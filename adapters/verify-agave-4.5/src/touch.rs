//! `EbpfVm::touched_memory` against what programs really wrote.
//!
//! Random programs store to stack and heap natively, through their frames in nested calls, through
//! builtins and past either end. They run over the same buffers one after the other, and the
//! buffers are cleared only as far as the VM says. Any byte it misses is found here at once, and
//! every backend must report the interpreter's results.

use crate::{
    agave_4_5_config,
    mem::{call, enc, held, loader, Host, Insn, MEMCPY, MEMSET},
    v3_elf,
};
use solana_sbpf::{
    aligned_memory::AlignedMemory,
    ebpf,
    elf::Executable,
    memory_region::{MemoryMapping, MemoryRegion},
    program::{FunctionRegistry, SBPFVersion},
    verifier::RequisiteVerifier,
    vm::{CallFrame, Config, EbpfVm, ExecutionMode},
};
use std::process::Command;

const PROGRAMS: u64 = 120;
/// Runs per program: the VM remembers how much a program needed.
const RUNS: usize = 3;
const STACK: u64 = ebpf::MM_STACK_START;
const HEAP: u64 = ebpf::MM_HEAP_START;

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
    /// An address in stack or heap, now and then across its end.
    fn address(&mut self, stack: u64, heap: u64, len: u64) -> u64 {
        let (base, size) = if self.below(2) == 0 { (STACK, stack) } else { (HEAP, heap) };
        base + match self.below(24) {
            0 => size - self.below(len + 1),
            1..=8 => self.below(size - len),
            9..=12 => size - len,
            _ => self.below(12_000.min(size - len)),
        }
    }
}

fn lddw(out: &mut Vec<Insn>, reg: u8, value: u64) {
    out.push(enc(0x18, reg, 0, 0, value as u32 as i32));
    out.push(enc(0, 0, 0, 0, (value >> 32) as i32));
}

/// The program, and where its recursive function starts.
fn program(rng: &mut Rng, stack: u64, heap: u64, v3: bool) -> (Vec<Insn>, usize) {
    let mut p = vec![enc(0xb7, 8, 0, 0, 0)];
    let mut calls = Vec::new();
    for _ in 0..1 + rng.below(12) {
        match rng.below(8) {
            0..=2 => {
                let (op, len) = [(0x73, 1), (0x6b, 2), (0x63, 4), (0x7b, 8)][rng.below(4) as usize];
                let to = rng.address(stack, heap, len);
                lddw(&mut p, 2, to);
                lddw(&mut p, 3, rng.0 | 0x0101_0101_0101_0101);
                p.push(enc(op, 2, 3, 0, 0));
            }
            3 => {
                let len = 1 + rng.below(3000);
                let to = rng.address(stack, heap, len);
                call(&mut p, MEMSET, [to, 0x5a, len, 0]);
            }
            4 => {
                let len = 1 + rng.below(600);
                let from = STACK + rng.below(4096 - len);
                call(&mut p, MEMCPY, [HEAP + 4096 + rng.below(heap - 4096 - len), from, len, 0]);
            }
            5 => {
                let from = rng.address(stack, heap, 8);
                lddw(&mut p, 2, from);
                p.push(enc(0x79, 4, 2, 0, 0)); // ldxdw r4, [r2]
                p.push(enc(0xaf, 8, 4, 0, 0)); // xor64 r8, r4
            }
            6 => p.push(enc(0x7a, 10, 0, -8 * (1 + rng.below(512) as i16), 0x77)), // stdw [r10 - k]
            _ => {
                let depth = if rng.below(6) == 0 { 58 + rng.below(9) } else { rng.below(12) };
                p.push(enc(0xb7, 1, 0, 0, depth as i32));
                calls.push(p.len());
                p.push(enc(0x85, 0, 1, 0, 0));
            }
        }
    }
    p.push(enc(0xbf, 0, 8, 0, 0)); // mov64 r0, r8
    p.push(enc(0x95, 0, 0, 0, 0));
    // f(n): mark both ends of the frame, recurse n times
    let f = p.len();
    p.extend([
        enc(0x7a, 10, 0, -4096, 0x11),
        enc(0x7a, 10, 0, -8, 0x22),
        enc(0x15, 1, 0, 2, 0), // jeq r1, 0, exit
        enc(0x07, 1, 0, 0, -1),
        enc(0x85, 0, 1, 0, 0),
        enc(0x95, 0, 0, 0, 0),
    ]);
    calls.push(f + 4);
    for at in calls {
        let imm = if v3 { f as i32 - at as i32 - 1 } else { function_key(f) as i32 };
        p[at][4..8].copy_from_slice(&imm.to_le_bytes());
    }
    (p, f)
}

fn function_key(pc: usize) -> u32 {
    ebpf::hash_symbol_name(&(pc as u64).to_le_bytes())
}

fn build(cfg: &Config, code: &[Insn], f: usize, v3: bool) -> Executable<Host> {
    let exe = if v3 {
        Executable::from_elf(&v3_elf(&[7; 32], code), loader(cfg)).expect("elf")
    } else {
        let mut functions = FunctionRegistry::default();
        functions.register_function(function_key(0), *b"entrypoint", 0).unwrap();
        functions.register_function(function_key(f), *b"f", f).unwrap();
        Executable::from_text_bytes(code.concat().leak(), loader(cfg), SBPFVersion::V0, functions)
            .expect("text")
    };
    exe.verify::<RequisiteVerifier>().expect("verify");
    let compiled = exe.jit_compile();
    if std::env::var("SBPF_JIT_BACKEND").is_ok_and(|b| b == "trjitt") {
        compiled.expect("compile");
    }
    exe
}

pub fn worker() {
    let mut cfg = agave_4_5_config(true);
    cfg.aligned_memory_mapping = false;
    let stack_len = cfg.stack_size();
    let mut stack = AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(stack_len);
    let mut heap = AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(256 << 10);
    let mut frames = vec![CallFrame::default(); cfg.max_call_depth];
    let (mut bounded, mut cleared) = (0, 0);
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    for i in 0..PROGRAMS {
        let v3 = i % 2 == 1;
        let heap_len = if i % 3 == 0 { 256 << 10 } else { 32 << 10 };
        let (code, f) = program(&mut rng, stack_len as u64, heap_len as u64, v3);
        let exe = build(&cfg, &code, f, v3);
        let budgets = [100_000, 100_000, rng.below(400)];
        for (run, budget) in budgets.into_iter().enumerate().take(RUNS) {
            // Every other program gets an account beside its input, so that a region table exists.
            let (mut input, mut account) = ([0u64; 8], [0u64; 8]);
            let mut regions = vec![
                exe.get_ro_region(),
                MemoryRegion::new(&raw mut stack.as_slice_mut()[..], STACK),
                MemoryRegion::new(&raw mut heap.as_slice_mut()[..heap_len], HEAP),
                MemoryRegion::new(
                    std::ptr::slice_from_raw_parts_mut((&raw mut input).cast::<u8>(), 64),
                    ebpf::MM_INPUT_START,
                ),
            ];
            if i % 4 < 2 {
                regions.push(MemoryRegion::new(
                    std::ptr::slice_from_raw_parts_mut((&raw mut account).cast::<u8>(), 64),
                    ebpf::MM_INPUT_START + 4096,
                ));
            }
            let mapping = unsafe { MemoryMapping::new(regions, &cfg, exe.get_sbpf_version()) }
                .expect("MemoryMapping");
            let mut host = Host { remaining: budget, mapping, price: (10, 250), calls: 0 };
            let mut vm =
                EbpfVm::new(exe.get_loader().clone(), exe.get_sbpf_version(), &mut host, stack_len);
            vm.registers[1] = ebpf::MM_INPUT_START;
            vm.track_touched_memory();
            let (cu, result) =
                vm.execute_program(&exe, &mut ExecutionMode::PreferJit, &mut frames);
            let touched = vm.touched_memory();
            drop(vm);
            drop(host);
            let hash = |bytes: &[u8]| {
                bytes.iter().enumerate().filter(|(_, b)| **b != 0).fold(0u64, |h, (at, b)| {
                    (h ^ (at as u64) << 8 ^ u64::from(*b)).wrapping_mul(0x100_0000_01b3).rotate_left(9)
                })
            };
            println!(
                "MEM|{i} v{} run {run}|{result:?} cu={cu} stack={:016x} heap={:016x}",
                if v3 { 3 } else { 0 },
                hash(stack.as_slice()),
                hash(heap.as_slice()),
            );
            let (s, h) = (touched.stack.min(stack_len), touched.heap.min(heap_len));
            if touched.stack != usize::MAX {
                bounded += 1;
                assert!(!touched.call_frames);
            }
            cleared += s + h;
            stack.as_slice_mut()[..s].fill(0);
            heap.as_slice_mut()[..h].fill(0);
            for (name, bytes, end) in [("stack", stack.as_slice(), s), ("heap", heap.as_slice(), h)] {
                if let Some(at) = bytes.iter().position(|b| *b != 0) {
                    panic!("program {i}, run {run}: {name} byte {at} is not zero, said to be written up to {end}");
                }
            }
        }
    }
    println!("STATS|{bounded}|{cleared}");
}

pub fn compare(exe: &std::path::Path) {
    let spawn = |backend: &'static str, preset: &'static str, track: &'static str| {
        let child = Command::new(exe)
            .arg("--touch-worker")
            .env("SBPF_JIT_BACKEND", backend)
            .env("TRJITT_OPT_PRESET", preset)
            .env("TRJITT_TRACK_MEMORY", track)
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("spawn");
        move || {
            let out = child.wait_with_output().expect("wait");
            let text = String::from_utf8_lossy(&out.stdout).into_owned();
            assert!(
                out.status.success(),
                "touched-memory worker {backend}/{preset}:\n{}\n{}",
                text.lines().last().unwrap_or(""),
                String::from_utf8_lossy(&out.stderr)
            );
            let lines: Vec<String> =
                text.lines().filter(|l| l.starts_with("MEM|")).map(str::to_owned).collect();
            let stats = text.lines().find_map(|l| l.strip_prefix("STATS|")).expect("stats");
            let (bounded, cleared) = stats.split_once('|').unwrap();
            (lines, bounded.parse::<usize>().unwrap(), cleared.parse::<usize>().unwrap())
        }
    };
    let runs = [
        ("trjitt", "quick", "1"),
        ("trjitt", "full", "1"),
        ("trjitt", "lazy", "1"),
        ("trjitt", "tiered", "1"),
        ("trjitt", "full", "0"),
    ]
    .map(|(b, p, t)| (p, t, spawn(b, p, t)));
    let (expected, none, all) = spawn("interpreter", "full", "1")();
    assert_eq!((expected.len(), none), (PROGRAMS as usize * RUNS, 0));
    assert!(expected.iter().any(|l| l.contains("CallDepthExceeded")));
    assert!(expected.iter().any(|l| l.contains("AccessViolation")));
    assert!(expected.iter().any(|l| l.contains("ExceededMaxInstructions")));
    for (preset, track, finish) in runs {
        let (lines, bounded, cleared) = finish();
        for (got, want) in lines.iter().zip(&expected) {
            assert_eq!(held(got), held(want), "touched memory, trjitt {preset}");
        }
        assert_eq!(lines.len(), expected.len());
        let native = cfg!(all(target_arch = "x86_64", target_os = "linux"));
        let tells = native && track == "1" && (preset == "quick" || preset == "full");
        // the interpreter does not say what it wrote, so a recorded run is not bounded
        let recorded = PROGRAMS as usize * RUNS.min(crate::recorded_runs() as usize);
        let bounds = if tells { expected.len() - recorded..=expected.len() } else { 0..=0 };
        assert!(bounds.contains(&bounded), "trjitt {preset}: {bounded} bounded runs");
        println!(
            "[agave-4.5.x touched memory, trjitt {preset}, TRJITT_TRACK_MEMORY={track}] {} runs equal, {bounded} bounded, {}% of the buffers cleared",
            lines.len(),
            cleared * 100 / all
        );
    }
}
