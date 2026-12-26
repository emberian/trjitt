//! Where a run ends, on every engine: directed programs for the edges of the unit meter, of calls
//! and of faults, and random texts the verifier accepts, each under many unit budgets.
//!
//! The reference is the interpreter of `solana-sbpf 0.27.0`, which is Agave 4.5.1's. Compared are
//! the error with its fields, the units consumed, `r0` after a success, the calls the host saw,
//! and every byte of stack, heap and input.

use crate::{
    agave_4_5_config,
    mem::{enc, Insn},
    v3_elf,
};
use solana_sbpf::{
    aligned_memory::AlignedMemory,
    ebpf,
    elf::Executable,
    error::{EbpfError, ProgramResult, StableResult},
    memory_region::{AccessType, MemoryMapping, MemoryRegion},
    program::{BuiltinProgram, FunctionRegistry, JitCompiler, SBPFVersion},
    verifier::RequisiteVerifier,
    vm::{CallFrame, Config, ContextObject, EbpfVm, EncryptedHostAddressToEbpfVm, ExecutionMode},
};
use std::{process::Command, ptr::NonNull, sync::Arc};

const TEXT: u64 = ebpf::MM_BYTECODE_START;
const STACK: u64 = ebpf::MM_STACK_START;
const HEAP: u64 = ebpf::MM_HEAP_START;
const INPUT: u64 = ebpf::MM_INPUT_START;
const HEAP_LEN: usize = 4096;
const INPUT_LEN: usize = 512;
const VERSIONS: [SBPFVersion; 4] = [SBPFVersion::V0, SBPFVersion::V1, SBPFVersion::V2, SBPFVersion::V3];

pub struct Host {
    remaining: u64,
    mapping: MemoryMapping,
    /// What each builtin saw: its units and arguments.
    seen: Vec<[u64; 5]>,
}
impl ContextObject for Host {
    fn consume(&mut self, amount: u64) {
        self.remaining = self.remaining.saturating_sub(amount);
    }
    fn get_remaining(&self) -> u64 {
        self.remaining
    }
    fn active_mapping_ptr(&mut self) -> NonNull<MemoryMapping> {
        NonNull::from_mut(&mut self.mapping)
    }
}
impl Host {
    /// `TransactionContext::compute_meter.consume_checked` of Agave 4.5.1.
    fn pay(&mut self, amount: u64) -> Result<(), EbpfError> {
        let short = self.remaining < amount;
        self.consume(amount);
        if short { Err(EbpfError::SyscallError("ComputationalBudgetExceeded".into())) } else { Ok(()) }
    }
    /// Charges `r1`, writes a word at `r2` unless that is 0, and fails if `r3` is 7.
    fn probe(&mut self, a: u64, b: u64, c: u64, d: u64) -> Result<u64, EbpfError> {
        self.seen.push([self.remaining, a, b, c, d]);
        self.pay(a)?;
        if b != 0 {
            match self.mapping.map(AccessType::Store, b, 8) {
                StableResult::Ok(h) => unsafe { (h.ptr_mut() as *mut u64).write_unaligned(self.remaining) },
                StableResult::Err(e) => return Err(e),
            }
        }
        if c == 7 { return Err(EbpfError::SyscallError("Refused".into())); }
        Ok(a ^ self.remaining)
    }
}
fn probe(mut vm: EncryptedHostAddressToEbpfVm<Host>, a: u64, b: u64, c: u64, d: u64, _: u64) {
    unsafe {
        vm.with_vm(|vm| {
            vm.program_result = match vm.context().probe(a, b, c, d) {
                Ok(v) => ProgramResult::Ok(v),
                Err(e) => ProgramResult::Err(e),
            }
        })
    }
}
fn cg_probe(jit: &mut JitCompiler<Host>) {
    jit.emit_external_call(probe);
}
fn probe_key() -> i32 {
    ebpf::hash_symbol_name(b"probe") as i32
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
    fn pick<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.below(of.len() as u64) as usize]
    }
}

/// A text. A call names its target slot; `text` encodes it for the version.
struct Program {
    code: Vec<Insn>,
    calls: Vec<(usize, usize)>,
    entry: usize,
}
impl Program {
    fn new() -> Self {
        Self { code: Vec::new(), calls: Vec::new(), entry: 0 }
    }
    fn i(&mut self, op: u8, dst: u8, src: u8, off: i16, imm: i32) -> &mut Self {
        self.code.push(enc(op, dst, src, off, imm));
        self
    }
    fn lddw(&mut self, dst: u8, v: u64) -> &mut Self {
        self.i(0x18, dst, 0, 0, v as u32 as i32).i(0, 0, 0, 0, (v >> 32) as i32)
    }
    /// A constant in two instructions on every version.
    fn word(&mut self, ver: SBPFVersion, dst: u8, v: u64) -> &mut Self {
        if ver.disable_lddw() {
            self.i(0xb4, dst, 0, 0, v as u32 as i32).i(0xf7, dst, 0, 0, (v >> 32) as i32)
        } else {
            self.lddw(dst, v)
        }
    }
    fn call(&mut self, to: usize) -> &mut Self {
        self.calls.push((self.code.len(), to));
        self.i(0x85, 0, 1, 0, 0)
    }
    fn probe(&mut self) -> &mut Self {
        self.i(0x85, 0, 0, 0, probe_key())
    }
    fn callx(&mut self, ver: SBPFVersion, r: u8) -> &mut Self {
        if ver.callx_uses_src_reg() {
            self.i(0x8d, 0, r, 0, 0)
        } else if ver.callx_uses_dst_reg() {
            self.i(0x8d, r, 0, 0, 0)
        } else {
            self.i(0x8d, 0, 0, 0, r as i32)
        }
    }
    fn exit(&mut self) -> &mut Self {
        self.i(0x95, 0, 0, 0, 0)
    }
}

fn function_key(pc: usize) -> u32 {
    ebpf::hash_symbol_name(&(pc as u64).to_le_bytes())
}

fn build(cfg: &Config, p: &Program, ver: SBPFVersion) -> Option<Executable<Host>> {
    let mut l = BuiltinProgram::<Host>::new_loader(cfg.clone());
    l.register_function("probe", (probe, cg_probe)).unwrap();
    let mut code = p.code.clone();
    let mut functions = FunctionRegistry::default();
    for &(at, to) in &p.calls {
        let imm = if ver.static_syscalls() { to as i32 - at as i32 - 1 } else { function_key(to) as i32 };
        code[at][4..8].copy_from_slice(&imm.to_le_bytes());
        functions.register_function(function_key(to), b"f".to_vec(), to).unwrap();
    }
    let exe = if ver.static_syscalls() && p.entry == 0 {
        Executable::from_elf(&v3_elf(&[7; 32], &code), Arc::new(l)).ok()?
    } else {
        if !p.calls.iter().any(|c| c.1 == p.entry) {
            functions.register_function(function_key(p.entry), b"entrypoint".to_vec(), p.entry).unwrap();
        } else {
            functions.unregister_function(function_key(p.entry));
            functions.register_function(function_key(p.entry), b"entrypoint".to_vec(), p.entry).unwrap();
        }
        Executable::from_text_bytes(code.concat().leak(), Arc::new(l), ver, functions).ok()?
    };
    exe.verify::<RequisiteVerifier>().ok()?;
    let compiled = exe.jit_compile();
    if std::env::var("SBPF_JIT_BACKEND").is_ok_and(|b| b.starts_with("trjitt")) {
        if let Err(e) = compiled {
            println!("REFUSED|{e:?}");
        }
    }
    Some(exe)
}

struct Room {
    stack: AlignedMemory<{ ebpf::HOST_ALIGN }>,
    heap: AlignedMemory<{ ebpf::HOST_ALIGN }>,
    frames: Vec<CallFrame>,
}

fn run(room: &mut Room, exe: &Executable<Host>, budget: u64) -> (String, u64) {
    let cfg = exe.get_config().clone();
    room.stack.as_slice_mut().fill(0);
    room.heap.as_slice_mut().fill(0);
    let mut input: Vec<u64> = (0..INPUT_LEN as u64 / 8).map(|i| i.wrapping_mul(0x0101_0203_0508_0D15)).collect();
    let bytes = std::ptr::slice_from_raw_parts_mut(input.as_mut_ptr().cast::<u8>(), INPUT_LEN);
    let regions = vec![
        exe.get_ro_region(),
        MemoryRegion::new(&raw mut room.stack.as_slice_mut()[..], STACK),
        MemoryRegion::new(&raw mut room.heap.as_slice_mut()[..], HEAP),
        MemoryRegion::new(bytes, INPUT),
    ];
    let mapping = unsafe { MemoryMapping::new(regions, &cfg, exe.get_sbpf_version()) }.expect("mapping");
    let mut host = Host { remaining: budget, mapping, seen: Vec::new() };
    let mut vm = EbpfVm::new(exe.get_loader().clone(), exe.get_sbpf_version(), &mut host, cfg.stack_size());
    vm.registers[1] = INPUT;
    let (cu, result) = vm.execute_program(exe, &mut ExecutionMode::PreferJit, &mut room.frames);
    drop(vm);
    let hash = |b: &[u8]| {
        b.iter().enumerate().filter(|(_, b)| **b != 0).fold(0u64, |h, (at, b)| {
            (h ^ (at as u64) << 8 ^ u64::from(*b)).wrapping_mul(0x100_0000_01b3).rotate_left(9)
        })
    };
    let words: Vec<u8> = input.iter().flat_map(|w| w.to_le_bytes()).collect();
    (
        format!(
            "{result:?}|{cu}|{}|{:?}|{:x}.{:x}.{:x}",
            host.remaining, host.seen, hash(room.stack.as_slice()), hash(room.heap.as_slice()), hash(&words)
        ),
        cu,
    )
}

type Directed = fn(&mut Program, SBPFVersion);
/// `f(r9)` calls itself until `r9` is 0, then `last` runs in that frame.
fn deep(p: &mut Program, ver: SBPFVersion, depth: i32, last: impl Fn(&mut Program, SBPFVersion)) {
    p.i(0xb7, 1, 0, 0, depth);
    let f = p.code.len() + 2;
    p.call(f).exit();
    p.i(0x15, 1, 0, 3, 0).i(0x07, 1, 0, 0, -1).call(f).exit();
    last(p, ver);
    p.exit();
}
/// A call to the second slot of the constant load in front of it.
fn into_constant(p: &mut Program, ver: SBPFVersion) {
    p.word(ver, 3, 0x77_0000_0001);
    let to = p.code.len() - 1;
    p.call(to);
}

const DIRECTED: &[(&str, Directed)] = &[
    ("call into a constant", |p, v| { into_constant(p, v); p.exit(); }),
    ("call into a constant, last frame but one", |p, v| deep(p, v, 61, into_constant)),
    ("call into a constant, last frame", |p, v| deep(p, v, 62, into_constant)),
    ("recursion past the last frame", |p, v| deep(p, v, 63, |_, _| ())),
    ("recursion to the last frame", |p, v| deep(p, v, 62, |_, _| ())),
    ("callx into a constant", |p, v| { p.word(v, 3, TEXT + 8).callx(v, 3).exit(); }),
    ("callx in front of the text", |p, v| { p.word(v, 3, TEXT - 8).callx(v, 3).exit(); }),
    ("callx behind the text", |p, v| { p.word(v, 3, TEXT + 32).callx(v, 3).exit(); }),
    ("callx behind the text, last frame", |p, v| deep(p, v, 62, |p, v| { p.word(v, 3, TEXT + 8000).callx(v, 3); })),
    ("callx, crooked address", |p, v| { p.word(v, 3, TEXT + 8 * 4 + 5).callx(v, 3).exit().i(0xb7, 0, 0, 0, 9).exit(); }),
    ("callx to zero", |p, v| { p.i(0xb7, 3, 0, 0, 0).callx(v, 3).exit(); }),
    ("no exit", |p, _| { p.i(0xb7, 0, 0, 0, 1).i(0xb7, 0, 0, 0, 2); }),
    ("no exit behind a call", |p, _| { p.i(0xb7, 1, 0, 0, 3).i(0xb7, 2, 0, 0, 0).probe(); }),
    ("entry inside a constant", |p, v| { p.word(v, 3, 5).exit(); p.entry = 1; }),
    ("free call", |p, _| { p.i(0xb7, 1, 0, 0, 0).i(0xb7, 2, 0, 0, 0).probe().probe().exit(); }),
    ("calls at a price", |p, _| {
        for _ in 0..3 { p.i(0xb7, 1, 0, 0, 5).i(0xbf, 2, 10, 0, 0).i(0x07, 2, 0, 0, -64); if p.code.len() > 90 { break; } p.probe(); }
        p.exit();
    }),
    ("call that is refused", |p, _| { p.i(0xb7, 1, 0, 0, 3).i(0xb7, 2, 0, 0, 0).i(0xb7, 3, 0, 0, 7).probe().exit(); }),
    ("call that faults", |p, _| { p.i(0xb7, 1, 0, 0, 3).i(0xb7, 2, 0, 0, 64).probe().exit(); }),
    ("call with a huge price", |p, _| { p.i(0xb7, 1, 0, 0, -1).i(0xb7, 2, 0, 0, 0).probe().exit(); }),
    ("call of nobody", |p, _| { p.i(0xb7, 0, 0, 0, 0).i(0x85, 0, 0, 0, 0x1234567).exit(); }),
    ("call of nobody, last frame", |p, v| deep(p, v, 62, |p, _| { p.i(0x85, 0, 0, 0, 0x1234567); })),
    ("call with source 2", |p, _| { p.i(0xb7, 0, 0, 0, 0).i(0x85, 0, 2, 0, 0).exit(); }),
    ("call out of the text", |p, _| { p.i(0xb7, 0, 0, 0, 0).i(0x85, 0, 1, 0, 7000).exit(); }),
    ("call in front of the text", |p, _| { p.i(0xb7, 0, 0, 0, 0).i(0x85, 0, 1, 0, -7000).exit(); }),
    ("call out of the text, last frame", |p, v| deep(p, v, 62, |p, _| { p.i(0x85, 0, 1, 0, 7000); })),
    ("constant with odd second slot", |p, v| {
        if v.disable_lddw() { p.i(0xb7, 0, 0, 0, 1); } else { p.i(0x18, 3, 0, 0, 5).i(0, 7, 3, 99, 6).i(0xbf, 0, 3, 0, 0); }
        p.exit();
    }),
    ("constant with odd first slot", |p, v| {
        if v.disable_lddw() { p.i(0xb7, 0, 0, 0, 1); } else { p.i(0x18, 3, 5, 77, -5).i(0, 0, 0, 0, 6).i(0xbf, 0, 3, 0, 0); }
        p.exit();
    }),
    ("exit with odd fields", |p, _| { p.i(0xb7, 0, 0, 0, 4).i(0x95, 3, 2, 9, 9); }),
];

/// Operation codes by their operands. Those a version does not know are dropped by its verifier.
const ALU: [u8; 13] = [0x00, 0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0x90, 0xa0, 0xb0, 0xc0, 0xd0];
const JUMP: [u8; 11] = [0x10, 0x20, 0x30, 0x40, 0x50, 0x60, 0x70, 0xa0, 0xb0, 0xc0, 0xd0];
const WORDS: [u64; 14] = [0, 1, 2, 7, 8, 31, 63, 64, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, 1 << 63, u64::MAX, u64::MAX - 1];

fn random(r: &mut Rng, ver: SBPFVersion) -> Program {
    let mut p = Program::new();
    let n = 4 + r.below(28) as usize;
    let mut jumps = Vec::new();
    while p.code.len() < n {
        let (d, s) = (r.below(10) as u8, r.below(11) as u8);
        let small = if r.below(3) == 0 { r.pick(&WORDS) as i32 } else { r.below(40) as i32 - 6 };
        match r.below(32) {
            0..=3 => { let w = r.pick(&WORDS); p.word(ver, d, w); }
            4..=6 => {
                let base = r.pick(&[TEXT, STACK, STACK + 4096, HEAP, HEAP + HEAP_LEN as u64, INPUT, INPUT + INPUT_LEN as u64, 0]);
                let by = r.below(48).wrapping_sub(16);
                p.word(ver, d, base.wrapping_add(by));
            }
            7..=10 => { let c = r.pick(&[4u8, 7, 0xc, 0xf, 6, 0xe]); let op = r.pick(&ALU); p.i(op | c, d, s, 0, small); }
            11 => { p.i(r.pick(&[0xd4, 0xdc]), d, 0, 0, r.pick(&[16, 32, 64])); }
            12 => { p.i(r.pick(&[0x84, 0x87]), d, 0, 0, 0); }
            13..=17 => {
                let op = if ver.move_memory_instruction_classes() {
                    r.pick(&[0x2c, 0x3c, 0x8c, 0x9c, 0x27, 0x37, 0x87, 0x97, 0x2f, 0x3f, 0x8f, 0x9f])
                } else {
                    r.pick(&[0x71, 0x69, 0x61, 0x79, 0x72, 0x6a, 0x62, 0x7a, 0x73, 0x6b, 0x63, 0x7b])
                };
                let load = matches!(op, 0x71 | 0x69 | 0x61 | 0x79 | 0x2c | 0x3c | 0x8c | 0x9c);
                let off = r.below(64) as i16 - 40;
                let base = if r.below(3) == 0 { 10 } else { s };
                if load { p.i(op, d, base, off, 0); } else { p.i(op, base, d, off, small); }
            }
            18..=22 => {
                jumps.push(p.code.len());
                let c = r.pick(&[5u8, 0xd, 6, 0xe]);
                if r.below(5) == 0 { p.i(5, 0, 0, 0, 0); } else { let op = r.pick(&JUMP); p.i(op | c, d, s, 0, small); }
            }
            23..=25 => { let to = r.below(n as u64) as usize; p.call(to); }
            26 => { let to = TEXT + r.below(8 * n as u64 + 16); p.word(ver, d, to).callx(ver, d); }
            27 => { p.callx(ver, d); }
            28..=29 => {
                let at = r.pick(&[0, HEAP + 16, STACK + 32, HEAP + HEAP_LEN as u64 - 7]);
                let price = r.below(24) as i32;
                p.word(ver, 2, at).i(0xb7, 1, 0, 0, price).probe();
            }
            30 if ver.manual_stack_frame_bump() => { p.i(0x07, 10, 0, 0, r.pick(&[-64, 64, 128, -4096])); }
            _ => { p.exit(); }
        }
    }
    if r.below(8) != 0 { p.exit(); }
    let len = p.code.len();
    for at in jumps {
        for _ in 0..8 {
            let to = r.below(len as u64) as usize;
            p.code[at][2..4].copy_from_slice(&((to as i64 - at as i64 - 1) as i16).to_le_bytes());
            if p.code[to][0] != 0 { break; }
        }
    }
    p
}

/// Random texts until `count` of them pass the verifier.
pub fn worker(seed: u64, count: u64) {
    let mut cfg = agave_4_5_config(true);
    cfg.aligned_memory_mapping = false;
    let mut room = Room {
        stack: AlignedMemory::zero_filled(cfg.stack_size()),
        heap: AlignedMemory::zero_filled(HEAP_LEN),
        frames: vec![CallFrame::default(); cfg.max_call_depth],
    };
    if seed == 1 {
        for (name, make) in DIRECTED {
            for ver in VERSIONS {
                let mut p = Program::new();
                make(&mut p, ver);
                let Some(exe) = build(&cfg, &p, ver) else { println!("EDGE|{name}|{ver:?}|-|rejected"); continue };
                // The same budgets on every engine, whatever it says it used.
                let last = if name.contains("frame") { 330 } else { 24 };
                for budget in (0..=last).chain([1000]) {
                    println!("EDGE|{name}|{ver:?}|{budget}|{}", run(&mut room, &exe, budget).0);
                }
            }
        }
    }
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut done = 0;
    while done < count {
        let ver = VERSIONS[(done % 4) as usize];
        let mut own = Rng(rng.0 ^ 0x5DEE_CE66);
        rng.below(2);
        let p = random(&mut own, ver);
        let id = rng.0;
        let Some(exe) = build(&cfg, &p, ver) else { continue };
        done += 1;
        for budget in [300, own.below(12), own.below(40), own.below(200)] {
            println!("EDGE|{id:016x}|{ver:?}|{budget}|{}", run(&mut room, &exe, budget).0);
        }
        if std::env::var("EDGE_SHOW").is_ok_and(|s| s == format!("{id:016x}")) {
            for (pc, i) in p.code.iter().enumerate() { println!("SHOW|{pc}|{i:02x?}"); }
            println!("SHOW|calls {:?}", p.calls);
        }
    }
}

const ENGINES: [(&str, &str); 5] =
    [("agave", "full"), ("trjitt", "quick"), ("trjitt", "full"), ("trjitt", "lazy"), ("trjitt-sem", "full")];

pub fn compare(exe: &std::path::Path) {
    let count = std::env::var("EDGE_PROGRAMS").ok().and_then(|n| n.parse().ok()).unwrap_or(4000u64);
    let seeds = std::env::var("EDGE_SEEDS").ok().and_then(|n| n.parse().ok()).unwrap_or(4u64);
    let spawn = |backend: &str, preset: &str, seed: u64| {
        let child = Command::new(exe)
            .args(["--edge-worker", &seed.to_string(), &(count / seeds).to_string()])
            .env("SBPF_JIT_BACKEND", backend)
            .env("TRJITT_OPT_PRESET", preset)
            // a recorded run is interpreted, and there would be a profile a program
            .env_remove("TRJITT_PROFILE_DIR")
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("spawn");
        std::thread::spawn(move || {
            let out = child.wait_with_output().expect("wait");
            assert!(out.status.success(), "edge worker: {}", String::from_utf8_lossy(&out.stderr));
            String::from_utf8_lossy(&out.stdout).lines().map(str::to_owned).collect::<Vec<_>>()
        })
    };
    let mut differ = 0;
    let all: Vec<_> = (1..=seeds)
        .map(|s| (spawn("interpreter", "full", s), ENGINES.map(|(b, p)| spawn(b, p, s))))
        .collect();
    let mut totals = [[0usize; 4]; ENGINES.len()];
    let mut kinds = std::collections::BTreeMap::<String, usize>::new();
    for (want, got) in all {
        let want = want.join().unwrap();
        for l in &want {
            let e = l.split('|').nth(4).unwrap_or("");
            *kinds.entry(e.split(['(', ' ']).take(2).collect::<Vec<_>>().join(" ")).or_default() += 1;
        }
        for (e, got) in got.into_iter().enumerate() {
            let got: Vec<_> = got.join().unwrap();
            totals[e][3] += got.iter().filter(|l| l.starts_with("REFUSED")).count();
            let got: Vec<_> = got.into_iter().filter(|l| !l.starts_with("REFUSED")).collect();
            assert_eq!(got.len(), want.len());
            for (g, w) in got.iter().zip(&want) {
                totals[e][0] += 1;
                if g == w { continue; }
                // memory after a failed run is nobody's to read
                let cut = |l: &str| l.rsplit_once('|').map(|x| x.0.to_owned()).unwrap_or_default();
                if cut(g) == cut(w) && w.contains("|Err(") { totals[e][1] += 1; continue; }
                totals[e][2] += 1;
                differ += usize::from(ENGINES[e].0 != "agave");
                println!("DIFF {}/{}\n  want {w}\n  got  {g}", ENGINES[e].0, ENGINES[e].1);
            }
        }
    }
    println!("reference ends: {kinds:?}");
    for (e, [n, soft, hard, refused]) in ENGINES.iter().zip(totals) {
        println!("[agave-4.5.x edges, {}/{}] {n} runs, {hard} differ, {soft} only in memory after a failure, {refused} texts without an image", e.0, e.1);
    }
    assert_eq!(differ, 0, "runs that end differently from Agave's interpreter");
}
