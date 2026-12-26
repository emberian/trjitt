//! `sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_` answered by the library, against
//! the same calls answered by a host builtin.
//!
//! The builtin follows `syscalls/src/mem_ops.rs` of Agave 4.5.1 step by step: charge
//! `max(10, len / 250)`, then the overlap check of `sol_memcpy_`, then the destination with the
//! copy-on-write handler, then the source. Every case runs as an sBPF v0 text and as a v3 ELF. The
//! interpreter's observables are the reference, and the number of calls that reached the builtin
//! shows which ones the library answered.

use crate::{agave_4_5_config, v3_elf};
use solana_sbpf::{
    aligned_memory::AlignedMemory,
    ebpf,
    elf::Executable,
    error::{EbpfError, ProgramResult, StableResult},
    memory_region::{AccessType, MemoryMapping, MemoryRegion},
    program::{BuiltinProgram, FunctionRegistry, JitCompiler, SBPFVersion},
    trjitt_jit::runtime_stats,
    verifier::RequisiteVerifier,
    vm::{CallFrame, Config, ContextObject, EbpfVm, EncryptedHostAddressToEbpfVm, ExecutionMode},
};
use std::{cell::RefCell, process::Command, ptr::NonNull, rc::Rc, sync::Arc};

pub const MEMCPY: &[u8] = b"sol_memcpy_";
const MEMMOVE: &[u8] = b"sol_memmove_";
pub const MEMSET: &[u8] = b"sol_memset_";
const MEMCMP: &[u8] = b"sol_memcmp_";

pub struct Host {
    pub remaining: u64,
    pub mapping: MemoryMapping,
    pub price: (u64, u64),
    pub calls: u32,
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
    fn load(&mut self, va: u64, n: u64) -> Result<*const u8, EbpfError> {
        if n == 0 {
            return Ok(NonNull::<u8>::dangling().as_ptr());
        }
        match self.mapping.map(AccessType::Load, va, n) {
            StableResult::Ok(hb) => Ok(hb.ptr() as *const u8),
            StableResult::Err(e) => Err(e),
        }
    }
    fn store(&mut self, va: u64, n: u64) -> Result<*mut u8, EbpfError> {
        if n == 0 {
            return Ok(NonNull::<u8>::dangling().as_ptr());
        }
        match self.mapping.map_with_access_violation_handler(AccessType::Store, va, n) {
            StableResult::Ok(hb) => Ok(hb.ptr_mut() as *mut u8),
            StableResult::Err(e) => Err(e),
        }
    }
    fn mem_op(&mut self, name: &[u8], a: u64, b: u64, n: u64, out: u64) -> Result<u64, EbpfError> {
        self.calls += 1;
        let cost = self.price.0.max(n / self.price.1);
        let short = self.remaining < cost;
        self.consume(cost);
        if short {
            return Err(EbpfError::SyscallError("Computational budget exceeded".into()));
        }
        if name == MEMCPY && a.abs_diff(b) < n {
            return Err(EbpfError::SyscallError("Overlapping copy".into()));
        }
        let bytes = n as usize;
        unsafe {
            if name == MEMSET {
                self.store(a, n)?.write_bytes(b as u8, bytes);
            } else if name == MEMCMP {
                let x = std::slice::from_raw_parts(self.load(a, n)?, bytes);
                let y = std::slice::from_raw_parts(self.load(b, n)?, bytes);
                let diff = x
                    .iter()
                    .zip(y)
                    .find(|(p, q)| p != q)
                    .map_or(0, |(p, q)| i32::from(*p) - i32::from(*q));
                let to = self.store(out, 4)? as *mut i32;
                if !to.is_aligned() {
                    return Err(EbpfError::SyscallError("Unaligned pointer".into()));
                }
                to.write(diff);
            } else {
                let to = self.store(a, n)?;
                std::ptr::copy(self.load(b, n)?, to, bytes);
            }
        }
        Ok(0)
    }
}

macro_rules! builtins {
    ($($call:ident $codegen:ident $name:ident),*) => {$(
        fn $call(mut vm: EncryptedHostAddressToEbpfVm<Host>, a: u64, b: u64, n: u64, o: u64, _: u64) {
            unsafe { vm.with_vm(|vm| {
                vm.program_result = match vm.context().mem_op($name, a, b, n, o) {
                    Ok(v) => ProgramResult::Ok(v),
                    Err(e) => ProgramResult::Err(e),
                };
            }) }
        }
        fn $codegen(jit: &mut JitCompiler<Host>) {
            jit.emit_external_call($call);
        }
    )*};
}
builtins!(memcpy cg_memcpy MEMCPY, memmove cg_memmove MEMMOVE, memset cg_memset MEMSET, memcmp cg_memcmp MEMCMP);

pub fn loader(config: &Config) -> Arc<BuiltinProgram<Host>> {
    let mut l = BuiltinProgram::<Host>::new_loader(config.clone());
    l.register_function("sol_memcpy_", (memcpy, cg_memcpy)).unwrap();
    l.register_function("sol_memmove_", (memmove, cg_memmove)).unwrap();
    l.register_function("sol_memset_", (memset, cg_memset)).unwrap();
    l.register_function("sol_memcmp_", (memcmp, cg_memcmp)).unwrap();
    Arc::new(l)
}

/// Guest addresses. `A` and `B` touch, and so do their guest addresses' neighbours; `COW` waits
/// for its private copy; `RO` is read-only for good.
const HEAP: u64 = ebpf::MM_HEAP_START;
const INPUT: u64 = ebpf::MM_INPUT_START;
const A: u64 = INPUT + 0x1000;
const B: u64 = A + ACCOUNT;
const COW: u64 = INPUT + 0x4000;
const RO: u64 = INPUT + 0x6000;
const BIG: u64 = INPUT + 0x10000;
const ACCOUNT: u64 = 0x1000;
const BIG_LEN: u64 = 0x4000;
const RESULT: u64 = INPUT + 256;

pub type Insn = [u8; 8];
pub fn enc(opc: u8, dst: u8, src: u8, off: i16, imm: i32) -> Insn {
    let mut b = [0u8; 8];
    b[0] = opc;
    b[1] = dst | src << 4;
    b[2..4].copy_from_slice(&off.to_le_bytes());
    b[4..8].copy_from_slice(&imm.to_le_bytes());
    b
}
pub fn call(out: &mut Vec<Insn>, name: &[u8], args: [u64; 4]) {
    for (r, v) in args.into_iter().enumerate() {
        out.push(enc(0x18, r as u8 + 1, 0, 0, v as u32 as i32));
        out.push(enc(0, 0, 0, 0, (v >> 32) as i32));
    }
    out.push(enc(0x85, 0, 0, 0, ebpf::hash_symbol_name(name) as i32));
}

/// Instructions after the last call: `AFTER` of them.
const AFTER: u64 = 7;
/// Warm-up call, the case's calls, then r0 and the sign-extended comparison result into the input.
fn program(calls: &[(&[u8], [u64; 4])]) -> Vec<Insn> {
    let mut p = vec![enc(0xbf, 6, 1, 0, 0)];
    call(&mut p, MEMSET, [HEAP, 0x5a, 16, 0]);
    for (name, args) in calls {
        call(&mut p, name, *args);
    }
    p.extend([
        enc(0x61, 7, 6, 256, 0), // ldxw r7, [r6 + 256]
        enc(0x67, 7, 0, 0, 32),  // lsh64 r7, 32
        enc(0xc7, 7, 0, 0, 32),  // arsh64 r7, 32
        enc(0x7b, 6, 7, 264, 0), // stxdw [r6 + 264], r7
        enc(0x7b, 6, 0, 272, 0), // stxdw [r6 + 272], r0
        enc(0xbf, 0, 7, 0, 0),   // mov64 r0, r7
        enc(0x95, 0, 0, 0, 0),
    ]);
    p
}

struct Outcome {
    line: String,
    ok: Option<u64>,
    cu: u64,
    calls: u32,
}

/// One execution over fresh memory.
fn run(exe: &Executable<Host>, budget: u64, price: (u64, u64), stack_bytes: usize) -> Outcome {
    let cfg = exe.get_config().clone();
    let fill = |len: u64, salt: u64| -> Vec<u64> {
        // Eight-byte elements keep account data aligned like Agave's.
        (0..len / 8).map(|i| (i / 40 + salt).wrapping_mul(0x0101_0101_0101_0101)).collect()
    };
    let mut stack = AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(cfg.stack_size());
    let mut heap = AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(4096);
    let mut input = fill(1024, 3);
    let mut a = fill(ACCOUNT, 11);
    let mut b = fill(ACCOUNT, 12);
    let mut big = fill(BIG_LEN, 13);
    let shared = fill(ACCOUNT, 14);
    let ro = fill(ACCOUNT, 11);
    let private = Rc::new(RefCell::new(None::<Vec<u64>>));
    let bytes = |v: &mut Vec<u64>| {
        std::ptr::slice_from_raw_parts_mut(v.as_mut_ptr() as *mut u8, v.len() * 8)
    };
    let shared_bytes = std::ptr::slice_from_raw_parts(shared.as_ptr() as *const u8, shared.len() * 8);
    let mut cow = MemoryRegion::new(shared_bytes, COW);
    cow.access_violation_handler_payload = Some(0);
    let regions = vec![
        exe.get_ro_region(),
        MemoryRegion::new(&raw mut stack.as_slice_mut()[..stack_bytes], ebpf::MM_STACK_START),
        MemoryRegion::new(&raw mut heap.as_slice_mut()[..], HEAP),
        MemoryRegion::new(bytes(&mut input), INPUT),
        MemoryRegion::new(bytes(&mut a), A),
        MemoryRegion::new(bytes(&mut b), B),
        cow,
        MemoryRegion::new(
            std::ptr::slice_from_raw_parts(ro.as_ptr() as *const u8, ro.len() * 8),
            RO,
        ),
        MemoryRegion::new(bytes(&mut big), BIG),
    ];
    let (copy, original) = (private.clone(), shared.clone());
    let mapping = unsafe {
        MemoryMapping::new_with_access_violation_handler(
            regions,
            &cfg,
            exe.get_sbpf_version(),
            Box::new(move |region, _max, access, _va, _len| {
                if access == AccessType::Store && region.access_violation_handler_payload == Some(0) {
                    let mut slot = copy.borrow_mut();
                    let data = slot.insert(original.clone());
                    let len = data.len() * 8;
                    region.redirect(std::ptr::slice_from_raw_parts_mut(data.as_mut_ptr() as *mut u8, len));
                }
            }),
        )
        .expect("MemoryMapping")
    };
    let mut host = Host { remaining: budget, mapping, price, calls: 0 };
    let stack_len = cfg.stack_size();
    let mut vm = EbpfVm::new(exe.get_loader().clone(), exe.get_sbpf_version(), &mut host, stack_len);
    vm.registers[1] = INPUT;
    // Copy-on-write swaps the region table in the middle of a tracked run.
    vm.track_touched_memory();
    let mut frames = vec![CallFrame::default(); cfg.max_call_depth];
    let (cu, result) = vm.execute_program(exe, &mut ExecutionMode::PreferJit, &mut frames);
    let touched = vm.touched_memory();
    drop(vm);
    let calls = host.calls;
    drop(host);
    for (bytes, end) in [(stack.as_slice(), touched.stack), (heap.as_slice(), touched.heap)] {
        assert!(bytes.iter().skip(end).all(|b| *b == 0), "written past {end}");
    }
    assert!(shared == fill(ACCOUNT, 14), "the shared original was written");
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    let empty = Vec::new();
    let private = private.borrow();
    let words = |s: &[u8]| s.iter().fold(0u64, |h, x| (h ^ u64::from(*x)).wrapping_mul(0x100_0000_01b3));
    for part in [&input, &a, &b, &big, private.as_ref().unwrap_or(&empty)] {
        for w in part {
            hash = (hash ^ w).wrapping_mul(0x100_0000_01b3).rotate_left(7);
        }
    }
    let ok = match &result {
        ProgramResult::Ok(v) => Some(*v),
        ProgramResult::Err(_) => None,
    };
    Outcome {
        line: format!(
            "{result:?} cu={cu} r0={:#x} mem={hash:016x} heap={:016x} copied={}",
            input[34],
            words(heap.as_slice()),
            private.is_some()
        ),
        ok,
        cu,
        calls,
    }
}

/// `host` is how many of the case's calls the builtin must see with the library in front.
struct Case {
    name: &'static str,
    calls: Vec<(&'static [u8], [u64; 4])>,
    host: u32,
    error: &'static str,
}

fn cases() -> Vec<Case> {
    let c = |name, f: &'static [u8], args, host, error| Case { name, calls: vec![(f, args)], host, error };
    vec![
        c("memcpy between accounts", MEMCPY, [A + 8, B + 24, 200, 0], 0, ""),
        c("memcpy of nothing", MEMCPY, [0, 0, 0, 0], 0, ""),
        c("memcpy, touching operands", MEMCPY, [A + 64, A, 64, 0], 0, ""),
        c("memcpy, overlap by one", MEMCPY, [A + 63, A, 64, 0], 1, "Overlapping copy"),
        c("memcpy, overlap below", MEMCPY, [A, A + 63, 64, 0], 1, "Overlapping copy"),
        c("memcpy onto itself", MEMCPY, [A, A, 64, 0], 1, "Overlapping copy"),
        c("memcpy, overlap in unmapped memory", MEMCPY, [16, 8, 64, 0], 1, "Overlapping copy"),
        c("memmove upwards", MEMMOVE, [A + 24, A, 500, 0], 0, ""),
        c("memmove downwards", MEMMOVE, [A, A + 24, 500, 0], 0, ""),
        c("memmove by one, both ways", MEMMOVE, [A + 1, A, 300, 0], 0, ""),
        c("memmove down by one", MEMMOVE, [A + 300, A + 301, 300, 0], 0, ""),
        c("memmove across accounts", MEMMOVE, [B - 16, BIG, 32, 0], 1, "AccessViolation"),
        c("memcpy to the end of an account", MEMCPY, [B - 32, BIG, 32, 0], 0, ""),
        c("memcpy across accounts, destination", MEMCPY, [B - 31, BIG, 32, 0], 1, "AccessViolation"),
        c("memcpy across accounts, source", MEMCPY, [BIG, B - 1, 32, 0], 1, "AccessViolation"),
        c("memset across accounts", MEMSET, [B - 1, 7, 2, 0], 1, "AccessViolation"),
        c("memcmp across accounts", MEMCMP, [B - 1, BIG, 2, RESULT], 1, "AccessViolation"),
        c("memcpy onto a pending copy", MEMCPY, [COW + 40, BIG, 64, 0], 1, ""),
        c("memset onto a pending copy", MEMSET, [COW + 40, 9, 64, 0], 1, ""),
        c("memmove within a pending copy", MEMMOVE, [COW + 40, COW, 64, 0], 1, ""),
        c("memcpy from a pending copy", MEMCPY, [A, COW + 40, 64, 0], 0, ""),
        Case {
            name: "second write to a copy",
            calls: vec![(MEMSET, [COW, 1, 32, 0]), (MEMCPY, [COW + 64, BIG, 64, 0]), (MEMCPY, [A, COW, 128, 0])],
            host: 1,
            error: "",
        },
        c("copy past the end of a pending copy", MEMCPY, [COW + ACCOUNT - 8, BIG, 16, 0], 1, "AccessViolation"),
        c("memcpy onto a read-only account", MEMCPY, [RO, BIG, 8, 0], 1, "AccessViolation"),
        c("memset in a gap", MEMSET, [RO + ACCOUNT, 1, 1, 0], 1, "AccessViolation"),
        c("memset, wrapping length", MEMSET, [A, 1, u64::MAX - 5, 0], 1, "budget exceeded"),
        c("memcmp equal, unaligned", MEMCMP, [A + 3, RO + 3, 300, RESULT], 0, ""),
        c("memcmp of 32 bytes, less", MEMCMP, [A + 1, B + 1, 32, RESULT], 0, ""),
        c("memcmp of 32 bytes, greater", MEMCMP, [B + 1, A + 1, 32, RESULT], 0, ""),
        c("memcmp of 700 bytes, late difference", MEMCMP, [A + 5, A + 325, 700, RESULT], 0, ""),
        c("memcmp, result at an odd address", MEMCMP, [A, B, 8, RESULT + 1], 1, "Unaligned pointer"),
        c("memcmp, result onto a pending copy", MEMCMP, [A, B, 8, COW], 1, ""),
        c("memcmp, result onto a read-only account", MEMCMP, [A, B, 8, RO], 1, "AccessViolation"),
        c("long memcpy, not yet priced", MEMCPY, [BIG, BIG + 0x2000, 5000, 0], 1, ""),
        Case {
            name: "long memcpy, priced",
            calls: vec![(MEMCPY, [BIG, BIG + 0x2000, 5000, 0]), (MEMCPY, [BIG + 0x2000, BIG, 2760, 0])],
            host: 1,
            error: "",
        },
    ]
}

/// Prints one line of observables for each execution, and `calls=` after them.
pub fn worker() {
    let mut cfg = agave_4_5_config(true);
    cfg.aligned_memory_mapping = false; // accounts share the input's 4 GiB, as in ABI v1
    let build = |v3: bool, code: &[Insn]| {
        let exe = if v3 {
            Executable::from_elf(&v3_elf(&[7; 32], code), loader(&cfg)).expect("elf")
        } else {
            Executable::from_text_bytes(
                code.concat().leak(),
                loader(&cfg),
                SBPFVersion::V0,
                FunctionRegistry::default(),
            )
            .expect("text")
        };
        exe.verify::<RequisiteVerifier>().expect("verify");
        let compiled = exe.jit_compile();
        if std::env::var("SBPF_JIT_BACKEND").is_ok_and(|b| b == "trjitt") {
            compiled.expect("compile");
        }
        exe
    };
    let full = cfg.stack_size();
    let agave = (10, 250);
    for v3 in [false, true] {
        for case in cases() {
            let code = program(&case.calls);
            let tag = format!("v{} {}", if v3 { 3 } else { 0 }, case.name);
            let out = run(&build(v3, &code), 100_000, agave, full);
            assert!(
                if case.error.is_empty() { out.ok.is_some() } else { out.line.contains(case.error) },
                "{tag}: {}",
                out.line
            );
            println!("MEM|{tag}|{}|calls={} want={}", out.line, out.calls, case.host + 1);
            if case.error.is_empty() {
                // The last unit the final call needs, and one less.
                let enough = run(&build(v3, &code), out.cu - AFTER, agave, full);
                assert!(enough.line.contains("ExceededMaxInstructions"), "{tag}: {}", enough.line);
                println!("MEM|{tag}, exact budget|{}|calls={} want={}", enough.line, enough.calls, case.host + 1);
                let short = run(&build(v3, &code), out.cu - AFTER - 1, agave, full);
                assert!(short.line.contains("budget exceeded"), "{tag}: {}", short.line);
                // The builtin reports the failure, unless it was going to see this call anyway.
                let last_is_host = case.host == case.calls.len() as u32;
                let want = case.host + 1 + u32::from(!last_is_host);
                println!("MEM|{tag}, one unit short|{}|calls={} want={want}", short.line, short.calls);
            }
        }

        // The sign of a comparison survives into a register, and r0 is the call's own result.
        let less = run(&build(v3, &program(&[(MEMCMP, [A + 1, B + 1, 32, RESULT])])), 9999, agave, full);
        assert_eq!(less.ok, Some(-1i64 as u64));
        assert!(less.line.contains("r0=0x0 "), "{}", less.line);

        // A program keeps what it learned, and a host with other prices keeps its calls.
        let short: Vec<_> = vec![(MEMCPY, [A, BIG, 100, 0]), (MEMMOVE, [A, BIG, 200, 0])];
        let long: Vec<_> = vec![(MEMCPY, [BIG, BIG + 0x2000, 5000, 0]), (MEMMOVE, [A, BIG, 200, 0])];
        for (name, calls, price, want) in [
            ("agave prices", &short, agave, [1, 0, 0]),
            ("agave prices, long", &long, agave, [2, 0, 0]),
            ("another base price", &short, (11, 250), [3, 3, 3]),
            ("free of charge", &short, (0, 250), [3, 3, 3]),
            ("another price by length", &long, (10, 200), [2, 3, 3]),
        ] {
            let exe = build(v3, &program(calls));
            for (i, want) in want.into_iter().enumerate() {
                let out = run(&exe, 100_000, price, full);
                assert!(out.ok.is_some());
                println!("MEM|v{} {name}, run {i}|{}|calls={} want={want}", if v3 { 3 } else { 0 }, out.line, out.calls);
            }
        }
    }

    // Recursion into a stack with room for two frames out of 64: native code must not be entered
    // on a promise the host does not keep.
    let deep = [
        enc(0x7b, 10, 1, -8, 0),  // stxdw [r10 - 8], r1
        enc(0x85, 0, 1, 0, -2),   // call -2
        enc(0x95, 0, 0, 0, 0),
    ];
    let exe = build(true, &deep);
    let out = run(&exe, 100_000, agave, 2 * cfg.stack_frame_size);
    assert!(out.line.contains("AccessViolation"), "{}", out.line);
    println!("MEM|short stack|{}|calls=0 want=0", out.line);
    let stats = runtime_stats();
    println!("STATS|{} programs, {} fallbacks", stats.region_mem_programs, stats.interp_fallbacks);
}

/// Time per 32-byte copy between two accounts: `verify-agave-4-5 --mem-bench`, with the engine and
/// `TRJITT_REGION_MEM` taken from the environment.
pub fn bench() {
    const LOOPS: u64 = 20_000;
    let mut cfg = agave_4_5_config(true);
    cfg.aligned_memory_mapping = false;
    let mut code = vec![enc(0xb7, 7, 0, 0, LOOPS as i32)]; // mov64 r7, LOOPS
    call(&mut code, MEMCPY, [A + 8, B + 24, 32, 0]);
    let back = -(code.len() as i16) - 1;
    code.extend([
        enc(0x07, 7, 0, 0, -1),    // add64 r7, -1
        enc(0x55, 7, 0, back, 0),  // jne r7, 0, back to the arguments
        enc(0x95, 0, 0, 0, 0),
    ]);
    let exe = Executable::from_elf(&v3_elf(&[7; 32], &code), loader(&cfg)).expect("elf");
    exe.verify::<RequisiteVerifier>().expect("verify");
    exe.jit_compile().expect("compile");
    let mut best = f64::MAX;
    let mut calls = 0;
    for _ in 0..200 {
        let start = std::time::Instant::now();
        let out = run(&exe, 1_000_000, (10, 250), cfg.stack_size());
        best = best.min(start.elapsed().as_nanos() as f64 / LOOPS as f64);
        assert_eq!(out.ok, Some(0));
        calls = out.calls;
    }
    println!("32-byte copy between accounts: {best:.1} ns, {calls} of {LOOPS} calls reach the builtin");
}

/// What has to be equal of a run by the library. Its code may run on for a little once the units are gone, without a call of the
/// host, and the failed transaction's memory is nobody's to read: then the error, the units and the copies made.
pub fn held(line: &str) -> String {
    if !line.contains("Err(ExceededMaxInstructions)") {
        return line.to_owned();
    }
    let kept = |w: &&str| !["r0=", "mem=", "heap=", "stack="].iter().any(|k| w.starts_with(k));
    line.split(' ').filter(kept).collect::<Vec<_>>().join(" ")
}

pub fn compare(exe: &std::path::Path) {
    let spawn = |backend: &'static str, preset: &'static str, region_mem: &'static str| {
        let (region_mem, track) = if region_mem == "untracked" { ("1", "0") } else { (region_mem, "1") };
        let child = Command::new(exe)
            .arg("--mem-worker")
            .env("SBPF_JIT_BACKEND", backend)
            .env("TRJITT_OPT_PRESET", preset)
            .env("TRJITT_REGION_MEM", region_mem)
            .env("TRJITT_TRACK_MEMORY", track)
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("spawn");
        move || -> Vec<[String; 3]> {
            let out = child.wait_with_output().expect("wait");
            let text = String::from_utf8_lossy(&out.stdout).into_owned();
            assert!(
                out.status.success(),
                "memory worker {backend}/{preset}:\n{}\n{}",
                text.lines().last().unwrap_or(""),
                String::from_utf8_lossy(&out.stderr)
            );
            text.lines()
                .filter_map(|l| l.strip_prefix("MEM|"))
                .map(|l| {
                    let mut f = l.splitn(3, '|').map(str::to_owned);
                    [f.next().unwrap(), f.next().unwrap(), f.next().unwrap()]
                })
                .collect()
        }
    };
    let reference = spawn("interpreter", "full", "1")();
    let calls = |c: &str| c.split_once(' ').map(|(a, b)| (a.replace("calls=", ""), b.replace("want=", ""))).unwrap();
    let check = |label: &str, got: Vec<[String; 3]>, library: bool| {
        assert_eq!(got.len(), reference.len());
        let mut answered = 0u32;
        for ([name, line, seen], [_, expected, all]) in got.iter().zip(&reference) {
            if label.starts_with("trjitt") {
                assert_eq!(held(line), held(expected), "{label}: {name}");
            } else {
                assert_eq!(line, expected, "{label}: {name}");
            }
            let (seen, want) = calls(seen);
            let all = calls(all).0;
            // a recorded run is interpreted and calls the builtin
            if crate::recorded_runs() == 0 {
                assert_eq!(&seen, if library { &want } else { &all }, "{label}: {name}: calls to the builtin");
            }
            answered += all.parse::<u32>().unwrap() - seen.parse::<u32>().unwrap();
        }
        println!("[agave-4.5.x memory syscalls, {label}] {} executions equal, {answered} calls answered by the library", got.len());
    };
    let stock = cfg!(target_arch = "x86_64").then(|| spawn("agave", "full", "1"));
    let presets = ["quick", "full", "lazy", "compact", "tiered"].map(|p| (p, spawn("trjitt", p, "1")));
    let off = spawn("trjitt", "full", "0");
    let untracked = spawn("trjitt", "full", "untracked");
    if let Some(finish) = stock {
        check("stock jit", finish(), false);
    }
    for (preset, finish) in presets {
        check(&format!("trjitt {preset}"), finish(), true);
    }
    check("trjitt full, TRJITT_REGION_MEM=0", off(), false);
    check("trjitt full, TRJITT_TRACK_MEMORY=0", untracked(), true);
}
