//! A run that ends for want of memory for more code. LAZY, COMPACT and TIERED make code while a
//! program runs, when it has stored to accounts and called the host already. Nothing takes that
//! back, so no other engine may run the program again: the host stops, as Rust does without memory.
//!
//! Here a call of the program takes the memory away (`no_memory.so` of verify_adapters.sh). Each
//! run has to end as in the interpreter, or not at all. If the memory is gone before the run, LAZY has
//! no code at all, nothing has happened, and the interpreter takes over.

use crate::{
    agave_4_5_config,
    mem::{enc, Insn},
    v3_elf,
};
use solana_sbpf::{
    aligned_memory::AlignedMemory,
    ebpf,
    elf::Executable,
    error::ProgramResult,
    memory_region::{MemoryMapping, MemoryRegion},
    program::{BuiltinProgram, JitCompiler, SBPFVersion},
    verifier::RequisiteVerifier,
    vm::{CallFrame, ContextObject, EbpfVm, EncryptedHostAddressToEbpfVm, ExecutionMode},
};
use std::{
    ffi::{c_char, c_int, c_void},
    os::unix::process::ExitStatusExt,
    process::Command,
    ptr::NonNull,
    sync::Arc,
};

const LAST_BUDGET: u64 = 24;
const SIGABRT: i32 = 6;

unsafe extern "C" {
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
}
fn no_memory(on: bool) {
    let flag = unsafe { dlsym(std::ptr::null_mut(), c"trjitt_test_no_memory".as_ptr()) } as *mut c_int;
    if !flag.is_null() {
        unsafe { flag.write_volatile(on.into()) };
    }
}

struct Host {
    remaining: u64,
    mapping: MemoryMapping,
    calls: u32,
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
fn take_memory(mut vm: EncryptedHostAddressToEbpfVm<Host>, _: u64, _: u64, _: u64, _: u64, _: u64) {
    unsafe {
        vm.with_vm(|vm| {
            vm.context().consume(2);
            vm.context().calls += 1;
            vm.program_result = ProgramResult::Ok(0);
        })
    }
    no_memory(true);
}
fn cg_take_memory(jit: &mut JitCompiler<Host>) {
    jit.emit_external_call(take_memory);
}

/// `[r1] += 1`, the call, `f()`, and `f` adds 1 to the same word.
fn program() -> Vec<Insn> {
    let add_one = [enc(0x79, 2, 6, 0, 0), enc(0x07, 2, 0, 0, 1), enc(0x7b, 6, 2, 0, 0)];
    let mut p = vec![enc(0xbf, 6, 1, 0, 0)];
    p.extend(add_one);
    p.push(enc(0x85, 0, 0, 0, ebpf::hash_symbol_name(b"take_memory") as i32));
    p.push(enc(0x85, 0, 1, 0, 2));
    p.extend([enc(0x79, 0, 6, 0, 0), enc(0x95, 0, 0, 0, 0)]);
    p.extend(add_one);
    p.push(enc(0x95, 0, 0, 0, 0));
    p
}

pub fn worker(budget: u64, before: bool) {
    let cfg = agave_4_5_config(true);
    let mut loader = BuiltinProgram::<Host>::new_loader(cfg.clone());
    loader.register_function("take_memory", (take_memory, cg_take_memory)).unwrap();
    let loader = Arc::new(loader);
    let exe = Executable::from_elf(&v3_elf(&[7; 32], &program()), loader.clone()).expect("from_elf");
    exe.verify::<RequisiteVerifier>().expect("verify");
    if !std::env::var("SBPF_JIT_BACKEND").is_ok_and(|b| b == "interpreter") {
        exe.jit_compile().expect("jit_compile");
    }
    let mut stack = AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(cfg.stack_size());
    let mut heap = AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(1024);
    let mut frames = vec![CallFrame::default(); cfg.max_call_depth];
    let mut account = [0u64; 8];
    let bytes = std::ptr::slice_from_raw_parts_mut(account.as_mut_ptr().cast::<u8>(), 64);
    let regions = vec![
        exe.get_ro_region(),
        MemoryRegion::new(&raw mut stack.as_slice_mut()[..], ebpf::MM_STACK_START),
        MemoryRegion::new(&raw mut heap.as_slice_mut()[..], ebpf::MM_HEAP_START),
        MemoryRegion::new(bytes, ebpf::MM_INPUT_START),
    ];
    let mapping = unsafe { MemoryMapping::new(regions, &cfg, SBPFVersion::V3) }.expect("mapping");
    let mut host = Host { remaining: budget, mapping, calls: 0 };
    let mut vm = EbpfVm::new(loader, SBPFVersion::V3, &mut host, cfg.stack_size());
    vm.registers[1] = ebpf::MM_INPUT_START;
    no_memory(before);
    let (cu, result) = vm.execute_program(&exe, &mut ExecutionMode::PreferJit, &mut frames);
    drop(vm);
    no_memory(false);
    println!("STOPPED|{result:?}|used {cu}|left {}|calls {}|account {}", host.remaining, host.calls, account[0]);
}

/// The account's word is not compared when the units are gone (`mem::held`).
fn held(line: &str) -> &str {
    if line.contains("Err(ExceededMaxInstructions)") { line.split("|account").next().unwrap() } else { line }
}

pub fn compare(exe: &std::path::Path) {
    let Some(shim) = std::env::var_os("TRJITT_NO_MEMORY_LIB") else { return };
    let spawn = |backend: &str, preset: &str, budget: u64, when: &str| {
        Command::new(exe)
            .args(["--stopped-worker", &budget.to_string(), when])
            .envs([("SBPF_JIT_BACKEND", backend), ("TRJITT_OPT_PRESET", preset)])
            .env("LD_PRELOAD", &shim)
            .env_remove("TRJITT_PROFILE_DIR")
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("spawn")
    };
    let wait = |child: std::process::Child| child.wait_with_output().expect("wait");
    let want: Vec<_> = (0..=LAST_BUDGET).map(|b| spawn("interpreter", "full", b, "in")).collect();
    let want: Vec<_> = want.into_iter().map(|c| String::from_utf8_lossy(&wait(c).stdout).into_owned()).collect();
    assert!(want.iter().all(|w| w.starts_with("STOPPED|")) && want[LAST_BUDGET as usize].contains("Ok(2)"));
    let mut wrong = 0;
    for preset in ["lazy", "compact", "tiered", "quick", "full"] {
        let runs: Vec<_> = (0..=LAST_BUDGET).map(|b| spawn("trjitt", preset, b, "in")).collect();
        let mut stopped = 0;
        for (budget, (run, want)) in runs.into_iter().zip(&want).enumerate() {
            let out = wait(run);
            let (got, err) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            if out.status.signal() == Some(SIGABRT) && got.is_empty() && err.contains("no memory for more code") {
                stopped += 1;
            } else if held(&got) != held(want) {
                wrong += 1;
                println!("{preset}, {budget} units, {:?}:\n  want {want}  got  {got}{err}", out.status);
            }
        }
        println!("[agave-4.5.x without memory in the middle of a run, {preset}] {stopped} of {} runs stop the host", LAST_BUDGET + 1);
        let makes_code = cfg!(target_arch = "x86_64") && matches!(preset, "lazy" | "compact" | "tiered");
        assert!(wrong != 0 || (stopped != 0) == makes_code, "{preset}: {stopped} runs were stopped");
    }
    let out = wait(spawn("trjitt", "lazy", LAST_BUDGET, "before"));
    assert_eq!(String::from_utf8_lossy(&out.stdout), want[LAST_BUDGET as usize], "no memory before the run: {:?}", out.status);
    assert_eq!(wrong, 0, "runs that went on from memory another engine had written");
}
