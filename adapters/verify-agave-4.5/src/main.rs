//! Locked Agave `4.5.x` (`solana-sbpf = 0.27.0`) drop-in verification harness.
//!
//! Verifies:
//! 1. Exact Agave `4.5.0`/`4.5.1` 13-field `Config` struct literal (`syscalls/src/lib.rs:340-355`)
//!    compiles completely unchanged under `--locked` `[patch.crates-io]`.
//! 2. `0`-byte direct-mapping growable account (`0 B -> 64 B -> 10 KiB`), `sol_log_` +
//!    `sol_set_return_data` host syscalls, positive `runtime_stats().trjitt_invocations`,
//!    dynamic page-rounded `Executable::mem_size()`, and zero-panic missing-library fallback.
//! 3. Memory syscalls answered inside the library against Agave's own algorithm (`mem.rs`).
//! 4. What the VM says a program wrote, over buffers cleared no further than that (`touch.rs`).
//! 5. A run that finds no memory for more code stops the host (`stopped.rs`).
//! 6. Where a run ends, with which error and what it leaves, against Agave's interpreter (`edge.rs`).
//! 7. Region tables kept between runs, the register of live programs, and a block profile written
//!    once (`adapter.rs`).

mod adapter;
mod edge;
mod mem;
mod stopped;
mod touch;

use solana_sbpf::{
    aligned_memory::AlignedMemory,
    ebpf,
    elf::Executable,
    error::{EbpfError, ProgramResult},
    memory_region::{AccessType, MemoryMapping, MemoryRegion},
    program::{BuiltinProgram, FunctionRegistry, JitCompiler, SBPFVersion},
    trjitt_jit::{
        flush_trjitt_promotions, reset_runtime_stats, runtime_stats, trjitt_runtime_status,
    },
    verifier::RequisiteVerifier,
    vm::{CallFrame, Config, ContextObject, EbpfVm, EncryptedHostAddressToEbpfVm, ExecutionMode},
};
use std::{
    cell::RefCell,
    process::Command,
    ptr::NonNull,
    rc::Rc,
    sync::Arc,
};

/// Runs that `TRJITT_PROFILE_RUNS` sends through the interpreter to record a block profile.
fn recorded_runs() -> u64 {
    if std::env::var_os("TRJITT_PROFILE_DIR").is_none() {
        return 0;
    }
    std::env::var("TRJITT_PROFILE_RUNS").ok().and_then(|n| n.parse().ok()).unwrap_or(0)
}

struct HostSimContext {
    remaining: u64,
    mapping: MemoryMapping,
    logs: Vec<String>,
    return_data: Vec<u8>,
}

impl ContextObject for HostSimContext {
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

fn codegen_sol_log(jit: &mut JitCompiler<HostSimContext>) {
    jit.emit_external_call(syscall_sol_log);
}

fn codegen_set_return_data(jit: &mut JitCompiler<HostSimContext>) {
    jit.emit_external_call(syscall_set_return_data);
}

fn syscall_sol_log(
    mut vm_addr: EncryptedHostAddressToEbpfVm<HostSimContext>,
    ptr_vaddr: u64,
    len: u64,
    _c: u64,
    _d: u64,
    _e: u64,
) {
    unsafe {
        vm_addr.with_vm(|vm| {
            vm.context().consume(100);
            let res = vm.context().mapping.map(AccessType::Load, ptr_vaddr, len);
            let solana_sbpf::error::StableResult::Ok(hb) = res else {
                vm.program_result = ProgramResult::Err(EbpfError::AccessViolation(
                    AccessType::Load,
                    ptr_vaddr,
                    len,
                    "rodata",
                ));
                return;
            };
            let slice = std::slice::from_raw_parts(hb.ptr() as *const u8, len as usize);
            let msg = String::from_utf8_lossy(slice).into_owned();
            vm.context().logs.push(format!("Program log: {}", msg));
            vm.program_result = ProgramResult::Ok(0);
        });
    }
}

fn syscall_set_return_data(
    mut vm_addr: EncryptedHostAddressToEbpfVm<HostSimContext>,
    ptr_vaddr: u64,
    len: u64,
    _c: u64,
    _d: u64,
    _e: u64,
) {
    unsafe {
        vm_addr.with_vm(|vm| {
            vm.context().consume(20);
            let res = vm.context().mapping.map(AccessType::Load, ptr_vaddr, len);
            let solana_sbpf::error::StableResult::Ok(hb) = res else {
                vm.program_result = ProgramResult::Err(EbpfError::AccessViolation(
                    AccessType::Load,
                    ptr_vaddr,
                    len,
                    "rodata",
                ));
                return;
            };
            let slice = std::slice::from_raw_parts(hb.ptr() as *const u8, len as usize);
            vm.context().return_data = slice.to_vec();
            vm.program_result = ProgramResult::Ok(0);
        });
    }
}

/// Construct Agave 4.5.0/4.5.1 `syscalls/src/lib.rs:340-355` 13-field struct literal verbatim!
fn agave_4_5_config(direct_mapping: bool) -> Config {
    Config {
        max_call_depth: 64,
        stack_frame_size: 4096,
        enable_stack_frame_gaps: !direct_mapping,
        instruction_meter_checkpoint_distance: 10_000,
        enable_symbol_and_section_labels: false,
        reject_broken_elfs: true,
        reject_unregistered_static_syscalls: false,
        noop_instruction_rate: 256,
        sanitize_user_provided_values: true,
        optimize_rodata: false,
        aligned_memory_mapping: direct_mapping,
        enabled_sbpf_versions: SBPFVersion::V0..=SBPFVersion::V3,
        aligned_region_size: ebpf::MM_REGION_SIZE as usize,
    }
}

fn build_v3_test_elf() -> Vec<u8> {
    let rodata = b"agave45-log-message!ret-45-data!"; // 32 bytes (20 + 12)
    let hash_log = ebpf::hash_symbol_name(b"sol_log_") as i32;
    let hash_ret = ebpf::hash_symbol_name(b"sol_set_return_data") as i32;
    let enc = |opc: u8, dst: u8, src: u8, off: i16, imm: i32| -> [u8; 8] {
        let mut b = [0u8; 8];
        b[0] = opc;
        b[1] = (dst & 0x0f) | ((src & 0x0f) << 4);
        b[2..4].copy_from_slice(&off.to_le_bytes());
        b[4..8].copy_from_slice(&imm.to_le_bytes());
        b
    };
    v3_elf(rodata, &[
        enc(0xbf, 6, 1, 0, 0),          // mov64 r6, r1
        enc(0xb7, 1, 0, 0, 0),          // mov64 r1, 0
        enc(0xb7, 2, 0, 0, 20),         // mov64 r2, 20
        enc(0x85, 0, 0, 0, hash_log),   // call sol_log_
        enc(0xb7, 1, 0, 0, 20),         // mov64 r1, 20
        enc(0xb7, 2, 0, 0, 12),         // mov64 r2, 12
        enc(0x85, 0, 0, 0, hash_ret),   // call sol_set_return_data
        // Write into initially 0-byte growable account in AlignedMemoryMapping slot 5 (`0x5_0000_0000`):
        enc(0x18, 6, 0, 0, 0),          // lddw r6, 0x5_0000_0000
        enc(0x00, 0, 0, 0, 5),
        enc(0xb7, 2, 0, 0, 0x4545_0001),
        enc(0x7b, 6, 2, 0, 0),          // stxdw [r6 + 0], r2 (0 B -> 64 B!)
        enc(0x07, 6, 0, 0, 10232),      // add64 r6, 10232 (end of 10 KiB MAX_PERMITTED_DATA_INCREASE!)
        enc(0xb7, 3, 0, 0, 0x4545_0002),
        enc(0x7b, 6, 3, 0, 0),          // stxdw [r6 + 0], r3 (64 B -> 10 KiB!)
        enc(0x79, 0, 6, 0, 0),          // ldxdw r0, [r6 + 0]
        enc(0x95, 0, 0, 0, 0),          // exit
    ])
}

/// Strict-header sBPF v3 ELF: `rodata` at 0, `insns` at `MM_BYTECODE_START`, entry at the first.
fn v3_elf(rodata: &[u8], insns: &[[u8; 8]]) -> Vec<u8> {
    let ehdr_len = 64usize;
    let phdr_len = 56usize * 2;
    let ro_off = ehdr_len + phdr_len;
    let text_off = ro_off + rodata.len();
    let text_len = insns.len() * 8;
    let mut elf = vec![0u8; text_off + text_len];
    elf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&247u16.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&ebpf::MM_BYTECODE_START.to_le_bytes());
    elf[32..40].copy_from_slice(&(ehdr_len as u64).to_le_bytes());
    elf[48..52].copy_from_slice(&3u32.to_le_bytes());
    elf[52..54].copy_from_slice(&(ehdr_len as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let write_phdr =
        |buf: &mut [u8], p_flags: u32, p_offset: u64, p_vaddr: u64, p_filesz: u64| {
            buf[0..4].copy_from_slice(&1u32.to_le_bytes());
            buf[4..8].copy_from_slice(&p_flags.to_le_bytes());
            buf[8..16].copy_from_slice(&p_offset.to_le_bytes());
            buf[16..24].copy_from_slice(&p_vaddr.to_le_bytes());
            buf[24..32].copy_from_slice(&p_vaddr.to_le_bytes());
            buf[32..40].copy_from_slice(&p_filesz.to_le_bytes());
            buf[40..48].copy_from_slice(&p_filesz.to_le_bytes());
            buf[48..56].copy_from_slice(&8u64.to_le_bytes());
        };
    write_phdr(
        &mut elf[64..120],
        4,
        ro_off as u64,
        ebpf::MM_RODATA_START,
        rodata.len() as u64,
    );
    write_phdr(
        &mut elf[120..176],
        1,
        text_off as u64,
        ebpf::MM_BYTECODE_START,
        text_len as u64,
    );
    elf[ro_off..text_off].copy_from_slice(rodata);
    for (i, insn) in insns.iter().enumerate() {
        elf[text_off + i * 8..text_off + (i + 1) * 8].copy_from_slice(insn);
    }
    elf
}

fn run_worker(tag: &str) {
    reset_runtime_stats();
    let cfg = agave_4_5_config(true);
    let mut loader = BuiltinProgram::<HostSimContext>::new_loader(cfg.clone());
    loader
        .register_function("sol_log_", (syscall_sol_log, codegen_sol_log))
        .expect("register sol_log_");
    loader
        .register_function(
            "sol_set_return_data",
            (syscall_set_return_data, codegen_set_return_data),
        )
        .expect("register sol_set_return_data");
    let loader = Arc::new(loader);

    // Also verify legacy gapped SBPFv0 (`!direct_mapping`) cleanly declines trjitt without panic.
    let legacy_cfg = agave_4_5_config(false);
    let legacy_loader = Arc::new(BuiltinProgram::<HostSimContext>::new_loader(legacy_cfg));
    let v0_exit = [0xb7, 0, 0, 0, 7, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0];
    let v0_exe = Executable::from_text_bytes(
        &v0_exit,
        legacy_loader,
        SBPFVersion::V0,
        FunctionRegistry::default(),
    )
    .expect("load v0");
    v0_exe.verify::<RequisiteVerifier>().expect("verify v0");
    let _ = v0_exe.jit_compile();

    let elf = build_v3_test_elf();
    let exe = Executable::from_elf(&elf, loader.clone()).expect("from_elf");
    exe.verify::<RequisiteVerifier>().expect("verify v3");
    let base_mem = exe.mem_size();
    let compile_res = exe.jit_compile();
    if tag != "interpreter" && (cfg!(target_arch = "x86_64") || tag != "missing_lib") {
        compile_res.expect("jit_compile must succeed");
    }

    let max_increase = 10 * 1024usize;
    let header = [0x99u8; 64];
    let acct_backing = Rc::new(RefCell::new(vec![0u8; max_increase]));
    let acct_base = ebpf::MM_INPUT_START + ebpf::MM_REGION_SIZE;

    let mut stack = AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(cfg.stack_size());
    let stack_len = stack.len();
    let mut heap = AlignedMemory::<{ ebpf::HOST_ALIGN }>::zero_filled(1024);
    let mut acct_reg = MemoryRegion::new(&raw mut acct_backing.borrow_mut()[..0], acct_base);
    acct_reg.access_violation_handler_payload = Some(0);

    let regions = vec![
        exe.get_ro_region(),
        MemoryRegion::new(&raw mut stack.as_slice_mut()[..], ebpf::MM_STACK_START),
        MemoryRegion::new(&raw mut heap.as_slice_mut()[..], ebpf::MM_HEAP_START),
        MemoryRegion::new(&raw const header[..], ebpf::MM_INPUT_START),
        acct_reg,
    ];
    let copy_backing = acct_backing.clone();
    let mapping = unsafe {
        MemoryMapping::new_with_access_violation_handler(
            regions,
            &cfg,
            SBPFVersion::V3,
            Box::new(move |reg, _max_len, access_type, vaddr, len| {
                if access_type == AccessType::Store && vaddr >= acct_base {
                    let end = vaddr.saturating_sub(acct_base).saturating_add(len) as usize;
                    if end <= max_increase {
                        let new_len = if end <= 64 { 64 } else { max_increase };
                        reg.redirect(&raw mut copy_backing.borrow_mut()[..new_len]);
                    }
                }
            }),
        )
        .expect("MemoryMapping")
    };

    let mut ctx = HostSimContext {
        remaining: 10_000,
        mapping,
        logs: Vec::new(),
        return_data: Vec::new(),
    };
    let mut vm = EbpfVm::new(loader, SBPFVersion::V3, &mut ctx, stack_len);
    vm.registers[1] = ebpf::MM_INPUT_START;
    let mut frames = vec![CallFrame::default(); cfg.max_call_depth];
    let mut mode = ExecutionMode::PreferJit;
    let (cu, res) = vm.execute_program(&exe, &mut mode, &mut frames);
    assert_eq!(res.unwrap(), 0x4545_0002);
    drop(vm);
    assert_eq!(ctx.logs, vec!["Program log: agave45-log-message!"]);
    assert_eq!(ctx.return_data, b"ret-45-data!");

    flush_trjitt_promotions();
    let stats = runtime_stats();
    let status = trjitt_runtime_status();
    if tag != "interpreter" && tag != "missing_lib" {
        assert!(status.loaded, "trjitt failed to load: {:?}", status.load_error);
        assert!(
            stats.trjitt_invocations + recorded_runs() >= 1,
            "expected trjitt_invocations >= 1 in {}, got {:?}",
            tag,
            stats
        );
        assert!(
            exe.mem_size() > base_mem,
            "Executable::mem_size()={} must reflect active native code above {}",
            exe.mem_size(),
            base_mem
        );
    } else if tag == "missing_lib" {
        assert!(!status.loaded && status.load_error.is_some());
    }
    println!(
        "OBSERVABLES_45|cu={}|logs={:?}|rd={:?}|w0={:#x}",
        cu,
        ctx.logs,
        String::from_utf8_lossy(&ctx.return_data),
        u64::from_le_bytes(acct_backing.borrow()[0..8].try_into().unwrap())
    );
}

fn spawn_worker(exe: &std::path::Path, tag: &str, backend: &str, preset: Option<&str>, bad_lib: bool) -> String {
    let mut cmd = Command::new(exe);
    cmd.arg("--worker").arg(tag).env("SBPF_JIT_BACKEND", backend).env("TRJITT_STATS", "1");
    if let Some(p) = preset {
        cmd.env("TRJITT_OPT_PRESET", p);
    } else {
        cmd.env_remove("TRJITT_OPT_PRESET");
    }
    if bad_lib {
        cmd.env("TRJITT_LIB", "/nonexistent_trjitt_dir/libleansvm_jit.so")
            .env_remove("TRJITT_RUNTIME_DIR");
    }
    let out = cmd.output().expect("spawn worker");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "worker `{}` failed:\nstdout={}\nstderr={}",
        tag,
        stdout,
        stderr
    );
    stdout
        .lines()
        .find(|l| l.starts_with("OBSERVABLES_45|"))
        .unwrap_or_else(|| panic!("missing OBSERVABLES_45 in `{}`:\n{}", tag, stdout))
        .to_owned()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--mem-worker" {
        mem::worker();
        return;
    }
    if args.len() == 2 && args[1] == "--touch-worker" {
        touch::worker();
        return;
    }
    if args.len() == 4 && args[1] == "--edge-worker" {
        edge::worker(args[2].parse().expect("seed"), args[3].parse().expect("programs"));
        return;
    }
    if args.len() == 4 && args[1] == "--stopped-worker" {
        stopped::worker(args[2].parse().expect("units"), args[3] == "before");
        return;
    }
    if args.len() == 2 && args[1] == "--adapter-worker" {
        adapter::worker();
        return;
    }
    #[cfg(target_os = "linux")]
    {
        if args.len() == 3 && args[1] == "--profile-worker" {
            adapter::profile_worker(&args[2]);
            return;
        }
    }
    if args.len() == 2 && args[1] == "--mem-bench" {
        mem::bench();
        return;
    }
    if args.len() == 3 && args[1] == "--thread-worker" {
        // Validators load programs on threads that end.
        let tag = args[2].clone();
        std::thread::spawn(move || run_worker(&tag)).join().expect("worker thread");
        return;
    }
    if args.len() == 3 && args[1] == "--worker" {
        run_worker(&args[2]);
        return;
    }

    let exe = std::env::current_exe().expect("current_exe");
    let baseline = spawn_worker(&exe, "interpreter", "interpreter", None, false);
    println!("[agave-4.5.x interpreter oracle] {}", baseline);

    let fallback = spawn_worker(&exe, "missing_lib", "trjitt", Some("quick"), true);
    assert_eq!(fallback, baseline);
    println!("[agave-4.5.x missing-lib zero-panic fallback] PASS");

    // A library with another context layout, made by verify_adapters.sh
    if let Some(lib) = std::env::var_os("TRJITT_OTHER_ABI_LIB") {
        let out = Command::new(&exe)
            .args(["--thread-worker", "missing_lib"])
            .envs([("SBPF_JIT_BACKEND", "trjitt"), ("TRJITT_OPT_PRESET", "quick"), ("TRJITT_STATS", "1")])
            .env("TRJITT_LIB", lib)
            .env_remove("TRJITT_RUNTIME_DIR")
            .output()
            .expect("spawn worker");
        assert!(out.status.success(), "a library of another ABI took the host down: {:?}", out.status);
        assert!(String::from_utf8_lossy(&out.stdout).contains(&baseline));
        println!("[agave-4.5.x library of another ABI, loaded on a thread that ends] PASS");
    }

    if trjitt_runtime_status().loaded {
        for preset in ["quick", "full", "lazy", "compact", "tiered"] {
            let got = spawn_worker(&exe, preset, "trjitt", Some(preset), false);
            assert_eq!(
                got, baseline,
                "Agave 4.5.x observables diverged in `{}`: {} vs {}",
                preset, got, baseline
            );
            println!("[agave-4.5.x trjitt preset={}] 100% parity & positive native counters PASS", preset);
        }
        mem::compare(&exe);
        touch::compare(&exe);
        stopped::compare(&exe);
        edge::compare(&exe);
        adapter::compare(&exe);
    } else if std::env::var_os("TRJITT_LIB").is_some() {
        panic!(
            "TRJITT_LIB was set but failed to load: {:?}",
            trjitt_runtime_status().load_error
        );
    } else {
        println!("[agave-4.5.x] libleansvm_jit not configured; struct-literal + fallback checks PASS");
    }
}
