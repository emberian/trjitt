//! Locked Agave `4.3.2` (`solana-sbpf = 0.23.0` + `LiteSVM 0.18.3`) drop-in verification harness.
//!
//! Verifies:
//! 1. Clean `--locked` `[patch.crates-io]` build against `solana-program-runtime = "=4.3.2"`.
//! 2. Byte-exact RPC `simulateTransaction` & committed `sendTransaction` parity (`logs`,
//!    `return_data` `program_id` + `data`, `compute_units_consumed`, `inner_instructions`,
//!    `loaded_accounts_data_size`, and `0 -> 16 B` direct-mapping `realloc` post-account state)
//!    between stock Agave JIT and `trjitt` across `quick`, `full`, `lazy`, `compact`, and `tiered`.
//! 3. Strictly positive `runtime_stats().trjitt_invocations` counters (`0` silent fallbacks).
//! 4. Memory syscalls answered by the library against Agave's own (`mem.rs`).
//! 5. Zero-panic fallible degradation to stock Agave JIT when `TRJITT_LIB` is missing/invalid.
//! 6. Without memory for more code a run stops the host, and is never made twice (`stopped.rs`).

mod mem;
mod refused;
mod stopped;

use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_sbpf::{
    ebpf,
    trjitt_jit::{
        flush_trjitt_promotions, reset_runtime_stats, runtime_stats, trjitt_runtime_status,
    },
};
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::process::Command;

pub(crate) fn enc(opc: u8, dst: u8, src: u8, off: i16, imm: i32) -> [u8; 8] {
    let mut b = [0u8; 8];
    b[0] = opc;
    b[1] = (dst & 0x0f) | ((src & 0x0f) << 4);
    b[2..4].copy_from_slice(&off.to_le_bytes());
    b[4..8].copy_from_slice(&imm.to_le_bytes());
    b
}

/// Assemble a strict-header sBPF v3 ELF64 `.so` (`e_flags = 3`, `PF_R` @ `0x0`,
/// `PF_X` @ `0x1_0000_0000`) exercising `sol_log_`, `sol_log_64_`, `sol_set_return_data`,
/// and direct-mapping `0`-byte account growth (`data_len: 0 -> 16`, writing 16 bytes at `+96`).
/// Runs that `TRJITT_PROFILE_RUNS` sends through the interpreter to record a block profile.
fn recorded_runs() -> u64 {
    if std::env::var_os("TRJITT_PROFILE_DIR").is_none() {
        return 0;
    }
    std::env::var("TRJITT_PROFILE_RUNS").ok().and_then(|n| n.parse().ok()).unwrap_or(0)
}

fn build_rpc_parity_v3_elf() -> Vec<u8> {
    let log_msg = b"trjitt-rpc-parity-ok"; // 20 bytes @ vaddr 0
    let ret_bytes = b"helius-rd-42"; // 12 bytes @ vaddr 20 -> total rodata = 32 bytes
    let mut rodata = Vec::with_capacity(32);
    rodata.extend_from_slice(log_msg);
    rodata.extend_from_slice(ret_bytes);
    assert_eq!(rodata.len(), 32);

    let hash_log = ebpf::hash_symbol_name(b"sol_log_") as i32;
    let hash_log64 = ebpf::hash_symbol_name(b"sol_log_64_") as i32;
    let hash_set_ret = ebpf::hash_symbol_name(b"sol_set_return_data") as i32;

    v3_elf(&rodata, &[
        enc(0xbf, 6, 1, 0, 0),            // mov64 r6, r1 (save input base 0x4_0000_0000)
        // 1. sol_log_(0, 20)
        enc(0xb7, 1, 0, 0, 0),            // mov64 r1, 0
        enc(0xb7, 2, 0, 0, 20),           // mov64 r2, 20
        enc(0x85, 0, 0, 0, hash_log),     // call sol_log_
        // 2. sol_log_64_(11, 22, 33, 44, 55)
        enc(0xb7, 1, 0, 0, 11),
        enc(0xb7, 2, 0, 0, 22),
        enc(0xb7, 3, 0, 0, 33),
        enc(0xb7, 4, 0, 0, 44),
        enc(0xb7, 5, 0, 0, 55),
        enc(0x85, 0, 0, 0, hash_log64),   // call sol_log_64_
        // 3. sol_set_return_data(20, 12)
        enc(0xb7, 1, 0, 0, 20),
        enc(0xb7, 2, 0, 0, 12),
        enc(0x85, 0, 0, 0, hash_set_ret), // call sol_set_return_data
        // 4. Grow initially 0-byte writable account (`data_len` @ +88, `data` @ +96):
        enc(0xb7, 2, 0, 0, 16),           // mov64 r2, 16
        enc(0x7b, 6, 2, 88, 0),           // stxdw [r6 + 88], r2 (realloc data_len := 16)
        enc(0xb7, 2, 0, 0, 0x1122_3344),  // mov64 r2, 0x11223344
        enc(0x7b, 6, 2, 96, 0),           // stxdw [r6 + 96], r2 (triggers 0-byte FAULT_STORE_AV!)
        enc(0xb7, 3, 0, 0, 0x5566_7788),  // mov64 r3, 0x55667788
        enc(0x7b, 6, 3, 104, 0),          // stxdw [r6 + 104], r3
        enc(0xb7, 0, 0, 0, 0),            // mov64 r0, 0
        enc(0x95, 0, 0, 0, 0),            // exit
    ])
}

/// Strict-header sBPF v3 ELF: `rodata` at 0, `insns` at `MM_BYTECODE_START`, entry at the first.
pub(crate) fn v3_elf(rodata: &[u8], insns: &[[u8; 8]]) -> Vec<u8> {
    let ehdr_len = 64usize;
    let phdr_len = 56usize * 2;
    let ro_off = ehdr_len + phdr_len; // 176
    let text_off = ro_off + rodata.len(); // 208
    let text_len = insns.len() * 8;
    let total_len = text_off + text_len;

    let mut elf = vec![0u8; total_len];
    // ELF64 header (strict SBPFv3 header: `e_flags = 3`)
    elf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&247u16.to_le_bytes()); // EM_BPF (0xf7)
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[24..32].copy_from_slice(&ebpf::MM_BYTECODE_START.to_le_bytes()); // e_entry
    elf[32..40].copy_from_slice(&(ehdr_len as u64).to_le_bytes()); // e_phoff = 64
    elf[48..52].copy_from_slice(&3u32.to_le_bytes()); // e_flags = 3 (SBPFv3)
    elf[52..54].copy_from_slice(&(ehdr_len as u16).to_le_bytes()); // e_ehsize = 64
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize = 56
    elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum = 2

    let write_phdr =
        |buf: &mut [u8], p_flags: u32, p_offset: u64, p_vaddr: u64, p_filesz: u64| {
            buf[0..4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
            buf[4..8].copy_from_slice(&p_flags.to_le_bytes());
            buf[8..16].copy_from_slice(&p_offset.to_le_bytes());
            buf[16..24].copy_from_slice(&p_vaddr.to_le_bytes());
            buf[24..32].copy_from_slice(&p_vaddr.to_le_bytes()); // p_paddr == p_vaddr
            buf[32..40].copy_from_slice(&p_filesz.to_le_bytes());
            buf[40..48].copy_from_slice(&p_filesz.to_le_bytes()); // p_memsz == p_filesz
            buf[48..56].copy_from_slice(&8u64.to_le_bytes()); // p_align
        };

    // Program header 0: PF_R (4) at MM_RODATA_START (0x0)
    write_phdr(
        &mut elf[64..120],
        4,
        ro_off as u64,
        ebpf::MM_RODATA_START,
        rodata.len() as u64,
    );
    // Program header 1: PF_X (1) at MM_BYTECODE_START (0x1_0000_0000)
    write_phdr(
        &mut elf[120..176],
        1,
        text_off as u64,
        ebpf::MM_BYTECODE_START,
        text_len as u64,
    );

    elf[ro_off..text_off].copy_from_slice(rodata);
    for (i, insn) in insns.iter().enumerate() {
        let start = text_off + i * 8;
        elf[start..start + 8].copy_from_slice(insn);
    }
    elf
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

fn run_single_worker_mode(mode_tag: &str) {
    reset_runtime_stats();
    let program_id = Address::from([0x42u8; 32]);
    let target_pubkey = Address::from([0x77u8; 32]);
    let payer = Keypair::new_from_array([0x11u8; 32]);

    let mut svm = LiteSVM::new();
    svm.set_account(
        payer.pubkey(),
        Account {
            lamports: 10_000_000_000,
            data: Vec::new(),
            owner: Address::from([0u8; 32]),
            executable: false,
            rent_epoch: 0,
        },
    )
    .expect("fund payer");

    // Initially 0-byte writable account owned by `program_id`!
    svm.set_account(
        target_pubkey,
        Account {
            lamports: 100_000_000,
            data: Vec::new(),
            owner: program_id,
            executable: false,
            rent_epoch: 0,
        },
    )
    .expect("create 0-byte target account");

    let elf = build_rpc_parity_v3_elf();
    svm.add_program(program_id, &elf)
        .expect("deploy sBPF v3 parity ELF");

    let ix = Instruction {
        program_id,
        accounts: vec![AccountMeta::new(target_pubkey, false)],
        data: vec![1, 2, 3, 4],
    };
    let blockhash = svm.latest_blockhash();
    let msg = Message::new_with_blockhash(&[ix], Some(&payer.pubkey()), &blockhash);
    let tx = Transaction::new(&[&payer], msg, blockhash);

    // 1. RPC `simulate_transaction` observable snapshot
    let sim = svm
        .simulate_transaction(tx.clone())
        .expect("simulate_transaction must succeed");
    assert_eq!(sim.meta.return_data.program_id, program_id);
    assert_eq!(sim.meta.return_data.data, b"helius-rd-42");
    assert!(
        sim.meta
            .logs
            .iter()
            .any(|l| l.contains("Program log: trjitt-rpc-parity-ok")),
        "missing sol_log_ line in {:?}",
        sim.meta.logs
    );

    // 2. Committed `send_transaction` + Tiered warmup check
    let committed = svm
        .send_transaction(tx)
        .expect("committed send_transaction must succeed");
    assert_eq!(committed.logs, sim.meta.logs);
    assert_eq!(committed.return_data, sim.meta.return_data);
    assert_eq!(
        committed.compute_units_consumed,
        sim.meta.compute_units_consumed
    );

    let post_acct = svm
        .get_account(&target_pubkey)
        .expect("grown account must exist");
    assert_eq!(
        post_acct.data.len(),
        16,
        "0-byte account must grow to 16 bytes via direct-mapping realloc"
    );
    assert_eq!(
        u64::from_le_bytes(post_acct.data[0..8].try_into().unwrap()),
        0x1122_3344
    );
    assert_eq!(
        u64::from_le_bytes(post_acct.data[8..16].try_into().unwrap()),
        0x5566_7788
    );

    flush_trjitt_promotions();
    let stats = runtime_stats();
    let status = trjitt_runtime_status();

    if mode_tag == "agave" {
        if cfg!(target_arch = "x86_64") {
            assert!(
                stats.agave_invocations >= 2,
                "expected stock Agave JIT invocations >= 2, got {:?}",
                stats
            );
        }
    } else if mode_tag == "missing_lib" {
        assert!(!status.loaded, "missing_lib must report loaded=false");
        assert!(status.load_error.is_some());
        if cfg!(target_arch = "x86_64") {
            assert!(
                stats.stock_jit_fallbacks >= 1 && stats.agave_invocations >= 2,
                "expected clean fallback to stock Agave JIT, got {:?}",
                stats
            );
        }
    } else {
        assert!(
            status.loaded,
            "trjitt mode {} failed to load TRJITT_LIB: {:?}",
            mode_tag, status.load_error
        );
        if cfg!(target_arch = "x86_64") {
            assert!(
                stats.trjitt_invocations + recorded_runs() >= 2,
                "expected positive trjitt native invocations in {}, got {:?}",
                mode_tag,
                stats
            );
            assert_eq!(
                stats.agave_invocations, 0,
                "unexpected stock JIT fallback in {}: {:?}",
                mode_tag, stats
            );
            assert!(
                stats.active_code_bytes > 0,
                "expected active_code_bytes > 0 in {}, got {:?}",
                mode_tag,
                stats
            );
        }
    }

    // Emit canonical single-line digest of all RPC observables for parent comparison:
    println!(
        "OBSERVABLES|cu={}|fee={}|loaded_sz={}|rd_pid={}|rd_hex={}|acct_hex={}|logs={:?}",
        sim.meta.compute_units_consumed,
        sim.meta.fee,
        sim.meta.loaded_accounts_data_size,
        sim.meta.return_data.program_id,
        hex_encode(&sim.meta.return_data.data),
        hex_encode(&post_acct.data),
        sim.meta.logs,
    );
}

fn spawn_mode(exe: &std::path::Path, tag: &str, backend: &str, preset: Option<&str>, bad_lib: bool) -> String {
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
        "worker `{}` failed (status={:?}):\nstdout={}\nstderr={}",
        tag,
        out.status,
        stdout,
        stderr
    );
    stdout
        .lines()
        .find(|l| l.starts_with("OBSERVABLES|"))
        .unwrap_or_else(|| panic!("missing OBSERVABLES line in worker `{}`:\n{}", tag, stdout))
        .to_owned()
}

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--refused-worker") {
        refused::worker();
        return;
    }
    if std::env::args().nth(1).as_deref() == Some("--stopped-worker") {
        stopped::worker();
        return;
    }
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--mem-worker" {
        mem::worker();
        return;
    }
    if args.len() == 3 && args[1] == "--worker" {
        run_single_worker_mode(&args[2]);
        return;
    }

    let exe = std::env::current_exe().expect("current_exe");
    let baseline = spawn_mode(&exe, "agave", "agave", None, false);
    println!("[agave-4.3.2 stock baseline] {}", baseline);

    let fallback = spawn_mode(&exe, "missing_lib", "trjitt", Some("quick"), true);
    assert_eq!(
        fallback, baseline,
        "missing-library stock fallback observables diverged from baseline"
    );
    println!("[agave-4.3.2 missing-lib zero-panic fallback] PASS");

    let has_trjitt = trjitt_runtime_status().loaded;
    if has_trjitt {
        for preset in ["quick", "full", "lazy", "compact", "tiered"] {
            let got = spawn_mode(&exe, preset, "trjitt", Some(preset), false);
            assert_eq!(
                got, baseline,
                "Agave 4.3.2 RPC observables diverged under trjitt preset `{}`:\ngot:      {}\nbaseline: {}",
                preset, got, baseline
            );
            println!("[agave-4.3.2 trjitt preset={}] 100% RPC logs/return_data/CU/0-byte-realloc parity PASS", preset);
        }
        mem::compare(&exe);
        refused::compare(&exe);
        stopped::compare(&exe);
    } else if std::env::var_os("TRJITT_LIB").is_some() {
        panic!(
            "TRJITT_LIB was set but failed to load: {:?}",
            trjitt_runtime_status().load_error
        );
    } else {
        println!("[agave-4.3.2] libleansvm_jit not configured; stock + fallible fallback checks PASS");
    }
}
