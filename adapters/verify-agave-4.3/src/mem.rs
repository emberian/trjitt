//! Memory syscalls on direct-mapped accounts, answered by the library against Agave 4.3.2's own
//! `solana-syscalls` inside LiteSVM. Each case is one transaction over fresh accounts; result,
//! logs, compute units and every account byte must be the ones stock Agave produces.

use crate::{enc, v3_elf};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_sbpf::{ebpf, trjitt_jit::runtime_stats};
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::process::Command;

const LEN: u64 = 4096;
/// Address of the first account's data in the aligned ABI v1 input, and the step to the next.
const A: u64 = ebpf::MM_INPUT_START + 96;
const STEP: u64 = LEN + 10 * 1024 + 8 + 88;
const B: u64 = A + STEP;
/// Passed read-only.
const RO: u64 = B + STEP;
const HEAP: u64 = ebpf::MM_HEAP_START;
/// Instructions after the call.
const AFTER: u64 = 8;

fn program(name: &[u8], args: [u64; 4]) -> Vec<[u8; 8]> {
    let mut p = Vec::new();
    for (name, args) in [(&b"sol_memset_"[..], [HEAP, 1, 16, 0]), (name, args)] {
        for (r, v) in args.into_iter().enumerate() {
            p.push(enc(0x18, r as u8 + 1, 0, 0, v as u32 as i32));
            p.push(enc(0, 0, 0, 0, (v >> 32) as i32));
        }
        p.push(enc(0x85, 0, 0, 0, ebpf::hash_symbol_name(name) as i32));
    }
    p.extend([
        enc(0x18, 6, 0, 0, HEAP as u32 as i32),
        enc(0, 0, 0, 0, (HEAP >> 32) as i32),
        enc(0x61, 0, 6, 64, 0), // ldxw r0, [heap + 64]: the comparison result, or 0
        enc(0x67, 0, 0, 0, 32), // lsh64 r0, 32
        enc(0xc7, 0, 0, 0, 32), // arsh64 r0, 32
        enc(0x18, 6, 0, 0, (A + 2048) as u32 as i32),
        enc(0, 0, 0, 0, ((A + 2048) >> 32) as i32),
        enc(0x7b, 6, 0, 0, 0),  // stxdw [account + 2048], r0: all 64 bits reach the digest
        enc(0xb7, 0, 0, 0, 0),
        enc(0x95, 0, 0, 0, 0),
    ]);
    p
}

struct Run {
    line: String,
    ok: bool,
    cu: u64,
}

fn run(name: &[u8], args: [u64; 4], limit: u32) -> Run {
    let id = Address::from([0x43u8; 32]);
    let payer = Keypair::new_from_array([0x12u8; 32]);
    let mut svm = LiteSVM::new();
    let account = |data: Vec<u8>, owner| Account { lamports: 1_000_000_000, data, owner, executable: false, rent_epoch: 0 };
    svm.set_account(payer.pubkey(), account(Vec::new(), Address::from([0u8; 32]))).expect("payer");
    let keys = [1u8, 2, 3].map(|k| Address::from([k + 0x50; 32]));
    for (k, key) in keys.iter().enumerate() {
        // `A` and `RO` start out equal; `B` is one larger everywhere.
        let data = (0..LEN).map(|i| (i / 40) as u8 + u8::from(k == 1)).collect();
        svm.set_account(*key, account(data, id)).expect("account");
    }
    svm.add_program(id, &v3_elf(&[7; 32], &program(name, args))).expect("deploy");
    let mut set_limit = vec![2u8];
    set_limit.extend(limit.to_le_bytes());
    let ixs = [
        Instruction {
            program_id: "ComputeBudget111111111111111111111111111111".parse().expect("address"),
            accounts: Vec::new(),
            data: set_limit,
        },
        Instruction {
            program_id: id,
            accounts: vec![
                AccountMeta::new(keys[0], false),
                AccountMeta::new(keys[1], false),
                AccountMeta::new_readonly(keys[2], false),
            ],
            data: Vec::new(),
        },
    ];
    let hash = svm.latest_blockhash();
    let tx = Transaction::new(&[&payer], Message::new_with_blockhash(&ixs, Some(&payer.pubkey()), &hash), hash);
    let (result, meta, ok) = match svm.send_transaction(tx) {
        Ok(meta) => ("Ok".to_owned(), meta, true),
        Err(e) => (format!("{:?}", e.err), e.meta, false),
    };
    let mut digest = 0xcbf2_9ce4_8422_2325u64;
    for key in &keys {
        for byte in svm.get_account(key).expect("account").data {
            digest = (digest ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3);
        }
    }
    Run {
        line: format!("{result} cu={} accounts={digest:016x} logs={:?}", meta.compute_units_consumed, meta.logs),
        ok,
        cu: meta.compute_units_consumed,
    }
}

pub fn worker() {
    let (cpy, mv, set, cmp) = (&b"sol_memcpy_"[..], &b"sol_memmove_"[..], &b"sol_memset_"[..], &b"sol_memcmp_"[..]);
    let out = HEAP + 64;
    let cases: Vec<(&str, &[u8], [u64; 4], &str)> = vec![
        ("copy between accounts", cpy, [A + 8, B + 24, 200, 0], ""),
        ("copy from a read-only account", cpy, [B, RO + 1, 999, 0], ""),
        ("overlapping copy", cpy, [A + 63, A, 64, 0], "Overlapping copy"),
        ("overlapping copy below", cpy, [A, A + 63, 64, 0], "Overlapping copy"),
        ("overlapping move up", mv, [A + 24, A, 500, 0], ""),
        ("overlapping move down", mv, [A, A + 24, 500, 0], ""),
        ("copy across the next account's header", cpy, [B - 200, A, 400, 0], "Access violation"),
        ("copy from past the data", cpy, [B, A + LEN - 8, 16, 0], "Failed to reallocate account data"),
        ("copy past the data, growing it", cpy, [A + LEN - 8, B, 16, 0], ""),
        ("copy onto a read-only account", cpy, [RO, A, 8, 0], "ReadonlyDataModified"),
        ("fill an account", set, [A + 3, 0x77, 777, 0], ""),
        ("long copy", cpy, [A, B, 3000, 0], ""),
        ("equal, unaligned", cmp, [A + 3, RO + 3, 300, out], ""),
        ("32 bytes, less", cmp, [A + 1, B + 1, 32, out], ""),
        ("32 bytes, greater", cmp, [B + 1, A + 1, 32, out], ""),
        ("700 bytes, late difference", cmp, [A + 5, A + 325, 700, out], ""),
        ("result at an odd address", cmp, [A, B, 8, out + 1], "Unaligned pointer"),
    ];
    for (tag, name, args, error) in cases {
        let all = run(name, args, 100_000);
        assert!(if error.is_empty() { all.ok } else { all.line.contains(error) }, "{tag}: {}", all.line);
        println!("MEM|{tag}|{}", all.line);
        if all.ok {
            for (what, less) in [("exact budget", 0), ("one unit short", 1)] {
                let r = run(name, args, (all.cu - AFTER - less) as u32);
                assert!(!r.ok, "{tag}, {what}: {}", r.line);
                println!("MEM|{tag}, {what}|{}", r.line);
            }
        }
    }
    println!("ANSWERING|{}", runtime_stats().region_mem_programs);
}

pub fn compare(exe: &std::path::Path) {
    let spawn = |backend: &'static str, preset: &'static str, region_mem: &'static str| {
        let child = Command::new(exe)
            .arg("--mem-worker")
            .env("SBPF_JIT_BACKEND", backend)
            .env("TRJITT_OPT_PRESET", preset)
            .env("TRJITT_REGION_MEM", region_mem)
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .expect("spawn");
        move || {
            let out = child.wait_with_output().expect("wait");
            let text = String::from_utf8_lossy(&out.stdout).into_owned();
            assert!(out.status.success(), "{backend}/{preset}: {text}{}", String::from_utf8_lossy(&out.stderr));
            let (lines, answering): (Vec<_>, Vec<_>) =
                text.lines().map(str::to_owned).partition(|l| l.starts_with("MEM|"));
            let programs: u64 = answering.last().unwrap().rsplit('|').next().unwrap().parse().unwrap();
            (lines, programs)
        }
    };
    let (reference, _) = spawn("agave", "full", "1")();
    let runs: Vec<_> = [("quick", "1"), ("full", "1"), ("lazy", "1"), ("compact", "1"), ("tiered", "1"), ("full", "0")]
        .map(|(preset, on)| (preset, on, spawn("trjitt", preset, on)))
        .into();
    for (preset, on, finish) in runs {
        let (got, programs) = finish();
        assert_eq!(got.len(), reference.len());
        for (g, r) in got.iter().zip(&reference) {
            assert_eq!(g, r, "trjitt {preset}, TRJITT_REGION_MEM={on}");
        }
        if cfg!(target_arch = "x86_64") {
            assert_eq!(programs > 0, on == "1", "trjitt {preset}: {programs} programs answered by the library");
        }
        println!("[agave-4.3.2 memory syscalls, trjitt {preset}, TRJITT_REGION_MEM={on}] {} transactions equal to Agave's, {programs} programs answered by the library", got.len());
    }
}
