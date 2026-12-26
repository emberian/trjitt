//! Transactions on a machine that runs out of memory for code. LAZY, COMPACT and TIERED make code
//! while a program runs. Before the first instruction the host can still turn to another engine.
//! Later it has to stop: what the program stored and called is not taken back. So each run ends as
//! on the stock JIT, or not at all. `verify-agave-4.5/src/stopped.rs` does it
//! at every unit budget and in every preset; here the others would only show that the stock crate
//! panics without memory for a program it loads.

use crate::{enc, refused::outcome, v3_elf};
use solana_sbpf::ebpf;
use std::{os::unix::process::ExitStatusExt, process::Command};

const SIGABRT: i32 = 6;
/// More mappings than the program needs.
const ENOUGH: usize = 6;

/// Logs, calls `f`, and `f` logs.
pub fn worker() {
    let log = enc(0x85, 0, 0, 0, ebpf::hash_symbol_name(b"sol_log_64_") as i32);
    let (zero, exit) = (enc(0xb7, 0, 0, 0, 0), enc(0x95, 0, 0, 0, 0));
    println!("STOPPED|{}", outcome(&v3_elf(&[7; 32], &[enc(0xb7, 1, 0, 0, 9), log, enc(0x85, 0, 1, 0, 2), zero, exit, log, exit])));
}

pub fn compare(exe: &std::path::Path) {
    let Some(shim) = std::env::var_os("TRJITT_NO_MEMORY_LIB") else { return };
    let spawn = |backend: &str, preset: &str, mappings: usize| {
        let mut worker = Command::new(exe);
        worker.arg("--stopped-worker").envs([("SBPF_JIT_BACKEND", backend), ("TRJITT_OPT_PRESET", preset)]).env_remove("TRJITT_PROFILE_DIR");
        if backend == "trjitt" {
            worker.env("LD_PRELOAD", &shim).env("TRJITT_NO_MEMORY_AFTER", mappings.to_string());
        }
        let child = worker.stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn().expect("spawn");
        move || child.wait_with_output().expect("wait")
    };
    let runs = ["lazy", "tiered"].map(|p| (p, (0..=ENOUGH).map(|n| spawn("trjitt", p, n)).collect::<Vec<_>>()));
    let want = String::from_utf8_lossy(&spawn("agave", "full", 0)().stdout).into_owned();
    assert!(want.starts_with("STOPPED|ok"), "{want}");
    for (preset, runs) in runs {
        let mut stopped = Vec::new();
        for (mappings, finish) in runs.into_iter().enumerate() {
            let out = finish();
            let (got, err) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            if out.status.signal() == Some(SIGABRT) && got.is_empty() && err.contains("no memory for more code") {
                stopped.push(mappings);
            } else {
                assert_eq!(got, want.as_str(), "trjitt {preset}, memory for {mappings} mappings: {:?} {err}", out.status);
            }
        }
        if cfg!(target_arch = "x86_64") {
            assert!(!stopped.is_empty() && !stopped.contains(&0) && !stopped.contains(&ENOUGH), "trjitt {preset}: {stopped:?}");
        }
        println!("[agave-4.3.x without memory for more code, trjitt {preset}] stops the host with memory for {stopped:?} mappings, else equal");
    }
}
