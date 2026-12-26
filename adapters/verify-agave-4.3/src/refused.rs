//! Programs Agave runs and the compiler has no image of. The host must run them all the same:
//! an error of `jit_compile` makes `ProgramCacheEntry::load` fail, and the program would be gone.

use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_sbpf::trjitt_jit::runtime_stats;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::process::Command;

fn insn(op: u8, dst: u8, src: u8, imm: i32) -> [u8; 8] {
    let i = imm.to_le_bytes();
    [op, dst | src << 4, 0, 0, i[0], i[1], i[2], i[3]]
}

/// An sBPF v0 ELF with nothing but its text, at 0x100, entered at slot `entry`.
pub fn v0_elf(text: &[[u8; 8]], entry: usize) -> Vec<u8> {
    const AT: usize = 0x100;
    let names = b"\0.text\0.shstrtab\0";
    let names_at = AT + text.len() * 8;
    let table = (names_at + names.len()).next_multiple_of(8);
    let mut elf = vec![0u8; table + 3 * 64];
    let mut put = |at: usize, bytes: &[u8]| elf[at..at + bytes.len()].copy_from_slice(bytes);
    put(0, &[0x7f, b'E', b'L', b'F', 2, 1, 1]);
    put(16, &3u16.to_le_bytes()); // ET_DYN
    put(18, &247u16.to_le_bytes()); // EM_BPF
    put(20, &1u32.to_le_bytes());
    put(24, &((AT + entry * 8) as u64).to_le_bytes());
    put(32, &64u64.to_le_bytes());
    put(40, &(table as u64).to_le_bytes());
    for (at, half) in [(52, 64u16), (54, 56), (56, 0), (58, 64), (60, 3), (62, 2)] {
        put(at, &half.to_le_bytes());
    }
    put(AT, &text.concat());
    put(names_at, names);
    let mut section = |i: usize, name: u32, kind: u32, flags: u64, addr: usize, at: usize, len: usize| {
        let h = table + i * 64;
        put(h, &name.to_le_bytes());
        put(h + 4, &kind.to_le_bytes());
        for (k, w) in [flags, addr as u64, at as u64, len as u64].into_iter().enumerate() {
            put(h + 8 + k * 8, &w.to_le_bytes());
        }
        put(h + 48, &8u64.to_le_bytes());
    };
    section(1, 1, 1, 6, AT, AT, text.len() * 8);
    section(2, 7, 3, 0, 0, names_at, names.len());
    elf
}

pub fn outcome(elf: &[u8]) -> String {
    let id = Address::from([0x42u8; 32]);
    let payer = Keypair::new_from_array([0x11u8; 32]);
    let mut svm = LiteSVM::new();
    let funds = Account { lamports: 10_000_000_000, data: Vec::new(), owner: Address::from([0u8; 32]), executable: false, rent_epoch: 0 };
    svm.set_account(payer.pubkey(), funds).expect("fund payer");
    if let Err(e) = svm.add_program(id, elf) {
        return format!("not loaded: {e:?}");
    }
    let ix = Instruction { program_id: id, accounts: vec![], data: vec![] };
    let hash = svm.latest_blockhash();
    let tx = Transaction::new(&[&payer], Message::new_with_blockhash(&[ix], Some(&payer.pubkey()), &hash), hash);
    match svm.send_transaction(tx) {
        Ok(m) => format!("ok, {} units, {:?}", m.compute_units_consumed, m.logs),
        Err(f) => format!("{:?}, {} units, {:?}", f.err, f.meta.compute_units_consumed, f.meta.logs),
    }
}

pub fn worker() {
    let (zero, exit) = (insn(0xb7, 0, 0, 0), insn(0x95, 0, 0, 0));
    let (lo, hi) = (insn(0x18, 3, 0, 1), insn(0, 0, 0, 2));
    let back = insn(0x85, 0, 1, -2); // the slot in front of the call: `hi`
    for (name, text, entry) in [
        ("a plain program", vec![zero, exit], 0),
        ("a call into a constant, never made", vec![zero, exit, lo, hi, back, exit], 0),
        ("a call into a constant", vec![zero, lo, hi, back, exit], 0),
        ("an entry inside a constant", vec![lo, hi, zero, exit], 1),
    ] {
        println!("REFUSED|{name}|{}", outcome(&v0_elf(&text, entry)));
    }
    let s = runtime_stats();
    println!("STATS|agave {} trjitt {} stock fallbacks {} errors {}", s.agave_invocations, s.trjitt_invocations, s.stock_jit_fallbacks, s.compile_errors);
}

/// Every preset ends every transaction as the stock JIT does.
pub fn compare(exe: &std::path::Path) {
    let spawn = |backend: &str, preset: &str| {
        let mut worker = Command::new(exe);
        worker.arg("--refused-worker").env("SBPF_JIT_BACKEND", backend).env("TRJITT_OPT_PRESET", preset).env("TRJITT_STATS", "1");
        // a recorded run is interpreted, and would not count as native
        worker.env_remove("TRJITT_PROFILE_DIR");
        let child = worker.stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn().expect("spawn");
        move || {
            let out = child.wait_with_output().expect("wait");
            assert!(out.status.success(), "refused worker: {}", String::from_utf8_lossy(&out.stderr));
            let text = String::from_utf8_lossy(&out.stdout).into_owned();
            let (runs, stats): (Vec<_>, Vec<_>) = text.lines().map(str::to_owned).partition(|l| l.starts_with("REFUSED|"));
            (runs, stats.concat())
        }
    };
    let runs = ["quick", "full", "lazy", "compact", "tiered"].map(|p| (p, spawn("trjitt", p)));
    let (want, _) = spawn("agave", "full")();
    assert_eq!(want.len(), 4);
    assert!(want[1].contains("never made|ok, 2 units"), "{}", want[1]);
    for (preset, finish) in runs {
        let (got, stats) = finish();
        assert_eq!(got, want, "programs without an image, trjitt {preset}");
        if cfg!(target_arch = "x86_64") {
            assert!(stats.contains("stock fallbacks 2 "), "trjitt {preset}: {stats}");
        }
        println!("[agave-4.3.x programs without an image, trjitt {preset}] {} transactions equal, {stats}", got.len());
    }
}
