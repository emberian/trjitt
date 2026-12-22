// Stock Agave `LiteSVM` (0.18.3, per-simulation account cloning) Head-to-Head
// Provider RPC `simulateTransaction`, Jito 5-Tx `simulateBundle`, and
// Counterfactual Quote Sweep Benchmark (`1T` & `8T`).
use litesvm::LiteSVM;
use rayon::prelude::*;
use solana_account::{Account, ReadableAccount};
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::Message;
use solana_transaction::Transaction;
use std::{env, fs, time::Instant};

const COMPUTE_BUDGET_ID: Address = Address::new_from_array([
    0x03, 0x06, 0x46, 0x6f, 0xe5, 0x21, 0x17, 0x32, 0xff, 0xec, 0xad, 0xba, 0x72, 0xc3, 0x9b, 0xe7,
    0xbc, 0x8c, 0xe5, 0xbb, 0xc5, 0xf7, 0x12, 0x6b, 0x2c, 0x43, 0x9b, 0x3a, 0x40, 0x00, 0x00, 0x00,
]);

const SYSTEM_PROGRAM_ID: Address = Address::new_from_array([0u8; 32]);

const SPL_TOKEN_2022_ID: Address = Address::new_from_array([
    6, 221, 246, 225, 238, 117, 143, 222, 24, 66, 93, 188, 228, 108, 205, 218, 182, 26, 252, 77,
    131, 185, 13, 39, 254, 189, 249, 40, 216, 161, 139, 252,
]);

fn u32at(b: &[u8], i: usize) -> usize {
    u32::from_le_bytes(b[i..i + 4].try_into().unwrap()) as usize
}
fn u64at(b: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(b[i..i + 8].try_into().unwrap())
}
fn addr(b: &[u8], i: usize) -> Address {
    Address::new_from_array(b[i..i + 32].try_into().unwrap())
}

fn pct_us(sorted_ns: &[u64], p: f64) -> f64 {
    if sorted_ns.is_empty() {
        return 0.0;
    }
    let idx = (((sorted_ns.len() - 1) as f64) * p) as usize;
    (sorted_ns[idx.min(sorted_ns.len() - 1)] as f64) / 1000.0
}

struct LoadedLive {
    name: String,
    svm: LiteSVM,
    tx: Transaction,
    raw_ixs: Vec<Instruction>,
    payer: Address,
    expected_cu: u64,
    /// Instructions of the captured transaction alone (no synthesized ComputeBudget).
    stage_ixs: Vec<Instruction>,
    has_cb: bool,
    req_heap: u32,
}

fn load_live_fixture(path: &str, elf_dir: &str) -> Option<LoadedLive> {
    let buf = fs::read(path).ok()?;
    let programs = u32at(&buf, 0);
    let count = u32at(&buf, 4);
    let state = u32at(&buf, 8);
    let budget = u32at(&buf, 12) as u32;
    let expected_cu = u32at(&buf, 16) as u64;

    let mut svm = LiteSVM::default()
        .with_mainnet_features()
        .with_builtins()
        .with_lamports(1_000_000_000)
        .with_sysvars()
        .with_feature_accounts()
        .with_sigverify(false)
        .with_blockhash_check(false)
        .with_transaction_history(0);

    let clock = Clock {
        slot: u64at(&buf, 20),
        epoch_start_timestamp: u64at(&buf, 28) as i64,
        epoch: u64at(&buf, 36),
        leader_schedule_epoch: u64at(&buf, 44),
        unix_timestamp: u64at(&buf, 52) as i64,
    };
    svm.set_sysvar(&clock);
    // Rent and EpochSchedule as captured with the slot (mainnet rent is no longer the SDK
    // default; programs that top accounts up to rent exemption depend on it).
    for (id, bytes) in [
        (solana_sdk_ids::sysvar::rent::id(), &buf[68..85]),
        (solana_sdk_ids::sysvar::epoch_schedule::id(), &buf[116..149]),
    ] {
        svm.set_account(
            id,
            Account {
                lamports: 1_000_000_000,
                owner: solana_sdk_ids::sysvar::id(),
                data: bytes.to_vec(),
                executable: false,
                rent_epoch: u64::MAX,
            },
        )
        .ok()?;
    }

    let bank = &buf[164 + 32 * programs..];
    let mut prog_keys = Vec::with_capacity(programs);
    for i in 0..programs {
        let k = addr(&buf, 164 + i * 32);
        prog_keys.push(k);
        let p1 = format!("{elf_dir}/{k}.so");
        let p2 = format!("{elf_dir}/elf/{k}.so");
        let elf = fs::read(&p1).or_else(|_| fs::read(&p2)).ok()?;
        // Deploy under the loader that owns the captured program account, so the account the
        // program presents to a CPI has its on-chain size (a BPFLoader2 program is its ELF).
        let captured_owner = (0..count)
            .map(|a| &bank[a * 96..])
            .find(|h| addr(h, 0) == k && u32at(h, 76) != 0)
            .map(|h| addr(h, 32));
        match captured_owner {
            Some(o) if o == solana_sdk_ids::bpf_loader::id()
                || o == solana_sdk_ids::bpf_loader_deprecated::id() =>
            {
                svm.add_program_with_loader(k, &elf, o).ok()?
            }
            _ => svm.add_program(k, &elf).ok()?,
        }
    }

    let pkts = &bank[state..];
    let stages = pkts.len() / 288;
    let payer = Address::new_from_array([77; 32]);
    svm.set_account(
        payer,
        Account {
            lamports: 1_000_000_000,
            ..Account::default()
        },
    )
    .ok()?;

    let mut keys = Vec::with_capacity(count);
    for i in 0..count {
        let h = &bank[i * 96..];
        let k = addr(h, 0);
        keys.push(k);
        if u32at(h, 76) != 0 || u64at(h, 64) == 0 {
            continue;
        }
        let off = u32at(h, 80) * 4;
        svm.set_account(
            k,
            Account {
                lamports: u64at(h, 64),
                owner: addr(h, 32),
                data: bank[off..off + u32at(h, 72)].to_vec(),
                executable: false,
                rent_epoch: u64::MAX,
            },
        )
        .ok()?;
    }

    let mut ixs = Vec::with_capacity(stages + 1);
    let mut has_cb = false;
    for s in 0..stages {
        let pkt = &pkts[s * 288..(s + 1) * 288];
        let psel = u32at(pkt, 0);
        let nm = u32at(pkt, 4);
        let dlen = u32at(pkt, 12);
        let pid = if psel == 253 {
            has_cb = true;
            COMPUTE_BUDGET_ID
        } else if psel == 254 {
            SYSTEM_PROGRAM_ID
        } else {
            prog_keys[psel]
        };
        let accts: Vec<AccountMeta> = (0..nm)
            .map(|m| {
                let mv = u32at(pkt, 32 + m * 4);
                AccountMeta {
                    pubkey: keys[mv & 0xffffff],
                    is_signer: (mv & (2 << 24)) != 0,
                    is_writable: (mv & (1 << 24)) != 0,
                }
            })
            .collect();
        let width = ((dlen + 3) & !3).max(88);
        let data = pkt[280 - width..280 - width + dlen].to_vec();
        ixs.push(Instruction {
            program_id: pid,
            accounts: accts,
            data,
        });
    }
    let stage_ixs = ixs.clone();
    let req_heap = u32at(pkts, 284) as u32;
    if !has_cb && req_heap > 32768 {
        let mut d = vec![1u8];
        d.extend_from_slice(&req_heap.to_le_bytes());
        ixs.push(Instruction {
            program_id: COMPUTE_BUDGET_ID,
            accounts: vec![],
            data: d,
        });
    }
    let _ = budget;

    let tx = Transaction::new_unsigned(Message::new(&ixs, Some(&payer)));
    Some(LoadedLive {
        name: std::path::Path::new(path)
            .file_name()
            .unwrap()
            .to_string_lossy()
            .into_owned(),
        svm,
        tx,
        raw_ixs: ixs,
        payer,
        expected_cu,
        stage_ixs,
        has_cb,
        req_heap,
    })
}

fn build_token2022_fixture(elf_path: &str) -> Option<(LiteSVM, Instruction, Address)> {
    let elf = fs::read(elf_path).ok()?;
    let mut svm = LiteSVM::default()
        .with_mainnet_features()
        .with_builtins()
        .with_lamports(1_000_000_000)
        .with_sysvars()
        .with_feature_accounts()
        .with_sigverify(false)
        .with_blockhash_check(false)
        .with_transaction_history(0);
    svm.add_program(SPL_TOKEN_2022_ID, &elf).ok()?;

    let payer = Address::new_from_array([0x11; 32]);
    let mint = Address::new_from_array([0x33; 32]);
    let src_a = Address::new_from_array([0x44; 32]);
    let dst_a = Address::new_from_array([0x55; 32]);

    svm.set_account(
        payer,
        Account {
            lamports: 1_000_000_000,
            ..Account::default()
        },
    )
    .ok()?;

    let mut mdat = vec![0u8; 278];
    mdat[0..4].copy_from_slice(&1u32.to_le_bytes());
    mdat[4..36].copy_from_slice(payer.as_ref());
    mdat[36..44].copy_from_slice(&1_000_000_000_000u64.to_le_bytes());
    mdat[44] = 6;
    mdat[45] = 1;
    mdat[165] = 1;
    mdat[166..168].copy_from_slice(&1u16.to_le_bytes());
    mdat[168..170].copy_from_slice(&108u16.to_le_bytes());
    mdat[170..202].copy_from_slice(payer.as_ref());
    mdat[202..234].copy_from_slice(payer.as_ref());
    mdat[250..258].copy_from_slice(&5000u64.to_le_bytes());
    mdat[258..260].copy_from_slice(&100u16.to_le_bytes());
    mdat[268..276].copy_from_slice(&5000u64.to_le_bytes());
    mdat[276..278].copy_from_slice(&100u16.to_le_bytes());

    let mut sdat = vec![0u8; 182];
    sdat[0..32].copy_from_slice(mint.as_ref());
    sdat[32..64].copy_from_slice(payer.as_ref());
    sdat[64..72].copy_from_slice(&1_000_000_000u64.to_le_bytes());
    sdat[108] = 1;
    sdat[165] = 2;
    sdat[166..168].copy_from_slice(&7u16.to_le_bytes());
    sdat[170..172].copy_from_slice(&2u16.to_le_bytes());
    sdat[172..174].copy_from_slice(&8u16.to_le_bytes());

    let mut ddat = sdat.clone();
    ddat[64..72].copy_from_slice(&500_000u64.to_le_bytes());

    for (k, d) in [(mint, mdat), (src_a, sdat), (dst_a, ddat)] {
        svm.set_account(
            k,
            Account {
                lamports: 10_000_000,
                owner: SPL_TOKEN_2022_ID,
                data: d,
                executable: false,
                rent_epoch: u64::MAX,
            },
        )
        .ok()?;
    }

    let mut ix_data = vec![12u8];
    ix_data.extend_from_slice(&50_000u64.to_le_bytes());
    ix_data.push(6u8);

    let ix = Instruction {
        program_id: SPL_TOKEN_2022_ID,
        accounts: vec![
            AccountMeta::new(src_a, false),
            AccountMeta::new_readonly(mint, false),
            AccountMeta::new(dst_a, false),
            AccountMeta::new_readonly(payer, true),
        ],
        data: ix_data,
    };
    Some((svm, ix, payer))
}

fn bench_sweep(
    label: &str,
    svm: &LiteSVM,
    base_ix: &Instruction,
    payer: &Address,
    patch_off: usize,
    base_amt: u64,
    max_threads: usize,
) {
    let sizes = [8usize, 64, 512, 4096, 16384];
    let all_txs: Vec<Transaction> = (0..16384usize)
        .map(|j| {
            let mut ix = base_ix.clone();
            ix.data[patch_off..patch_off + 8]
                .copy_from_slice(&(base_amt + j as u64).to_le_bytes());
            Transaction::new_unsigned(Message::new(&[ix], Some(payer)))
        })
        .collect();

    let t_list: Vec<usize> = if max_threads > 1 {
        vec![1, max_threads]
    } else {
        vec![1]
    };
    for &nt in &t_list {
        let pool = make_pool(nt);
        // Warmup
        let _ = svm.simulate_transaction(all_txs[0].clone()).unwrap();
        for &n in &sizes {
            let reps = if n <= 64 { 21 } else if n <= 512 { 7 } else if n <= 4096 { 3 } else { 1 };
            let mut ns = Vec::with_capacity(reps);
            let mut sum_cu = 0u64;
            for _ in 0..reps {
                let t0 = Instant::now();
                let cus: Vec<u64> = pool.install(|| {
                    all_txs[..n]
                        .par_iter()
                        .map(|tx| {
                            svm.simulate_transaction(tx.clone())
                                .unwrap()
                                .meta
                                .compute_units_consumed
                        })
                        .collect()
                });
                ns.push(t0.elapsed().as_nanos() as u64);
                sum_cu = cus.into_iter().sum();
            }
            let best = *ns.iter().min().unwrap();
            let med = median(&mut ns);
            println!(
                "LITESVM_SWEEP label={label} threads={nt} n={n} best_us={:.2} median_us={:.2} quotes_s={:.1} us_per_quote={:.3} gcu_s={:.4}",
                best as f64 / 1e3,
                med as f64 / 1e3,
                (n as f64) * 1e9 / (med as f64),
                med as f64 / 1e3 / (n as f64),
                (sum_cu as f64) / (med as f64)
            );
        }
    }
}

extern "C" {
    fn sched_setaffinity(pid: i32, cpusetsize: usize, mask: *const u64) -> i32;
}

/// `BENCH_PIN_CPUS=1,2,3`: pool thread `i` runs on the `i`-th listed CPU (as in
/// `bench_provider_sim`).
fn pin_cpus() -> Vec<usize> {
    env::var("BENCH_PIN_CPUS")
        .map(|v| v.split(',').filter_map(|s| s.parse().ok()).collect())
        .unwrap_or_default()
}

fn pin_self(index: usize, cpus: &[usize]) {
    if cpus.is_empty() {
        return;
    }
    let cpu = cpus[index % cpus.len()];
    let mut mask = [0u64; 16];
    mask[cpu / 64] = 1u64 << (cpu % 64);
    unsafe {
        sched_setaffinity(0, std::mem::size_of_val(&mask), mask.as_ptr());
    }
}

fn make_pool(threads: usize) -> rayon::ThreadPool {
    let cpus = pin_cpus();
    rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .start_handler(move |i| pin_self(i, &cpus))
        .build()
        .unwrap()
}

/// `BENCH_ONLY=token,mix,bundle,whirl,clob` runs a subset (same names as `bench_provider_sim`).
fn wants(section: &str) -> bool {
    match env::var("BENCH_ONLY") {
        Ok(v) if !v.is_empty() => v.split(',').any(|s| s == section),
        _ => true,
    }
}

fn median(v: &mut [u64]) -> u64 {
    v.sort_unstable();
    v[v.len() / 2]
}

/// The two large-account programs of `bench_provider_sim.c` (`CLOB_BUMP_CODE`,
/// `CLOB_SCATTER_CODE`), byte for byte.
const CLOB_BUMP_CODE: [u8; 40] = [
    0x79, 0x14, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x04, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0x7b, 0x41, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
];
const CLOB_SCATTER_CODE: [u8; 248] = [
    0x79, 0x16, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0x79, 0x17, 0x58, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x77, 0x07, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x07, 0x07, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff,
    0x57, 0x07, 0x00, 0x00, 0xf8, 0xff, 0xff, 0xff, 0xb7, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xbf, 0x63, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x0f, 0x83, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x07, 0x03, 0x00, 0x00, 0x67, 0x45, 0x23, 0x01, 0xbf, 0x34, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x67, 0x04, 0x00, 0x00, 0x0d, 0x00, 0x00, 0x00, 0xaf, 0x43, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0xbf, 0x34, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x77, 0x04, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00,
    0xaf, 0x43, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xbf, 0x34, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x67, 0x04, 0x00, 0x00, 0x11, 0x00, 0x00, 0x00, 0xaf, 0x43, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x5f, 0x73, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xbf, 0x14, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x0f, 0x34, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x79, 0x45, 0x60, 0x10, 0x00, 0x00, 0x00, 0x00,
    0x0f, 0x65, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x07, 0x05, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0x7b, 0x54, 0x60, 0x10, 0x00, 0x00, 0x00, 0x00, 0x07, 0x08, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0xa5, 0x08, 0xeb, 0xff, 0x20, 0x00, 0x00, 0x00, 0x07, 0x06, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
    0x7b, 0x61, 0xa0, 0x00, 0x00, 0x00, 0x00, 0x00, 0xb7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
];

/// A minimal sBPF v0 ELF (`.text` + `.shstrtab`, one PT_LOAD) around `code`.
fn build_v0_elf(code: &[u8]) -> Vec<u8> {
    let shstr = b"\0.text\0.shstrtab\0";
    let shstr_padded = (shstr.len() + 7) & !7;
    let text_off = 64usize + 56usize;
    let shstr_off = text_off + code.len();
    let shdr_off = shstr_off + shstr_padded;
    let mut e = vec![0u8; shdr_off + 3 * 64];
    e[0..4].copy_from_slice(b"\x7fELF");
    e[4] = 2; e[5] = 1; e[6] = 1;
    e[16..18].copy_from_slice(&3u16.to_le_bytes());
    e[18..20].copy_from_slice(&247u16.to_le_bytes());
    e[20..24].copy_from_slice(&1u32.to_le_bytes());
    e[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
    e[32..40].copy_from_slice(&64u64.to_le_bytes());
    e[40..48].copy_from_slice(&(shdr_off as u64).to_le_bytes());
    e[52..54].copy_from_slice(&64u16.to_le_bytes());
    e[54..56].copy_from_slice(&56u16.to_le_bytes());
    e[56..58].copy_from_slice(&1u16.to_le_bytes());
    e[58..60].copy_from_slice(&64u16.to_le_bytes());
    e[60..62].copy_from_slice(&3u16.to_le_bytes());
    e[62..64].copy_from_slice(&2u16.to_le_bytes());
    e[64..68].copy_from_slice(&1u32.to_le_bytes());
    e[68..72].copy_from_slice(&5u32.to_le_bytes());
    e[72..80].copy_from_slice(&(text_off as u64).to_le_bytes());
    e[80..88].copy_from_slice(&(text_off as u64).to_le_bytes());
    e[96..104].copy_from_slice(&(code.len() as u64).to_le_bytes());
    e[104..112].copy_from_slice(&(code.len() as u64).to_le_bytes());
    e[112..120].copy_from_slice(&8u64.to_le_bytes());
    e[text_off..text_off + code.len()].copy_from_slice(code);
    e[shstr_off..shstr_off + shstr.len()].copy_from_slice(shstr);
    let s1 = shdr_off + 64;
    e[s1..s1 + 4].copy_from_slice(&1u32.to_le_bytes());
    e[s1 + 4..s1 + 8].copy_from_slice(&1u32.to_le_bytes());
    e[s1 + 8..s1 + 16].copy_from_slice(&6u64.to_le_bytes());
    e[s1 + 16..s1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    e[s1 + 24..s1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    e[s1 + 32..s1 + 40].copy_from_slice(&(code.len() as u64).to_le_bytes());
    e[s1 + 48..s1 + 56].copy_from_slice(&8u64.to_le_bytes());
    let s2 = shdr_off + 128;
    e[s2..s2 + 4].copy_from_slice(&7u32.to_le_bytes());
    e[s2 + 4..s2 + 8].copy_from_slice(&3u32.to_le_bytes());
    e[s2 + 24..s2 + 32].copy_from_slice(&(shstr_off as u64).to_le_bytes());
    e[s2 + 32..s2 + 40].copy_from_slice(&(shstr.len() as u64).to_le_bytes());
    e[s2 + 48..s2 + 56].copy_from_slice(&1u64.to_le_bytes());
    e
}

/// 1 MiB and 4 MiB program-owned accounts written by `bump` (one 8-byte update) and `scatter`
/// (33 updates spread over half the account). Every simulation hands LiteSVM the whole account.
fn bench_large_account_writes(max_threads: usize) {
    let progs: [(&str, &[u8]); 2] = [("bump", &CLOB_BUMP_CODE), ("scatter", &CLOB_SCATTER_CODE)];
    for (pname, code) in progs {
        let elf = build_v0_elf(code);
        for mb in [1usize, 4] {
            let mut svm = LiteSVM::default()
                .with_mainnet_features()
                .with_builtins()
                .with_lamports(1_000_000_000)
                .with_sysvars()
                .with_feature_accounts()
                .with_sigverify(false)
                .with_blockhash_check(false)
                .with_transaction_history(0);
            let clob_pid = Address::new_from_array([0xC1; 32]);
            let payer = Address::new_from_array([0x11; 32]);
            let clob_pk = Address::new_from_array([0x77; 32]);
            svm.add_program(clob_pid, &elf).unwrap();
            svm.set_account(payer, Account { lamports: 1_000_000_000, ..Account::default() }).unwrap();
            let mut mbuf = vec![0u8; mb << 20];
            for k in (0..mbuf.len()).step_by(4096) {
                mbuf[k] = 0x5A;
            }
            mbuf[64] = 0x5A;
            svm.set_account(
                clob_pk,
                Account { lamports: 50_000_000, owner: clob_pid, data: mbuf, executable: false, rent_epoch: u64::MAX },
            )
            .unwrap();
            let n_ops = 512usize;
            let txs: Vec<Transaction> = (0..n_ops)
                .map(|q| {
                    let ix = Instruction {
                        program_id: clob_pid,
                        accounts: vec![AccountMeta::new(clob_pk, false)],
                        data: (1u64 + q as u64).to_le_bytes().to_vec(),
                    };
                    Transaction::new_unsigned(Message::new(&[ix], Some(&payer)))
                })
                .collect();
            let r0 = svm.simulate_transaction(txs[0].clone()).unwrap();
            let post = r0.post_accounts.iter().find(|(k, _)| *k == clob_pk).unwrap();
            let word_sum: u64 = post
                .1
                .data()
                .chunks_exact(8)
                .fold(0u64, |a, c| a.wrapping_add(u64::from_le_bytes(c.try_into().unwrap())));
            println!(
                "LITESVM_CLOB_STATE program={pname} state_mb={mb} cu={} word_sum={word_sum}",
                r0.meta.compute_units_consumed
            );
            let t_list: Vec<usize> = if max_threads > 1 { vec![1, max_threads] } else { vec![1] };
            for nt in t_list {
                let pool = make_pool(nt);
                let mut ns = Vec::new();
                for rep in 0..7 {
                    let t0 = Instant::now();
                    pool.install(|| {
                        txs.par_iter().for_each(|tx| {
                            let _ = svm.simulate_transaction(tx.clone()).unwrap();
                        });
                    });
                    if rep >= 2 {
                        ns.push(t0.elapsed().as_nanos() as u64);
                    }
                }
                let best = *ns.iter().min().unwrap();
                let med = median(&mut ns);
                println!(
                    "LITESVM_CLOB_WRITE_SIM program={pname} state_mb={mb} threads={nt} n={n_ops} best_us={:.2} median_us={:.2} sims_s={:.1} us_per_sim={:.3}",
                    best as f64 / 1e3,
                    med as f64 / 1e3,
                    (n_ops as f64) * 1e9 / (med as f64),
                    med as f64 / 1e3 / (n_ops as f64)
                );
            }
        }
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Write what stock LiteSVM observes for one transaction, in the line format
/// `tests/sim_engine_conformance.c` reads back and compares field by field.
fn write_oracle(path: &str, svm: &LiteSVM, tx: &Transaction) {
    let keys = tx.message.account_keys.clone();
    let (err, meta) = match svm.simulate_transaction(tx.clone()) {
        Ok(info) => ("ok".to_string(), info.meta),
        Err(f) => (format!("{:?}", f.err), f.meta),
    };
    let mut out = String::new();
    out.push_str(&format!("err {err}\n"));
    out.push_str(&format!("cu {}\n", meta.compute_units_consumed));
    out.push_str(&format!("nlogs {}\n", meta.logs.len()));
    for l in &meta.logs {
        out.push_str(&format!("log {}\n", l.replace('\\', "\\\\").replace('\n', "\\n")));
    }
    if meta.return_data.data.is_empty() {
        out.push_str("ret none\n");
    } else {
        out.push_str(&format!(
            "ret {} {}\n",
            hex(meta.return_data.program_id.as_ref()),
            hex(&meta.return_data.data)
        ));
    }
    let n_inner: usize = meta.inner_instructions.iter().map(|v| v.len()).sum();
    out.push_str(&format!("ninner {n_inner}\n"));
    for (outer, list) in meta.inner_instructions.iter().enumerate() {
        for ii in list {
            let ci = &ii.instruction;
            let accts: String = ci
                .accounts
                .iter()
                .map(|&a| hex(keys[a as usize].as_ref()))
                .collect();
            out.push_str(&format!(
                "inner {} {} {} {} {}\n",
                outer,
                ii.stack_height,
                hex(keys[ci.program_id_index as usize].as_ref()),
                if ci.data.is_empty() { "-".to_string() } else { hex(&ci.data) },
                if accts.is_empty() { "-".to_string() } else { accts }
            ));
        }
    }
    out.push_str("end\n");
    fs::write(path, out).unwrap();
}

/// `ORACLE_OUT_DIR=<dir>`: for every live fixture write `<fixture>.<variant>.oracle`.
/// A fixture that carries no ComputeBudget instruction of its own gets an explicit
/// `SetComputeUnitLimit` (and `RequestHeapFrame` when it needs one) so both simulators meter
/// against the same limit: `base` leaves room, `cu_cap` stops the transaction halfway.
fn dump_oracles(fix_dir: &str, elf_dir: &str, out_dir: &str) {
    let names = [
        "285.bin", "fee.bin", "tx40.bin", "tx49.bin", "tx285.bin", "tx356.bin", "route296.bin",
        "route302.bin",
    ];
    fs::create_dir_all(out_dir).unwrap();
    for name in names {
        let Some(l) = load_live_fixture(&format!("{fix_dir}/{name}"), elf_dir) else {
            continue;
        };
        let variants: &[(&str, u32)] = if l.has_cb {
            &[("base", 0)]
        } else {
            &[("base", 1_400_000), ("cu_cap", (l.expected_cu / 2) as u32)]
        };
        for &(variant, limit) in variants {
            let mut ixs = l.stage_ixs.clone();
            if !l.has_cb {
                let mut d = vec![2u8];
                d.extend_from_slice(&limit.to_le_bytes());
                ixs.push(Instruction { program_id: COMPUTE_BUDGET_ID, accounts: vec![], data: d });
                if l.req_heap > 32768 {
                    let mut h = vec![1u8];
                    h.extend_from_slice(&l.req_heap.to_le_bytes());
                    ixs.push(Instruction { program_id: COMPUTE_BUDGET_ID, accounts: vec![], data: h });
                }
            }
            let tx = Transaction::new_unsigned(Message::new(&ixs, Some(&l.payer)));
            write_oracle(&format!("{out_dir}/{name}.{variant}.oracle"), &l.svm, &tx);
            println!("LITESVM_ORACLE_WROTE fixture={name} variant={variant} cu_limit={limit}");
        }
    }
}

fn unhex(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn key_of(s: &str) -> Address {
    Address::new_from_array(unhex(s).try_into().unwrap())
}

/// `STATE_ORACLE_DIR=<dir>`: run every `<dir>/*.scn` that `sim_account_rules --emit` wrote
/// (accounts, one transaction, accounts to report) and write what stock LiteSVM makes of it to
/// `<name>.state`: `err`, `cu`, and owner, lamports, length and FNV-1a of the data per account.
fn dump_state_oracles(dir: &str) {
    let elf = fs::read(format!("{dir}/script.so")).unwrap();
    let mut names: Vec<_> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "scn"))
        .collect();
    names.sort();
    for path in &names {
        let mut svm = LiteSVM::default()
            .with_mainnet_features()
            .with_builtins()
            .with_lamports(1_000_000_000)
            .with_sysvars()
            .with_feature_accounts()
            .with_sigverify(false)
            .with_blockhash_check(false)
            .with_transaction_history(0);
        let (mut payer, mut ixs, mut watch) = (Address::default(), Vec::new(), Vec::new());
        for line in fs::read_to_string(path).unwrap().lines() {
            let w: Vec<&str> = line.split(' ').collect();
            match w[0] {
                "payer" => {
                    payer = key_of(w[1]);
                    let acct = Account { lamports: 1_000_000 * 1_000_000_000, ..Account::default() };
                    svm.set_account(payer, acct).unwrap();
                }
                "prog" => svm.add_program(key_of(w[1]), &elf).unwrap(),
                "acct" => svm
                    .set_account(
                        key_of(w[1]),
                        Account {
                            lamports: w[3].parse().unwrap(),
                            owner: key_of(w[2]),
                            data: vec![w[5].parse().unwrap(); w[4].parse().unwrap()],
                            executable: false,
                            rent_epoch: u64::MAX,
                        },
                    )
                    .unwrap(),
                "ix" => ixs.push(Instruction {
                    program_id: key_of(w[1]),
                    accounts: w[3..]
                        .iter()
                        .map(|a| {
                            let (k, f) = a.split_once(':').unwrap();
                            let f: u8 = f.parse().unwrap();
                            AccountMeta { pubkey: key_of(k), is_signer: f & 2 != 0, is_writable: f & 1 != 0 }
                        })
                        .collect(),
                    data: unhex(w[2]),
                }),
                "watch" => watch.push(key_of(w[1])),
                other => panic!("{other}"),
            }
        }
        let tx = Transaction::new_unsigned(Message::new(&ixs, Some(&payer)));
        let mut out = String::new();
        match svm.simulate_transaction(tx) {
            Err(f) => out.push_str(&format!("err {:?}\ncu {}\n", f.err, f.meta.compute_units_consumed)),
            Ok(info) => {
                out.push_str(&format!("err ok\ncu {}\n", info.meta.compute_units_consumed));
                for (i, k) in watch.iter().enumerate() {
                    let a = &info.post_accounts.iter().find(|(p, _)| p == k).unwrap().1;
                    let h = a.data().iter().fold(0xcbf29ce484222325u64, |h, &b| {
                        (h ^ b as u64).wrapping_mul(0x100000001b3)
                    });
                    out.push_str(&format!(
                        "acct {i} {} {} {} {h:016x}\n",
                        hex(a.owner().as_ref()),
                        a.lamports(),
                        a.data().len()
                    ));
                }
            }
        }
        fs::write(path.with_extension("state"), out).unwrap();
    }
    println!("LITESVM_STATE_ORACLE scenarios={}", names.len());
}

fn main() {
    if let Ok(dir) = env::var("STATE_ORACLE_DIR") {
        dump_state_oracles(&dir);
        return;
    }
    let args: Vec<String> = env::args().collect();
    let max_threads: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(8);
    let fix_dir = env::var("LIVE_FIXTURE_DIR").unwrap_or_else(|_| "live_fixtures".to_string());
    let elf_dir = env::var("LIVE_ELF_DIR").unwrap_or_else(|_| "corpus/mainnet".to_string());
    pin_self(0, &pin_cpus());
    if let Ok(out_dir) = env::var("ORACLE_OUT_DIR") {
        dump_oracles(&fix_dir, &elf_dir, &out_dir);
        return;
    }

    if wants("clob") {
        bench_large_account_writes(max_threads);
    }

    if !wants("token") {
    } else if let Some((t22_svm, t22_ix, t22_payer)) =
        build_token2022_fixture("corpus/mainnet/spl_token_2022.so")
    {
        bench_sweep(
            "token2022_fee",
            &t22_svm,
            &t22_ix,
            &t22_payer,
            1,
            50_000,
            max_threads,
        );
    }

    let mix_names = [
        "tx40.bin",
        "tx49.bin",
        "tx285.bin",
        "tx356.bin",
        "route296.bin",
        "route302.bin",
    ];
    let mut mix: Vec<LoadedLive> = Vec::new();
    for name in mix_names.iter().filter(|_| wants("mix")) {
        let p = format!("{fix_dir}/{name}");
        if let Some(l) = load_live_fixture(&p, &elf_dir) {
            let r = l.svm.simulate_transaction(l.tx.clone()).unwrap();
            let inner_cnt: usize = r.meta.inner_instructions.iter().map(|v| v.len()).sum();
            println!(
                "LITESVM_ORACLE fixture={} cu={} expected_cu={} inner_ixs={} logs={}",
                l.name,
                r.meta.compute_units_consumed,
                l.expected_cu,
                inner_cnt,
                r.meta.logs.len()
            );
            mix.push(l);
        }
    }

    for m in &mix {
        let mut fl: Vec<u64> = (0..400)
            .map(|_| {
                let s0 = Instant::now();
                let _ = m.svm.simulate_transaction(m.tx.clone()).unwrap();
                s0.elapsed().as_nanos() as u64
            })
            .collect();
        fl.sort_unstable();
        println!(
            "LITESVM_RPC_FIXTURE name={} p50_us={:.2} p99_us={:.2} min_us={:.2}",
            m.name,
            pct_us(&fl, 0.50),
            pct_us(&fl, 0.99),
            fl[0] as f64 / 1e3
        );
    }

    if !mix.is_empty() {
        let samples = 1200usize;
        let mut lats = Vec::with_capacity(samples);
        let mut cu_1t = 0u64;
        let t0 = Instant::now();
        for k in 0..samples {
            let m = &mix[k % mix.len()];
            let s0 = Instant::now();
            let r = m.svm.simulate_transaction(m.tx.clone()).unwrap();
            lats.push(s0.elapsed().as_nanos() as u64);
            cu_1t += r.meta.compute_units_consumed;
        }
        let dt_1t = t0.elapsed().as_nanos() as u64;
        lats.sort_unstable();
        println!(
            "LITESVM_RPC_MIX_1T count={samples} p50_us={:.2} p95_us={:.2} p99_us={:.2} qps={:.1} gcu_s={:.4}",
            pct_us(&lats, 0.50),
            pct_us(&lats, 0.95),
            pct_us(&lats, 0.99),
            (samples as f64) * 1e9 / (dt_1t as f64),
            (cu_1t as f64) / (dt_1t as f64)
        );

        if max_threads > 1 {
            let mt_ops = 4800usize;
            let pool = make_pool(max_threads);
            let mt_t0 = Instant::now();
            let mt_cu: u64 = pool.install(|| {
                (0..mt_ops)
                    .into_par_iter()
                    .map(|k| {
                        let m = &mix[k % mix.len()];
                        m.svm
                            .simulate_transaction(m.tx.clone())
                            .unwrap()
                            .meta
                            .compute_units_consumed
                    })
                    .sum()
            });
            let dmt = mt_t0.elapsed().as_nanos() as u64;
            println!(
                "LITESVM_RPC_MIX_{max_threads}T count={mt_ops} wall_ms={:.3} qps={:.1} gcu_s={:.4}",
                dmt as f64 / 1e6,
                (mt_ops as f64) * 1e9 / (dmt as f64),
                (mt_cu as f64) / (dmt as f64)
            );
        }
    }

    // Jito 5-Tx Ordered `simulateBundle` (`svm.clone()` + 5 sequential `send_transaction`s)
    let w285 = if wants("bundle") || wants("whirl") {
        load_live_fixture(&format!("{fix_dir}/285.bin"), &elf_dir)
    } else {
        None
    };
    if let Some(w285) = w285 {
        let base_amt = u64at(&w285.raw_ixs[0].data, 8) / 16;
        let bundle_txs: Vec<Transaction> = (0..5u64)
            .map(|i| {
                let mut ix = w285.raw_ixs[0].clone();
                ix.data[8..16].copy_from_slice(&(base_amt + i * 1000).to_le_bytes());
                ix.data[16..24].copy_from_slice(&0u64.to_le_bytes());
                Transaction::new_unsigned(Message::new(&[ix], Some(&w285.payer)))
            })
            .collect();

        // Warmup & verify all 5 sequential txs succeed
        {
            let mut bvm = w285.svm.clone();
            for tx in &bundle_txs {
                bvm.send_transaction(tx.clone()).unwrap();
            }
        }

        // LiteSVM has no bundle simulation: carrying state from one transaction to the next
        // means executing on a copy of the whole VM. The line below is five independent
        // simulations on the unchanged VM instead, a floor for what the five executions cost
        // without that copy (it does not carry state, so it is not a bundle).
        {
            let n = 200usize;
            let mut ns = Vec::with_capacity(n);
            for _ in 0..n {
                let s0 = Instant::now();
                for tx in &bundle_txs {
                    let _ = w285.svm.simulate_transaction(tx.clone());
                }
                ns.push(s0.elapsed().as_nanos() as u64);
            }
            ns.sort_unstable();
            println!(
                "LITESVM_FIVE_INDEPENDENT_SIMS_1T count={n} p50_us={:.2} p99_us={:.2}",
                pct_us(&ns, 0.50),
                pct_us(&ns, 0.99)
            );
        }

        let n_b1 = 200usize;
        let mut blats = Vec::with_capacity(n_b1);
        let mut bcu_1t = 0u64;
        let t0 = Instant::now();
        for _ in 0..n_b1 {
            let s0 = Instant::now();
            let mut bvm = w285.svm.clone();
            for tx in &bundle_txs {
                let r = bvm.send_transaction(tx.clone()).unwrap();
                bcu_1t += r.compute_units_consumed;
            }
            blats.push(s0.elapsed().as_nanos() as u64);
        }
        let dt_1t = t0.elapsed().as_nanos() as u64;
        blats.sort_unstable();
        println!(
            "LITESVM_JITO_BUNDLE5_1T bundles={n_b1} p50_us={:.2} p99_us={:.2} bundles_s={:.1} txs_s={:.1} gcu_s={:.4}",
            pct_us(&blats, 0.50),
            pct_us(&blats, 0.99),
            (n_b1 as f64) * 1e9 / (dt_1t as f64),
            ((n_b1 * 5) as f64) * 1e9 / (dt_1t as f64),
            (bcu_1t as f64) / (dt_1t as f64)
        );

        if max_threads > 1 {
            let n_bmt = 800usize;
            let pool = make_pool(max_threads);
            let mt0 = Instant::now();
            let mt_cu: u64 = pool.install(|| {
                (0..n_bmt)
                    .into_par_iter()
                    .map(|_| {
                        let mut bvm = w285.svm.clone();
                        let mut c = 0u64;
                        for tx in &bundle_txs {
                            c += bvm.send_transaction(tx.clone()).unwrap().compute_units_consumed;
                        }
                        c
                    })
                    .sum()
            });
            let dmt = mt0.elapsed().as_nanos() as u64;
            println!(
                "LITESVM_JITO_BUNDLE5_{max_threads}T bundles={n_bmt} wall_ms={:.3} bundles_s={:.1} txs_s={:.1} gcu_s={:.4}",
                dmt as f64 / 1e6,
                (n_bmt as f64) * 1e9 / (dmt as f64),
                ((n_bmt * 5) as f64) * 1e9 / (dmt as f64),
                (mt_cu as f64) / (dmt as f64)
            );
        }

        let full_base_amt = u64at(&w285.raw_ixs[0].data, 8);
        if wants("whirl") {
        bench_sweep(
            "whirlpool_captured",
            &w285.svm,
            &w285.raw_ixs[0],
            &w285.payer,
            8,
            full_base_amt,
            max_threads,
        );
        }
    }

    if !wants("whirl") {
    } else if let Some(wfee) = load_live_fixture(&format!("{fix_dir}/fee.bin"), &elf_dir) {
        let full_base_amt = u64at(&wfee.raw_ixs[0].data, 8);
        bench_sweep(
            "whirlpool_token2022_fee",
            &wfee.svm,
            &wfee.raw_ixs[0],
            &wfee.payer,
            8,
            full_base_amt,
            max_threads,
        );
    }
}
