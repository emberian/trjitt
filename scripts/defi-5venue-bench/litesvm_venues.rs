// Stock LiteSVM on the venue fixtures of the 5-venue benchmark.
//
//     litesvm-venues ELF_DIR REPS FIXTURE.bin...
//
// Each fixture (written by gpu/elf_megakernel/capture.py --transaction) holds the accounts a
// captured mainnet transaction read, its sysvars and its instructions; FIXTURE.post holds the
// accounts after the transaction executed on chain. One simulation is checked against the
// capture: success, compute units, and owner, lamports and data of every account. REPS further
// simulations are timed on one thread. Output, one line per fixture:
//
//     litesvm,<fixture>,<ok|reason>,<units>,<expected units>,<accounts compared>,<ns per simulation>
use litesvm::LiteSVM;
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

fn u32at(b: &[u8], i: usize) -> usize {
    u32::from_le_bytes(b[i..i + 4].try_into().unwrap()) as usize
}
fn u64at(b: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(b[i..i + 8].try_into().unwrap())
}
fn addr(b: &[u8], i: usize) -> Address {
    Address::new_from_array(b[i..i + 32].try_into().unwrap())
}

struct Loaded {
    svm: LiteSVM,
    tx: Transaction,
    expected_cu: u64,
    accounts: Vec<(Address, bool)>,
    nonces: Vec<Address>,
}

fn load(path: &str, elf_dir: &str) -> Option<Loaded> {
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

    // One record per instruction: 288 bytes, or the larger multiple in its third word
    let mut pkts = Vec::new();
    let mut rest = &bank[state..];
    while !rest.is_empty() {
        let size = match u32at(rest, 8) {
            0xffff_ffff => 288,
            wide => wide,
        };
        let (record, tail) = rest.split_at_checked(size)?;
        pkts.push(record);
        rest = tail;
    }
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

    let mut ixs = Vec::with_capacity(pkts.len() + 1);
    let mut has_cb = false;
    let mut nonces = Vec::new();
    for pkt in &pkts {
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
        let end = pkt.len() - 8;
        let data = pkt[end - width..end - width + dlen].to_vec();
        if pid == SYSTEM_PROGRAM_ID && data.starts_with(&[4, 0, 0, 0]) {
            nonces.push(accts[0].pubkey); // AdvanceNonceAccount
        }
        ixs.push(Instruction {
            program_id: pid,
            accounts: accts,
            data,
        });
    }
    let req_heap = u32at(pkts[0], pkts[0].len() - 4) as u32;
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
    // Captured accounts in bank order: key, executable flag.
    let accounts = (0..count)
        .map(|i| (keys[i], u32at(&bank[i * 96..], 76) != 0))
        .collect();
    Some(Loaded {
        svm,
        tx,
        expected_cu,
        accounts,
        nonces,
    })
}

/// The value a nonce account advances to. LiteSVM's own latest blockhash decides it, and that
/// cannot be set to the captured one.
fn durable_nonce(svm: &LiteSVM) -> [u8; 32] {
    use sha2::Digest;
    let mut h = sha2::Sha256::new();
    h.update(b"DURABLE_NONCE");
    h.update(svm.latest_blockhash().to_bytes());
    h.finalize().into()
}

/// Compare the simulated accounts with the on-chain postimage. Returns the number compared.
fn check_post(l: &Loaded, post: &[u8], got: &[(Address, solana_account::AccountSharedData)]) -> Result<usize, String> {
    let mut pos = 0;
    let mut compared = 0;
    for (key, executable) in &l.accounts {
        let owner = addr(post, pos);
        let lamports = u64at(post, pos + 32);
        let len = u64at(post, pos + 40) as usize;
        let mut data = post[pos + 48..pos + 48 + len].to_vec();
        pos += 48 + len;
        if l.nonces.contains(key) {
            data[40..72].copy_from_slice(&durable_nonce(&l.svm));
        }
        if *executable {
            continue;
        }
        // Accounts the transaction does not name are absent from the result and unchanged.
        let sim = got.iter().find(|(k, _)| k == key).map(|(_, a)| a.clone()).or_else(|| l.svm.get_account(key).map(Into::into));
        match sim {
            None if lamports == 0 => {}
            None => return Err(format!("missing {key}")),
            Some(a) if lamports == 0 => {
                if a.lamports() != 0 {
                    return Err(format!("not closed {key}"));
                }
            }
            Some(a) => {
                if a.lamports() != lamports || *a.owner() != owner || a.data() != &data[..] {
                    return Err(format!("differs {key}"));
                }
            }
        }
        compared += 1;
    }
    if pos != post.len() {
        return Err("postimage length".into());
    }
    Ok(compared)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let elf_dir = &args[1];
    let reps: u32 = args[2].parse().unwrap();
    for path in &args[3..] {
        let name = std::path::Path::new(path).file_stem().unwrap().to_string_lossy().into_owned();
        let Some(l) = load(path, elf_dir) else {
            println!("litesvm,{name},load,0,0,0,0");
            continue;
        };
        let post = fs::read(std::path::Path::new(path).with_extension("post")).unwrap();
        let (status, units, compared) = match l.svm.simulate_transaction(l.tx.clone()) {
            Err(e) => {
                for line in e.meta.logs.iter().rev().take(6).rev() {
                    eprintln!("{name}: {line}");
                }
                (format!("failed:{:?}", e.err).replace(',', ";"), e.meta.compute_units_consumed, 0)
            }
            Ok(r) => {
                let units = r.meta.compute_units_consumed;
                match check_post(&l, &post, &r.post_accounts) {
                    Err(why) => (format!("post:{why}"), units, 0),
                    Ok(n) if units != l.expected_cu => ("units".to_string(), units, n),
                    Ok(n) => ("ok".to_string(), units, n),
                }
            }
        };
        let mut ns = 0u128;
        if status == "ok" && reps > 0 {
            for _ in 0..reps.min(16) {
                let _ = l.svm.simulate_transaction(l.tx.clone());
            }
            let t = Instant::now();
            for _ in 0..reps {
                let r = l.svm.simulate_transaction(l.tx.clone()).unwrap();
                std::hint::black_box(&r);
            }
            ns = t.elapsed().as_nanos() / reps as u128;
        }
        println!("litesvm,{name},{status},{units},{},{compared},{ns}", l.expected_cu);
    }
}
