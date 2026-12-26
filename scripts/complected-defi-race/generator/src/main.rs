// SPDX-License-Identifier: Apache-2.0
//! storm-gen make PROGRAMS FIXTURE [--slots N] [--seed S] [--units-per-slot U] [--window-v3 DIR]
//! storm-gen finalize DIR RECORD
//! storm-gen replay PROGRAMS FIXTURE OUT [--rounds R]
//!
//! `make` writes a fixture (README.md, "Format") and, in FIXTURE/oracle, what stock Agave 4.5.1 makes of it.
//! The reference is Agave's own `Bank`, one transaction after the other. `replay` is the Agave
//! adapter: it reads the fixture without the oracle and writes a run for verify_receipts.py.

mod parent;
mod window;
mod traffic;
mod world;

use {
    agave_feature_set::FeatureSet,
    serde_json::json,
    solana_account::{Account, AccountSharedData, ReadableAccount},
    solana_clock::Clock,
    solana_epoch_schedule::EpochSchedule,
    solana_fee_calculator::FeeRateGovernor,
    solana_hash::Hash,
    solana_leader_schedule::SlotLeader,
    solana_pubkey::Pubkey,
    solana_runtime::{
        bank::Bank, bank_forks::BankForks,
        genesis_utils::{ValidatorVoteKeypairs, create_genesis_config_with_vote_accounts_and_cluster_type},
    },
    solana_sdk_ids::bpf_loader_upgradeable,
    solana_svm::transaction_processor::ExecutionRecordingConfig,
    solana_svm_timings::ExecuteTimings,
    solana_transaction::versioned::VersionedTransaction,
    std::{
        cell::RefCell,
        collections::{BTreeMap, BTreeSet, HashMap},
        fs,
        path::{Path, PathBuf},
        sync::{Arc, RwLock},
        time::{Duration, Instant},
    },
    world::sha,
};

pub const START_TIME: u64 = 1_798_000_000;
const FIRST_SLOT: u64 = 484_000_001;
const EPOCH: u64 = 1_120;
const SEED: u64 = 0x5EED_2026_1224_0001;
/// The rent sysvar of mainnet in December 2026: 2,575 lamports a byte, threshold 1.0, 50 % burned.
const MAINNET_RENT: [u8; 17] = [0x0f, 0x0a, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xf0, 0x3f, 0x32];

/// (sha256, file, address) of each line of programs.sha256.
pub fn programs(manifest: &str) -> Vec<(String, String, String)> {
    manifest.lines().filter(|l| !l.is_empty() && !l.starts_with('#')).map(|l| {
        let f: Vec<&str> = l.split_whitespace().collect();
        (f[0].into(), f[1].into(), f[2].into())
    }).collect()
}

/// Agave's bank of the current slot and everything written down about it.
pub struct Reference {
    bank: Arc<Bank>,
    forks: Arc<RwLock<BankForks>>,
    leader: SlotLeader,
    seed: u64,
    index: u64,
    units: u64,
    /// Accounts as the last slot left them, for those that a transaction ever named writable.
    before: HashMap<Pubkey, Option<AccountSharedData>>,
    named: BTreeSet<Pubkey>,
    /// Account data read while building transactions, dropped at each commit.
    cache: RefCell<HashMap<Pubkey, Vec<u8>>>,
    txs: Vec<u8>,
    n_txs: u32,
    slots: Vec<u8>,
    receipts: Vec<u8>,
    effects: Vec<u8>,
    digests: Vec<serde_json::Value>,
    dropped: BTreeMap<String, u64>,
    regimes: [[u64; 3]; 7],
    errors: BTreeMap<String, u64>,
    logs: bool,
    /// Loading, running and committing transactions, nothing else.
    clock: Duration,
}

impl Reference {
    fn new(bank: Arc<Bank>, forks: Arc<RwLock<BankForks>>, seed: u64, n_slots: u32) -> Self {
        let leader = *bank.leader();
        let mut slots = b"STORMSLT".to_vec();
        slots.extend(n_slots.to_le_bytes());
        let r = Self {
            bank, forks, leader, seed, index: 0, units: 0, before: HashMap::new(), named: BTreeSet::new(), cache: Default::default(),
            txs: vec![], n_txs: 0, slots, receipts: vec![], effects: vec![], digests: vec![], dropped: BTreeMap::new(),
            regimes: [[0; 3]; 7], errors: BTreeMap::new(), logs: std::env::var_os("STORM_LOGS").is_some(), clock: Duration::ZERO,
        };
        r.bank.register_recent_blockhash_for_test(&r.hash_of(0), Some(5_000));
        r.bank.freeze();
        r
    }

    pub fn slot(&self) -> u64 {
        self.index
    }
    pub fn slot_units(&self) -> u64 {
        self.units
    }
    pub fn blockhash(&self) -> Hash {
        self.bank.last_blockhash()
    }
    pub fn data(&self, k: &Pubkey) -> Vec<u8> {
        self.cache.borrow_mut().entry(*k)
            .or_insert_with(|| self.bank.get_account(k).map_or(vec![], |a| a.data().to_vec())).clone()
    }

    fn hash_of(&self, index: u64) -> Hash {
        Hash::new_from_array(sha(&[b"blockhash", &self.seed.to_le_bytes(), &index.to_le_bytes()]))
    }

    fn begin(&mut self) {
        self.index += 1;
        self.bank = Bank::new_from_parent_with_bank_forks(&self.forks, self.bank.clone(), self.leader, self.index);
        let clock = Clock {
            slot: FIRST_SLOT + self.index - 1,
            epoch_start_timestamp: START_TIME as i64 - 100_000,
            epoch: EPOCH,
            leader_schedule_epoch: EPOCH + 1,
            unix_timestamp: START_TIME as i64 + (self.index * 2 / 5) as i64,
        };
        self.bank.set_sysvar_for_tests(&clock);
        self.units = 0;
        for w in [clock.slot, clock.epoch_start_timestamp as u64, clock.epoch, clock.leader_schedule_epoch, clock.unix_timestamp as u64] {
            self.slots.extend(w.to_le_bytes());
        }
        self.slots.extend(self.bank.last_blockhash().as_ref());
    }

    /// Execute and commit one transaction and write its receipt. A transaction that could not
    /// stand in a block (the bank refuses it without a fee) is left out and counted.
    pub fn execute(&mut self, regime: u8, tx: VersionedTransaction) {
        let wire = wincode::serialize(&tx).unwrap();
        assert!(wire.len() <= 1_232, "{} bytes in a packet", wire.len());
        let mut writable: Vec<Pubkey> = vec![];
        let keys = tx.message.static_account_keys();
        let h = tx.message.header();
        let (signed, n) = (h.num_required_signatures as usize, keys.len());
        for (i, k) in keys.iter().enumerate() {
            if i < signed - h.num_readonly_signed_accounts as usize || (i >= signed && i < n - h.num_readonly_unsigned_accounts as usize) {
                writable.push(*k);
            }
        }
        for l in tx.message.address_table_lookups().unwrap_or(&[]) {
            let table = self.data(&l.account_key);
            writable.extend(l.writable_indexes.iter().map(|&i| Pubkey::try_from(&table[56 + 32 * i as usize..][..32]).unwrap()));
        }
        let pre: Vec<_> = writable.iter().map(|k| self.bank.get_account(k)).collect();
        let payer = keys[0];
        let bank = self.bank.clone();
        let batch = bank.prepare_entry_batch(std::iter::once(tx)).expect("a transaction that can be read");
        let recording = ExecutionRecordingConfig {
            enable_cpi_recording: false,
            enable_log_recording: self.logs,
            enable_return_data_recording: false,
            enable_transaction_balance_recording: false,
        };
        let start = Instant::now();
        let (mut done, ..) = bank.load_execute_and_commit_transactions(&batch, recording, &mut ExecuteTimings::default(), None);
        self.clock += start.elapsed();
        drop(batch);
        let done = match done.remove(0) {
            Ok(done) => done,
            Err(e) => {
                *self.dropped.entry(format!("{e:?}")).or_default() += 1;
                return;
            }
        };
        self.cache.borrow_mut().clear();
        let error = match &done.status {
            Ok(()) => vec![],
            Err(e) => bincode::serialize(e).unwrap(),
        };
        if let Err(e) = &done.status {
            *self.errors.entry(format!("{} {e:?}", traffic::REGIMES[regime as usize - 1])).or_default() += 1;
            if self.logs {
                eprintln!("{regime} {e:?}");
                let logs = done.log_messages.as_deref().unwrap_or(&[]);
                logs[logs.len().saturating_sub(8)..].iter().for_each(|l| eprintln!("    {l}"));
            }
        }
        let mut row = [0u8; 40];
        row[0] = error.len() as u8;
        row[1..1 + error.len()].copy_from_slice(&error);
        row[16..24].copy_from_slice(&(done.fee_details.total_fee()).to_le_bytes());
        row[24..32].copy_from_slice(&self.bank.get_balance(&payer).to_le_bytes());
        row[32..36].copy_from_slice(&(done.executed_units as u32).to_le_bytes());
        row[36] = regime;
        self.receipts.extend(row);
        // which of its writable accounts did it change, and which 64 byte chunks of them
        self.effects.push(writable.len() as u8);
        for (k, old) in writable.iter().zip(pre) {
            let new = self.bank.get_account(k);
            let chunks = changed_chunks(old.as_ref(), new.as_ref());
            self.effects.extend((chunks.len() as u16).to_le_bytes());
            chunks.iter().for_each(|c| self.effects.extend(c.to_le_bytes()));
            self.before.entry(*k).or_insert(old);
            self.named.insert(*k);
        }
        self.units += done.executed_units;
        let r = &mut self.regimes[regime as usize];
        r[0] += 1;
        r[1] += done.status.is_err() as u64;
        r[2] += done.executed_units;
        self.n_txs += 1;
        self.txs.push(regime);
        self.txs.extend((wire.len() as u16).to_le_bytes());
        self.txs.extend(wire);
    }

    fn end(&mut self, block: Option<&window::Block>) {
        let hash = block.map_or_else(|| self.hash_of(self.index), |b| Hash::new_from_array(b.tip));
        self.bank.register_recent_blockhash_for_test(&hash, Some(5_000));
        let mut bytes = vec![];
        let mut changed = 0u32;
        for k in std::mem::take(&mut self.named) {
            let new = self.bank.get_account(&k).filter(|a| a.lamports() != 0);
            let old = self.before.insert(k, new.clone()).unwrap().filter(|a| a.lamports() != 0);
            let view = |a: &AccountSharedData| (a.lamports(), *a.owner(), a.data().to_vec());
            if old.as_ref().map(view) != new.as_ref().map(view) {
                write_account(&mut bytes, &k, new.as_ref());
                changed += 1;
            }
        }
        self.digests.push(json!({
            "slot": FIRST_SLOT + self.index - 1, "transactions": self.n_txs, "units": self.units,
            "changed_accounts": changed, "sha256": hex::encode(sha(&[&bytes])),
        }));
        self.slots.extend(self.n_txs.to_le_bytes());
        self.slots.append(&mut self.txs);
        self.n_txs = 0;
        self.bank.freeze();
        if self.index % 16 == 0 {
            self.bank.squash();
        }
    }
}

/// address, owner, lamports, data length, data. An account without lamports is all zeros.
fn write_account(out: &mut Vec<u8>, k: &Pubkey, a: Option<&AccountSharedData>) {
    out.extend(k.as_ref());
    match a {
        None => out.extend([0; 48]),
        Some(a) => {
            out.extend(a.owner().as_ref());
            out.extend(a.lamports().to_le_bytes());
            out.extend((a.data().len() as u64).to_le_bytes());
            out.extend(a.data());
        }
    }
}

/// Chunk 0 is owner, lamports and length; chunk 1 + n is bytes 64 n to 64 n + 63 of the data.
fn changed_chunks(old: Option<&AccountSharedData>, new: Option<&AccountSharedData>) -> Vec<u32> {
    let head = |a: Option<&AccountSharedData>| a.map_or((0, Pubkey::default(), 0), |a| (a.lamports(), *a.owner(), a.data().len()));
    let mut out = if head(old) == head(new) { vec![] } else { vec![0] };
    let (o, n) = (old.map_or(&[][..], |a| a.data()), new.map_or(&[][..], |a| a.data()));
    for at in (0..o.len().max(n.len())).step_by(64) {
        let part = |d: &[u8]| d.get(at..(at + 64).min(d.len())).map(<[u8]>::to_vec);
        if part(o) != part(n) {
            out.push(1 + at as u32 / 64);
        }
    }
    out
}

/// A bank with the features, rent and fees of mainnet and nothing of its state.
fn empty_bank(seed: u64, feature_ids: &[String]) -> (Arc<Bank>, Arc<RwLock<BankForks>>) {
    let mut features = FeatureSet::default();
    feature_ids.iter().for_each(|f| features.activate(&f.parse().unwrap(), 0));
    let key = |label: &str| solana_keypair::Keypair::new_from_array(sha(&[&seed.to_le_bytes(), label.as_bytes()]));
    let validator = ValidatorVoteKeypairs::new(key("node"), key("vote"), key("stake"));
    let mut genesis = create_genesis_config_with_vote_accounts_and_cluster_type(
        1_000_000_000_000_000, &[validator], vec![1_000_000_000_000], solana_cluster_type::ClusterType::MainnetBeta, features,
    ).genesis_config;
    genesis.fee_rate_governor = FeeRateGovernor { lamports_per_signature: 5_000, ..FeeRateGovernor::new(10_000, 0) };
    genesis.creation_time = START_TIME as i64;
    genesis.rent = bincode::deserialize(&MAINNET_RENT).unwrap();
    genesis.epoch_schedule = EpochSchedule::custom(432_000, 432_000, false);
    let (bank, forks) = Bank::new_for_tests(&genesis).wrap_with_bank_forks_for_tests();
    assert_eq!(bank.get_account(&solana_sdk_ids::sysvar::rent::id()).unwrap().data(), MAINNET_RENT);
    (bank, forks)
}

fn make(programs_dir: &Path, out: &Path, n_slots: u64, seed: u64, units: u64, window: Option<&Path>) {
    if let Some(dir) = window {
        assert!((1..=(EPOCH + 1) * 432_000 - FIRST_SLOT).contains(&n_slots) && units > 0);
        fs::create_dir(dir).expect("Window v3 output must be a new directory");
    }
    let here = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let read = |p: &str| fs::read_to_string(here.join(p)).unwrap_or_else(|e| panic!("{p}: {e}"));
    fs::create_dir_all(out.join("oracle")).unwrap();
    let feature_ids: Vec<String> = serde_json::from_str(&read("state/features.json")).unwrap();
    let (bank, forks) = empty_bank(seed, &feature_ids);
    let manifest = read("programs.sha256");
    let rent = bincode::deserialize(&MAINNET_RENT).unwrap();
    let world = world::World::new(seed, rent, programs_dir, &manifest, serde_json::from_str(&read("state/accounts.json")).unwrap());
    let mut initial = vec![];
    let mut count = 0u32;
    for (k, a) in &world.accounts {
        bank.store_account(k, a);
        // the ELF of an upgradeable program is in the programs directory
        if a.owner() == &bpf_loader_upgradeable::id() && a.data().first() == Some(&3) {
            continue;
        }
        initial.push(a.executable() as u8);
        write_account(&mut initial, k, Some(a));
        count += 1;
    }
    for k in world::FIXED_SYSVARS {
        initial.push(0);
        write_account(&mut initial, &k, bank.get_account(&k).as_ref());
        count += 1;
    }
    let mut accounts = b"STORMACC".to_vec();
    accounts.extend(count.to_le_bytes());
    accounts.append(&mut initial);

    let router = world.router;
    let mut r = Reference::new(bank, forks, seed, n_slots as u32);
    let parent_tip = r.blockhash();
    let mut blocks = Vec::new();
    let mut named = BTreeSet::new();
    let mut traffic = traffic::Traffic::new(world);
    for _ in 0..n_slots {
        r.begin();
        traffic.slot(&mut r, units);
        if window.is_some() {
            blocks.push(window::Block::build(&r, &mut named));
        }
        r.end(blocks.last());
    }

    let mut sums = BTreeMap::new();
    for (name, bytes) in [
        ("accounts.bin", &accounts), ("slots.bin", &r.slots), ("oracle/receipts.bin", &r.receipts), ("oracle/effects.bin", &r.effects),
        ("oracle/slots.json", &serde_json::to_vec_pretty(&r.digests).unwrap()),
    ] {
        fs::write(out.join(name), bytes).unwrap();
        sums.insert(name, hex::encode(sha(&[bytes])));
    }
    let list: Vec<_> = programs(&manifest).into_iter().map(|(sha256, file, id)| {
        json!({"address": if id == "ROUTER" { router.to_string() } else { id }, "file": file, "sha256": sha256})
    }).collect();
    let mut fixture = json!({
        "format": 1, "seed": format!("{seed:#x}"), "slots": n_slots, "units_per_slot": units,
        "reference": "agave 4.5.1", "programs": list, "features": feature_ids, "sha256": sums,
    });
    if window.is_some() {
        fixture["blockhashes"] = json!("poh-v3");
    }
    fs::write(out.join("fixture.json"), serde_json::to_vec_pretty(&fixture).unwrap()).unwrap();

    if let Some(dir) = window {
        let parent = parent::build_parent_and_accounts(&traffic.world, &named, &here, dir, parent_tip);
        window::generate_blocks(&parent, blocks, dir, &fixture);
    }

    println!("{:14} {:>7} {:>7} {:>14}", "kind", "txs", "failed", "units");
    for (name, [n, failed, units]) in traffic::REGIMES.iter().zip(&r.regimes[1..]) {
        println!("{name:14} {n:7} {failed:7} {units:14}");
    }
    r.errors.iter().for_each(|(e, n)| println!("  {n:6} {e}"));
    r.dropped.iter().for_each(|(e, n)| println!("  left out {n:6} {e}"));
}

fn replay(programs_dir: &Path, fixture: &Path, out: &Path, rounds: u64) {
    let load = |p: PathBuf| fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    let f: serde_json::Value = serde_json::from_slice(&load(fixture.join("fixture.json"))).unwrap();
    let features: Vec<String> = serde_json::from_value(f["features"].clone()).unwrap();
    let seed = u64::from_str_radix(&f["seed"].as_str().unwrap()[2..], 16).unwrap();
    let (accounts, slots) = (load(fixture.join("accounts.bin")), load(fixture.join("slots.bin")));
    let u32_at = |b: &[u8], at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap());
    let key_at = |b: &[u8], at: usize| Pubkey::try_from(&b[at..at + 32]).unwrap();
    fs::create_dir_all(out).unwrap();
    for round in 0..rounds {
        let (bank, forks) = empty_bank(seed, &features);
        let mut p = 12;
        for _ in 0..u32_at(&accounts, 8) {
            let (lamports, len) = (world::u64_at(&accounts, p + 65), world::u64_at(&accounts, p + 73) as usize);
            let (key, owner, data) = (key_at(&accounts, p + 1), key_at(&accounts, p + 33), &accounts[p + 81..p + 81 + len]);
            let a = Account { lamports, data: data.to_vec(), owner, executable: accounts[p] != 0, rent_epoch: u64::MAX };
            if !world::FIXED_SYSVARS.contains(&key) {
                bank.store_account(&key, &a.into());
            }
            if owner == bpf_loader_upgradeable::id() {
                let program = f["programs"].as_array().unwrap().iter().find(|q| q["address"] == key.to_string()).expect("a listed program");
                let mut d = vec![0; 45];
                d[0] = 3;
                d.extend(load(programs_dir.join(program["file"].as_str().unwrap())));
                let a = Account { lamports: u64::MAX / 1_000_000, data: d, owner, executable: false, rent_epoch: u64::MAX };
                bank.store_account(&key_at(data, 4), &a.into());
            }
            p += 81 + len;
        }
        let mut r = Reference::new(bank, forks, seed, u32_at(&slots, 8));
        let (mut first, mut p) = ((Duration::ZERO, 0), 12);
        for s in 0..u32_at(&slots, 8) {
            r.begin();
            assert_eq!(r.slots[r.slots.len() - 72..], slots[p..p + 72], "clock and blockhash of slot {s}");
            let n = u32_at(&slots, p + 72);
            p += 76;
            for _ in 0..n {
                let len = u16::from_le_bytes([slots[p + 1], slots[p + 2]]) as usize;
                r.execute(slots[p], wincode::deserialize(&slots[p + 3..p + 3 + len]).unwrap());
                p += 3 + len;
            }
            let block = (f["blockhashes"] == "poh-v3").then(|| window::Block::build(&r, &mut BTreeSet::new()));
            r.end(block.as_ref());
            if s == 0 {
                first = (r.clock, r.units);
            }
        }
        let units: u64 = r.regimes.iter().map(|x| x[2]).sum();
        let txs = r.receipts.len() / 40;
        println!(
            "agave round {round}: {txs} transactions, {units} units, {:.1} ms, {:.0} tx/s; behind the first slot {:.0} M units/s; programs compile inside the first slot",
            r.clock.as_secs_f64() * 1e3, txs as f64 / r.clock.as_secs_f64(), (units - first.1) as f64 / 1e6 / (r.clock - first.0).as_secs_f64().max(1e-9),
        );
        let text: String = r.digests.iter().map(|d| {
            format!("{} {} {} {} {}\n", d["slot"], d["transactions"], d["units"], d["changed_accounts"], d["sha256"].as_str().unwrap())
        }).collect();
        fs::write(out.join("receipts.bin"), &r.receipts).unwrap();
        fs::write(out.join("slots.txt"), text).unwrap();
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let option = |name: &str, default: u64| {
        args.iter().position(|a| a == name).map_or(default, |i| {
            let v = &args[i + 1];
            v.strip_prefix("0x").map_or_else(|| v.parse(), |h| u64::from_str_radix(h, 16)).expect(name)
        })
    };
    let path = |i: usize| Path::new(&args[i]);
    match args.first().map(String::as_str) {
        Some("make") if args.len() >= 3 => make(path(1), path(2), option("--slots", 64), option("--seed", SEED), option("--units-per-slot", 45_000_000),
            args.iter().position(|a| a == "--window-v3").map(|i| path(i + 1))),
        Some("finalize") if args.len() == 3 => window::finalize_window(path(1), path(2)),
        Some("replay") if args.len() >= 4 => replay(path(1), path(2), path(3), option("--rounds", 1)),
        _ => {
            eprintln!("usage: storm-gen make PROGRAMS FIXTURE [--slots N] [--seed S] [--units-per-slot U] [--window-v3 DIR]\n       storm-gen finalize DIR RECORD\n       storm-gen replay PROGRAMS FIXTURE OUT [--rounds R]");
            std::process::exit(2);
        }
    }
}
