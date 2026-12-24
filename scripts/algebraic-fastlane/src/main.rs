//! Algebraic fast-lane batch executor: serial account-lock schedule against a
//! parallel schedule that virtualizes zero-net shared vaults and sums the
//! deltas of a shared fee collector. See README.md for the model and limits.
use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_account::{Account, AccountSharedData, ReadableAccount};
use solana_address::{Address, AddressHasherBuilder};
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::Message;
use solana_sbpf::trjitt_jit::{flush_trjitt_promotions, runtime_stats, trjitt_runtime_status};
use solana_transaction::Transaction;
use std::{
    cmp::Reverse,
    collections::{BinaryHeap, HashMap, HashSet},
    env, fs,
    ops::Range,
    sync::{
        mpsc::{channel, Receiver, Sender},
        Arc, Mutex,
    },
    time::Instant,
};

// Agave validators run on jemalloc; glibc malloc serializes the per-invocation
// stack and heap mappings of concurrent VMs on the process address-space lock.
#[global_allocator]
static ALLOC: tikv_jemallocator::Jemalloc = tikv_jemallocator::Jemalloc;

const JUPITER: &str = "JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4";
const WHIRLPOOL: &str = "whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc";
const TOKEN: &str = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const MEMO: &str = "MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr";
const ATA: &str = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL";
const TOKEN_RENT: u64 = 2_039_280;
/// Anchor discriminator of `shared_accounts_route`: sha256("global:shared_accounts_route")[..8].
const SHARED_ACCOUNTS_ROUTE: [u8; 8] = [0xc1, 0x20, 0x9b, 0x33, 0x41, 0xd6, 0x9c, 0x81];

fn b58(s: &str) -> Address {
    const A: &[u8] = b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    let mut out = [0u8; 32];
    for c in s.bytes() {
        let mut carry = A.iter().position(|&x| x == c).expect("base58") as u32;
        for b in out.iter_mut().rev() {
            carry += *b as u32 * 58;
            *b = carry as u8;
            carry >>= 8;
        }
        assert_eq!(carry, 0);
    }
    Address::new_from_array(out)
}
fn fresh(tag: u8, i: u32, j: u8) -> Address {
    let mut h = Sha256::new();
    h.update(b"algebraic-fastlane");
    h.update([tag, j]);
    h.update(i.to_le_bytes());
    Address::new_from_array(h.finalize().into())
}
fn u64at(b: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(b[i..i + 8].try_into().unwrap())
}
fn pda(seeds: &[&[u8]], program: &Address) -> (Address, u8) {
    Address::find_program_address(seeds, program)
}
fn token_account(mint: &Address, owner: &Address, amount: u64, native: bool) -> Account {
    let mut data = vec![0u8; 165];
    data[..32].copy_from_slice(mint.as_ref());
    data[32..64].copy_from_slice(owner.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1;
    if native {
        data[109] = 1;
        data[113..121].copy_from_slice(&TOKEN_RENT.to_le_bytes());
    }
    Account {
        lamports: TOKEN_RENT + if native { amount } else { 0 },
        data,
        owner: b58(TOKEN),
        executable: false,
        rent_epoch: u64::MAX,
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
struct Outcome {
    ok: bool,
    err: String,
    cu: u64,
    fee: u64,
    ret: Vec<u8>,
    logs: [u8; 32],
}

struct World {
    svm: LiteSVM,
    txs: Arc<Vec<Transaction>>,
    /// Regime 1: shared accounts every transaction must leave byte-identical.
    vaults: Vec<Address>,
    /// Regime 2: the shared collector, changed only through its balance.
    collector: Address,
    /// First writable pool account of pool 0, used by the split-pool control.
    pool0: Address,
}

struct Fixture {
    clock: Clock,
    accounts: HashMap<u8, (Address, Account)>,
}
fn read_fixture(path: &str) -> Fixture {
    let b = fs::read(path).expect("fixture");
    assert_eq!(&b[..8], b"AFLFIX01");
    let s = &b[8..];
    let clock = Clock {
        slot: u64at(s, 0),
        epoch_start_timestamp: u64at(s, 8) as i64,
        epoch: u64at(s, 16),
        leader_schedule_epoch: u64at(s, 24),
        unix_timestamp: u64at(s, 32) as i64,
    };
    let mut p = 8 + 144;
    let n = u32::from_le_bytes(b[p..p + 4].try_into().unwrap());
    p += 4;
    let mut accounts = HashMap::new();
    for _ in 0..n {
        let (role, exe) = (b[p], b[p + 1]);
        let key = Address::new_from_array(b[p + 2..p + 34].try_into().unwrap());
        let owner = Address::new_from_array(b[p + 34..p + 66].try_into().unwrap());
        let lamports = u64at(&b, p + 66);
        let len = u32::from_le_bytes(b[p + 74..p + 78].try_into().unwrap()) as usize;
        let data = b[p + 78..p + 78 + len].to_vec();
        p += 78 + len;
        accounts.insert(
            role,
            (key, Account { lamports, data, owner, executable: exe != 0, rent_epoch: u64::MAX }),
        );
    }
    assert_eq!(p, b.len());
    Fixture { clock, accounts }
}

struct Opts {
    elf_dir: String,
    fixture: String,
    txs: usize,
    pools: usize,
    workers: Vec<usize>,
    runs: usize,
    control: String,
    fee_bps: u8,
    cpus: Vec<usize>,
    all_features: bool,
    probe: bool,
    serial_only: bool,
    max_rounds: usize,
}
fn opts() -> Opts {
    let mut o = Opts {
        elf_dir: String::new(),
        fixture: String::new(),
        txs: 1024,
        pools: 64,
        workers: vec![1, 2, 4, 8, 16],
        runs: 5,
        control: "none".into(),
        fee_bps: 85,
        cpus: (0..16).collect(),
        all_features: false,
        probe: false,
        serial_only: false,
        max_rounds: 4,
    };
    let a: Vec<String> = env::args().collect();
    let mut i = 1;
    let list = |s: &str| s.split(',').map(|x| x.parse().unwrap()).collect::<Vec<usize>>();
    while i < a.len() {
        let v = a.get(i + 1).cloned().unwrap_or_default();
        match a[i].as_str() {
            "--elf-dir" => o.elf_dir = v,
            "--fixture" => o.fixture = v,
            "--txs" => o.txs = v.parse().unwrap(),
            "--pools" => o.pools = v.parse().unwrap(),
            "--workers" => o.workers = list(&v),
            "--runs" => o.runs = v.parse().unwrap(),
            "--control" => o.control = v,
            "--fee-bps" => o.fee_bps = v.parse().unwrap(),
            "--cpus" => o.cpus = list(&v),
            "--max-rounds" => o.max_rounds = v.parse().unwrap(),
            "--all-features" => {
                o.all_features = true;
                i -= 1
            }
            "--serial-only" => {
                o.serial_only = true;
                i -= 1
            }
            "--probe" => {
                o.probe = true;
                i -= 1
            }
            x => panic!("unknown argument {x}"),
        }
        i += 2;
    }
    assert!(!o.elf_dir.is_empty() && !o.fixture.is_empty(), "--elf-dir and --fixture are required");
    o
}

fn build_world(o: &Opts) -> World {
    let fx = read_fixture(&o.fixture);
    let (jup, whirl, token, memo) = (b58(JUPITER), b58(WHIRLPOOL), b58(TOKEN), b58(MEMO));
    let mut svm = LiteSVM::default();
    svm = if o.all_features {
        svm.with_feature_set(agave_feature_set::FeatureSet::all_enabled())
    } else {
        svm.with_mainnet_features()
    };
    let mut svm = svm
        .with_builtins()
        .with_lamports(1_000_000_000_000)
        .with_sysvars()
        .with_feature_accounts()
        .with_sigverify(false)
        .with_blockhash_check(false)
        .with_transaction_history(0);
    svm.set_sysvar(&fx.clock);
    for (name, id) in [("jupiter", jup), ("whirlpool", whirl), ("token", token), ("memo", memo)] {
        let path = format!("{}/{id}.so", o.elf_dir);
        let elf = fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
        let sha: [u8; 32] = Sha256::digest(&elf).into();
        println!("elf|{name}|{id}|bytes={}|sha256={}", elf.len(), hex(&sha));
        svm.add_program(id, &elf).unwrap_or_else(|e| panic!("{name}: {e:?}"));
    }

    let (wp0, wp_acct) = &fx.accounts[&1];
    let (mint_a, mint_a_acct) = &fx.accounts[&2];
    let (mint_b, mint_b_acct) = &fx.accounts[&3];
    for (k, a) in [(mint_a, mint_a_acct), (mint_b, mint_b_acct), (&fx.accounts[&10].0, &fx.accounts[&10].1)] {
        svm.set_account(*k, a.clone()).unwrap();
    }
    // The captured pool must be reproduced by the derivations used for the clones.
    let seed = |cfg: &[u8], d: &[u8]| pda(&[b"whirlpool", cfg, mint_a.as_ref(), mint_b.as_ref(), &d[41..43]], &whirl);
    let (derived, bump) = seed(&wp_acct.data[8..40], &wp_acct.data);
    assert!(derived == *wp0 && bump == wp_acct.data[40], "whirlpool PDA derivation");
    let tick_key = |wp: &Address, d: &[u8]| {
        let start = i32::from_le_bytes(d[8..12].try_into().unwrap()).to_string();
        pda(&[b"tick_array", wp.as_ref(), start.as_bytes()], &whirl).0
    };
    for r in 6..9u8 {
        assert!(tick_key(wp0, &fx.accounts[&r].1.data) == fx.accounts[&r].0, "tick array PDA derivation");
    }
    assert!(pda(&[b"oracle", wp0.as_ref()], &whirl).0 == fx.accounts[&9].0, "oracle PDA derivation");

    let authority = pda(&[b"authority", &[0u8]], &jup).0;
    let ata = |owner: &Address, mint: &Address| pda(&[owner.as_ref(), token.as_ref(), mint.as_ref()], &b58(ATA)).0;
    let (program_src, program_dst) = (ata(&authority, mint_b), ata(&authority, mint_a));
    let collector = fresh(5, 0, 1);
    svm.set_account(program_src, token_account(mint_b, &authority, 1_000_000, false)).unwrap();
    svm.set_account(program_dst, token_account(mint_a, &authority, 5_000_000, true)).unwrap();
    svm.set_account(collector, token_account(mint_a, &fresh(5, 0, 0), 123_456_789, true)).unwrap();

    let mut pools = Vec::new();
    for p in 0..o.pools as u32 {
        let cfg = fresh(1, p, 0);
        let mut w = wp_acct.clone();
        let (wp, bump) = seed(cfg.as_ref(), &w.data);
        let (va, vb) = (fresh(2, p, 0), fresh(2, p, 1));
        w.data[8..40].copy_from_slice(cfg.as_ref());
        w.data[40] = bump;
        w.data[133..165].copy_from_slice(va.as_ref());
        w.data[213..245].copy_from_slice(vb.as_ref());
        svm.set_account(wp, w).unwrap();
        for (k, role) in [(va, 4u8), (vb, 5)] {
            let mut v = fx.accounts[&role].1.clone();
            v.data[32..64].copy_from_slice(wp.as_ref());
            svm.set_account(k, v).unwrap();
        }
        let mut ticks = Vec::new();
        for r in 6..9u8 {
            let mut t = fx.accounts[&r].1.clone();
            let n = t.data.len();
            t.data[n - 32..].copy_from_slice(wp.as_ref());
            let k = tick_key(&wp, &t.data);
            svm.set_account(k, t).unwrap();
            ticks.push(k);
        }
        let oracle = pda(&[b"oracle", wp.as_ref()], &whirl).0;
        svm.set_account(oracle, fx.accounts[&9].1.clone()).unwrap();
        pools.push((wp, va, vb, ticks, oracle));
    }

    let mut txs = Vec::new();
    for g in 0..o.txs {
        let (wallet, usdc, wsol) = (fresh(3, g as u32, 0), fresh(3, g as u32, 1), fresh(3, g as u32, 2));
        svm.set_account(wallet, Account { lamports: 1_000_000_000, ..Account::default() }).unwrap();
        svm.set_account(usdc, token_account(mint_b, &wallet, 1_000_000_000, false)).unwrap();
        svm.set_account(wsol, token_account(mint_a, &wallet, 0, true)).unwrap();
        let (wp, va, vb, ticks, oracle) = &pools[g % o.pools];
        let amount = 1_000_000 + 137 * g as u64 % 4_000_000;
        // Every 97th request quotes an unreachable output and fails its slippage check.
        let quoted: u64 = if g % 97 == 96 { u64::MAX >> 8 } else { 1 };
        let mut data = SHARED_ACCOUNTS_ROUTE.to_vec();
        data.push(0); // program authority id
        data.extend(1u32.to_le_bytes());
        // WhirlpoolSwapV2 { a_to_b: false, remaining_accounts_info: None }, 100%, input 0, output 1.
        data.extend([0x2f, 0, 0, 100, 0, 1]);
        data.extend(amount.to_le_bytes());
        data.extend(quoted.to_le_bytes());
        data.extend(0u16.to_le_bytes());
        data.push(o.fee_bps);
        let ro = |k: &Address| AccountMeta::new_readonly(*k, false);
        let rw = |k: &Address| AccountMeta::new(*k, false);
        let mut accounts = vec![
            ro(&token),
            ro(&authority),
            AccountMeta::new_readonly(wallet, true),
            rw(&usdc),
            rw(&program_src),
            rw(&program_dst),
            rw(&wsol),
            ro(mint_b),
            ro(mint_a),
            rw(&collector),
            ro(&jup), // token_2022_program: None
            ro(&fx.accounts[&10].0),
            ro(&jup),
            ro(&whirl),
            ro(&token),
            ro(&token),
            ro(&memo),
            ro(&authority),
            rw(wp),
            ro(mint_a),
            ro(mint_b),
            rw(&program_dst),
            rw(va),
            rw(&program_src),
            rw(vb),
        ];
        accounts.extend(ticks.iter().map(rw));
        accounts.push(rw(oracle));
        let ix = Instruction { program_id: jup, accounts, data };
        txs.push(Transaction::new_unsigned(Message::new(&[ix], Some(&wallet))));
    }
    if o.control == "vault-deposit" {
        // A direct SPL Token transfer into the shared source vault: not zero-net.
        let g = o.txs / 2;
        let (wallet, usdc) = (fresh(3, g as u32, 0), fresh(3, g as u32, 1));
        let mut data = vec![3u8];
        data.extend(777u64.to_le_bytes());
        let ix = Instruction {
            program_id: token,
            accounts: vec![
                AccountMeta::new(usdc, false),
                AccountMeta::new(program_src, false),
                AccountMeta::new_readonly(wallet, true),
            ],
            data,
        };
        txs[g] = Transaction::new_unsigned(Message::new(&[ix], Some(&wallet)));
    }
    World { svm, txs: Arc::new(txs), vaults: vec![program_src, program_dst], collector, pool0: pools[0].0 }
}

fn get(svm: &LiteSVM, key: &Address) -> AccountSharedData {
    svm.accounts_db().inner.get(key).cloned().unwrap_or_default()
}
/// Shares the data where `LiteSVM::set_account` would copy it. Nothing the batch writes is a
/// program or a sysvar, whose caches only `set_account` keeps.
fn put(svm: &mut LiteSVM, key: Address, account: AccountSharedData) {
    if account.lamports() == 0 || account.executable() {
        svm.set_account(key, account.into()).unwrap();
    } else {
        svm.set_account_no_checks(key, account);
    }
}
fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn execute(svm: &mut LiteSVM, tx: &Transaction) -> (Outcome, u64) {
    let start = Instant::now();
    let result = svm.send_transaction(tx.clone());
    let ns = start.elapsed().as_nanos() as u64;
    let (ok, err, meta) = match result {
        Ok(m) => (true, String::new(), m),
        Err(f) => (false, format!("{:?}", f.err), f.meta),
    };
    let mut h = Sha256::new();
    for line in &meta.logs {
        h.update(line.as_bytes());
        h.update([0]);
    }
    (
        Outcome {
            ok,
            err,
            cu: meta.compute_units_consumed,
            fee: meta.fee,
            ret: meta.return_data.data,
            logs: h.finalize().into(),
        },
        ns,
    )
}

fn thread_cpu_ns() -> u64 {
    let mut t = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut t) };
    t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64
}
fn pin(cpu: usize) {
    unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        libc::CPU_SET(cpu, &mut set);
        let rc = libc::sched_setaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &set);
        assert_eq!(rc, 0, "cannot run on CPU {cpu}");
    }
}

/// What every transaction touches, from the message headers, with the accounts numbered.
struct Access {
    keys: Vec<Address>,
    /// The accounts the fast lane exempts from conflicts: shared vaults and collector.
    lane: Vec<bool>,
    /// `(account, written)`; transaction `g` has the entries `spans[g]..spans[g + 1]`.
    uses: Vec<(u32, bool)>,
    spans: Vec<usize>,
}
impl Access {
    fn new(txs: &[Transaction], lanes: &[Address]) -> Self {
        let mut ids: HashMap<Address, u32, AddressHasherBuilder> = HashMap::default();
        let (mut keys, mut uses, mut spans) = (Vec::new(), Vec::new(), vec![0]);
        for tx in txs {
            let m = &tx.message;
            let (s, rs, ru) = (
                m.header.num_required_signatures as usize,
                m.header.num_readonly_signed_accounts as usize,
                m.header.num_readonly_unsigned_accounts as usize,
            );
            let n = m.account_keys.len();
            for (i, k) in m.account_keys.iter().enumerate() {
                let id = *ids.entry(*k).or_insert_with(|| {
                    keys.push(*k);
                    keys.len() as u32 - 1
                });
                uses.push((id, i < s - rs || (i >= s && i < n - ru)));
            }
            spans.push(uses.len());
        }
        let lane = keys.iter().map(|k| lanes.contains(k)).collect();
        Self { keys, lane, uses, spans }
    }
    /// What `g` touches outside the lanes.
    fn of(&self, g: usize) -> impl Iterator<Item = (usize, bool)> + '_ {
        self.uses[self.spans[g]..self.spans[g + 1]]
            .iter()
            .map(|&(k, written)| (k as usize, written))
            .filter(|&(k, _)| !self.lane[k])
    }
}

/// Transactions that have to run one after another, in the original order.
struct Chain {
    txs: Vec<usize>,
    /// The accounts one of them writes and another one touches.
    shared: Vec<Address>,
}

/// Connected components of the conflict graph over `idxs` (ascending), where two
/// transactions conflict when one writes an account the other touches, the lanes exempt.
fn chains(a: &Access, idxs: &[usize]) -> Vec<Chain> {
    const NONE: usize = usize::MAX;
    fn find(p: &mut [usize], mut x: usize) -> usize {
        while p[x] != x {
            p[x] = p[p[x]];
            x = p[x];
        }
        x
    }
    let mut parent: Vec<usize> = (0..idxs.len()).collect();
    let mut writer = vec![NONE; a.keys.len()];
    let mut touched = vec![0usize; a.keys.len()];
    for (i, &g) in idxs.iter().enumerate() {
        for (k, written) in a.of(g) {
            touched[k] += 1;
            if written && writer[k] == NONE {
                writer[k] = i;
            }
        }
    }
    for (i, &g) in idxs.iter().enumerate() {
        for (k, _) in a.of(g).filter(|&(k, _)| writer[k] != NONE) {
            let (x, y) = (find(&mut parent, i), find(&mut parent, writer[k]));
            parent[x] = y;
        }
    }
    let mut number = vec![NONE; idxs.len()];
    let mut out: Vec<Chain> = Vec::new();
    for (i, &g) in idxs.iter().enumerate() {
        let root = find(&mut parent, i);
        if number[root] == NONE {
            number[root] = out.len();
            out.push(Chain { txs: Vec::new(), shared: Vec::new() });
        }
        out[number[root]].txs.push(g);
    }
    for k in (0..a.keys.len()).filter(|&k| writer[k] != NONE && touched[k] > 1) {
        out[number[find(&mut parent, writer[k])]].shared.push(a.keys[k]);
    }
    out
}

struct Record {
    index: usize,
    outcome: Outcome,
    ns: u64,
    /// Change of the collector's token amount and lamports.
    delta: (i128, i128),
    /// The transaction left a virtual vault changed, or changed the collector
    /// other than through its balance.
    violation: bool,
    /// The transaction's writable accounts outside the lanes, as it left them.
    post: Vec<(usize, AccountSharedData)>,
}

/// One speculative round. Every transaction runs against the vaults and the collector as they
/// were when the round began.
struct Round {
    txs: Arc<Vec<Transaction>>,
    access: Arc<Access>,
    plan: Vec<Chain>,
    vaults: Vec<(Address, AccountSharedData)>,
    collector: (Address, AccountSharedData),
    workers: usize,
    queue: Mutex<Queue>,
}
struct Queue {
    /// Chains nobody is running, by how much of them is left.
    waiting: BinaryHeap<(usize, Reverse<usize>)>,
    /// Each chain's `shared` accounts after its last finished slice.
    state: Vec<Vec<AccountSharedData>>,
    /// Transactions not handed out yet.
    left: usize,
}
/// No slice but a chain's last is shorter than this.
const MIN_SLICE: usize = 4;

impl Round {
    fn new(w: &World, bank: &LiteSVM, access: &Arc<Access>, plan: Vec<Chain>, workers: usize) -> Self {
        let queue = Queue {
            waiting: plan.iter().enumerate().map(|(c, x)| (x.txs.len(), Reverse(c))).collect(),
            state: plan.iter().map(|c| c.shared.iter().map(|k| get(bank, k)).collect()).collect(),
            left: plan.iter().map(|c| c.txs.len()).sum(),
        };
        Self {
            txs: w.txs.clone(),
            access: access.clone(),
            vaults: w.vaults.iter().map(|k| (*k, get(bank, k))).collect(),
            collector: (w.collector, get(bank, &w.collector)),
            workers,
            plan,
            queue: Mutex::new(queue),
        }
    }

    /// The next slice of the longest waiting chain. Slices are whole chains while plenty is
    /// left and get shorter towards the end, so that the workers finish together. A worker
    /// that finds nothing is done: every chain still running stays with the worker that has it.
    fn next(&self) -> Option<(usize, Range<usize>, Vec<AccountSharedData>)> {
        let mut q = self.queue.lock().unwrap();
        let (rest, Reverse(c)) = q.waiting.pop()?;
        let len = (q.left / (4 * self.workers)).max(MIN_SLICE).min(rest);
        q.left -= len;
        let start = self.plan[c].txs.len() - rest;
        Some((c, start..start + len, std::mem::take(&mut q.state[c])))
    }

    fn hand_back(&self, c: usize, end: usize, state: Vec<AccountSharedData>) {
        let rest = self.plan[c].txs.len() - end;
        if rest > 0 {
            let mut q = self.queue.lock().unwrap();
            q.state[c] = state;
            q.waiting.push((rest, Reverse(c)));
        }
    }

    fn work(&self, svm: &mut LiteSVM) -> Vec<Record> {
        let mut records = Vec::with_capacity(self.txs.len());
        while let Some((c, slice, state)) = self.next() {
            let chain = &self.plan[c];
            for (k, a) in chain.shared.iter().zip(state) {
                put(svm, *k, a);
            }
            let end = slice.end;
            records.extend(chain.txs[slice].iter().map(|&g| self.run(svm, g)));
            self.hand_back(c, end, chain.shared.iter().map(|k| get(svm, k)).collect());
        }
        records
    }

    fn run(&self, svm: &mut LiteSVM, g: usize) -> Record {
        let (outcome, ns) = execute(svm, &self.txs[g]);
        // Whatever the engine did to the transaction's own accounts stands, failed
        // transactions included.
        let post = self
            .access
            .of(g)
            .filter(|&(_, written)| written)
            .map(|(k, _)| (k, get(svm, &self.access.keys[k])))
            .collect();
        let mut violation = false;
        for (k, v0) in &self.vaults {
            if svm.accounts_db().inner.get(k) != Some(v0) {
                violation = true;
                put(svm, *k, v0.clone());
            }
        }
        let (key, f0) = &self.collector;
        let mut delta = (0, 0);
        let f = get(svm, key);
        if f != *f0 {
            let (a, b) = (f.data(), f0.data());
            if f.owner() != f0.owner()
                || f.executable() != f0.executable()
                || a.len() != b.len()
                || a.len() < 72
                || a[..64] != b[..64]
                || a[72..] != b[72..]
            {
                violation = true;
            } else {
                delta = (
                    u64at(a, 64) as i128 - u64at(b, 64) as i128,
                    f.lamports() as i128 - f0.lamports() as i128,
                );
            }
            put(svm, *key, f0.clone());
        }
        Record { index: g, outcome, ns, delta, violation, post }
    }
}

/// A private copy of the bank. Copies share only immutable program cache entries and
/// reference-counted account data.
struct Copy(LiteSVM);
unsafe impl Send for Copy {}

struct WorkerOut {
    svm: Copy,
    records: Vec<Record>,
    /// Wall and CPU time of the worker's round: they part when the box
    /// preempts the worker.
    wall_ns: u64,
    cpu_ns: u64,
}

/// Worker threads, one per CPU, that live as long as the rounds they serve. Agave keeps the VM
/// stacks and heaps (7 MB) per thread, and so does the allocator with its caches: a new thread per
/// round would pay for them again every time.
struct Crew {
    jobs: Vec<Sender<(Arc<Round>, Copy)>>,
    done: Receiver<WorkerOut>,
}
impl Crew {
    fn new(workers: usize, cpus: &[usize]) -> Self {
        let stride = if workers * 2 <= cpus.len() { 2 } else { 1 };
        let (report, done) = channel();
        let jobs = (0..workers)
            .map(|t| {
                let (cpu, report) = (cpus[(t * stride) % cpus.len()], report.clone());
                let (send, jobs) = channel::<(Arc<Round>, Copy)>();
                std::thread::spawn(move || {
                    pin(cpu);
                    for (round, mut svm) in jobs {
                        let (wall0, cpu0) = (Instant::now(), thread_cpu_ns());
                        let records = round.work(&mut svm.0);
                        let (wall_ns, cpu_ns) = (wall0.elapsed().as_nanos() as u64, thread_cpu_ns() - cpu0);
                        drop(round);
                        if report.send(WorkerOut { svm, records, wall_ns, cpu_ns }).is_err() {
                            break;
                        }
                    }
                });
                send
            })
            .collect();
        Self { jobs, done }
    }
    fn run(&self, round: &Arc<Round>, copies: Vec<LiteSVM>) -> Vec<WorkerOut> {
        assert_eq!(copies.len(), self.jobs.len());
        for (job, svm) in self.jobs.iter().zip(copies) {
            job.send((round.clone(), Copy(svm))).expect("worker");
        }
        self.jobs.iter().map(|_| self.done.recv().expect("worker")).collect()
    }
}

/// The first transaction, in original order, at which the round is not
/// justified: a violation, or a collector prefix outside `[0, 2^64)`.
/// Otherwise the total of the deltas.
fn validate(f0: &AccountSharedData, records: &[Record]) -> Result<(i128, i128), usize> {
    let (a0, l0) = (u64at(f0.data(), 64) as i128, f0.lamports() as i128);
    let (mut amount, mut lamports) = (a0, l0);
    let range = 0..1i128 << 64;
    for r in records {
        amount += r.delta.0;
        lamports += r.delta.1;
        if r.violation || !range.contains(&amount) || !range.contains(&lamports) {
            return Err(r.index);
        }
    }
    Ok((amount - a0, lamports - l0))
}

/// Writes what `records` (in original order) left behind to the bank: of every account the
/// last version.
fn commit(bank: &mut LiteSVM, w: &World, access: &Access, records: &mut [Record], total: (i128, i128)) {
    let mut written = vec![false; access.keys.len()];
    for r in records.iter_mut().rev() {
        for (k, a) in r.post.drain(..) {
            if !std::mem::replace(&mut written[k], true) {
                put(bank, access.keys[k], a);
            }
        }
    }
    let mut f = Account::from(get(bank, &w.collector));
    let amount = (u64at(&f.data, 64) as i128 + total.0) as u64;
    f.data[64..72].copy_from_slice(&amount.to_le_bytes());
    f.lamports = (f.lamports as i128 + total.1) as u64;
    bank.set_account(w.collector, f).unwrap();
}

#[derive(Default)]
struct FastStats {
    /// `plan`, `execute`, `validate` and `commit` add up to it, but for later rounds' copies of
    /// the bank and what runs serially.
    wall_ns: u64,
    plan_ns: u64,
    execute_ns: u64,
    validate_ns: u64,
    commit_ns: u64,
    rounds: usize,
    serial: usize,
    discarded: usize,
    chains: usize,
    first_bad: Option<usize>,
    /// First round: the slowest and the fastest worker's wall time, and all workers' CPU time.
    worker_wall_ns: u64,
    worker_wall_min_ns: u64,
    worker_cpu_ns: u64,
    worker_cpu_max_ns: u64,
}

/// The fast-lane schedule with its fallback. Of a round that does not validate
/// only what came before its first refused transaction is committed. That transaction runs on
/// the real bank and a new round starts behind it; after `max_rounds` the
/// tail runs serially. `copies` are the workers' banks for the first round.
fn fast_lane(
    w: &World,
    mut bank: LiteSVM,
    copies: Vec<LiteSVM>,
    crew: &Crew,
    max_rounds: usize,
    split: bool,
) -> (LiteSVM, Vec<Outcome>, Vec<u64>, FastStats) {
    let n = w.txs.len();
    let workers = crew.jobs.len();
    let mut results: Vec<(Outcome, u64)> = Vec::with_capacity(n);
    let mut st = FastStats::default();
    let mut copies = Some(copies);
    // A validator's workers share one account store. The private copies stand in for it, so
    // making and freeing them is not part of the schedule's time.
    let mut used = Vec::new();
    let lap = |t: &mut Instant, ns: &mut u64| {
        let now = Instant::now();
        *ns += (now - *t).as_nanos() as u64;
        *t = now;
    };
    let start = Instant::now();
    let mut t = start;
    let lanes: Vec<Address> = w.vaults.iter().copied().chain([w.collector]).collect();
    let access = Arc::new(Access::new(&w.txs, &lanes));
    while results.len() < n {
        if st.rounds >= max_rounds {
            for tx in &w.txs[results.len()..] {
                results.push(execute(&mut bank, tx));
                st.serial += 1;
            }
            break;
        }
        st.rounds += 1;
        let first = results.len();
        let mut plan = chains(&access, &(first..n).collect::<Vec<_>>());
        if split {
            // Unsound on purpose: tear one pool's chain into two that start
            // from the same snapshot.
            let c = plan.iter().position(|c| c.shared.contains(&w.pool0)).unwrap();
            let Chain { txs, shared } = plan.swap_remove(c);
            for half in 0..2 {
                let txs = txs.iter().copied().skip(half).step_by(2).collect();
                plan.push(Chain { txs, shared: shared.clone() });
            }
        }
        if st.rounds == 1 {
            st.chains = plan.len();
        }
        let round = Arc::new(Round::new(w, &bank, &access, plan, workers));
        lap(&mut t, &mut st.plan_ns);
        let banks = copies.take().unwrap_or_else(|| (0..workers).map(|_| bank.clone()).collect());
        t = Instant::now();
        let outs = crew.run(&round, banks);
        lap(&mut t, &mut st.execute_ns);
        if st.rounds == 1 {
            st.worker_wall_ns = outs.iter().map(|x| x.wall_ns).max().unwrap();
            st.worker_wall_min_ns = outs.iter().map(|x| x.wall_ns).min().unwrap();
            st.worker_cpu_ns = outs.iter().map(|x| x.cpu_ns).sum();
            st.worker_cpu_max_ns = outs.iter().map(|x| x.cpu_ns).max().unwrap();
        }
        let mut slots: Vec<Option<Record>> = (first..n).map(|_| None).collect();
        for out in outs {
            used.push(out.svm);
            for r in out.records {
                let i = r.index - first;
                slots[i] = Some(r);
            }
        }
        let mut records: Vec<Record> = slots.into_iter().map(|r| r.expect("every transaction ran")).collect();
        let f0 = &round.collector.1;
        let verdict = validate(f0, &records);
        let (total, bad) = match verdict {
            Ok(total) => (total, None),
            Err(bad) => {
                // Up to `bad` every transaction ran on exactly what the serial schedule
                // shows it. Speculation behind it is discarded.
                st.first_bad.get_or_insert(bad);
                st.discarded += n - bad;
                records.truncate(bad - first);
                (validate(f0, &records).expect("everything before the first refusal is justified"), Some(bad))
            }
        };
        lap(&mut t, &mut st.validate_ns);
        commit(&mut bank, w, &access, &mut records, total);
        results.extend(records.into_iter().map(|r| (r.outcome, r.ns)));
        lap(&mut t, &mut st.commit_ns);
        if let Some(bad) = bad {
            results.push(execute(&mut bank, &w.txs[bad]));
            st.serial += 1;
            t = Instant::now();
        }
    }
    st.wall_ns = start.elapsed().as_nanos() as u64;
    drop(used);
    let (outcomes, lat) = results.into_iter().unzip();
    (bank, outcomes, lat, st)
}

fn serial(w: &World, mut bank: LiteSVM, cpu: usize) -> (LiteSVM, Vec<Outcome>, Vec<u64>, u64, u64) {
    pin(cpu);
    let (start, cpu0) = (Instant::now(), thread_cpu_ns());
    let mut outcomes = Vec::with_capacity(w.txs.len());
    let mut lat = Vec::with_capacity(w.txs.len());
    for tx in w.txs.iter() {
        let (o, ns) = execute(&mut bank, tx);
        outcomes.push(o);
        lat.push(ns);
    }
    let wall = start.elapsed().as_nanos() as u64;
    (bank, outcomes, lat, wall, thread_cpu_ns() - cpu0)
}

/// Accounts that differ between two banks, over every key either holds.
fn bank_diff(a: &LiteSVM, b: &LiteSVM) -> (usize, usize) {
    let (x, y) = (&a.accounts_db().inner, &b.accounts_db().inner);
    let keys: HashSet<&Address> = x.keys().chain(y.keys()).collect();
    let none = AccountSharedData::default();
    let diff = keys.iter().filter(|k| x.get(**k).unwrap_or(&none) != y.get(**k).unwrap_or(&none)).count();
    (diff, keys.len())
}
fn outcome_diff(a: &[Outcome], b: &[Outcome]) -> usize {
    a.iter().zip(b).filter(|(x, y)| x != y).count()
}
fn pct(v: &mut [u64], p: f64) -> f64 {
    v.sort_unstable();
    v[((v.len() - 1) as f64 * p).round() as usize] as f64 / 1e3
}
fn median(v: &mut [u64]) -> u64 {
    v.sort_unstable();
    v[v.len() / 2]
}

fn main() {
    let o = opts();
    let mut w = build_world(&o);
    println!(
        "backend|{}|preset={}|trjitt_loaded={}|features={}",
        runtime_stats().backend,
        env::var("TRJITT_OPT_PRESET").unwrap_or_default(),
        trjitt_runtime_status().loaded,
        if o.all_features { "all" } else { "mainnet" }
    );
    if o.probe {
        let mut svm = w.svm.clone();
        for (g, tx) in w.txs.iter().enumerate().take(3) {
            let before: Vec<_> = w.vaults.iter().chain([&w.collector]).map(|k| svm.get_account(k).unwrap()).collect();
            let r = svm.send_transaction(tx.clone());
            let (err, meta) = match r {
                Ok(m) => (None, m),
                Err(f) => (Some(f.err), f.meta),
            };
            println!("probe tx {g}: err={err:?} cu={}", meta.compute_units_consumed);
            for l in &meta.logs {
                println!("  {l}");
            }
            for (k, b) in w.vaults.iter().chain([&w.collector]).zip(before) {
                let a = svm.get_account(k).unwrap();
                println!(
                    "  {k}: amount {} -> {}, lamports {} -> {}, other bytes equal {}",
                    u64at(&b.data, 64),
                    u64at(&a.data, 64),
                    b.lamports,
                    a.lamports,
                    a.data[..64] == b.data[..64] && a.data[72..] == b.data[72..]
                );
            }
        }
        println!("stats|{:?}", runtime_stats());
        return;
    }

    let lanes: Vec<Address> = w.vaults.iter().copied().chain([w.collector]).collect();
    let all: Vec<usize> = (0..w.txs.len()).collect();
    println!(
        "conflict|txs={}|lock_schedule_chains={}|fast_lane_chains={}",
        w.txs.len(),
        chains(&Access::new(&w.txs, &[]), &all).len(),
        chains(&Access::new(&w.txs, &lanes), &all).len()
    );

    // Warm-up on a discarded bank: every program compiled and resident.
    let _ = serial(&w, w.svm.clone(), o.cpus[0]);
    flush_trjitt_promotions();

    if o.control == "fee-overflow" || o.control == "lamport-overflow" {
        // Leave room in the collector for about three quarters of the batch's fees.
        let crew = Crew::new(1, &o.cpus);
        let (_, outs, _, _) = fast_lane(&w, w.svm.clone(), vec![w.svm.clone()], &crew, o.max_rounds, false);
        assert!(outs.iter().filter(|x| x.ok).count() > w.txs.len() / 2);
        let (bank, _, _, _, _) = serial(&w, w.svm.clone(), o.cpus[0]);
        let f0 = w.svm.get_account(&w.collector).unwrap();
        let total = u64at(&bank.get_account(&w.collector).unwrap().data, 64) - u64at(&f0.data, 64);
        let mut f = f0;
        if o.control == "fee-overflow" {
            f.data[64..72].copy_from_slice(&(u64::MAX - total / 4 * 3).to_le_bytes());
        } else {
            f.lamports = u64::MAX - total / 4 * 3;
        }
        w.svm.set_account(w.collector, f).unwrap();
        println!("control|{}|batch_fees={total}|headroom={}", o.control, total / 4 * 3);
    }

    let (mut seq_walls, mut seq_cpus) = (Vec::new(), Vec::new());
    let mut reference = None;
    let mut seq_lat = Vec::new();
    for _ in 0..o.runs {
        let bank = w.svm.clone();
        let (bank, outcomes, lat, wall, cpu) = serial(&w, bank, o.cpus[0]);
        seq_walls.push(wall);
        seq_cpus.push(cpu);
        seq_lat = lat;
        reference = Some((bank, outcomes));
    }
    let (seq_bank, seq_out) = reference.unwrap();
    let seq_samples = seq_walls.iter().map(|x| format!("{:.1}", *x as f64 / 1e6)).collect::<Vec<_>>().join(",");
    let seq_wall = median(&mut seq_walls);
    let n = w.txs.len() as f64;
    let ok = seq_out.iter().filter(|x| x.ok).count();
    let cu: u64 = seq_out.iter().map(|x| x.cu).sum();
    let first_fail = seq_out.iter().position(|x| !x.ok);
    let collector = |bank: &LiteSVM| {
        let a = bank.get_account(&w.collector).unwrap();
        (u64at(&a.data, 64), a.lamports)
    };
    println!("collector|before={:?}|after_serial={:?}", collector(&w.svm), collector(&seq_bank));
    let mut errors: HashMap<&str, (usize, usize)> = HashMap::new();
    for (g, x) in seq_out.iter().enumerate().filter(|(_, x)| !x.ok) {
        let e = errors.entry(x.err.as_str()).or_insert((g, 0));
        e.1 += 1;
    }
    for (e, (first, count)) in errors {
        println!("serial_error|{e}|first={first}|count={count}");
    }
    println!(
        "serial|txs={}|ok={ok}|failed={}|first_failed={first_fail:?}|cu={cu}|wall_ms={:.3}|cpu_ms={:.3}|tps={:.1}|exec_p50_us={:.1}|exec_p95_us={:.1}|runs_ms={seq_samples}",
        w.txs.len(),
        w.txs.len() - ok,
        seq_wall as f64 / 1e6,
        median(&mut seq_cpus) as f64 / 1e6,
        n / (seq_wall as f64 / 1e9),
        pct(&mut seq_lat.clone(), 0.5),
        pct(&mut seq_lat.clone(), 0.95),
    );
    if o.serial_only {
        return;
    }
    let mut failed = false;
    for &workers in &o.workers {
        let split = o.control == "split-pool";
        if split && workers < 2 {
            continue;
        }
        let (mut walls, mut clone_ns) = (Vec::new(), Vec::new());
        let (mut accounts, mut results, mut keys) = (0, 0, 0);
        let mut last = None;
        let crew = Crew::new(workers, &o.cpus);
        // One discarded run, as for the serial schedule.
        for run in 0..=o.runs {
            let t = Instant::now();
            let bank = w.svm.clone();
            let copies: Vec<LiteSVM> = (0..workers).map(|_| w.svm.clone()).collect();
            let copy_ns = t.elapsed().as_nanos() as u64;
            let r = fast_lane(&w, bank, copies, &crew, o.max_rounds, split);
            if run == 0 {
                continue;
            }
            clone_ns.push(copy_ns);
            walls.push(r.3.wall_ns);
            // Every timed run is compared, and the worst one is reported.
            let (a, k) = bank_diff(&seq_bank, &r.0);
            let d = outcome_diff(&seq_out, &r.1);
            if last.is_none() || (a, d) > (accounts, results) {
                (accounts, results, keys) = (a, d, k);
            }
            last = Some(r);
        }
        let (_, outcomes, mut lat, st) = last.unwrap();
        let samples = walls.iter().map(|x| format!("{:.1}", *x as f64 / 1e6)).collect::<Vec<_>>().join(",");
        let wall = median(&mut walls);
        let fcu: u64 = outcomes.iter().map(|x| x.cu).sum();
        println!(
            "fastlane|workers={workers}|chains={}|wall_ms={:.3}|tps={:.1}|speedup={:.2}|exec_p50_us={:.1}|exec_p95_us={:.1}|plan_ms={:.3}|execute_ms={:.3}|validate_ms={:.3}|commit_ms={:.3}|snapshot_ms={:.3}|slowest_worker_ms={:.3}|fastest_worker_ms={:.3}|workers_cpu_ms={:.3}|busiest_worker_cpu_ms={:.3}|rounds={}|serial_fallback_txs={}|discarded_speculations={}|first_unjustified={:?}|cu={fcu}|account_mismatches={accounts}/{keys}|outcome_mismatches={results}/{}|runs_ms={samples}",
            st.chains,
            wall as f64 / 1e6,
            n / (wall as f64 / 1e9),
            seq_wall as f64 / wall as f64,
            pct(&mut lat, 0.5),
            pct(&mut lat, 0.95),
            st.plan_ns as f64 / 1e6,
            st.execute_ns as f64 / 1e6,
            st.validate_ns as f64 / 1e6,
            st.commit_ns as f64 / 1e6,
            median(&mut clone_ns) as f64 / 1e6,
            st.worker_wall_ns as f64 / 1e6,
            st.worker_wall_min_ns as f64 / 1e6,
            st.worker_cpu_ns as f64 / 1e6,
            st.worker_cpu_max_ns as f64 / 1e6,
            st.rounds,
            st.serial,
            st.discarded,
            st.first_bad,
            w.txs.len(),
        );
        if split {
            // The control passes when the comparison notices the unsound split.
            failed |= accounts == 0 && results == 0;
        } else {
            failed |= accounts != 0 || results != 0;
        }
    }
    flush_trjitt_promotions();
    println!("stats|{:?}", runtime_stats());
    if o.control == "split-pool" {
        println!("verdict|{}", if failed { "FAILED: the unsound split went unnoticed" } else { "PASS: the comparison caught the unsound split" });
    } else {
        println!("verdict|{}", if failed { "FAILED: fast lane diverged from the serial schedule" } else { "PASS: byte-identical bank and outcomes" });
    }
    std::process::exit(failed as i32);
}
