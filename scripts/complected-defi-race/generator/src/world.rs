// SPDX-License-Identifier: Apache-2.0
//! The state before the first slot: five tokens, twelve pools of three venues, four bonding
//! curves, the traders and their accounts. Every key comes from the seed. Pool accounts are
//! written in the layouts of the deployed programs, and those programs are what checks them.

use {
    serde_json::Value,
    sha2::{Digest, Sha256},
    solana_account::{Account, AccountSharedData, ReadableAccount},
    solana_instruction::{AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_pubkey::Pubkey,
    solana_rent::Rent,
    solana_sdk_ids::{
        address_lookup_table, bpf_loader, bpf_loader_upgradeable, system_program, sysvar,
    },
    solana_signer::Signer,
    std::{collections::BTreeMap, path::Path},
};

pub const TOKEN: Pubkey = Pubkey::from_str_const("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
pub const TOKEN22: Pubkey = Pubkey::from_str_const("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
pub const ATA: Pubkey = Pubkey::from_str_const("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
pub const MEMO: Pubkey = Pubkey::from_str_const("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr");
pub const CPMM: Pubkey = Pubkey::from_str_const("CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C");
pub const WHIRL: Pubkey = Pubkey::from_str_const("whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc");
pub const DLMM: Pubkey = Pubkey::from_str_const("LBUZKhRxPF3XUpBCjp4YzTKgLccjZhTSDM9YuVaPwxo");
pub const PUMP: Pubkey = Pubkey::from_str_const("6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P");
pub const PUMP_FEES: Pubkey = Pubkey::from_str_const("pfeeUxB6jkeY1Hxd7CsFCAjcbHA9rWtchMGdZ6VojVZ");
pub const WSOL: Pubkey = Pubkey::from_str_const("So11111111111111111111111111111111111111112");

pub const TICKS: i32 = 88;
pub const BINS: i32 = 70;
/// Tick and bin arrays on each side of the array the price starts in.
const ARRAYS: i32 = 12;

pub const N_TRADERS: usize = 256;
pub const N_CHURNERS: usize = 64;
pub const N_MAKERS: usize = 16;
pub const NONCES_PER_MAKER: usize = 4;
pub const CELLS_PER_MAKER: usize = 32;
const SOL: u64 = 1_000_000_000;

pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    pub fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
    /// Log-uniform between `lo` and `hi`: many small trades, a few large ones.
    pub fn size(&mut self, lo: u64, hi: u64) -> u64 {
        let doublings = (hi / lo).ilog2() as usize;
        let base = lo << self.below(doublings.max(1));
        (base + self.next() % base).min(hi)
    }
}

pub struct Mint {
    pub key: Pubkey,
    pub program: Pubkey,
    pub decimals: u8,
    /// Price of one whole token in dollars.
    pub usd: f64,
    /// Token-2022 transfer fee in basis points.
    pub fee_bps: u16,
}

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    Cpmm,
    /// tick spacing
    Whirl(u16),
    /// bin step in basis points
    Dlmm(u16),
}

pub struct Pool {
    pub kind: Kind,
    pub key: Pubkey,
    /// positions in `World::mints`, in the pool's own order
    pub mints: [usize; 2],
    pub vaults: [Pubkey; 2],
    /// CPMM: fee configuration. DLMM and Whirlpool: oracle.
    pub aux: Pubkey,
    /// CPMM: price observations.
    pub observation: Pubkey,
}

pub struct Curve {
    pub mint: usize,
    pub key: Pubkey,
    pub creator: Pubkey,
}

pub struct World {
    pub seed: u64,
    pub router: Pubkey,
    pub mints: Vec<Mint>,
    pub pools: Vec<Pool>,
    pub curves: Vec<Curve>,
    pub traders: Vec<Keypair>,
    pub churners: Vec<Keypair>,
    pub makers: Vec<Keypair>,
    pub nonces: Vec<Pubkey>,
    pub slab: Pubkey,
    /// Named writable by one transaction in seven, read and written by none.
    pub referral: Pubkey,
    pub tables: Vec<(Pubkey, Vec<Pubkey>)>,
    pub accounts: BTreeMap<Pubkey, AccountSharedData>,
    refs: Value,
    rent: Rent,
}

pub fn sha(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    parts.iter().for_each(|p| h.update(p));
    h.finalize().into()
}

pub fn disc(name: &str) -> [u8; 8] {
    sha(&[name.as_bytes()])[..8].try_into().unwrap()
}

pub fn pda(seeds: &[&[u8]], program: &Pubkey) -> (Pubkey, u8) {
    Pubkey::find_program_address(seeds, program)
}

pub fn ata(owner: &Pubkey, m: &Mint) -> Pubkey {
    pda(&[owner.as_ref(), m.program.as_ref(), m.key.as_ref()], &ATA).0
}

pub fn u64_at(d: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(d[at..at + 8].try_into().unwrap())
}
pub fn u128_at(d: &[u8], at: usize) -> u128 {
    u128::from_le_bytes(d[at..at + 16].try_into().unwrap())
}
pub fn i32_at(d: &[u8], at: usize) -> i32 {
    i32::from_le_bytes(d[at..at + 4].try_into().unwrap())
}

/// Bytes at an offset, for layouts written field by field.
struct Layout(Vec<u8>);

impl Layout {
    fn new(len: usize, disc_name: &str) -> Self {
        let mut d = vec![0; len];
        d[..8].copy_from_slice(&disc(disc_name));
        Self(d)
    }
    fn put(&mut self, at: usize, b: impl AsRef<[u8]>) -> &mut Self {
        let b = b.as_ref();
        self.0[at..at + b.len()].copy_from_slice(b);
        self
    }
}

impl World {
    fn key(seed: u64, label: &str, i: usize) -> Keypair {
        Keypair::new_from_array(sha(&[&seed.to_le_bytes(), label.as_bytes(), &(i as u64).to_le_bytes()]))
    }

    fn insert(&mut self, key: Pubkey, owner: Pubkey, extra: u64, data: Vec<u8>, executable: bool) {
        let lamports = self.rent.minimum_balance(data.len()) + extra;
        let a = Account { lamports, data, owner, executable, rent_epoch: u64::MAX };
        self.accounts.insert(key, a.into());
    }

    fn insert_token(&mut self, key: Pubkey, mint: usize, owner: Pubkey, amount: u64) {
        let m = &self.mints[mint];
        let mut d = vec![0; 165];
        d[..32].copy_from_slice(m.key.as_ref());
        d[32..64].copy_from_slice(owner.as_ref());
        d[64..72].copy_from_slice(&amount.to_le_bytes());
        d[108] = 1;
        if m.program == TOKEN22 {
            d.push(2); // account type
            d.extend([7, 0, 0, 0]); // ImmutableOwner
            if m.fee_bps != 0 {
                d.extend([2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]); // TransferFeeAmount
            }
        }
        let (program, native) = (m.program, m.key == WSOL);
        if native {
            d[109] = 1;
            d[113..121].copy_from_slice(&self.rent.minimum_balance(165).to_le_bytes());
        }
        self.insert(key, program, if native { amount } else { 0 }, d, false);
    }

    fn reference(&self, name: &str) -> (Pubkey, Pubkey, u64, Vec<u8>) {
        let r = &self.refs[name];
        let text = |f: &str| r[f].as_str().unwrap();
        (
            text("address").parse().unwrap(),
            text("owner").parse().unwrap(),
            r["lamports"].as_u64().unwrap(),
            hex::decode(text("data")).unwrap(),
        )
    }

    /// Raw units of `b` per raw unit of `a` at the dollar prices of the two tokens.
    fn price(&self, a: usize, b: usize) -> f64 {
        let raw = |m: &Mint| m.usd / 10f64.powi(m.decimals as i32);
        raw(&self.mints[a]) / raw(&self.mints[b])
    }

    /// Raw units of a token worth `usd` dollars.
    fn worth(&self, mint: usize, usd: f64) -> u64 {
        let m = &self.mints[mint];
        (usd / m.usd * 10f64.powi(m.decimals as i32)) as u64
    }

    pub fn new(seed: u64, rent: Rent, programs: &Path, manifest: &str, refs: Value) -> Self {
        let keys = |label: &str, n: usize| (0..n).map(|i| Self::key(seed, label, i)).collect::<Vec<_>>();
        let pubkey = |label: &str, i: usize| Self::key(seed, label, i).pubkey();
        let mint = |i, program, decimals, usd, fee_bps| Mint { key: pubkey("mint", i), program, decimals, usd, fee_bps };
        let mut mints = vec![
            Mint { key: WSOL, program: TOKEN, decimals: 9, usd: 200.0, fee_bps: 0 },
            mint(1, TOKEN, 6, 1.0, 0),
            mint(2, TOKEN, 6, 0.02, 0),
            mint(3, TOKEN22, 6, 0.5, 100),
            mint(4, TOKEN, 9, 3.0, 0),
        ];
        // tokens still on their bonding curve, half of each token program
        for i in 0..4 {
            mints.push(mint(5 + i, if i % 2 == 0 { TOKEN } else { TOKEN22 }, 6, 0.00001, 0));
        }
        let mut w = Self {
            seed,
            router: pubkey("router", 0),
            mints,
            pools: vec![],
            curves: vec![],
            traders: keys("trader", N_TRADERS),
            churners: keys("churner", N_CHURNERS),
            makers: keys("maker", N_MAKERS),
            nonces: keys("nonce", N_MAKERS * NONCES_PER_MAKER).iter().map(|k| k.pubkey()).collect(),
            slab: pubkey("slab", 0),
            referral: pubkey("referral", 0),
            tables: vec![],
            accounts: BTreeMap::new(),
            refs,
            rent,
        };
        w.programs(programs, manifest);
        w.mint_accounts();
        w.pump_globals();
        // The first pool of each venue is a hot one. Prices start a little apart.
        let plan: [(Kind, usize, usize, f64); 12] = [
            (Kind::Cpmm, 0, 1, 1.000),
            (Kind::Whirl(4), 0, 1, 1.002),
            (Kind::Dlmm(10), 0, 1, 0.997),
            (Kind::Cpmm, 0, 2, 1.004),
            (Kind::Whirl(64), 0, 2, 0.995),
            (Kind::Dlmm(50), 2, 0, 1.003),
            (Kind::Cpmm, 0, 3, 0.998),
            (Kind::Dlmm(50), 3, 0, 1.002),
            (Kind::Whirl(64), 1, 3, 1.001),
            (Kind::Cpmm, 1, 4, 0.999),
            (Kind::Whirl(16), 0, 4, 1.003),
            (Kind::Dlmm(25), 4, 1, 1.000),
        ];
        for (i, (kind, a, b, skew)) in plan.into_iter().enumerate() {
            match kind {
                Kind::Cpmm => w.cpmm_pool(i, a, b, skew),
                Kind::Whirl(spacing) => w.whirl_pool(i, a, b, spacing, skew),
                Kind::Dlmm(step) => w.dlmm_pool(a, b, step, skew),
            }
        }
        for mint in 5..9 {
            w.curve(mint);
        }
        w.people();
        w.lookup_tables();
        w
    }

    fn programs(&mut self, dir: &Path, manifest: &str) {
        for (sha256, file, id) in crate::programs(manifest) {
            let id = if id == "ROUTER" { self.router } else { id.parse().unwrap() };
            let elf = std::fs::read(dir.join(&file)).unwrap_or_else(|e| panic!("{file}: {e}"));
            assert_eq!(hex::encode(sha(&[&elf])), sha256, "{file} is not the pinned program");
            if [ATA, MEMO].contains(&id) {
                self.insert(id, bpf_loader::id(), 0, elf, true);
                continue;
            }
            let (data, _) = pda(&[id.as_ref()], &bpf_loader_upgradeable::id());
            let mut program = vec![2, 0, 0, 0];
            program.extend(data.as_ref());
            self.insert(id, bpf_loader_upgradeable::id(), 0, program, true);
            let mut d = vec![0; 45];
            d[0] = 3;
            d.extend(elf);
            self.insert(data, bpf_loader_upgradeable::id(), 0, d, false);
        }
    }

    fn mint_accounts(&mut self) {
        for i in 0..self.mints.len() {
            let m = &self.mints[i];
            let mut d = vec![0; 82];
            d[36..44].copy_from_slice(&if m.key == WSOL { 0u64 } else { 1_000_000_000_000_000_000 }.to_le_bytes());
            d[44] = m.decimals;
            d[45] = 1;
            if m.fee_bps != 0 {
                d.resize(165, 0);
                d.push(1); // a mint
                d.extend([1, 0, 108, 0]); // TransferFeeConfig
                d.extend([0; 72]); // no authorities, nothing withheld
                for _ in 0..2 {
                    d.extend(0u64.to_le_bytes()); // from epoch
                    d.extend(u64::MAX.to_le_bytes()); // most a transfer can cost
                    d.extend(m.fee_bps.to_le_bytes());
                }
            }
            let (key, program) = (m.key, m.program);
            self.insert(key, program, 0, d, false);
        }
    }

    fn cpmm_pool(&mut self, i: usize, a: usize, b: usize, skew: f64) {
        let [a, b] = if self.mints[a].key < self.mints[b].key { [a, b] } else { [b, a] };
        let authority = pda(&[b"vault_and_lp_mint_auth_seed"], &CPMM);
        let config = pda(&[b"amm_config", &(i as u16).to_be_bytes()], &CPMM);
        let (ka, kb) = (self.mints[a].key, self.mints[b].key);
        let lp = Self::key(self.seed, "lp", i).pubkey();
        let key = pda(&[b"pool", config.0.as_ref(), ka.as_ref(), kb.as_ref()], &CPMM).0;
        let vaults = [ka, kb].map(|m| pda(&[b"pool_vault", key.as_ref(), m.as_ref()], &CPMM).0);
        let observation = pda(&[b"observation", key.as_ref()], &CPMM).0;
        let mut c = Layout::new(236, "account:AmmConfig");
        c.put(8, [config.1]).put(10, (i as u16).to_le_bytes());
        for (at, v) in [(12, 2_500u64), (20, 120_000), (28, 40_000)] {
            c.put(at, v.to_le_bytes());
        }
        self.insert(config.0, CPMM, 0, c.0, false);
        let mut p = Layout::new(637, "account:PoolState");
        let programs = [self.mints[a].program, self.mints[b].program];
        for (n, k) in [config.0, lp, vaults[0], vaults[1], lp, ka, kb, programs[0], programs[1], observation].iter().enumerate() {
            p.put(8 + 32 * n, k);
        }
        p.put(328, [authority.1, 0, 9, self.mints[a].decimals, self.mints[b].decimals]);
        p.put(333, 1_000_000_000_000u64.to_le_bytes());
        self.insert(key, CPMM, 0, p.0, false);
        let mut o = Layout::new(4075, "account:ObservationState");
        o.put(8, [1]).put(11, key);
        self.insert(observation, CPMM, 0, o.0, false);
        let dollars = 1_000_000.0;
        let amounts = [self.worth(a, dollars), self.worth(b, dollars * skew)];
        self.insert_token(vaults[0], a, authority.0, amounts[0]);
        self.insert_token(vaults[1], b, authority.0, amounts[1]);
        self.pools.push(Pool { kind: Kind::Cpmm, key, mints: [a, b], vaults, aux: config.0, observation });
    }

    fn whirl_pool(&mut self, i: usize, a: usize, b: usize, spacing: u16, skew: f64) {
        let [a, b] = if self.mints[a].key < self.mints[b].key { [a, b] } else { [b, a] };
        let (ka, kb) = (self.mints[a].key, self.mints[b].key);
        let config = Self::key(self.seed, "whirlpools-config", 0).pubkey();
        let (key, bump) = pda(&[b"whirlpool", config.as_ref(), ka.as_ref(), kb.as_ref(), &spacing.to_le_bytes()], &WHIRL);
        let vaults = [0, 1].map(|n| Self::key(self.seed, "whirl-vault", 2 * i + n).pubkey());
        let price = self.price(a, b) * skew;
        let tick = (price.ln() / 1.0001f64.ln()).floor() as i32;
        let spacing_i = spacing as i32;
        // A million dollars a side if the liquidity covered every price; the band that a swap
        // meets is made of steps four spacings wide, each with an amount of its own.
        let base = ((self.worth(a, 1_000_000.0) as f64) * (self.worth(b, 1_000_000.0) as f64)).sqrt() as u128;
        let seed = self.seed;
        let liquidity = |t: i32| {
            let n = t.div_euclid(4 * spacing_i) as i64 as u64;
            base * (70 + (Rng(n ^ seed).next() % 61) as u128) / 100
        };
        let mut p = Layout::new(653, "account:Whirlpool");
        p.put(8, config).put(40, [bump]).put(41, spacing.to_le_bytes()).put(43, spacing.to_le_bytes());
        p.put(45, 400u16.to_le_bytes()).put(47, 1_300u16.to_le_bytes());
        p.put(49, liquidity(tick).to_le_bytes());
        p.put(65, ((price.sqrt() * 2f64.powi(64)) as u128).to_le_bytes());
        p.put(81, tick.to_le_bytes());
        p.put(101, ka).put(133, vaults[0]).put(181, kb).put(213, vaults[1]);
        p.put(261, crate::START_TIME.to_le_bytes());
        let span = TICKS * spacing_i;
        let first = tick.div_euclid(span);
        for n in first - ARRAYS..=first + ARRAYS {
            let start = n * span;
            let mut t = Layout::new(9988, "account:TickArray");
            t.put(8, start.to_le_bytes()).put(9956, key);
            for k in (0..TICKS).filter(|k| (start + k * spacing_i) % (4 * spacing_i) == 0) {
                let at = start + k * spacing_i;
                let (below, above) = (liquidity(at - 1), liquidity(at));
                let o = 12 + 113 * k as usize;
                t.put(o, [1]).put(o + 1, (above as i128 - below as i128).to_le_bytes()).put(o + 17, (above + below).to_le_bytes());
            }
            self.insert(tick_array(&key, start), WHIRL, 0, t.0, false);
        }
        self.insert(key, WHIRL, 0, p.0, false);
        self.insert_token(vaults[0], a, key, self.worth(a, 20_000_000.0));
        self.insert_token(vaults[1], b, key, self.worth(b, 20_000_000.0));
        let aux = pda(&[b"oracle", key.as_ref()], &WHIRL).0;
        self.pools.push(Pool { kind: Kind::Whirl(spacing), key, mints: [a, b], vaults, aux, observation: Pubkey::default() });
    }

    fn dlmm_pool(&mut self, x: usize, y: usize, step: u16, skew: f64) {
        let (kx, ky) = (self.mints[x].key, self.mints[y].key);
        let factor = 2_000u16.to_le_bytes();
        let (key, bump) = pda(&[kx.min(ky).as_ref(), kx.max(ky).as_ref(), &step.to_le_bytes(), &factor], &DLMM);
        let vaults = [kx, ky].map(|m| pda(&[key.as_ref(), m.as_ref()], &DLMM).0);
        let oracle = pda(&[b"oracle", key.as_ref()], &DLMM).0;
        let one = 1.0 + step as f64 / 10_000.0;
        let price = self.price(x, y) * skew;
        let active = (price.ln() / one.ln()).round() as i32;
        let first = active.div_euclid(BINS);
        let mut p = Layout(self.reference("lb_pair").3);
        // the fee parameters are those of a deployed pool, its range is wide open
        p.put(24, (-43_636i32).to_le_bytes()).put(28, 43_636i32.to_le_bytes());
        p.put(40, [0; 32]).put(48, active.to_le_bytes()).put(56, crate::START_TIME.to_le_bytes());
        p.put(72, [bump]).put(73, step.to_le_bytes()).put(76, active.to_le_bytes()).put(80, step.to_le_bytes());
        p.put(88, kx).put(120, ky).put(152, vaults[0]).put(184, vaults[1]).put(216, [0; 16]).put(552, oracle);
        let mut bitmap = [0u8; 128];
        for n in first - ARRAYS..=first + ARRAYS {
            let bit = (n + 512) as usize;
            bitmap[bit / 8] |= 1 << (bit % 8);
        }
        p.put(584, bitmap).put(712, [0; 8]);
        p.put(880, [self.mints[x].program == TOKEN22, self.mints[y].program == TOKEN22].map(u8::from));
        let mut o = Layout(self.reference("lb_oracle").3);
        o.0[8..].fill(0);
        o.put(16, 100u64.to_le_bytes()).put(24, 100u64.to_le_bytes());
        // Each bin holds between two and six thousand dollars, so a deep trade walks many.
        for n in first - ARRAYS..=first + ARRAYS {
            let mut b = Layout::new(10_136, "account:BinArray");
            b.put(8, (n as i64).to_le_bytes()).put(16, [2]).put(24, key);
            for k in 0..BINS {
                let id = n * BINS + k;
                let dollars = 2_000.0 + (Rng(id as i64 as u64 ^ self.seed).next() % 4_000) as f64;
                let at = 56 + 144 * k as usize;
                if id >= active {
                    b.put(at, self.worth(x, dollars).to_le_bytes());
                }
                if id <= active {
                    b.put(at + 8, self.worth(y, dollars).to_le_bytes());
                }
                b.put(at + 16, bin_price(id, step).to_le_bytes()).put(at + 32, (1u128 << 100).to_le_bytes());
            }
            self.insert(bin_array(&key, n as i64), DLMM, 0, b.0, false);
        }
        self.insert(key, DLMM, 0, p.0, false);
        self.insert(oracle, DLMM, 0, o.0, false);
        self.insert_token(vaults[0], x, key, self.worth(x, 20_000_000.0));
        self.insert_token(vaults[1], y, key, self.worth(y, 20_000_000.0));
        self.pools.push(Pool { kind: Kind::Dlmm(step), key, mints: [x, y], vaults, aux: oracle, observation: Pubkey::default() });
    }

    /// The accounts every trade on a bonding curve names, as they were on mainnet.
    fn pump_globals(&mut self) {
        for name in ["global", "fee_config", "volume", "fee_recipient", "buyback"] {
            let (key, owner, lamports, data) = self.reference(name);
            self.insert(key, owner, lamports, data, false);
        }
    }

    pub fn pump_global(&self, name: &str) -> Pubkey {
        self.reference(name).0
    }

    fn curve(&mut self, mint: usize) {
        let k = self.mints[mint].key;
        let key = pda(&[b"bonding-curve", k.as_ref()], &PUMP).0;
        let creator = Self::key(self.seed, "creator", mint).pubkey();
        let mut c = Layout(self.reference("curve").3);
        let real_sol = 40 * SOL;
        let sol = 30 * SOL + real_sol;
        let tokens = (1_073_000_000_000_000u128 * 30 * SOL as u128 / sol as u128) as u64;
        let real_tokens = tokens - 279_900_000_000_000;
        for (at, v) in [(8, tokens), (16, sol), (24, real_tokens), (32, real_sol), (40, 1_000_000_000_000_000)] {
            c.put(at, v.to_le_bytes());
        }
        c.put(49, creator).put(174, creator);
        self.insert(key, PUMP, real_sol, c.0, false);
        let vault = ata(&key, &self.mints[mint]);
        self.insert_token(vault, mint, key, real_tokens + 206_900_000_000_000);
        self.insert(pda(&[b"creator-vault", creator.as_ref()], &PUMP).0, system_program::id(), SOL, vec![], false);
        self.curves.push(Curve { mint, key, creator });
    }

    fn people(&mut self) {
        // older than any blockhash of the fixture, so every nonce can advance in the first slot
        let nonce_hash = solana_hash::Hash::new_from_array(sha(&[b"nonce", &self.seed.to_le_bytes()]));
        let everyone: Vec<(Pubkey, bool)> = self.traders.iter().map(|k| (k.pubkey(), true))
            .chain(self.churners.iter().map(|k| (k.pubkey(), false))).collect();
        for (who, wraps) in everyone {
            self.insert(who, system_program::id(), 20_000 * SOL, vec![], false);
            for m in 0..self.mints.len() {
                // a churner opens and closes its wrapped SOL account inside each transaction
                if m == 0 && !wraps {
                    continue;
                }
                let amount = if m >= 5 { 1_000_000_000_000 } else { self.worth(m, 4_000_000.0) };
                self.insert_token(ata(&who, &self.mints[m]), m, who, amount);
            }
        }
        let mut slab = Layout::new(64 * (1 + N_MAKERS * CELLS_PER_MAKER), "account:Slab");
        for m in 0..N_MAKERS {
            let maker = self.makers[m].pubkey();
            self.insert(maker, system_program::id(), 1_000 * SOL, vec![], false);
            for c in 0..CELLS_PER_MAKER {
                slab.put(64 * (1 + m * CELLS_PER_MAKER + c), maker);
            }
            for n in 0..NONCES_PER_MAKER {
                let mut d = vec![1, 0, 0, 0, 1, 0, 0, 0];
                d.extend(maker.as_ref());
                d.extend(solana_nonce::state::DurableNonce::from_blockhash(&nonce_hash).as_hash().as_ref());
                d.extend(5_000u64.to_le_bytes());
                self.insert(self.nonces[m * NONCES_PER_MAKER + n], system_program::id(), 0, d, false);
            }
        }
        self.insert(self.slab, self.router, 0, slab.0, false);
        self.insert(self.referral, system_program::id(), SOL, vec![], false);
    }

    /// Everything shared goes into lookup tables, as routers do it, so three legs fit a packet.
    fn lookup_tables(&mut self) {
        let mut shared: Vec<Pubkey> = vec![TOKEN, TOKEN22, MEMO, CPMM, WHIRL, DLMM, system_program::id(), self.referral];
        shared.extend(self.mints.iter().take(5).map(|m| m.key));
        shared.push(pda(&[b"vault_and_lp_mint_auth_seed"], &CPMM).0);
        shared.push(pda(&[b"__event_authority"], &DLMM).0);
        for p in &self.pools {
            shared.extend([p.key, p.vaults[0], p.vaults[1], p.aux]);
            let d = self.accounts[&p.key].data();
            match p.kind {
                Kind::Cpmm => shared.push(p.observation),
                Kind::Whirl(s) => {
                    let n = i32_at(d, 81).div_euclid(TICKS * s as i32);
                    shared.extend((n - ARRAYS..=n + ARRAYS).map(|n| tick_array(&p.key, n * TICKS * s as i32)));
                }
                Kind::Dlmm(_) => {
                    let n = i32_at(d, 76).div_euclid(BINS);
                    shared.extend((n - ARRAYS..=n + ARRAYS).map(|n| bin_array(&p.key, n as i64)));
                }
            }
        }
        for (i, part) in shared.chunks(240).enumerate() {
            let key = Self::key(self.seed, "table", i).pubkey();
            let mut d = vec![1, 0, 0, 0];
            d.extend(u64::MAX.to_le_bytes()); // never deactivated
            d.resize(56, 0);
            part.iter().for_each(|k| d.extend(k.as_ref()));
            self.insert(key, address_lookup_table::id(), 0, d, false);
            self.tables.push((key, part.to_vec()));
        }
    }
}

pub fn tick_array(pool: &Pubkey, start: i32) -> Pubkey {
    pda(&[b"tick_array", pool.as_ref(), start.to_string().as_bytes()], &WHIRL).0
}

pub fn bin_array(pool: &Pubkey, index: i64) -> Pubkey {
    pda(&[b"bin_array", pool.as_ref(), &index.to_le_bytes()], &DLMM).0
}

/// (1 + step / 10,000) ^ id with 64 fractional bits, rounded as the DLMM program rounds it.
fn bin_price(id: i32, step: u16) -> u128 {
    let one = 1u128 << 64;
    let (mut square, mut invert, mut r) = (one + ((step as u128) << 64) / 10_000, id < 0, one);
    if square >= one {
        square = u128::MAX / square;
        invert = !invert;
    }
    for bit in 0..19 {
        if id.unsigned_abs() >> bit & 1 != 0 {
            r = (r * square) >> 64;
        }
        square = (square * square) >> 64;
    }
    if invert { u128::MAX / r } else { r }
}

const fn rw(k: Pubkey) -> AccountMeta {
    AccountMeta { pubkey: k, is_signer: false, is_writable: true }
}
const fn ro(k: Pubkey) -> AccountMeta {
    AccountMeta { pubkey: k, is_signer: false, is_writable: false }
}

impl Pool {
    /// Reserves this pool trades against right now, in its own order. For the two venues with
    /// ranges they are the virtual ones around the current price.
    pub fn reserves(&self, data: &dyn Fn(&Pubkey) -> Vec<u8>) -> [f64; 2] {
        let d = data(&self.key);
        match self.kind {
            Kind::Cpmm => [0, 1].map(|n| {
                let fees = u64_at(&d, 341 + 8 * n) + u64_at(&d, 357 + 8 * n);
                (u64_at(&data(&self.vaults[n]), 64) - fees) as f64
            }),
            Kind::Whirl(_) => {
                let (l, s) = (u128_at(&d, 49) as f64, u128_at(&d, 65) as f64 / 2f64.powi(64));
                [l / s, l * s]
            }
            Kind::Dlmm(step) => {
                let p = (1.0 + step as f64 / 10_000.0).powi(i32_at(&d, 76));
                [1e15, 1e15 * p] // deep: only the price counts
            }
        }
    }

    pub fn fee(&self) -> f64 {
        match self.kind {
            Kind::Cpmm => 0.0025,
            Kind::Whirl(_) => 0.0004,
            Kind::Dlmm(step) => step as f64 * 2_000.0 * 10.0 / 1e9,
        }
    }

    pub fn swap(&self, w: &World, user: Pubkey, side: usize, amount: u64, min: u64, data: &dyn Fn(&Pubkey) -> Vec<u8>) -> Instruction {
        let m = self.mints.map(|i| &w.mints[i]);
        let mine = m.map(|m| ata(&user, m));
        let signer = AccountMeta { pubkey: user, is_signer: true, is_writable: true };
        let (i, o) = (side, 1 - side);
        let mut d = Vec::with_capacity(48);
        match self.kind {
            Kind::Cpmm => {
                d.extend(disc("global:swap_base_input"));
                d.extend(amount.to_le_bytes());
                d.extend(min.to_le_bytes());
                let accounts = vec![
                    signer, ro(pda(&[b"vault_and_lp_mint_auth_seed"], &CPMM).0), ro(self.aux), rw(self.key),
                    rw(mine[i]), rw(mine[o]), rw(self.vaults[i]), rw(self.vaults[o]),
                    ro(m[i].program), ro(m[o].program), ro(m[i].key), ro(m[o].key), rw(self.observation),
                ];
                Instruction { program_id: CPMM, accounts, data: d }
            }
            Kind::Whirl(spacing) => {
                let a_to_b = side == 0;
                let span = TICKS * spacing as i32;
                let tick = i32_at(&data(&self.key), 81) + if a_to_b { 0 } else { spacing as i32 };
                let n = tick.div_euclid(span);
                let arrays = [0, 1, 2].map(|k| rw(tick_array(&self.key, (if a_to_b { n - k } else { n + k }) * span)));
                let v2 = m.iter().any(|m| m.program == TOKEN22);
                d.extend(disc(if v2 { "global:swap_v2" } else { "global:swap" }));
                d.extend(amount.to_le_bytes());
                d.extend(min.to_le_bytes());
                d.extend([0; 16]); // no price limit
                d.extend([1, a_to_b as u8]);
                let mut accounts = if v2 {
                    d.push(0); // no remaining accounts
                    vec![
                        ro(m[0].program), ro(m[1].program), ro(MEMO), signer, rw(self.key), ro(m[0].key), ro(m[1].key),
                        rw(mine[0]), rw(self.vaults[0]), rw(mine[1]), rw(self.vaults[1]),
                    ]
                } else {
                    vec![ro(TOKEN), signer, rw(self.key), rw(mine[0]), rw(self.vaults[0]), rw(mine[1]), rw(self.vaults[1])]
                };
                accounts.extend(arrays);
                accounts.push(rw(self.aux));
                Instruction { program_id: WHIRL, accounts, data: d }
            }
            Kind::Dlmm(_) => {
                d.extend(disc("global:swap2"));
                d.extend(amount.to_le_bytes());
                d.extend(min.to_le_bytes());
                d.extend(0u32.to_le_bytes()); // no accounts for transfer hooks
                let n = i32_at(&data(&self.key), 76).div_euclid(BINS) as i64;
                let mut accounts = vec![
                    rw(self.key), ro(DLMM), rw(self.vaults[0]), rw(self.vaults[1]), rw(mine[i]), rw(mine[o]),
                    ro(m[0].key), ro(m[1].key), rw(self.aux), ro(DLMM), signer, ro(m[0].program), ro(m[1].program),
                    ro(MEMO), ro(pda(&[b"__event_authority"], &DLMM).0), ro(DLMM),
                ];
                accounts.extend([0, 1, 2].map(|k| rw(bin_array(&self.key, if side == 0 { n - k } else { n + k }))));
                Instruction { program_id: DLMM, accounts, data: d }
            }
        }
    }
}

impl Curve {
    pub fn trade(&self, w: &World, user: Pubkey, buy: bool, tokens: u64, limit: u64) -> Instruction {
        let m = &w.mints[self.mint];
        let signer = AccountMeta { pubkey: user, is_signer: true, is_writable: true };
        let creator = rw(pda(&[b"creator-vault", self.creator.as_ref()], &PUMP).0);
        let mut accounts = vec![
            ro(w.pump_global("global")), rw(w.pump_global("fee_recipient")), ro(m.key), rw(self.key),
            rw(ata(&self.key, m)), rw(ata(&user, m)), signer, ro(system_program::id()),
        ];
        let program = ro(m.program);
        accounts.extend(if buy { [program, creator] } else { [creator, program] });
        accounts.extend([ro(pda(&[b"__event_authority"], &PUMP).0), ro(PUMP)]);
        if buy {
            accounts.extend([ro(w.pump_global("volume")), rw(pda(&[b"user_volume_accumulator", user.as_ref()], &PUMP).0)]);
        }
        accounts.extend([
            ro(w.pump_global("fee_config")), ro(PUMP_FEES),
            ro(pda(&[b"bonding-curve-v2", m.key.as_ref()], &PUMP).0), rw(w.pump_global("buyback")),
        ]);
        let mut data = disc(if buy { "global:buy" } else { "global:sell" }).to_vec();
        data.extend(tokens.to_le_bytes());
        data.extend(limit.to_le_bytes());
        Instruction { program_id: PUMP, accounts, data }
    }
}

/// Sysvars that no transaction changes, taken into the fixture as the reference had them.
pub const FIXED_SYSVARS: [Pubkey; 2] = [sysvar::rent::id(), sysvar::epoch_schedule::id()];
