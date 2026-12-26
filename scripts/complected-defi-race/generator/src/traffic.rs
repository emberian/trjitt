// SPDX-License-Identifier: Apache-2.0
//! The transactions: six kinds of traffic of a price crash, mixed slot by slot. A transaction is
//! built from the state its sender would have seen, executed at once by the reference, and the
//! next one is built. What fails does so for the reasons it fails on mainnet.

use {
    crate::{
        Reference,
        world::*,
    },
    solana_compute_budget_interface::ComputeBudgetInstruction,
    solana_hash::Hash,
    solana_instruction::{AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::{AddressLookupTableAccount, VersionedMessage, v0},
    solana_pubkey::Pubkey,
    solana_sdk_ids::system_program,
    solana_signer::Signer,
    solana_system_interface::instruction as system,
    solana_transaction::versioned::VersionedTransaction,
    std::collections::HashMap,
};

pub const REGIMES: [&str; 6] = ["arbitrage", "hot pools", "shared slab", "payer bursts", "deep math", "account churn"];

/// Transactions of each kind in 100. A burst of 8 to 16 transactions counts as one draw.
const WEIGHTS: [u64; 6] = [20, 40, 12, 2, 16, 10];

type Leg = (usize, usize);

pub struct Traffic {
    pub world: World,
    rng: Rng,
    tables: Vec<AddressLookupTableAccount>,
    /// Ways from SOL back to SOL over two or three pools: (pool, side that goes in).
    cycles: Vec<Vec<Leg>>,
    /// Pools by popularity, the first most.
    by_heat: Vec<usize>,
    trader: usize,
    churner: usize,
    seq: u64,
    price: u64,
}

/// SOL falls by a tenth within 25 slots (ten seconds), wins back most of it, and falls again.
fn target_price(slot: u64) -> f64 {
    let t = (slot % 100) as f64;
    let drop = if t < 25.0 { t / 25.0 } else { (1.0 - (t - 25.0) / 60.0).max(0.2) };
    1.0 - 0.10 * drop
}

impl Traffic {
    pub fn new(world: World) -> Self {
        let mut cycles: Vec<Vec<Leg>> = vec![];
        let sides: Vec<Leg> = (0..world.pools.len()).flat_map(|p| [(p, 0), (p, 1)]).collect();
        let (from, to) = (|l: Leg| world.pools[l.0].mints[l.1], |l: Leg| world.pools[l.0].mints[1 - l.1]);
        for &a in sides.iter().filter(|&&l| from(l) == 0) {
            for &b in sides.iter().filter(|&&l| from(l) == to(a) && l.0 != a.0) {
                if to(b) == 0 {
                    cycles.push(vec![a, b]);
                    continue;
                }
                for &c in sides.iter().filter(|&&l| from(l) == to(b) && to(l) == 0 && l.0 != a.0 && l.0 != b.0) {
                    cycles.push(vec![a, b, c]);
                }
            }
        }
        let tables = world.tables.iter()
            .map(|(key, addresses)| AddressLookupTableAccount { key: *key, addresses: addresses.clone() }).collect();
        let rng = Rng(world.seed ^ 0x7AFF_1C);
        // Whirlpool SOL/USD first, then the constant product pool of the meme token, and so on.
        let by_heat = vec![1, 3, 0, 2, 4, 5, 6, 7, 10, 8, 9, 11];
        Self { world, rng, tables, cycles, by_heat, trader: 0, churner: 0, seq: 0, price: 0 }
    }

    /// Zipf with exponent one over the pools.
    fn hot_pool(&mut self) -> usize {
        let n = self.by_heat.len();
        let total: f64 = (1..=n).map(|i| 1.0 / i as f64).sum();
        let mut x = self.rng.next() as f64 / u64::MAX as f64 * total;
        for i in 0..n {
            x -= 1.0 / (i + 1) as f64;
            if x <= 0.0 {
                return self.by_heat[i];
            }
        }
        self.by_heat[0]
    }

    fn next_trader(&mut self) -> usize {
        self.trader = (self.trader + 1) % N_TRADERS;
        self.trader
    }

    fn budget(&mut self, units: u32) -> Vec<Instruction> {
        self.price += 1; // no two transactions are alike
        vec![
            ComputeBudgetInstruction::set_compute_unit_limit(units),
            ComputeBudgetInstruction::set_compute_unit_price(1_000 + self.price),
        ]
    }

    fn sign(&self, payer: &Keypair, ixs: &[Instruction], hash: Hash) -> VersionedTransaction {
        let m = v0::Message::try_compile(&payer.pubkey(), ixs, &self.tables, hash).expect("message");
        let m = if m.address_table_lookups.is_empty() {
            VersionedMessage::Legacy(solana_message::legacy::Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &hash))
        } else {
            VersionedMessage::V0(m)
        };
        VersionedTransaction::try_new(m, &[payer]).expect("signature")
    }

    fn quote(&self, legs: &[Leg], amount: u64, data: &dyn Fn(&Pubkey) -> Vec<u8>) -> f64 {
        let mut x = amount as f64;
        for &(p, side) in legs {
            let pool = &self.world.pools[p];
            let r = pool.reserves(data);
            let keep = |m: usize| 1.0 - self.world.mints[m].fee_bps as f64 / 10_000.0;
            let net = x * keep(pool.mints[side]) * (1.0 - pool.fee());
            x = r[1 - side] * net / (r[side] + net) * keep(pool.mints[1 - side]);
        }
        x
    }

    /// The router's instruction for these legs, with a look at the live reserves first if asked.
    fn route(&mut self, user: Pubkey, legs: &[Leg], amount: u64, min_out: u64, probe: Option<(u64, u8)>, data: &dyn Fn(&Pubkey) -> Vec<u8>) -> Instruction {
        let mut accounts: Vec<AccountMeta> = vec![];
        let mut at = |m: AccountMeta| -> u8 {
            let i = accounts.iter().position(|a| a.pubkey == m.pubkey).unwrap_or_else(|| {
                accounts.push(m.clone());
                accounts.len() - 1
            });
            accounts[i].is_writable |= m.is_writable;
            accounts[i].is_signer |= m.is_signer;
            i as u8
        };
        let mut body = vec![1, legs.len() as u8];
        body.extend(amount.to_le_bytes());
        body.extend(min_out.to_le_bytes());
        let mut pools = vec![];
        for &(p, side) in legs {
            let pool = &self.world.pools[p];
            let ix = pool.swap(&self.world, user, side, 0, 0, data);
            let program = at(AccountMeta::new_readonly(ix.program_id, false));
            let list: Vec<u8> = ix.accounts.into_iter().map(&mut at).collect();
            let out = at(AccountMeta::new(ata(&user, &self.world.mints[pool.mints[1 - side]]), false));
            body.extend([program, list.len() as u8, 8, out, ix.data.len() as u8]);
            body.extend(&list);
            body.extend(&ix.data);
            let mut find = |k: Pubkey| at(AccountMeta::new(k, false));
            pools.extend(match pool.kind {
                Kind::Cpmm => [0, find(pool.vaults[side]), find(pool.vaults[1 - side]), 0],
                Kind::Whirl(_) => [1, find(pool.key), find(pool.key), side as u8],
                Kind::Dlmm(_) => [2, find(pool.key), find(pool.key), side as u8],
            });
        }
        // One router transaction in three names a referral account that nothing ever looks at.
        if self.rng.chance(33) {
            at(AccountMeta::new(self.world.referral, false));
        }
        let data = match probe {
            None => body,
            Some((min_gain, steps)) => {
                let mut d = vec![2, legs.len() as u8, steps];
                d.extend((amount / 16).to_le_bytes());
                d.extend((amount * 2).to_le_bytes());
                d.extend(min_gain.to_le_bytes());
                d.extend(pools);
                d.extend(&body[1..]); // the probe is followed by the route without its own tag
                d
            }
        };
        Instruction { program_id: self.world.router, accounts, data }
    }

    /// One slot of traffic; stops once the reference has consumed `units`.
    pub fn slot(&mut self, r: &mut Reference, units: u64) {
        let hash = r.blockhash();
        // What a sender who last looked at the start of the slot believes.
        let mut stale: HashMap<Pubkey, Vec<u8>> = HashMap::new();
        for p in &self.world.pools {
            for k in [p.key, p.vaults[0], p.vaults[1]] {
                stale.insert(k, r.data(&k));
            }
        }
        let mut nonces = vec![0usize; N_MAKERS];
        while r.slot_units() < units {
            let mut draw = self.rng.next() % WEIGHTS.iter().sum::<u64>();
            let mut kind = 0;
            while draw >= WEIGHTS[kind] {
                draw -= WEIGHTS[kind];
                kind += 1;
            }
            match kind {
                0 => self.arbitrage(r, hash),
                1 => self.hot_pools(r, hash, &stale),
                2 => {
                    let maker = self.rng.below(N_MAKERS);
                    let ix = self.quote_cells(maker);
                    let mut ixs = self.budget(20_000);
                    ixs.push(ix);
                    r.execute(3, self.sign(&self.world.makers[maker], &ixs, hash));
                }
                3 => self.burst(r, hash, &mut nonces),
                4 => self.deep(r, hash),
                _ => self.churn(r, hash),
            }
        }
    }

    /// 1. Around a cycle of two or three venues in one transaction. Of three cycles the sender
    /// takes the best, and two in five insist on not losing anything.
    fn arbitrage(&mut self, r: &mut Reference, hash: Hash) {
        let t = self.next_trader();
        let user = self.world.traders[t].pubkey();
        let amount = self.rng.size(200_000_000, 12_800_000_000);
        let live = |k: &Pubkey| r.data(k);
        let mut best = (0.0, 0);
        for _ in 0..3 {
            let c = self.rng.below(self.cycles.len());
            let q = self.quote(&self.cycles[c], amount, &live);
            if q > best.0 {
                best = (q, c);
            }
        }
        let legs = self.cycles[best.1].clone();
        let min_out = if self.rng.chance(40) { amount } else { amount * 9 / 10 };
        let ix = self.route(user, &legs, amount, min_out, None, &live);
        let mut ixs = self.budget(200_000 + 200_000 * legs.len() as u32);
        ixs.push(ix);
        let tx = self.sign(&self.world.traders[t], &ixs, hash);
        r.execute(1, tx);
    }

    /// 2. Bots on the pools everybody watches. Four in five look at the live reserves of a pair of
    /// venues, find an edge or none, and lock pools and vaults for writing either way. The
    /// others swap directly, against a price from the start of the slot.
    fn hot_pools(&mut self, r: &mut Reference, hash: Hash, stale: &HashMap<Pubkey, Vec<u8>>) {
        let t = self.next_trader();
        let user = self.world.traders[t].pubkey();
        let hot = self.hot_pool();
        let live = |k: &Pubkey| r.data(k);
        let mut ixs = self.budget(500_000);
        if self.rng.chance(80) {
            let near: Vec<usize> = (0..self.cycles.len())
                .filter(|&c| self.cycles[c].len() == 2 && self.cycles[c].iter().any(|l| l.0 == hot)).collect();
            let amount = self.rng.size(100_000_000, 3_200_000_000);
            let legs = if near.is_empty() { self.cycles[self.rng.below(self.cycles.len())].clone() } else { self.cycles[near[self.rng.below(near.len())]].clone() };
            let steps = 8 + self.rng.below(25) as u8;
            // the route may keep nothing: whoever saw an edge takes the trade
            let ix = self.route(user, &legs, amount, amount * 98 / 100, Some((amount / 5_000, steps)), &live);
            ixs.push(ix);
        } else {
            // the side that takes the pool towards where the market goes
            let side = self.crash_side(hot, r);
            let amount = self.trade_size(self.world.pools[hot].mints[side], 6);
            let pool = &self.world.pools[hot];
            let seen = |k: &Pubkey| stale[k].clone();
            let slack = 1.0 - [10.0, 30.0, 100.0][self.rng.below(3)] / 10_000.0;
            let min = self.quote(&[(hot, side)], amount, &seen) * slack;
            ixs.push(pool.swap(&self.world, user, side, amount, min as u64, &live));
        }
        let tx = self.sign(&self.world.traders[t], &ixs, hash);
        r.execute(2, tx);
    }

    /// The side to sell into a pool so that its price follows the crash.
    fn crash_side(&mut self, p: usize, r: &Reference) -> usize {
        let pool = &self.world.pools[p];
        let v = pool.reserves(&|k| r.data(k));
        let usd = |m: usize| {
            let m = &self.world.mints[m];
            m.usd * if m.key == WSOL { target_price(r.slot()) } else { 1.0 } / 10f64.powi(m.decimals as i32)
        };
        let fair = usd(pool.mints[0]) / usd(pool.mints[1]);
        let now = v[1] / v[0];
        // some trade against it, whatever the price
        if (now > fair) ^ (self.rng.chance(15)) { 0 } else { 1 }
    }

    /// Between about ten dollars and `10 * 2^doublings`.
    fn trade_size(&mut self, mint: usize, doublings: u32) -> u64 {
        let m = &self.world.mints[mint];
        let unit = (10.0 / m.usd * 10f64.powi(m.decimals as i32)) as u64;
        self.rng.size(unit, unit << doublings)
    }

    /// 3. A maker moves some of its own quotes in the slab that all makers share.
    fn quote_cells(&mut self, maker: usize) -> Instruction {
        let n = 2 + self.rng.below(7);
        let first = maker * CELLS_PER_MAKER + self.rng.below(CELLS_PER_MAKER - n);
        self.seq += 1;
        // one update in twenty is late and finds newer cells
        let seq = if self.rng.chance(5) { 1 } else { self.seq + 1 };
        let mut data = vec![3, n as u8];
        data.extend((first as u16).to_le_bytes());
        data.extend(seq.to_le_bytes());
        for _ in 0..n {
            data.extend((200_000_000 + self.rng.next() % 1_000_000).to_le_bytes());
            data.extend(self.rng.size(1 << 20, 1 << 36).to_le_bytes());
        }
        let accounts = vec![
            AccountMeta::new(self.world.slab, false),
            AccountMeta::new(self.world.makers[maker].pubkey(), true),
        ];
        Instruction { program_id: self.world.router, accounts, data }
    }

    /// 4. Eight to sixteen transactions of one fee payer back to back. A nonce account advances
    /// once per block, so a maker with several uses each of them once and then a blockhash.
    fn burst(&mut self, r: &mut Reference, hash: Hash, used: &mut [usize]) {
        let maker = self.rng.below(N_MAKERS);
        let who = self.world.makers[maker].pubkey();
        for _ in 0..8 + self.rng.below(9) {
            let mut ixs = vec![];
            let mut lifetime = hash;
            if used[maker] < NONCES_PER_MAKER {
                let nonce = self.world.nonces[maker * NONCES_PER_MAKER + used[maker]];
                used[maker] += 1;
                lifetime = Hash::new_from_array(r.data(&nonce)[40..72].try_into().unwrap());
                ixs.push(system::advance_nonce_account(&nonce, &who));
            }
            ixs.extend(self.budget(30_000));
            if self.rng.chance(30) {
                let to = self.world.traders[self.rng.below(N_TRADERS)].pubkey();
                ixs.push(system::transfer(&who, &to, 1_000 + self.rng.next() % 1_000_000));
            } else {
                ixs.push(self.quote_cells(maker));
            }
            r.execute(4, self.sign(&self.world.makers[maker], &ixs, lifetime));
        }
    }

    /// 5. Trades that cross many ticks or bins, and trades on bonding curves.
    fn deep(&mut self, r: &mut Reference, hash: Hash) {
        let t = self.next_trader();
        let user = self.world.traders[t].pubkey();
        let mut ixs = self.budget(1_000_000);
        if self.rng.chance(50) {
            let c = self.rng.below(self.world.curves.len());
            let curve = &self.world.curves[c];
            let real_sol = u64_at(&r.data(&curve.key), 32);
            // a curve that fills up would leave for a pool, one that empties has nothing to pay
            let buy = if real_sol > 60_000_000_000 { false } else { real_sol < 20_000_000_000 || self.rng.chance(50) };
            let tokens = self.rng.size(10_000_000_000, 5_000_000_000_000).min(900_000_000_000);
            ixs.push(self.world.curves[c].trade(&self.world, user, buy, tokens, if buy { 4_000_000_000 } else { 0 }));
        } else {
            let ranged = [1, 2, 4, 5, 7, 8, 10, 11];
            let p = ranged[self.rng.below(ranged.len())];
            let side = self.crash_side(p, r);
            let amount = self.trade_size(self.world.pools[p].mints[side], 11);
            let live = |k: &Pubkey| r.data(k);
            ixs.push(self.world.pools[p].swap(&self.world, user, side, amount, 0, &live));
        }
        let tx = self.sign(&self.world.traders[t], &ixs, hash);
        r.execute(5, tx);
    }

    /// 6. Open a wrapped SOL account, trade out of it, close it: the rent goes and comes back.
    fn churn(&mut self, r: &mut Reference, hash: Hash) {
        self.churner = (self.churner + 1) % N_CHURNERS;
        let user = self.world.churners[self.churner].pubkey();
        let sol = &self.world.mints[0];
        let wrapped = ata(&user, sol);
        let amount = self.rng.size(50_000_000, 1_600_000_000);
        let pools: Vec<Leg> = self.world.pools.iter().enumerate()
            .filter_map(|(i, p)| p.mints.iter().position(|&m| m == 0).map(|s| (i, s))).collect();
        let (p, side) = pools[self.rng.below(pools.len())];
        let mut ixs = self.budget(400_000);
        ixs.push(Instruction {
            program_id: ATA,
            accounts: vec![
                AccountMeta::new(user, true), AccountMeta::new(wrapped, false), AccountMeta::new_readonly(user, false),
                AccountMeta::new_readonly(WSOL, false), AccountMeta::new_readonly(system_program::id(), false),
                AccountMeta::new_readonly(TOKEN, false),
            ],
            data: vec![1], // create if absent
        });
        ixs.push(system::transfer(&user, &wrapped, amount));
        ixs.push(Instruction { program_id: TOKEN, accounts: vec![AccountMeta::new(wrapped, false)], data: vec![17] });
        // one in ten asks for more than any pool gives, and everything above is undone
        let min = if self.rng.chance(10) { u64::MAX } else { 0 };
        let live = |k: &Pubkey| r.data(k);
        ixs.push(self.world.pools[p].swap(&self.world, user, side, amount, min, &live));
        ixs.push(Instruction {
            program_id: TOKEN,
            accounts: vec![AccountMeta::new(wrapped, false), AccountMeta::new(user, false), AccountMeta::new_readonly(user, true)],
            data: vec![9],
        });
        let tx = self.sign(&self.world.churners[self.churner], &ixs, hash);
        r.execute(6, tx);
    }
}
