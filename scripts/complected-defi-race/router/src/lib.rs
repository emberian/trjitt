// SPDX-License-Identifier: Apache-2.0
//! The one program of this benchmark that is not a deployed mainnet program: a small router
//! that chains swaps of any venue through CPI, an arbitrage bot that reads live reserves and
//! gives up when there is no edge, and a slab in which every maker writes only its own cells.
//!
//! It has no dependencies. All instruction data is little endian.
//!
//! ```text
//! ROUTE  1, n_legs u8, amount_in u64, min_out u64, leg*
//! PROBE  2, n_pools u8, steps u8, lo u64, hi u64, min_gain u64, pool*, ROUTE
//!          pool = kind u8, a u8, b u8, flip u8
//! QUOTE  3, n_cells u8, first u16, seq u64, (price u64, size u64)*
//! leg  = program u8, n_accounts u8, amount_at u8, out u8, data_len u8, accounts, data
//! ```
//!
//! A leg spends what the leg before it brought in: the change of token account `out`. The last
//! leg has to bring in `min_out`. `out`, `program` and `accounts` are positions among the
//! instruction's accounts, which carry the signer and writable flags of the inner instructions.
#![no_std]

use core::ptr::{read_unaligned, write_unaligned};

const ERR_DATA: u64 = 6000;
const ERR_SLIPPAGE: u64 = 6001;
const ERR_STALE_QUOTE: u64 = 6003;
const ERR_NO_EDGE: u64 = 6004;
const ERR_NOT_MAKER: u64 = 6005;
const HEAP: u64 = 0x3_0000_0000;
const MAX_ACCOUNTS: usize = 96;
const ACCOUNTS: *mut Account = HEAP as *mut Account; // 96 * 56 = 5,376 bytes
const METAS: *mut Meta = (HEAP + 0x1800) as *mut Meta; // 96 * 16 = 1,536 bytes
const DATA: *mut u8 = (HEAP + 0x2000) as *mut u8;
const SNAPSHOT: *mut u8 = (HEAP + 0x3000) as *mut u8; // 4 * 1,024 bytes

#[repr(C)]
#[derive(Clone, Copy)]
struct Account {
    key: u64,
    lamports: u64,
    len: u64,
    data: u64,
    owner: u64,
    rent_epoch: u64,
    signer: u8,
    writable: u8,
    executable: u8,
    pad: [u8; 5],
}

#[repr(C)]
struct Meta {
    key: u64,
    writable: u8,
    signer: u8,
    pad: [u8; 6],
}

#[repr(C)]
struct Instruction {
    program: u64,
    metas: u64,
    n_metas: u64,
    data: u64,
    len: u64,
}

extern "C" {
    fn sol_invoke_signed_c(ix: *const Instruction, infos: *const Account, n: u64, seeds: *const u8, n_seeds: u64) -> u64;
    fn sol_memcpy_(to: *mut u8, from: *const u8, n: u64);
    fn abort() -> !;
}

#[cfg(target_os = "solana")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe { abort() }
}

/// Instruction data, read front to back.
struct Reader {
    at: *const u8,
    end: *const u8,
}

impl Reader {
    unsafe fn take(&mut self, n: usize) -> Result<*const u8, u64> {
        if (self.end as usize) - (self.at as usize) < n {
            return Err(ERR_DATA);
        }
        let p = self.at;
        self.at = p.add(n);
        Ok(p)
    }
    unsafe fn u8(&mut self) -> Result<u8, u64> {
        Ok(*self.take(1)?)
    }
    unsafe fn u64(&mut self) -> Result<u64, u64> {
        Ok(read_unaligned(self.take(8)? as *const u64))
    }
}

unsafe fn account(i: u8, n: usize) -> Result<&'static Account, u64> {
    if i as usize >= n { Err(ERR_DATA) } else { Ok(&*ACCOUNTS.add(i as usize)) }
}

unsafe fn word(a: &Account, at: u64) -> Result<u64, u64> {
    if a.len < at + 8 { Err(ERR_DATA) } else { Ok(read_unaligned((a.data + at) as *const u64)) }
}

/// The balance of a token account of either token program.
unsafe fn balance(a: &Account) -> Result<u64, u64> {
    word(a, 64)
}

unsafe fn route(r: &mut Reader, n: usize, best: Option<u64>) -> Result<(), u64> {
    let legs = r.u8()?;
    let mut amount = r.u64()?;
    let mut min_out = r.u64()?;
    if let Some(size) = best {
        // the bot asks for its stake back and the gain it saw is its own affair
        min_out = (min_out as u128 * size as u128 / (amount as u128).max(1)) as u64;
        amount = size;
    }
    for _ in 0..legs {
        let program = account(r.u8()?, n)?;
        let n_metas = r.u8()? as usize;
        let amount_at = r.u8()? as usize;
        let out = account(r.u8()?, n)?;
        let len = r.u8()? as usize;
        let list = r.take(n_metas)?;
        let data = r.take(len)?;
        if n_metas > MAX_ACCOUNTS || amount_at + 8 > len {
            return Err(ERR_DATA);
        }
        for i in 0..n_metas {
            let a = account(*list.add(i), n)?;
            METAS.add(i).write(Meta { key: a.key, writable: a.writable, signer: a.signer, pad: [0; 6] });
        }
        sol_memcpy_(DATA, data, len as u64);
        write_unaligned(DATA.add(amount_at) as *mut u64, amount);
        let before = balance(out)?;
        let ix = Instruction { program: program.key, metas: METAS as u64, n_metas: n_metas as u64, data: DATA as u64, len: len as u64 };
        let rc = sol_invoke_signed_c(&ix, ACCOUNTS, n as u64, core::ptr::null(), 0);
        if rc != 0 {
            return Err(rc);
        }
        amount = balance(out)?.wrapping_sub(before);
    }
    if amount < min_out { Err(ERR_SLIPPAGE) } else { Ok(()) }
}

/// `a * b / 2^64` for factors below 2^96.
fn mul_q64(a: u128, b: u128) -> u128 {
    (a >> 32) * (b >> 32)
}

/// Virtual reserves (in, out) of a pool as it is now.
unsafe fn reserves(kind: u8, a: &Account, b: &Account, flip: u8, snapshot: *mut u8) -> Result<(u128, u128), u64> {
    let (x, y) = match kind {
        // constant product: the balances of two vaults
        0 => (balance(a)? as u128, balance(b)? as u128),
        // Orca Whirlpool: liquidity and square root price of the tick it stands in
        1 => {
            if a.len < 653 {
                return Err(ERR_DATA);
            }
            sol_memcpy_(snapshot, a.data as *const u8, 653);
            let l = read_unaligned(snapshot.add(49) as *const u128);
            let s = read_unaligned(snapshot.add(65) as *const u128);
            if s >> 32 == 0 || l >> 64 != 0 {
                return Err(ERR_DATA);
            }
            ((l << 64) / s, mul_q64(l << 32, s) >> 32)
        }
        // Meteora DLMM: the price of the active bin, (1 + step / 10,000) ^ id, and deep reserves
        2 => {
            if a.len < 904 {
                return Err(ERR_DATA);
            }
            sol_memcpy_(snapshot, a.data as *const u8, 904);
            let id = read_unaligned(snapshot.add(76) as *const i32);
            let step = read_unaligned(snapshot.add(80) as *const u16);
            let one = 1u128 << 64;
            let mut base = one + ((step as u128) << 64) / 10_000;
            let mut e = id.unsigned_abs();
            let mut p = one;
            while e != 0 {
                if e & 1 != 0 {
                    p = mul_q64(p, base);
                }
                base = mul_q64(base, base);
                e >>= 1;
                if (p | base) >> 96 != 0 {
                    return Err(ERR_DATA);
                }
            }
            // of a price below one take the inverse on the other side: it keeps the digits
            let deep = 1u128 << 50;
            if id < 0 { ((deep * (p >> 32)) >> 32, deep) } else { (deep, (deep * (p >> 32)) >> 32) }
        }
        _ => return Err(ERR_DATA),
    };
    Ok(if flip == 0 { (x, y) } else { (y, x) })
}

/// Try `steps` sizes between `lo` and `hi` around the cycle of pools; the best one if it gains enough.
unsafe fn probe(r: &mut Reader, n: usize) -> Result<u64, u64> {
    let pools = r.u8()? as usize;
    let steps = r.u8()?.max(1) as u64;
    let (lo, hi, min_gain) = (r.u64()?, r.u64()?, r.u64()?);
    if pools == 0 || pools > 4 || hi < lo {
        return Err(ERR_DATA);
    }
    let mut pool = [(0u128, 0u128); 4];
    for (i, slot) in pool.iter_mut().enumerate().take(pools) {
        let (kind, a, b, flip) = (r.u8()?, r.u8()?, r.u8()?, r.u8()?);
        *slot = reserves(kind, account(a, n)?, account(b, n)?, flip, SNAPSHOT.add(1024 * i))?;
    }
    let (mut best, mut size) = (0u64, 0u64);
    for i in 0..steps {
        let stake = lo + (hi - lo) / steps * i;
        let mut amount = stake as u128;
        for &(x, y) in &pool[..pools] {
            let net = amount * 9_988;
            amount = y * net / (x * 10_000 + net).max(1);
        }
        let gain = (amount as u64).saturating_sub(stake);
        if gain > best {
            best = gain;
            size = stake;
        }
    }
    if best < min_gain.max(1) { Err(ERR_NO_EDGE) } else { Ok(size) }
}

/// A slab is a header of 64 bytes and cells of 64 bytes: maker (32), seq, price, size, checksum.
/// Nobody writes the header, so makers of different cells share the account and no byte of it.
unsafe fn quote(r: &mut Reader, n: usize) -> Result<(), u64> {
    let slab = account(0, n)?;
    let maker = account(1, n)?;
    if maker.signer == 0 {
        return Err(ERR_NOT_MAKER);
    }
    let cells = r.u8()? as u64;
    let first = read_unaligned(r.take(2)? as *const u16) as u64;
    let seq = r.u64()?;
    if slab.len < 64 * (1 + first + cells) {
        return Err(ERR_DATA);
    }
    for i in 0..cells {
        let (price, size) = (r.u64()?, r.u64()?);
        let cell = (slab.data + 64 * (1 + first + i)) as *mut u64;
        let key = maker.key as *const u64;
        let mut tag = 0;
        for w in 0..4 {
            tag |= *cell.add(w) ^ *key.add(w);
        }
        if tag != 0 {
            return Err(ERR_NOT_MAKER);
        }
        if *cell.add(4) >= seq {
            return Err(ERR_STALE_QUOTE);
        }
        *cell.add(4) = seq;
        *cell.add(5) = price;
        *cell.add(6) = size;
        *cell.add(7) = seq ^ price.rotate_left(17) ^ size.rotate_left(41);
    }
    Ok(())
}

unsafe fn run(input: *mut u8) -> Result<(), u64> {
    let n = read_unaligned(input as *const u64) as usize;
    if n > MAX_ACCOUNTS {
        return Err(ERR_DATA);
    }
    let mut p = input.add(8);
    for i in 0..n {
        if *p != 0xff {
            *ACCOUNTS.add(i) = *ACCOUNTS.add(*p as usize);
            p = p.add(8);
            continue;
        }
        let len = read_unaligned(p.add(80) as *const u64);
        let data = p.add(88);
        let end = (data as usize + len as usize + 10_240 + 7) & !7;
        ACCOUNTS.add(i).write(Account {
            key: p.add(8) as u64,
            lamports: p.add(72) as u64,
            len,
            data: data as u64,
            owner: p.add(40) as u64,
            rent_epoch: read_unaligned(end as *const u64),
            signer: *p.add(1),
            writable: *p.add(2),
            executable: *p.add(3),
            pad: [0; 5],
        });
        p = (end + 8) as *mut u8;
    }
    let len = read_unaligned(p as *const u64) as usize;
    let mut r = Reader { at: p.add(8), end: p.add(8 + len) };
    match r.u8()? {
        1 => route(&mut r, n, None),
        2 => {
            let size = probe(&mut r, n)?;
            route(&mut r, n, Some(size))
        }
        3 => quote(&mut r, n),
        _ => Err(ERR_DATA),
    }
}

/// # Safety
/// Called by the loader with the serialized accounts and instruction data.
#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    match run(input) {
        Ok(()) => 0,
        Err(e) => e,
    }
}
