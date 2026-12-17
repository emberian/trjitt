//! WETH9's `transfer` over three Solana accounts, reading the runtime's
//! serialized input at the fixed offsets documented in
//! `Trjitt/Compile/WethTransfer.lean`. Return codes 1..10 are that module's.
#![no_std]

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

const SIGNER0: usize = 9;
const KEY0: usize = 16;
const LEN0: usize = 88;
const DUP1: usize = 10344;
const LEN1: usize = 10424;
const DATA1: usize = 10432;
const DUP2: usize = 20744;
const LEN2: usize = 20824;
const DATA2: usize = 20832;
const IX_LEN: usize = 31144;
const WAD: usize = 31152;

#[inline(always)]
unsafe fn rd64(p: *const u8, off: usize) -> u64 {
    core::ptr::read_unaligned(p.add(off) as *const u64)
}

#[inline(always)]
unsafe fn limbs(p: *const u8, off: usize) -> [u64; 4] {
    [rd64(p, off), rd64(p, off + 8), rd64(p, off + 16), rd64(p, off + 24)]
}

#[inline(always)]
unsafe fn put(p: *mut u8, off: usize, v: [u64; 4]) {
    let mut i = 0;
    while i < 4 {
        core::ptr::write_unaligned(p.add(off + 8 * i) as *mut u64, v[i]);
        i += 1;
    }
}

/// # Safety
/// `input` is the buffer the runtime passes to a program's entrypoint.
#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    if rd64(input, 0) != 3 {
        return 1;
    }
    if *input.add(SIGNER0) == 0 {
        return 2;
    }
    if rd64(input, LEN0) != 0 {
        return 3;
    }
    if *input.add(DUP1) != 255 {
        return 4;
    }
    if rd64(input, LEN1) != 64 {
        return 5;
    }
    if *input.add(DUP2) != 255 {
        return 6;
    }
    if rd64(input, LEN2) != 64 {
        return 7;
    }
    if rd64(input, IX_LEN) != 32 {
        return 8;
    }
    if limbs(input, KEY0) != limbs(input, DATA1) {
        return 9;
    }
    let src = limbs(input, DATA1 + 32);
    let wad = limbs(input, WAD);
    let mut diff = [0u64; 4];
    let mut borrow = false;
    let mut i = 0;
    while i < 4 {
        let (d, b1) = src[i].overflowing_sub(wad[i]);
        let (d, b2) = d.overflowing_sub(borrow as u64);
        diff[i] = d;
        borrow = b1 | b2;
        i += 1;
    }
    if borrow {
        return 10;
    }
    put(input, DATA1 + 32, diff);
    let dst = limbs(input, DATA2 + 32);
    let mut sum = [0u64; 4];
    let mut carry = false;
    let mut i = 0;
    while i < 4 {
        let (s, c1) = dst[i].overflowing_add(wad[i]);
        let (s, c2) = s.overflowing_add(carry as u64);
        sum[i] = s;
        carry = c1 | c2;
        i += 1;
    }
    put(input, DATA2 + 32, sum);
    0
}
