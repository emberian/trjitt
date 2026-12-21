//! Separate test ELF for signed self-invocation, depth, memory and rollback.
#![no_std]
use solana_define_syscall::definitions::*;

#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    // Two nonduplicates, a program with no data and a 40-byte PDA.
    let first = input.add(8);
    let second = first.add(96 + 10240);
    let data = second.add(88);
    let ix = second.add(96 + 10240 + 40 + 8);
    let remaining = *ix;
    let mode = *ix.add(1);
    if mode == 3 {
        *second.add(72) += 1;
        return 0;
    }
    if mode == 4 {
        *data = 42;
        return 0;
    }
    let height = sol_get_stack_height();
    if height != 1 && *second.add(1) == 0 {
        return 42;
    }
    let seed = *b"probe";
    let mut bump = 0u8;
    let mut address = [0u8; 32];
    let slices = [seed.as_ptr() as u64, 5, &bump as *const u8 as u64, 1];
    if height == 1 {
        if sol_try_find_program_address(
            slices.as_ptr().cast(),
            1,
            first.add(8),
            address.as_mut_ptr(),
            &mut bump,
        ) != 0
        {
            return 43;
        }
        let mut cmp = 1;
        sol_memcmp_(second.add(8), address.as_ptr(), 32, &mut cmp);
        if cmp != 0 {
            return 44;
        }
    }
    if remaining == 1 {
        *data = height as u8;
        sol_sha256(slices.as_ptr().cast(), 1, data.add(1));
        sol_memmove_(data.add(2), data.add(1), 32);
        return 0;
    }
    let info = |a: *mut u8, len| {
        [
            a.add(8) as u64,
            a.add(72) as u64,
            len,
            a.add(88) as u64,
            a.add(40) as u64,
            u64::MAX,
            (*a.add(1) as u64) | ((*a.add(2) as u64) << 8) | ((*a.add(3) as u64) << 16),
        ]
    };
    let infos = [info(first, 0), info(second, 40)];
    let metas = [first.add(8) as u64, 0, second.add(8) as u64, 257];
    let child = [remaining - 1, mode];
    let instruction = [
        first.add(8) as u64,
        metas.as_ptr() as u64,
        2,
        child.as_ptr() as u64,
        2,
    ];
    let seeds = [slices.as_ptr() as u64, 2];
    let rc = sol_invoke_signed_c(
        instruction.as_ptr().cast(),
        infos.as_ptr().cast(),
        2,
        seeds.as_ptr().cast(),
        (height == 1 && mode != 1) as u64,
    );
    if rc != 0 || *data != (remaining as u64 + height - 1) as u8 {
        return 45;
    }
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
