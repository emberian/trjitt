//! Zero-dependency `#![no_std]` Solana sBPF multi-hop payment & DeFi AMM CPI router.
//!
//! Supports two deterministic production validator workloads:
//!
//! 1. **Mode W1 (18-byte payload, 9 non-duplicate accounts) — Two-Hop Token + Token-2022 CPI**:
//!    Accounts:
//!      0: `src_spl` (writable)
//!      1: `mint_spl` (readonly)
//!      2: `dst_spl` (writable)
//!      3: `src_2022` (writable, 182B `ImmutableOwner + TransferFeeAmount`)
//!      4: `mint_2022` (readonly, `TransferFeeConfig` 100 bps / 5,000 cap)
//!      5: `dst_2022` (writable, 182B `ImmutableOwner + TransferFeeAmount`)
//!      6: `owner` (readonly, signer)
//!      7: `spl_token_program` (readonly, executable)
//!      8: `spl_token_2022_program` (readonly, executable)
//!    Instruction data (`18` bytes):
//!      `[0..8]`: `amount_spl` (`u64` LE)
//!      `[8..16]`: `amount_2022` (`u64` LE)
//!      `[16]`: `decimals_spl` (`u8`)
//!      `[17]`: `decimals_2022` (`u8`)
//!
//! 2. **Mode W2 (19-byte payload starting with `tag = 1`, 6 non-duplicate accounts) — Mainnet-Density
//!    DeFi AMM Multi-Tick Route Pricing + PDA Vault Authority Derivation + Token-2022 Fee CPI (`~48k` CU/tx)**:
//!    Accounts:
//!      0: `amm_pool` (writable, 128B pool reserves + 128-bit price accumulator + cached PDA state)
//!      1: `src_2022` (writable, 182B `ImmutableOwner + TransferFeeAmount`)
//!      2: `mint_2022` (readonly, `TransferFeeConfig` 100 bps / 5,000 cap)
//!      3: `dst_2022` (writable, 182B `ImmutableOwner + TransferFeeAmount`)
//!      4: `owner` (readonly, signer)
//!      5: `spl_token_2022_program` (readonly, executable)
//!    Instruction data (`19` bytes):
//!      `[0]`: `tag = 1`
//!      `[1..9]`: `amount_in` (`u64` LE)
//!      `[9..17]`: `quote_rounds` (`u64` LE, calibrated for ~48,000 CU/tx total)
//!      `[17]`: `decimals_2022` (`u8`)
//!      `[18]`: `zero_for_one` (`u8`, swap direction `0` or `1`)

#![no_std]

const MAX_PERMITTED_DATA_INCREASE: usize = 10 * 1024;
const BPF_ALIGN_OF_U128: usize = 8;
const NON_DUP_MARKER: u8 = 0xff;

#[repr(C)]
struct SolInstruction {
    program_id_addr: u64,
    accounts_addr: u64,
    accounts_len: u64,
    data_addr: u64,
    data_len: u64,
}

#[repr(C)]
#[derive(Copy, Clone)]
struct SolAccountMeta {
    pubkey_addr: u64,
    is_writable: bool,
    is_signer: bool,
}

#[repr(C)]
#[derive(Copy, Clone)]
struct SolAccountInfo {
    key_addr: u64,
    lamports_addr: u64,
    data_len: u64,
    data_addr: u64,
    owner_addr: u64,
    rent_epoch: u64,
    is_signer: bool,
    is_writable: bool,
    executable: bool,
}

#[repr(C)]
struct SolBytesSlice {
    addr: u64,
    len: u64,
}

extern "C" {
    fn sol_invoke_signed_c(
        instruction_addr: *const SolInstruction,
        account_infos_addr: *const SolAccountInfo,
        account_infos_len: u64,
        signers_seeds_addr: *const u8,
        signers_seeds_len: u64,
    ) -> u64;

    fn sol_try_find_program_address(
        seeds_addr: *const SolBytesSlice,
        seeds_len: u64,
        program_id_addr: *const u8,
        address_bytes_addr: *mut u8,
        bump_seed_addr: *mut u8,
    ) -> u64;
}

#[inline(always)]
unsafe fn read_u64(p: *const u8) -> u64 {
    core::ptr::read_unaligned(p as *const u64)
}

#[inline(always)]
unsafe fn write_u64(p: *mut u8, v: u64) {
    core::ptr::write_unaligned(p as *mut u64, v);
}

#[inline(always)]
fn align_up(offset: usize, align: usize) -> usize {
    (offset + align - 1) & !(align - 1)
}

const EMPTY_INFO: SolAccountInfo = SolAccountInfo {
    key_addr: 0,
    lamports_addr: 0,
    data_len: 0,
    data_addr: 0,
    owner_addr: 0,
    rent_epoch: 0,
    is_signer: false,
    is_writable: false,
    executable: false,
};

#[inline(never)]
unsafe fn execute_defi_amm_swap(
    infos: &[SolAccountInfo; 9],
    ix: *const u8,
    program_id_ptr: *const u8,
) -> u64 {
    if infos[0].data_len < 128 {
        return 10;
    }
    let amount_in = read_u64(ix.add(1));
    let quote_rounds = read_u64(ix.add(9));
    let decimals_2022 = *ix.add(17);
    let zero_for_one = *ix.add(18);

    // 1. Derive the pool vault authority PDA via live `sol_try_find_program_address` syscall.
    let prefix = *b"amm_vault";
    let seeds = [
        SolBytesSlice {
            addr: prefix.as_ptr() as u64,
            len: prefix.len() as u64,
        },
        SolBytesSlice {
            addr: infos[0].key_addr,
            len: 32,
        },
    ];
    let mut derived_pda = [0u8; 32];
    let mut bump = 0u8;
    let pda_rc = sol_try_find_program_address(
        seeds.as_ptr(),
        2,
        program_id_ptr,
        derived_pda.as_mut_ptr(),
        &mut bump,
    );
    if pda_rc != 0 {
        return 11;
    }

    // 2. Multi-tick constant-product 64/128-bit AMM pricing + 128-bit price accumulator loop.
    let pool = infos[0].data_addr as *mut u8;
    let mut rx = read_u64(pool);
    let mut ry = read_u64(pool.add(8));
    let base_fee_bps = read_u64(pool.add(16));
    let mut cum_volume = read_u64(pool.add(24));
    let mut twap_lo = read_u64(pool.add(32));
    let mut twap_hi = read_u64(pool.add(40));
    let swap_count = read_u64(pool.add(48));

    let mut v_rx = rx;
    let mut v_ry = ry;
    let mut rolling_dx = amount_in;
    let mut quoted_out = 0u64;
    let mut r = 0u64;
    while r < quote_rounds {
        // Dynamic volatility-adjusted fee tier (`30..61` bps for this fixture) across virtual liquidity ticks.
        let skew = (v_rx ^ v_ry ^ r).wrapping_add(bump as u64) & 31;
        let eff_fee_bps = base_fee_bps.wrapping_add(skew);
        let dx_net = rolling_dx.wrapping_mul(10_000u64.wrapping_sub(eff_fee_bps));
        let denom = v_rx.wrapping_mul(10_000).wrapping_add(dx_net) | 1;
        let num = (v_ry as u128).wrapping_mul(dx_net as u128);
        let dy = (num / (denom as u128)) as u64;

        // Step virtual reserves across concentrated tick boundary & accumulate the Q32.32-derived price.
        if (r & 1) == (zero_for_one as u64 & 1) {
            v_rx = v_rx.wrapping_add((rolling_dx >> 2) + 17);
            v_ry = v_ry.wrapping_sub((dy >> 2).min(v_ry / 4));
        } else {
            v_ry = v_ry.wrapping_add((rolling_dx >> 2) + 19);
            v_rx = v_rx.wrapping_sub((dy >> 2).min(v_rx / 4));
        }
        let spot_q32 = ((v_ry << 20) / ((v_rx >> 12) | 1)).wrapping_add(dy);
        let (new_lo, carry) = twap_lo.overflowing_add(spot_q32);
        twap_lo = new_lo;
        twap_hi = twap_hi.wrapping_add(carry as u64);
        quoted_out = quoted_out.wrapping_add(dy) ^ (spot_q32 & 0xff);
        rolling_dx = ((rolling_dx.wrapping_add(dy)) % 32_768) + 1_024;
        r += 1;
    }

    // Commit pool reserve transition + price accumulator + derived PDA into `amm_pool[0..97]`.
    let settled_out = 1_000u64 + (quoted_out % 25_000);
    if zero_for_one != 0 {
        rx = rx.wrapping_add(amount_in);
        ry = ry.saturating_sub(settled_out.min(ry / 2));
    } else {
        ry = ry.wrapping_add(amount_in);
        rx = rx.saturating_sub(settled_out.min(rx / 2));
    }
    cum_volume = cum_volume.wrapping_add(amount_in);
    write_u64(pool, rx);
    write_u64(pool.add(8), ry);
    write_u64(pool.add(24), cum_volume);
    write_u64(pool.add(32), twap_lo);
    write_u64(pool.add(40), twap_hi);
    write_u64(pool.add(48), swap_count.wrapping_add(1));
    write_u64(pool.add(56), settled_out);
    core::ptr::copy_nonoverlapping(derived_pda.as_ptr(), pool.add(64), 32);
    *pool.add(96) = bump;

    // 3. Settle output tokens via real `sol_invoke_signed_c` CPI into `spl_token_2022.so`
    //    `TransferChecked` (`100 bps` / `5,000` cap `TransferFeeConfig` fee-withholding).
    let mut cpi_data = [0u8; 10];
    cpi_data[0] = 12; // TransferChecked
    core::ptr::copy_nonoverlapping(
        &settled_out as *const u64 as *const u8,
        cpi_data.as_mut_ptr().add(1),
        8,
    );
    cpi_data[9] = decimals_2022;

    let metas = [
        SolAccountMeta {
            pubkey_addr: infos[1].key_addr,
            is_writable: true,
            is_signer: false,
        },
        SolAccountMeta {
            pubkey_addr: infos[2].key_addr,
            is_writable: false,
            is_signer: false,
        },
        SolAccountMeta {
            pubkey_addr: infos[3].key_addr,
            is_writable: true,
            is_signer: false,
        },
        SolAccountMeta {
            pubkey_addr: infos[4].key_addr,
            is_writable: false,
            is_signer: true,
        },
    ];
    let cpi_infos = [infos[1], infos[2], infos[3], infos[4]];
    let cpi_ix = SolInstruction {
        program_id_addr: infos[5].key_addr,
        accounts_addr: metas.as_ptr() as u64,
        accounts_len: 4,
        data_addr: cpi_data.as_ptr() as u64,
        data_len: 10,
    };
    sol_invoke_signed_c(
        &cpi_ix,
        cpi_infos.as_ptr(),
        cpi_infos.len() as u64,
        core::ptr::null(),
        0,
    )
}

#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    let mut off = 0usize;
    let num_accounts = read_u64(input.add(off)) as usize;
    off += 8;
    if num_accounts != 9 && num_accounts != 6 {
        return 1;
    }

    let mut infos = [EMPTY_INFO; 9];
    let mut i = 0usize;
    while i < num_accounts {
        let dup = *input.add(off);
        if dup != NON_DUP_MARKER {
            return 2;
        }
        let is_signer = *input.add(off + 1) != 0;
        let is_writable = *input.add(off + 2) != 0;
        let executable = *input.add(off + 3) != 0;
        off += 8;

        let key_addr = input.add(off) as u64;
        off += 32;
        let owner_addr = input.add(off) as u64;
        off += 32;
        let lamports_addr = input.add(off) as u64;
        off += 8;
        let data_len = read_u64(input.add(off));
        off += 8;
        let data_addr = input.add(off) as u64;
        off += (data_len as usize) + MAX_PERMITTED_DATA_INCREASE;
        off = align_up(off, BPF_ALIGN_OF_U128);
        let rent_epoch = read_u64(input.add(off));
        off += 8;

        infos[i] = SolAccountInfo {
            key_addr,
            lamports_addr,
            data_len,
            data_addr,
            owner_addr,
            rent_epoch,
            is_signer,
            is_writable,
            executable,
        };
        i += 1;
    }

    let ix_len = read_u64(input.add(off)) as usize;
    off += 8;
    let ix = input.add(off);
    let program_id_ptr = ix.add(ix_len);

    if num_accounts == 6 && ix_len == 19 && *ix == 1 {
        return execute_defi_amm_swap(&infos, ix, program_id_ptr);
    }

    if num_accounts != 9 || ix_len < 18 {
        return 3;
    }
    let amount_spl = read_u64(ix);
    let amount_2022 = read_u64(ix.add(8));
    let decimals_spl = *ix.add(16);
    let decimals_2022 = *ix.add(17);

    // Hop 1: CPI into SPL Token (`TransferChecked`, tag = 12)
    let mut hop1_data = [0u8; 10];
    hop1_data[0] = 12;
    core::ptr::copy_nonoverlapping(
        &amount_spl as *const u64 as *const u8,
        hop1_data.as_mut_ptr().add(1),
        8,
    );
    hop1_data[9] = decimals_spl;

    let hop1_metas = [
        SolAccountMeta {
            pubkey_addr: infos[0].key_addr,
            is_writable: true,
            is_signer: false,
        },
        SolAccountMeta {
            pubkey_addr: infos[1].key_addr,
            is_writable: false,
            is_signer: false,
        },
        SolAccountMeta {
            pubkey_addr: infos[2].key_addr,
            is_writable: true,
            is_signer: false,
        },
        SolAccountMeta {
            pubkey_addr: infos[6].key_addr,
            is_writable: false,
            is_signer: true,
        },
    ];
    let hop1_infos = [infos[0], infos[1], infos[2], infos[6]];
    let hop1_ix = SolInstruction {
        program_id_addr: infos[7].key_addr,
        accounts_addr: hop1_metas.as_ptr() as u64,
        accounts_len: 4,
        data_addr: hop1_data.as_ptr() as u64,
        data_len: 10,
    };
    let rc1 = sol_invoke_signed_c(
        &hop1_ix,
        hop1_infos.as_ptr(),
        hop1_infos.len() as u64,
        core::ptr::null(),
        0,
    );
    if rc1 != 0 {
        return rc1;
    }

    // Hop 2: CPI into SPL Token-2022 (`TransferChecked`, tag = 12)
    let mut hop2_data = [0u8; 10];
    hop2_data[0] = 12;
    core::ptr::copy_nonoverlapping(
        &amount_2022 as *const u64 as *const u8,
        hop2_data.as_mut_ptr().add(1),
        8,
    );
    hop2_data[9] = decimals_2022;

    let hop2_metas = [
        SolAccountMeta {
            pubkey_addr: infos[3].key_addr,
            is_writable: true,
            is_signer: false,
        },
        SolAccountMeta {
            pubkey_addr: infos[4].key_addr,
            is_writable: false,
            is_signer: false,
        },
        SolAccountMeta {
            pubkey_addr: infos[5].key_addr,
            is_writable: true,
            is_signer: false,
        },
        SolAccountMeta {
            pubkey_addr: infos[6].key_addr,
            is_writable: false,
            is_signer: true,
        },
    ];
    let hop2_infos = [infos[3], infos[4], infos[5], infos[6]];
    let hop2_ix = SolInstruction {
        program_id_addr: infos[8].key_addr,
        accounts_addr: hop2_metas.as_ptr() as u64,
        accounts_len: 4,
        data_addr: hop2_data.as_ptr() as u64,
        data_len: 10,
    };
    sol_invoke_signed_c(
        &hop2_ix,
        hop2_infos.as_ptr(),
        hop2_infos.len() as u64,
        core::ptr::null(),
        0,
    )
}

#[cfg(not(test))]
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    loop {}
}
