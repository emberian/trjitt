//! Minimal zero-dependency `#![no_std]` Solana sBPF multi-hop CPI router.
//!
//! Expects 9 non-duplicate accounts:
//!   0: `src_spl` (writable)
//!   1: `mint_spl` (readonly)
//!   2: `dst_spl` (writable)
//!   3: `src_2022` (writable)
//!   4: `mint_2022` (readonly)
//!   5: `dst_2022` (writable)
//!   6: `owner` (readonly, signer)
//!   7: `spl_token_program` (readonly, executable)
//!   8: `spl_token_2022_program` (readonly, executable)
//!
//! And 18 bytes of instruction data:
//!   `[0..8]`: `amount_spl` (little-endian `u64`)
//!   `[8..16]`: `amount_2022` (little-endian `u64`)
//!   `[16]`: `decimals_spl` (`u8`)
//!   `[17]`: `decimals_2022` (`u8`)
//!
//! Executes two real cross-program invocations via `sol_invoke_signed_c`:
//!   Hop 1 -> `spl_token.so` `TransferChecked` (tag 12)
//!   Hop 2 -> `spl_token_2022.so` `TransferChecked` (tag 12)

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

extern "C" {
    fn sol_invoke_signed_c(
        instruction_addr: *const SolInstruction,
        account_infos_addr: *const SolAccountInfo,
        account_infos_len: u64,
        signers_seeds_addr: *const u8,
        signers_seeds_len: u64,
    ) -> u64;
}

#[inline(always)]
unsafe fn read_u64(p: *const u8) -> u64 {
    core::ptr::read_unaligned(p as *const u64)
}

#[inline(always)]
fn align_up(offset: usize, align: usize) -> usize {
    (offset + align - 1) & !(align - 1)
}

#[no_mangle]
pub unsafe extern "C" fn entrypoint(input: *mut u8) -> u64 {
    let mut off = 0usize;
    let num_accounts = read_u64(input.add(off)) as usize;
    off += 8;
    if num_accounts != 9 {
        return 1;
    }

    let mut infos = [SolAccountInfo {
        key_addr: 0,
        lamports_addr: 0,
        data_len: 0,
        data_addr: 0,
        owner_addr: 0,
        rent_epoch: 0,
        is_signer: false,
        is_writable: false,
        executable: false,
    }; 9];

    let mut i = 0usize;
    while i < 9 {
        let dup = *input.add(off);
        if dup != NON_DUP_MARKER {
            return 2;
        }
        let is_signer = *input.add(off + 1) != 0;
        let is_writable = *input.add(off + 2) != 0;
        let executable = *input.add(off + 3) != 0;
        off += 8; // dup(1) + signer(1) + writable(1) + exec(1) + original_data_len_padding(4)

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
    if ix_len < 18 {
        return 3;
    }
    let ix = input.add(off);
    let amount_spl = read_u64(ix);
    let amount_2022 = read_u64(ix.add(8));
    let decimals_spl = *ix.add(16);
    let decimals_2022 = *ix.add(17);

    // Hop 1: CPI into SPL Token (`TransferChecked`, tag = 12)
    let mut hop1_data = [0u8; 10];
    hop1_data[0] = 12;
    core::ptr::copy_nonoverlapping(&amount_spl as *const u64 as *const u8, hop1_data.as_mut_ptr().add(1), 8);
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
    // Refresh owner/infos in case data_len changed (here TransferChecked preserves lengths).
    let mut hop2_data = [0u8; 10];
    hop2_data[0] = 12;
    core::ptr::copy_nonoverlapping(&amount_2022 as *const u64 as *const u8, hop2_data.as_mut_ptr().add(1), 8);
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
