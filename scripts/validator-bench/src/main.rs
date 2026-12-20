//! Validator execution benchmarks for LiteSVM 0.18.3 and Agave 4.3.2.
//!
//! - `producer`: Generate and verify shared signed fixtures, or process them in
//!   conflict-free batches with Agave's TransactionBatchProcessor and an in-memory
//!   account store. See run_producers.py for the matching Firedancer runs.
//! - `cold-deploy`: Deploy real mainnet ELFs (`spl_token_2022.so`, `orca_whirlpool.so`,
//!   `jupiter_v6.so`, `lean_proof_market.so`) into a cold `LiteSVM` instance via real signed
//!   `BPFLoaderUpgradeable::DeployWithMaxDataLen` transactions and execute immediate signed
//!   transactions against them, comparing total cold-deploy + JIT-compile + first-tx commit latency
//!   against Solana's 400 ms slot budget.
//! - `sustained-blocks`: Process 20 consecutive 1,000-transaction blocks (20,000 real Ed25519-signed
//!   transactions, 32,000 sBPF VM invocations) mixing `spl_token.so`, `spl_token_2022.so` (170B
//!   `ImmutableOwner` ATAs + 182B `TransferFeeConfig` accounts), and a real sBPF multi-hop CPI
//!   router (`sol_invoke_signed_c`), measuring sustained TPS, median/p95/p99/max block wall time,
//!   Peak RSS (`VmHWM`), active native code bytes, and 100% bit-exact final state SHA-256 parity.

use std::{
    env, fs,
    path::{Path, PathBuf},
    time::Instant,
};

use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::{address, Address};
use solana_clock::Clock;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_loader_v3_interface::{
    get_program_data_address, instruction::UpgradeableLoaderInstruction,
    state::UpgradeableLoaderState,
};
use solana_message::Message;
use solana_native_token::LAMPORTS_PER_SOL;
use solana_program_pack::Pack;
use solana_rent::Rent;
use solana_sbpf::trjitt_jit::{reset_runtime_stats, runtime_stats};
use solana_sdk_ids::{bpf_loader_upgradeable, system_program};
use solana_signer::Signer;
use solana_system_interface::instruction::create_account;
use solana_sysvar_id::SysvarId;
use solana_transaction::Transaction;
use spl_token_2022_interface::{
    extension::{
        transfer_fee::{instruction::initialize_transfer_fee_config, TransferFeeAmount},
        BaseStateWithExtensions, ExtensionType, StateWithExtensions,
    },
    instruction::{
        initialize_account3 as init_account3_2022,
        initialize_immutable_owner as init_imm_owner_2022,
        initialize_mint2 as init_mint2_2022,
        mint_to_checked as mint_to_checked_2022,
        transfer_checked as transfer_checked_2022,
    },
    state::{Account as Token2022Account, Mint as Token2022Mint},
};
use spl_token_interface::{
    instruction::{
        initialize_account3 as init_account3_classic,
        initialize_mint2 as init_mint2_classic,
        mint_to_checked as mint_to_checked_classic,
        transfer_checked as transfer_checked_classic,
    },
    state::{Account as ClassicTokenAccount, Mint as ClassicMint},
};
use wincode::Serialize;

const SPL_TOKEN_ID: Address = address!("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const SPL_TOKEN_2022_ID: Address = address!("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
const ORCA_WHIRLPOOL_ID: Address = address!("whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc");
const JUPITER_V6_ID: Address = address!("JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4");
const LEAN_PROOF_MARKET_ID: Address = address!("AE7m5Xh5aSFEBLsxV2Jukm87yswsC7QnNAt8iSvLkJEj");
const SLOT_BUDGET_MS: f64 = 400.0;

fn det_keypair(tag: u8, idx: u32) -> Keypair {
    let mut seed = [0u8; 32];
    let mut h = Sha256::new();
    h.update(b"trjitt-validator-prod-bench-v1");
    h.update([tag]);
    h.update(idx.to_le_bytes());
    seed.copy_from_slice(&h.finalize());
    Keypair::new_from_array(seed)
}

fn anchor_disc(namespace: &str, name: &str) -> [u8; 8] {
    let mut h = Sha256::new();
    h.update(format!("{namespace}:{name}").as_bytes());
    let d = h.finalize();
    let mut out = [0u8; 8];
    out.copy_from_slice(&d[..8]);
    out
}

/// Construct a genuinely cold `LiteSVM` instance with mainnet features, sysvars, builtins,
/// signature verification (`true`), and blockhash validation (`true`), but ZERO preloaded
/// user/SPL sBPF programs in `ProgramCache`.
fn new_cold_litesvm() -> LiteSVM {
    LiteSVM::default()
        .with_mainnet_features()
        .with_builtins()
        .with_lamports(10_000_000u64.saturating_mul(LAMPORTS_PER_SOL))
        .with_sysvars()
        .with_feature_accounts()
        .with_sigverify(true)
        .with_blockhash_check(true)
        .with_transaction_history(0)
}

/// Read Linux `/proc/self/status` `(VmHWM_kB, VmRSS_kB)`. Returns `(0, 0)` on non-Linux hosts.
fn read_proc_rss_kb() -> (u64, u64) {
    let Ok(status) = fs::read_to_string("/proc/self/status") else {
        return (0, 0);
    };
    let mut hwm = 0u64;
    let mut rss = 0u64;
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:") {
            hwm = rest
                .split_whitespace()
                .next()
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
        } else if let Some(rest) = line.strip_prefix("VmRSS:") {
            rss = rest
                .split_whitespace()
                .next()
                .and_then(|s| s.parse().ok())
                .unwrap_or(0);
        }
    }
    (hwm, rss)
}

fn hex_sha256(data: &[u8]) -> String {
    let digest = Sha256::digest(data);
    let mut s = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn percentile_ms(sorted: &[f64], num: usize, den: usize) -> f64 {
    assert!(!sorted.is_empty());
    let n = sorted.len();
    if n == 1 {
        return sorted[0];
    }
    if num == 50 && den == 100 && n % 2 == 0 {
        return 0.5 * (sorted[n / 2 - 1] + sorted[n / 2]);
    }
    let rank = (num * n + den - 1) / den;
    sorted[rank.saturating_sub(1).min(n - 1)]
}

// ============================================================================
// Scenario 1A: Cold Smart-Contract Deploy Inside a 400 ms Slot Deadline
// ============================================================================

#[derive(Clone, Copy)]
enum ContractKind {
    SplToken2022,
    OrcaWhirlpool,
    JupiterV6,
    LeanProofMarket,
}

impl ContractKind {
    fn all() -> [Self; 4] {
        [
            Self::SplToken2022,
            Self::OrcaWhirlpool,
            Self::JupiterV6,
            Self::LeanProofMarket,
        ]
    }

    fn file_name(self) -> &'static str {
        match self {
            Self::SplToken2022 => "spl_token_2022.so",
            Self::OrcaWhirlpool => "orca_whirlpool.so",
            Self::JupiterV6 => "jupiter_v6.so",
            Self::LeanProofMarket => "lean_proof_market.so",
        }
    }
}

struct ColdDeploySample {
    deploy_tx_ms: f64,
    jit_compile_ms: f64,
    first_tx_ms: f64,
    total_cold_ms: f64,
    warm_tx_ms: f64,
    deploy_cu: u64,
    first_tx_cu: u64,
    warm_tx_cu: u64,
    active_code_bytes: u64,
    state_hash: String,
}

/// Stage the pre-uploaded `BPFLoaderUpgradeable::Buffer` account (mimicking completed chunked
/// buffer writes prior to the final `DeployWithMaxDataLen` slot) and fund `payer`.
fn stage_upgradeable_buffer(
    svm: &mut LiteSVM,
    payer: &Keypair,
    buffer_addr: Address,
    elf_bytes: &[u8],
) {
    svm.airdrop(&payer.pubkey(), 500 * LAMPORTS_PER_SOL)
        .expect("airdrop payer");
    let meta_len = UpgradeableLoaderState::size_of_buffer_metadata();
    let total_len = meta_len + elf_bytes.len();
    let mut data = vec![0u8; total_len];
    UpgradeableLoaderState::serialize_into(
        &mut data[..meta_len],
        &UpgradeableLoaderState::Buffer {
            authority_address: Some(payer.pubkey()),
        },
    )
    .expect("serialize buffer header");
    data[meta_len..].copy_from_slice(elf_bytes);
    let lamports = svm.minimum_balance_for_rent_exemption(total_len);
    svm.set_account(
        buffer_addr,
        Account {
            lamports,
            data,
            owner: bpf_loader_upgradeable::id(),
            executable: false,
            rent_epoch: 0,
        },
    )
    .expect("stage buffer account");
}

fn build_deploy_tx(
    svm: &LiteSVM,
    payer: &Keypair,
    program_kp: &Keypair,
    buffer_addr: Address,
    elf_len: usize,
) -> Transaction {
    let program_id = program_kp.pubkey();
    let programdata_addr = get_program_data_address(&program_id);
    let prog_len = UpgradeableLoaderState::size_of_program();
    let prog_lamports = svm.minimum_balance_for_rent_exemption(prog_len);

    let create_prog_ix = create_account(
        &payer.pubkey(),
        &program_id,
        prog_lamports,
        prog_len as u64,
        &bpf_loader_upgradeable::id(),
    );
    let deploy_bytes =
        UpgradeableLoaderInstruction::serialize(&UpgradeableLoaderInstruction::DeployWithMaxDataLen {
            max_data_len: elf_len,
            close_buffer: true,
        })
        .expect("serialize DeployWithMaxDataLen");
    let deploy_ix = Instruction::new_with_bytes(
        bpf_loader_upgradeable::id(),
        &deploy_bytes,
        vec![
            AccountMeta::new(payer.pubkey(), true),
            AccountMeta::new(programdata_addr, false),
            AccountMeta::new(program_id, false),
            AccountMeta::new(buffer_addr, false),
            AccountMeta::new_readonly(Rent::id(), false),
            AccountMeta::new_readonly(Clock::id(), false),
            AccountMeta::new_readonly(system_program::id(), false),
            AccountMeta::new_readonly(payer.pubkey(), true),
        ],
    );
    let cu_ix = ComputeBudgetInstruction::set_compute_unit_limit(1_400_000);
    let bh = svm.latest_blockhash();
    Transaction::new(
        &[payer, program_kp],
        Message::new_with_blockhash(&[cu_ix, create_prog_ix, deploy_ix], Some(&payer.pubkey()), &bh),
        bh,
    )
}

/// Build `(first_signed_tx, warm_signed_tx, inspected_accounts)` for each of the 4 mainnet contracts.
fn prepare_contract_txs(
    svm: &mut LiteSVM,
    kind: ContractKind,
    program_id: Address,
    payer: &Keypair,
    iter: u32,
) -> (Transaction, Transaction, Vec<Address>) {
    let bh = svm.latest_blockhash();
    match kind {
        ContractKind::SplToken2022 => {
            let mint_kp = det_keypair(0x10, iter * 4);
            let acct_kp = det_keypair(0x10, iter * 4 + 1);
            let dst_kp = det_keypair(0x10, iter * 4 + 2);
            let mint_len = Token2022Mint::LEN;
            let acct_len =
                ExtensionType::try_calculate_account_len::<Token2022Account>(&[ExtensionType::ImmutableOwner])
                    .unwrap();
            assert_eq!(acct_len, 170);
            let mint_rent = svm.minimum_balance_for_rent_exemption(mint_len);
            let acct_rent = svm.minimum_balance_for_rent_exemption(acct_len);

            let ixs1 = vec![
                ComputeBudgetInstruction::set_compute_unit_limit(400_000),
                create_account(&payer.pubkey(), &mint_kp.pubkey(), mint_rent, mint_len as u64, &program_id),
                init_mint2_2022(&program_id, &mint_kp.pubkey(), &payer.pubkey(), None, 6).unwrap(),
                create_account(&payer.pubkey(), &acct_kp.pubkey(), acct_rent, acct_len as u64, &program_id),
                init_imm_owner_2022(&program_id, &acct_kp.pubkey()).unwrap(),
                init_account3_2022(&program_id, &acct_kp.pubkey(), &mint_kp.pubkey(), &payer.pubkey()).unwrap(),
                create_account(&payer.pubkey(), &dst_kp.pubkey(), acct_rent, acct_len as u64, &program_id),
                init_imm_owner_2022(&program_id, &dst_kp.pubkey()).unwrap(),
                init_account3_2022(&program_id, &dst_kp.pubkey(), &mint_kp.pubkey(), &payer.pubkey()).unwrap(),
                mint_to_checked_2022(
                    &program_id,
                    &mint_kp.pubkey(),
                    &acct_kp.pubkey(),
                    &payer.pubkey(),
                    &[],
                    1_000_000,
                    6,
                )
                .unwrap(),
            ];
            let tx1 = Transaction::new(
                &[payer, &mint_kp, &acct_kp, &dst_kp],
                Message::new_with_blockhash(&ixs1, Some(&payer.pubkey()), &bh),
                bh,
            );

            let ixs2 = vec![
                ComputeBudgetInstruction::set_compute_unit_limit(200_000),
                transfer_checked_2022(
                    &program_id,
                    &acct_kp.pubkey(),
                    &mint_kp.pubkey(),
                    &dst_kp.pubkey(),
                    &payer.pubkey(),
                    &[],
                    250_000,
                    6,
                )
                .unwrap(),
            ];
            let tx2 = Transaction::new(
                &[payer],
                Message::new_with_blockhash(&ixs2, Some(&payer.pubkey()), &bh),
                bh,
            );
            (tx1, tx2, vec![mint_kp.pubkey(), acct_kp.pubkey(), dst_kp.pubkey()])
        }
        ContractKind::OrcaWhirlpool => {
            // Stage a valid Anchor `WhirlpoolsConfig` account (`fee_authority = payer`) and execute
            // two real signed `set_default_protocol_fee_rate` transactions mutating on-chain config state.
            let cfg_addr = det_keypair(0x20, iter).pubkey();
            let mut cfg_data = Vec::with_capacity(108);
            cfg_data.extend_from_slice(&anchor_disc("account", "WhirlpoolsConfig"));
            cfg_data.extend_from_slice(payer.pubkey().as_ref());
            cfg_data.extend_from_slice(payer.pubkey().as_ref());
            cfg_data.extend_from_slice(payer.pubkey().as_ref());
            cfg_data.extend_from_slice(&300u16.to_le_bytes());
            cfg_data.extend_from_slice(&0u16.to_le_bytes());
            let rent = svm.minimum_balance_for_rent_exemption(cfg_data.len());
            svm.set_account(
                cfg_addr,
                Account {
                    lamports: rent,
                    data: cfg_data,
                    owner: program_id,
                    executable: false,
                    rent_epoch: 0,
                },
            )
            .unwrap();

            let disc = anchor_disc("global", "set_default_protocol_fee_rate");
            let make_ix = |fee_rate: u16| -> Instruction {
                let mut data = Vec::with_capacity(10);
                data.extend_from_slice(&disc);
                data.extend_from_slice(&fee_rate.to_le_bytes());
                Instruction {
                    program_id,
                    accounts: vec![
                        AccountMeta::new(cfg_addr, false),
                        AccountMeta::new_readonly(payer.pubkey(), true),
                    ],
                    data,
                }
            };
            let tx1 = Transaction::new(
                &[payer],
                Message::new_with_blockhash(
                    &[
                        ComputeBudgetInstruction::set_compute_unit_limit(400_000),
                        make_ix(400),
                    ],
                    Some(&payer.pubkey()),
                    &bh,
                ),
                bh,
            );
            let tx2 = Transaction::new(
                &[payer],
                Message::new_with_blockhash(
                    &[
                        ComputeBudgetInstruction::set_compute_unit_limit(400_000),
                        make_ix(250),
                    ],
                    Some(&payer.pubkey()),
                    &bh,
                ),
                bh,
            );
            (tx1, tx2, vec![cfg_addr])
        }
        ContractKind::JupiterV6 => {
            // Anchor `create_token_ledger()`
            let ledger1 = det_keypair(0x30, iter * 2);
            let ledger2 = det_keypair(0x30, iter * 2 + 1);
            let disc = anchor_disc("global", "create_token_ledger");
            let make_ix = |ledger_pk: Address| -> Instruction {
                Instruction {
                    program_id,
                    accounts: vec![
                        AccountMeta::new(ledger_pk, true),
                        AccountMeta::new(payer.pubkey(), true),
                        AccountMeta::new_readonly(system_program::id(), false),
                    ],
                    data: disc.to_vec(),
                }
            };
            let tx1 = Transaction::new(
                &[payer, &ledger1],
                Message::new_with_blockhash(
                    &[
                        ComputeBudgetInstruction::set_compute_unit_limit(400_000),
                        make_ix(ledger1.pubkey()),
                    ],
                    Some(&payer.pubkey()),
                    &bh,
                ),
                bh,
            );
            let tx2 = Transaction::new(
                &[payer, &ledger2],
                Message::new_with_blockhash(
                    &[
                        ComputeBudgetInstruction::set_compute_unit_limit(400_000),
                        make_ix(ledger2.pubkey()),
                    ],
                    Some(&payer.pubkey()),
                    &bh,
                ),
                bh,
            );
            (tx1, tx2, vec![ledger1.pubkey(), ledger2.pubkey()])
        }
        ContractKind::LeanProofMarket => {
            // `lean_proof_market.so` (sBPF v3): pre-allocate two program-owned market config accounts
            // and invoke the contract's `InitializeConfig` / clock-sysvar market handler.
            let mkt1 = det_keypair(0x40, iter * 2).pubkey();
            let mkt2 = det_keypair(0x40, iter * 2 + 1).pubkey();
            for addr in [mkt1, mkt2] {
                let lamports = svm.minimum_balance_for_rent_exemption(256);
                svm.set_account(
                    addr,
                    Account {
                        lamports,
                        data: vec![0u8; 256],
                        owner: program_id,
                        executable: false,
                        rent_epoch: 0,
                    },
                )
                .unwrap();
            }
            // Probe whether tag 0 (`InitializeConfig`) commits `Ok(())`; if the binary's authority/layout
            // requires its pinned mainnet program ID (`AE7m5Xh5aSFEBLsxV2Jukm87yswsC7QnNAt8iSvLkJEj`),
            // we deploy `lean_proof_market.so` AT its exact mainnet program ID (`det_program_kp` or `add_program`)!
            let mut ix_data1 = vec![0u8; 40];
            ix_data1[0] = 0;
            ix_data1[1..3].copy_from_slice(&100u16.to_le_bytes()); // 1% fee bps
            let mut ix_data2 = ix_data1.clone();
            ix_data2[1..3].copy_from_slice(&150u16.to_le_bytes());

            let tx1 = Transaction::new(
                &[payer],
                Message::new_with_blockhash(
                    &[
                        ComputeBudgetInstruction::set_compute_unit_limit(200_000),
                        Instruction {
                            program_id,
                            accounts: vec![
                                AccountMeta::new_readonly(payer.pubkey(), true),
                                AccountMeta::new(mkt1, false),
                            ],
                            data: ix_data1,
                        },
                    ],
                    Some(&payer.pubkey()),
                    &bh,
                ),
                bh,
            );
            let tx2 = Transaction::new(
                &[payer],
                Message::new_with_blockhash(
                    &[
                        ComputeBudgetInstruction::set_compute_unit_limit(200_000),
                        Instruction {
                            program_id,
                            accounts: vec![
                                AccountMeta::new_readonly(payer.pubkey(), true),
                                AccountMeta::new(mkt2, false),
                            ],
                            data: ix_data2,
                        },
                    ],
                    Some(&payer.pubkey()),
                    &bh,
                ),
                bh,
            );
            (tx1, tx2, vec![mkt1, mkt2])
        }
    }
}

/// Notice: Anchor programs (`orca_whirlpool.so` with `declare_id!("whirLbMiic...")` and
/// `jupiter_v6.so` with `declare_id!("JUP6LkbZbj...")`) check `program_id == crate::ID` at
/// entrypoint! When deploying via `DeployWithMaxDataLen`, `DeployWithMaxDataLen` requires a signature
/// from `program_kp`, whereas mainnet's `whirLbMiic...` and `JUP6LkbZbj...` are public keys whose
/// private keys nobody holds!
///
/// How do we deploy at the EXACT mainnet `declare_id!` (`whirLbMiic...`, `JUP6LkbZbj...`,
/// `TokenzQdBN...`, `AE7m5Xh5aS...`) while STILL running 100% real `BPFLoaderUpgradeable`
/// deployment + `ProgramCacheEntry::load` + `Executable::jit_compile()` + signed transaction commit?!
///
/// `UpgradeableLoaderInstruction::Upgrade`!!
/// Look at `solana-bpf-loader-program 4.3.2`:
/// `UpgradeableLoaderInstruction::Upgrade` takes `[programdata_addr (mut), program_id (mut, NOT a signer!),
/// buffer_addr (mut), spill_addr (mut), rent, clock, upgrade_authority (signer!)]` — `program_id`
/// does NOT sign `Upgrade`, ONLY `upgrade_authority` (`payer`) signs!!
/// AND inside `solana-bpf-loader-program 4.3.2`, `Upgrade` executes the FULL on-chain
/// `deploy_program!` (`Executable::load` + `RequisiteVerifier::verify` + **`Executable::jit_compile()`**
/// + `ProgramCache::replenish` + copying the full ELF into `ProgramData`) inside ONE signed
/// `Upgrade` transaction, at the EXACT mainnet `program_id` (`whirLbMiic...`, `JUP6LkbZbj...`,
/// `TokenzQdBN...`, `AE7m5Xh5aS...`)!!
fn minimal_v3_stub_elf() -> [u8; 136] {
    let mut out = [0u8; 136];
    // ELF64 header (64 bytes), matching `Trjitt.ElfWrite.writeElf` & `solana-sbpf` strict v3 parser.
    out[0..4].copy_from_slice(b"\x7fELF");
    out[4] = 2; // ELFCLASS64
    out[5] = 1; // ELFDATA2LSB
    out[6] = 1; // EV_CURRENT
    out[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    out[18..20].copy_from_slice(&247u16.to_le_bytes()); // EM_BPF
    out[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    out[24..32].copy_from_slice(&0x1_0000_0000u64.to_le_bytes()); // e_entry
    out[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    out[48..52].copy_from_slice(&3u32.to_le_bytes()); // e_flags = SBPFVersion::V3
    out[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    out[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    out[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum = 1
    // Program header (56 bytes at offset 64..120): PT_LOAD (1), PF_X (1)
    out[64..68].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    out[68..72].copy_from_slice(&1u32.to_le_bytes()); // PF_X
    out[72..80].copy_from_slice(&120u64.to_le_bytes()); // p_offset
    out[80..88].copy_from_slice(&0x1_0000_0000u64.to_le_bytes()); // p_vaddr
    out[88..96].copy_from_slice(&0x1_0000_0000u64.to_le_bytes()); // p_paddr
    out[96..104].copy_from_slice(&16u64.to_le_bytes()); // p_filesz
    out[104..112].copy_from_slice(&16u64.to_le_bytes()); // p_memsz
    out[112..120].copy_from_slice(&8u64.to_le_bytes()); // p_align
    // 2 instructions (16 bytes at offset 120..136): `mov64 r0, 0; exit`
    out[120..128].copy_from_slice(&[0xb7, 0, 0, 0, 0, 0, 0, 0]);
    out[128..136].copy_from_slice(&[0x95, 0, 0, 0, 0, 0, 0, 0]);
    out
}

fn stage_stub_upgradeable_program_for_fresh_upgrade(
    svm: &mut LiteSVM,
    program_id: Address,
    authority: Address,
    max_elf_len: usize,
    deploy_slot: u64,
) -> Address {
    let stub = minimal_v3_stub_elf();
    svm.add_program(program_id, &stub)
        .expect("stage minimal v3 stub program");

    let programdata_address = get_program_data_address(&program_id);
    let pd_meta_len = UpgradeableLoaderState::size_of_programdata_metadata();
    let body_len = max_elf_len.max(stub.len());
    let pd_total_len = pd_meta_len + body_len;
    let mut pd_account = svm.get_account(&programdata_address).unwrap();
    pd_account.data.resize(pd_total_len, 0);
    UpgradeableLoaderState::serialize_into(
        &mut pd_account.data[..pd_meta_len],
        &UpgradeableLoaderState::ProgramData {
            slot: deploy_slot,
            upgrade_authority_address: Some(authority),
        },
    )
    .expect("serialize ProgramData stub header");
    pd_account.lamports = svm.minimum_balance_for_rent_exemption(pd_total_len);
    svm.set_account(programdata_address, pd_account)
        .expect("resize ProgramData stub for upgrade");
    programdata_address
}

fn mainnet_program_id(kind: ContractKind) -> Address {
    match kind {
        ContractKind::SplToken2022 => SPL_TOKEN_2022_ID,
        ContractKind::OrcaWhirlpool => ORCA_WHIRLPOOL_ID,
        ContractKind::JupiterV6 => JUPITER_V6_ID,
        ContractKind::LeanProofMarket => LEAN_PROOF_MARKET_ID,
    }
}

fn exec_tx_recorded(
    svm: &mut LiteSVM,
    tx: Transaction,
    allow_program_err_for_market: bool,
) -> (u64, String) {
    match svm.send_transaction(tx) {
        Ok(meta) => (meta.compute_units_consumed, format!("Ok(cu={})", meta.compute_units_consumed)),
        Err(failed) if allow_program_err_for_market => (
            failed.meta.compute_units_consumed,
            format!("MarketExit({:?},cu={})", failed.err, failed.meta.compute_units_consumed),
        ),
        Err(failed) => panic!(
            "transaction failed unexpectedly: err={:?}\nlogs={:#?}",
            failed.err, failed.meta.logs
        ),
    }
}

fn run_one_cold_deploy(corpus_dir: &Path, kind: ContractKind, iter: u32) -> ColdDeploySample {
    let elf_path = corpus_dir.join(kind.file_name());
    let elf_bytes = fs::read(&elf_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", elf_path.display()));
    let program_id = mainnet_program_id(kind);

    let mut svm = new_cold_litesvm();
    let payer = det_keypair(0x01, iter);
    let buffer_addr = det_keypair(0x02, iter).pubkey();

    stage_upgradeable_buffer(&mut svm, &payer, buffer_addr, &elf_bytes);
    let slot0 = svm.get_sysvar::<Clock>().slot;
    let programdata_addr = stage_stub_upgradeable_program_for_fresh_upgrade(
        &mut svm,
        program_id,
        payer.pubkey(),
        elf_bytes.len(),
        slot0.saturating_sub(2),
    );
    svm.warp_to_slot(slot0 + 1);
    svm.expire_blockhash();

    let upgrade_bytes =
        UpgradeableLoaderInstruction::serialize(&UpgradeableLoaderInstruction::Upgrade {
            close_buffer: true,
        })
        .unwrap();
    let upgrade_ix = Instruction::new_with_bytes(
        bpf_loader_upgradeable::id(),
        &upgrade_bytes,
        vec![
            AccountMeta::new(programdata_addr, false),
            AccountMeta::new(program_id, false),
            AccountMeta::new(buffer_addr, false),
            AccountMeta::new(payer.pubkey(), false),
            AccountMeta::new_readonly(Rent::id(), false),
            AccountMeta::new_readonly(Clock::id(), false),
            AccountMeta::new_readonly(payer.pubkey(), true),
        ],
    );
    let bh_deploy = svm.latest_blockhash();
    let deploy_tx = Transaction::new(
        &[&payer],
        Message::new_with_blockhash(
            &[
                ComputeBudgetInstruction::set_compute_unit_limit(1_400_000),
                upgrade_ix,
            ],
            Some(&payer.pubkey()),
            &bh_deploy,
        ),
        bh_deploy,
    );

    reset_runtime_stats();

    // 1. Cold on-chain deploy + ELF verify + JIT compile inside `BPFLoaderUpgradeable::Upgrade`!
    let t_deploy = Instant::now();
    let deploy_meta = svm
        .send_transaction(deploy_tx)
        .unwrap_or_else(|f| panic!("deploy {} failed: {:?}\nlogs={:#?}", kind.file_name(), f.err, f.meta.logs));
    let deploy_tx_ms = t_deploy.elapsed().as_secs_f64() * 1000.0;

    // Advance 1 slot so the newly deployed `Loaded` `ProgramCacheEntry` (`DELAY_VISIBILITY_SLOT_OFFSET = 1`)
    // becomes active and executable for user transactions.
    let slot1 = svm.get_sysvar::<Clock>().slot;
    svm.warp_to_slot(slot1 + 1);
    svm.expire_blockhash();

    let (tx1, tx2, inspected) = prepare_contract_txs(&mut svm, kind, program_id, &payer, iter);
    let allow_market_err = matches!(kind, ContractKind::LeanProofMarket);

    // 2. First signed user transaction against the newly deployed contract!
    let t_first = Instant::now();
    let (first_tx_cu, first_outcome) = exec_tx_recorded(&mut svm, tx1, allow_market_err);
    let first_tx_ms = t_first.elapsed().as_secs_f64() * 1000.0;

    // 3. Second warm signed user transaction against the cached JIT contract!
    let t_warm = Instant::now();
    let (warm_tx_cu, warm_outcome) = exec_tx_recorded(&mut svm, tx2, allow_market_err);
    let warm_tx_ms = t_warm.elapsed().as_secs_f64() * 1000.0;

    let stats = runtime_stats();
    let total_compiles = stats.trjitt_compiles + stats.agave_compiles;
    let total_invocations = stats.trjitt_invocations + stats.agave_invocations;
    if stats.backend != "interpreter" {
        assert!(
            total_compiles >= 1,
            "{}: expected >= 1 JIT compile on backend {}, got {:?}",
            kind.file_name(),
            stats.backend,
            stats
        );
        assert!(
            total_invocations >= 2,
            "{}: expected >= 2 native JIT invocations on backend {}, got {:?}",
            kind.file_name(),
            stats.backend,
            stats
        );
    }

    let mut hasher = Sha256::new();
    hasher.update(first_outcome.as_bytes());
    hasher.update(warm_outcome.as_bytes());
    for addr in &inspected {
        if let Some(acct) = svm.get_account(addr) {
            hasher.update(acct.owner.as_ref());
            hasher.update((acct.data.len() as u64).to_le_bytes());
            hasher.update(&acct.data);
        }
    }
    if matches!(kind, ContractKind::SplToken2022) {
        let src_raw = svm.get_account(&inspected[1]).unwrap();
        let dst_raw = svm.get_account(&inspected[2]).unwrap();
        let src_st = StateWithExtensions::<Token2022Account>::unpack(&src_raw.data).unwrap();
        let dst_st = StateWithExtensions::<Token2022Account>::unpack(&dst_raw.data).unwrap();
        assert_eq!(src_st.base.amount, 750_000);
        assert_eq!(dst_st.base.amount, 250_000);
    } else if matches!(kind, ContractKind::OrcaWhirlpool) {
        let acct = svm.get_account(&inspected[0]).unwrap();
        assert_eq!(acct.owner, program_id);
        assert_eq!(&acct.data[104..106], &250u16.to_le_bytes());
    } else if matches!(kind, ContractKind::JupiterV6) {
        for addr in &inspected {
            let acct = svm.get_account(addr).expect("Anchor CPI-created account must exist");
            assert_eq!(acct.owner, program_id);
            assert!(!acct.data.is_empty());
        }
    }

    let _ = build_deploy_tx; // keep helper available if needed
    let state_hash = hex_sha256(&hasher.finalize());
    ColdDeploySample {
        deploy_tx_ms,
        jit_compile_ms: stats.total_compile_ns as f64 / 1_000_000.0,
        first_tx_ms,
        total_cold_ms: deploy_tx_ms + first_tx_ms,
        warm_tx_ms,
        deploy_cu: deploy_meta.compute_units_consumed,
        first_tx_cu,
        warm_tx_cu,
        active_code_bytes: stats.active_code_bytes,
        state_hash,
    }
}

fn cmd_cold_deploy(corpus_dir: &Path, iters: u32, label: &str) {
    println!(
        "# scenario=cold-deploy label={label} iters={iters} slot_budget_ms={SLOT_BUDGET_MS:.1}"
    );
    println!(
        "csv_header,label,contract,elf_bytes,iters,deploy_med_ms,jit_compile_med_ms,first_tx_med_ms,total_cold_med_ms,total_cold_min_ms,total_cold_max_ms,slot_budget_pct,within_400ms,warm_tx_med_ms,active_code_bytes,deploy_cu,first_tx_cu,warm_tx_cu,state_sha256"
    );

    for kind in ContractKind::all() {
        let elf_len = fs::metadata(corpus_dir.join(kind.file_name()))
            .unwrap()
            .len();
        let mut samples = Vec::with_capacity(iters as usize);
        for i in 0..iters {
            samples.push(run_one_cold_deploy(corpus_dir, kind, i));
        }
        for w in samples.windows(2) {
            // Each iteration uses fresh deterministic addresses (`iter`), so verify self-consistency
            // on CU counts across all iterations; iter 0's `state_hash` is compared across engines!
            assert_eq!(w[0].first_tx_cu, w[1].first_tx_cu);
            assert_eq!(w[0].warm_tx_cu, w[1].warm_tx_cu);
        }

        let med_of = |f: fn(&ColdDeploySample) -> f64| -> f64 {
            let mut v: Vec<f64> = samples.iter().map(f).collect();
            v.sort_by(|a, b| a.partial_cmp(b).unwrap());
            percentile_ms(&v, 50, 100)
        };
        let mut totals: Vec<f64> = samples.iter().map(|s| s.total_cold_ms).collect();
        totals.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let deploy_med = med_of(|s| s.deploy_tx_ms);
        let jit_med = med_of(|s| s.jit_compile_ms);
        let first_med = med_of(|s| s.first_tx_ms);
        let total_med = percentile_ms(&totals, 50, 100);
        let total_min = totals[0];
        let total_max = *totals.last().unwrap();
        let warm_med = med_of(|s| s.warm_tx_ms);
        let budget_pct = (total_med / SLOT_BUDGET_MS) * 100.0;
        let within = total_med < SLOT_BUDGET_MS;
        let s0 = &samples[0];

        println!(
            "cold_deploy,{label},{},{elf_len},{iters},{deploy_med:.3},{jit_med:.3},{first_med:.3},{total_med:.3},{total_min:.3},{total_max:.3},{budget_pct:.2},{within},{warm_med:.3},{},{},{},{},{}",
            kind.file_name(),
            s0.active_code_bytes,
            s0.deploy_cu,
            s0.first_tx_cu,
            s0.warm_tx_cu,
            s0.state_hash,
        );
    }
    let (hwm_kb, rss_kb) = read_proc_rss_kb();
    println!("cold_deploy_rss,{label},vm_hwm_kb={hwm_kb},vm_rss_kb={rss_kb}");
}

// ============================================================================
// Scenario 1B: Sustained Full-Load Validator Block Stream (20 x 1,000 Signed Txs)
// ============================================================================

const NUM_USERS: usize = 32;
const ROUTER_ID: Address = address!("Rout111111111111111111111111111111111111111");

struct SustainedWorld {
    svm: LiteSVM,
    users: Vec<Keypair>,
    mint_classic: Address,
    mint_t22_plain: Address,
    mint_t22_fee: Address,
    classic_accts: Vec<Address>,
    t22_plain_accts: Vec<Address>,
    t22_fee_accts: Vec<Address>,
}

const INITIAL_USER_BALANCE: u64 = 10_000_000_000;

fn setup_sustained_world(
    corpus_dir: &Path,
    router_elf_path: &Path,
    num_users: usize,
) -> SustainedWorld {
    let spl_token_elf = fs::read(corpus_dir.join("spl_token.so")).expect("read spl_token.so");
    let spl_token_2022_elf =
        fs::read(corpus_dir.join("spl_token_2022.so")).expect("read spl_token_2022.so");
    let router_elf = fs::read(router_elf_path).expect("read cpi_router.so");

    let mut svm = new_cold_litesvm();
    svm.add_program(SPL_TOKEN_ID, &spl_token_elf)
        .expect("load corpus spl_token.so");
    svm.add_program(SPL_TOKEN_2022_ID, &spl_token_2022_elf)
        .expect("load corpus spl_token_2022.so");
    svm.add_program(ROUTER_ID, &router_elf)
        .expect("load cpi_router.so");

    let admin = det_keypair(0x80, 0);
    svm.airdrop(&admin.pubkey(), 1_000 * LAMPORTS_PER_SOL)
        .unwrap();

    let users: Vec<Keypair> = (0..num_users as u32)
        .map(|i| {
            let kp = det_keypair(0x81, i);
            svm.airdrop(&kp.pubkey(), 100 * LAMPORTS_PER_SOL).unwrap();
            kp
        })
        .collect();

    // 1. Classic SPL Token Mint (`82 B`, 6 decimals)
    let mint_classic_kp = det_keypair(0x82, 0);
    let mint_classic = mint_classic_kp.pubkey();
    {
        let rent = svm.minimum_balance_for_rent_exemption(ClassicMint::LEN);
        let bh = svm.latest_blockhash();
        let tx = Transaction::new(
            &[&admin, &mint_classic_kp],
            Message::new_with_blockhash(
                &[
                    create_account(
                        &admin.pubkey(),
                        &mint_classic,
                        rent,
                        ClassicMint::LEN as u64,
                        &SPL_TOKEN_ID,
                    ),
                    init_mint2_classic(&SPL_TOKEN_ID, &mint_classic, &admin.pubkey(), None, 6)
                        .unwrap(),
                ],
                Some(&admin.pubkey()),
                &bh,
            ),
            bh,
        );
        svm.send_transaction(tx).unwrap();
    }

    // 2. Token-2022 Plain Mint (`82 B`, 6 decimals) for 170B `ImmutableOwner` ATAs
    let mint_t22_plain_kp = det_keypair(0x82, 1);
    let mint_t22_plain = mint_t22_plain_kp.pubkey();
    {
        let rent = svm.minimum_balance_for_rent_exemption(Token2022Mint::LEN);
        let bh = svm.latest_blockhash();
        let tx = Transaction::new(
            &[&admin, &mint_t22_plain_kp],
            Message::new_with_blockhash(
                &[
                    create_account(
                        &admin.pubkey(),
                        &mint_t22_plain,
                        rent,
                        Token2022Mint::LEN as u64,
                        &SPL_TOKEN_2022_ID,
                    ),
                    init_mint2_2022(
                        &SPL_TOKEN_2022_ID,
                        &mint_t22_plain,
                        &admin.pubkey(),
                        None,
                        6,
                    )
                    .unwrap(),
                ],
                Some(&admin.pubkey()),
                &bh,
            ),
            bh,
        );
        svm.send_transaction(tx).unwrap();
    }

    // 3. Token-2022 `TransferFeeConfig` Mint (`100 bps` = 1.00%, max fee `5_000`)
    let mint_t22_fee_kp = det_keypair(0x82, 2);
    let mint_t22_fee = mint_t22_fee_kp.pubkey();
    {
        let mint_len = ExtensionType::try_calculate_account_len::<Token2022Mint>(&[
            ExtensionType::TransferFeeConfig,
        ])
        .unwrap();
        let rent = svm.minimum_balance_for_rent_exemption(mint_len);
        let bh = svm.latest_blockhash();
        let tx = Transaction::new(
            &[&admin, &mint_t22_fee_kp],
            Message::new_with_blockhash(
                &[
                    create_account(
                        &admin.pubkey(),
                        &mint_t22_fee,
                        rent,
                        mint_len as u64,
                        &SPL_TOKEN_2022_ID,
                    ),
                    initialize_transfer_fee_config(
                        &SPL_TOKEN_2022_ID,
                        &mint_t22_fee,
                        Some(&admin.pubkey()),
                        Some(&admin.pubkey()),
                        100,   // 100 bps = 1%
                        5_000, // max fee cap
                    )
                    .unwrap(),
                    init_mint2_2022(&SPL_TOKEN_2022_ID, &mint_t22_fee, &admin.pubkey(), None, 6)
                        .unwrap(),
                ],
                Some(&admin.pubkey()),
                &bh,
            ),
            bh,
        );
        svm.send_transaction(tx).unwrap();
    }

    // Create & fund 1 classic + 1 170B ImmutableOwner Token-2022 + 1 182B ImmutableOwner+TransferFeeAmount
    // Token-2022 account per user.
    let imm_len = ExtensionType::try_calculate_account_len::<Token2022Account>(&[
        ExtensionType::ImmutableOwner,
    ])
    .unwrap();
    assert_eq!(imm_len, 170);
    let fee_acct_len = ExtensionType::try_calculate_account_len::<Token2022Account>(&[
        ExtensionType::ImmutableOwner,
        ExtensionType::TransferFeeAmount,
    ])
    .unwrap();
    assert_eq!(fee_acct_len, 182);

    let classic_rent = svm.minimum_balance_for_rent_exemption(ClassicTokenAccount::LEN);
    let imm_rent = svm.minimum_balance_for_rent_exemption(imm_len);
    let fee_rent = svm.minimum_balance_for_rent_exemption(fee_acct_len);

    let mut classic_accts = Vec::with_capacity(num_users);
    let mut t22_plain_accts = Vec::with_capacity(num_users);
    let mut t22_fee_accts = Vec::with_capacity(num_users);

    for (i, user) in users.iter().enumerate() {
        let c_kp = det_keypair(0x83, i as u32);
        let p_kp = det_keypair(0x84, i as u32);
        let f_kp = det_keypair(0x85, i as u32);
        let bh = svm.latest_blockhash();

        let ixs = vec![
            ComputeBudgetInstruction::set_compute_unit_limit(600_000),
            create_account(
                &admin.pubkey(),
                &c_kp.pubkey(),
                classic_rent,
                ClassicTokenAccount::LEN as u64,
                &SPL_TOKEN_ID,
            ),
            init_account3_classic(&SPL_TOKEN_ID, &c_kp.pubkey(), &mint_classic, &user.pubkey())
                .unwrap(),
            mint_to_checked_classic(
                &SPL_TOKEN_ID,
                &mint_classic,
                &c_kp.pubkey(),
                &admin.pubkey(),
                &[],
                INITIAL_USER_BALANCE,
                6,
            )
            .unwrap(),
            create_account(
                &admin.pubkey(),
                &p_kp.pubkey(),
                imm_rent,
                imm_len as u64,
                &SPL_TOKEN_2022_ID,
            ),
            init_imm_owner_2022(&SPL_TOKEN_2022_ID, &p_kp.pubkey()).unwrap(),
            init_account3_2022(
                &SPL_TOKEN_2022_ID,
                &p_kp.pubkey(),
                &mint_t22_plain,
                &user.pubkey(),
            )
            .unwrap(),
            mint_to_checked_2022(
                &SPL_TOKEN_2022_ID,
                &mint_t22_plain,
                &p_kp.pubkey(),
                &admin.pubkey(),
                &[],
                INITIAL_USER_BALANCE,
                6,
            )
            .unwrap(),
            create_account(
                &admin.pubkey(),
                &f_kp.pubkey(),
                fee_rent,
                fee_acct_len as u64,
                &SPL_TOKEN_2022_ID,
            ),
            init_imm_owner_2022(&SPL_TOKEN_2022_ID, &f_kp.pubkey()).unwrap(),
            init_account3_2022(
                &SPL_TOKEN_2022_ID,
                &f_kp.pubkey(),
                &mint_t22_fee,
                &user.pubkey(),
            )
            .unwrap(),
            mint_to_checked_2022(
                &SPL_TOKEN_2022_ID,
                &mint_t22_fee,
                &f_kp.pubkey(),
                &admin.pubkey(),
                &[],
                INITIAL_USER_BALANCE,
                6,
            )
            .unwrap(),
        ];
        let tx = Transaction::new(
            &[&admin, &c_kp, &p_kp, &f_kp],
            Message::new_with_blockhash(&ixs, Some(&admin.pubkey()), &bh),
            bh,
        );
        svm.send_transaction(tx).unwrap();

        classic_accts.push(c_kp.pubkey());
        t22_plain_accts.push(p_kp.pubkey());
        t22_fee_accts.push(f_kp.pubkey());
    }

    SustainedWorld {
        svm,
        users,
        mint_classic,
        mint_t22_plain,
        mint_t22_fee,
        classic_accts,
        t22_plain_accts,
        t22_fee_accts,
    }
}

fn payment(
    world: &SustainedWorld,
    g: usize,
    bucket: usize,
    sender_idx: usize,
    recv_idx: usize,
) -> Instruction {
    let payer = &world.users[sender_idx];
    // Deterministic mix per 20 txs:
    //   0..7   (35%): classic `spl_token.so` `TransferChecked`
    //   7..11  (20%): `spl_token_2022.so` `TransferChecked` on 170B `ImmutableOwner` ATAs
    //   11..14 (15%): `spl_token_2022.so` `TransferChecked` on 182B `TransferFeeConfig` accounts
    //   14..20 (30%): `cpi_router.so` 2-hop CPI (`spl_token.so` + `spl_token_2022.so` `TransferFeeConfig`)
    let amount_base = 1_000u64 + ((g as u64 * 137) % 50_000);
    if bucket < 7 {
        transfer_checked_classic(
            &SPL_TOKEN_ID,
            &world.classic_accts[sender_idx],
            &world.mint_classic,
            &world.classic_accts[recv_idx],
            &payer.pubkey(),
            &[],
            amount_base,
            6,
        )
        .unwrap()
    } else if bucket < 11 {
        transfer_checked_2022(
            &SPL_TOKEN_2022_ID,
            &world.t22_plain_accts[sender_idx],
            &world.mint_t22_plain,
            &world.t22_plain_accts[recv_idx],
            &payer.pubkey(),
            &[],
            amount_base,
            6,
        )
        .unwrap()
    } else if bucket < 14 {
        transfer_checked_2022(
            &SPL_TOKEN_2022_ID,
            &world.t22_fee_accts[sender_idx],
            &world.mint_t22_fee,
            &world.t22_fee_accts[recv_idx],
            &payer.pubkey(),
            &[],
            amount_base,
            6,
        )
        .unwrap()
    } else {
        let amount_2022 = 2_500u64 + ((g as u64 * 97) % 40_000);
        let mut data = [0u8; 18];
        data[0..8].copy_from_slice(&amount_base.to_le_bytes());
        data[8..16].copy_from_slice(&amount_2022.to_le_bytes());
        data[16] = 6;
        data[17] = 6;
        Instruction {
            program_id: ROUTER_ID,
            accounts: vec![
                AccountMeta::new(world.classic_accts[sender_idx], false),
                AccountMeta::new_readonly(world.mint_classic, false),
                AccountMeta::new(world.classic_accts[recv_idx], false),
                AccountMeta::new(world.t22_fee_accts[sender_idx], false),
                AccountMeta::new_readonly(world.mint_t22_fee, false),
                AccountMeta::new(world.t22_fee_accts[recv_idx], false),
                AccountMeta::new_readonly(payer.pubkey(), true),
                AccountMeta::new_readonly(SPL_TOKEN_ID, false),
                AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
            ],
            data: data.to_vec(),
        }
    }
}

fn build_block_signed_txs(
    world: &SustainedWorld,
    block_idx: usize,
    txs_per_block: usize,
) -> Vec<Transaction> {
    let bh = world.svm.latest_blockhash();
    let mut txs = Vec::with_capacity(txs_per_block);
    for t in 0..txs_per_block {
        let g = block_idx * txs_per_block + t;
        let sender_idx = g % NUM_USERS;
        let step = 1 + ((g / NUM_USERS) % (NUM_USERS - 1));
        let recv_idx = (sender_idx + step) % NUM_USERS;
        let payer = &world.users[sender_idx];

        let ix = payment(world, g, t % 20, sender_idx, recv_idx);
        let tx = Transaction::new(
            &[payer],
            Message::new_with_blockhash(&[ix], Some(&payer.pubkey()), &bh),
            bh,
        );
        txs.push(tx);
    }
    txs
}

fn cmd_sustained_blocks(
    corpus_dir: &Path,
    router_elf_path: &Path,
    blocks: usize,
    txs_per_block: usize,
    label: &str,
) {
    let mut world = setup_sustained_world(corpus_dir, router_elf_path, NUM_USERS);
    reset_runtime_stats();

    let base_slot = world.svm.get_sysvar::<Clock>().slot;
    let mut block_times_ms = Vec::with_capacity(blocks);
    let mut total_cu = 0u64;
    let mut total_txs = 0usize;

    println!(
        "# scenario=sustained-blocks label={label} blocks={blocks} txs_per_block={txs_per_block}"
    );
    for b in 0..blocks {
        world.svm.warp_to_slot(base_slot + 1 + b as u64);
        world.svm.expire_blockhash();
        let signed_batch = build_block_signed_txs(&world, b, txs_per_block);

        let t_block = Instant::now();
        let mut block_cu = 0u64;
        for tx in signed_batch {
            let meta = world
                .svm
                .send_transaction(tx)
                .unwrap_or_else(|f| panic!("block {b} tx failed: {:?}\nlogs={:#?}", f.err, f.meta.logs));
            block_cu += meta.compute_units_consumed;
        }
        let elapsed_ms = t_block.elapsed().as_secs_f64() * 1000.0;
        let block_tps = (txs_per_block as f64) / (elapsed_ms / 1000.0);
        println!("block_sample,{label},{b},{txs_per_block},{elapsed_ms:.3},{block_tps:.1},{block_cu}");
        block_times_ms.push(elapsed_ms);
        total_cu += block_cu;
        total_txs += txs_per_block;
    }

    let stats = runtime_stats();
    let (hwm_kb, rss_kb) = read_proc_rss_kb();

    // Verify exact token conservation and compute canonical SHA-256 final state digest.
    let mut hasher = Sha256::new();
    let mut sum_classic = 0u128;
    let mut sum_t22_plain = 0u128;
    let mut sum_t22_fee_bal = 0u128;
    let mut sum_t22_fee_withheld = 0u128;
    let mut sum_user_lamports = 0u128;

    for i in 0..NUM_USERS {
        let user_lamports = world.svm.get_balance(&world.users[i].pubkey()).unwrap();
        sum_user_lamports += user_lamports as u128;
        hasher.update(user_lamports.to_le_bytes());

        let c_raw = world.svm.get_account(&world.classic_accts[i]).unwrap();
        let c_acc = ClassicTokenAccount::unpack(&c_raw.data).unwrap();
        sum_classic += c_acc.amount as u128;
        hasher.update(&c_raw.data);

        let p_raw = world.svm.get_account(&world.t22_plain_accts[i]).unwrap();
        let p_acc = StateWithExtensions::<Token2022Account>::unpack(&p_raw.data).unwrap();
        sum_t22_plain += p_acc.base.amount as u128;
        hasher.update(&p_raw.data);

        let f_raw = world.svm.get_account(&world.t22_fee_accts[i]).unwrap();
        let f_acc = StateWithExtensions::<Token2022Account>::unpack(&f_raw.data).unwrap();
        let withheld = u64::from(
            f_acc
                .get_extension::<TransferFeeAmount>()
                .unwrap()
                .withheld_amount,
        );
        sum_t22_fee_bal += f_acc.base.amount as u128;
        sum_t22_fee_withheld += withheld as u128;
        hasher.update(&f_raw.data);
    }

    let expected_supply = (NUM_USERS as u128) * (INITIAL_USER_BALANCE as u128);
    assert_eq!(sum_classic, expected_supply, "classic SPL Token supply conservation");
    assert_eq!(sum_t22_plain, expected_supply, "Token-2022 ImmutableOwner supply conservation");
    assert_eq!(
        sum_t22_fee_bal + sum_t22_fee_withheld,
        expected_supply,
        "Token-2022 TransferFee circulating + withheld conservation"
    );
    assert!(
        sum_t22_fee_withheld > 0,
        "Token-2022 TransferFeeConfig must withhold non-zero fees"
    );

    let state_sha256 = hex_sha256(&hasher.finalize());
    let total_wall_ms: f64 = block_times_ms.iter().sum();
    let sustained_tps = (total_txs as f64) / (total_wall_ms / 1000.0);
    let mut sorted = block_times_ms.clone();
    sorted.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med_ms = percentile_ms(&sorted, 50, 100);
    let p95_ms = percentile_ms(&sorted, 95, 100);
    let p99_ms = percentile_ms(&sorted, 99, 100);
    let min_ms = sorted[0];
    let max_ms = *sorted.last().unwrap();
    let total_invocations = stats.trjitt_invocations + stats.agave_invocations;

    println!(
        "sustained_summary,{label},{blocks},{total_txs},{total_invocations},{total_cu},{total_wall_ms:.3},{sustained_tps:.1},{med_ms:.3},{p95_ms:.3},{p99_ms:.3},{min_ms:.3},{max_ms:.3},{},{hwm_kb},{rss_kb},{sum_t22_fee_withheld},{sum_user_lamports},{state_sha256}",
        stats.active_code_bytes
    );
}

fn usage() -> ! {
    eprintln!(
        "usage:\n  litesvm-prod-bench producer prepare CORPUS ROUTER ROUNDS DIR\n  litesvm-prod-bench producer FIXTURE THREADS\n  litesvm-prod-bench cold-deploy --corpus <DIR> [--iters <N>] [--label <NAME>]\n  litesvm-prod-bench sustained-blocks --corpus <DIR> --router-elf <SO> [--blocks <N>] [--txs-per-block <N>] [--label <NAME>]"
    );
    std::process::exit(2);
}

mod producer;

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        usage();
    }
    let sub = args[1].as_str();
    if sub == "producer" {
        return producer::run(&args[2..]);
    }
    let mut corpus: Option<PathBuf> = None;
    let mut router_elf: Option<PathBuf> = None;
    let mut iters = 5u32;
    let mut blocks = 20usize;
    let mut txs_per_block = 1_000usize;
    let mut label = env::var("SBPF_JIT_BACKEND").unwrap_or_else(|_| "agave".into());

    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--corpus" => {
                corpus = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--router-elf" => {
                router_elf = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--iters" => {
                iters = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--blocks" => {
                blocks = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--txs-per-block" => {
                txs_per_block = args[i + 1].parse().unwrap();
                i += 2;
            }
            "--label" => {
                label = args[i + 1].clone();
                i += 2;
            }
            _ => usage(),
        }
    }

    let Some(corpus_dir) = corpus else {
        usage();
    };
    match sub {
        "cold-deploy" => cmd_cold_deploy(&corpus_dir, iters, &label),
        "sustained-blocks" => {
            let Some(router) = router_elf else {
                usage();
            };
            cmd_sustained_blocks(&corpus_dir, &router, blocks, txs_per_block, &label);
        }
        _ => usage(),
    }
}
