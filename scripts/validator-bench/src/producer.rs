//! Signed fixture generation and conflict-free Agave execution batches.
use super::*;
use rayon::prelude::*;
use solana_account::{AccountSharedData, ReadableAccount};
use solana_fee_structure::FeeDetails;
use solana_program_runtime::{
    execution_budget::{SVMTransactionExecutionAndFeeBudgetLimits, SVMTransactionExecutionBudget},
    loaded_programs::{BlockRelation, ForkGraph, ProgramRuntimeEnvironments},
    program_cache_entry::ProgramCacheEntry,
};
use solana_sbpf::program::BuiltinFunctionDefinition;
use solana_svm::{
    account_loader::CheckedTransactionDetails,
    transaction_processing_result::ProcessedTransaction,
    transaction_processor::{TransactionBatchProcessor, TransactionProcessingEnvironment},
};
use solana_svm_callback::{InvokeContextCallback, TransactionProcessingCallback};
use solana_transaction::sanitized::SanitizedTransaction;
use std::{
    collections::HashMap,
    io::{BufWriter, Write},
    sync::{Arc, RwLock},
    time::Instant,
};

const PAIRS: usize = 64;
const BLOCK: usize = 1000;
const BLOCKS: usize = 20;
const SHARED: u8 = 255;
type Bank = HashMap<Address, AccountSharedData>;
struct Shard(Bank);
impl InvokeContextCallback for Shard {}
impl TransactionProcessingCallback for Shard {
    fn get_account_shared_data(&self, key: &Address) -> Option<(AccountSharedData, u64)> {
        self.0.get(key).map(|a| (a.clone(), 0))
    }
}
struct Chain;
impl ForkGraph for Chain {
    fn relationship(&self, a: u64, b: u64) -> BlockRelation {
        use std::cmp::Ordering::*;
        match a.cmp(&b) {
            Less => BlockRelation::Ancestor,
            Equal => BlockRelation::Equal,
            Greater => BlockRelation::Descendant,
        }
    }
}
fn swap(w: &SustainedWorld, pool: Address, g: usize, rounds: u64) -> Instruction {
    let i = g % PAIRS * 2;
    let mut data = vec![1];
    data.extend((1000 + 137 * g as u64 % 50000).to_le_bytes());
    data.extend((rounds - u64::from(g % 4 == 0)).to_le_bytes());
    data.extend([6, ((g / PAIRS) % 2) as u8]);
    Instruction {
        program_id: ROUTER_ID,
        data,
        accounts: vec![
            AccountMeta::new(pool, false),
            AccountMeta::new(w.t22_fee_accts[i], false),
            AccountMeta::new_readonly(w.mint_t22_fee, false),
            AccountMeta::new(w.t22_fee_accts[i + 1], false),
            AccountMeta::new_readonly(w.users[i].pubkey(), true),
            AccountMeta::new_readonly(SPL_TOKEN_2022_ID, false),
        ],
    }
}

// Both runtimes consume this same ordering. The three loader-v3 program
// accounts and their ProgramData accounts come last, in adjacent pairs.
fn prepare(args: &[String]) {
    let w = setup_sustained_world(Path::new(&args[1]), Path::new(&args[2]), 2 * PAIRS);
    let rounds: u64 = args[3].parse().unwrap();
    assert!(rounds > 0);
    let mut accounts = Vec::new();
    let get = |k| w.svm.get_account(&k).unwrap();
    let mut pools = Vec::new();
    for p in 0..PAIRS {
        for i in 2 * p..2 * p + 2 {
            for key in [
                w.users[i].pubkey(),
                w.classic_accts[i],
                w.t22_plain_accts[i],
                w.t22_fee_accts[i],
            ] {
                accounts.push((p as u8, key, get(key)));
            }
        }
        let pool = det_keypair(0x86, p as u32).pubkey();
        pools.push(pool);
        let mut data = vec![0; 128];
        for (i, n) in [1_000_000_000_000u64, 1_000_000_000_000, 30]
            .into_iter()
            .enumerate()
        {
            data[i * 8..i * 8 + 8].copy_from_slice(&n.to_le_bytes());
        }
        accounts.push((
            p as u8,
            pool,
            Account {
                owner: ROUTER_ID,
                lamports: 10_000_000,
                data,
                ..Default::default()
            },
        ));
    }
    for key in [w.mint_classic, w.mint_t22_plain, w.mint_t22_fee] {
        accounts.push((SHARED, key, get(key)));
    }
    for key in [SPL_TOKEN_ID, SPL_TOKEN_2022_ID, ROUTER_ID] {
        let a = get(key);
        assert_eq!(a.owner, bpf_loader_upgradeable::id());
        let programdata = Address::new_from_array(a.data[4..36].try_into().unwrap());
        accounts.push((SHARED, key, a));
        let mut deployed = get(programdata);
        // Rebase the LiteSVM deployment onto the genesis of the execution banks.
        deployed.data[4..12].fill(0);
        accounts.push((SHARED, programdata, deployed));
    }
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(8)
        .build()
        .unwrap();
    for workload in ["W1", "W2"] {
        let mut file =
            BufWriter::new(fs::File::create(format!("{}/{workload}.bin", args[4])).unwrap());
        let txs: Vec<_> = (0..BLOCK * BLOCKS)
            .map(|g| {
                let p = g % PAIRS;
                let payer = &w.users[2 * p];
                let ix = if workload == "W1" {
                    payment(&w, g, g % 20, 2 * p, 2 * p + 1)
                } else {
                    swap(&w, pools[p], g, rounds)
                };
                Transaction::new_signed_with_payer(
                    &[ix],
                    Some(&payer.pubkey()),
                    &[payer],
                    [0xab; 32].into(),
                )
            })
            .collect();
        let start = Instant::now();
        pool.install(|| txs.par_iter().for_each(|tx| tx.verify().unwrap()));
        let elapsed = start.elapsed().as_secs_f64();
        println!(
            "sigverify,{workload},{:.3},{:.1}",
            elapsed * 1000.,
            txs.len() as f64 / elapsed
        );
        file.write_all(b"SVMPROD1").unwrap();
        file.write_all(&(accounts.len() as u64).to_le_bytes())
            .unwrap();
        for (pair, key, a) in &accounts {
            file.write_all(&[*pair, a.executable as u8]).unwrap();
            file.write_all(key.as_ref()).unwrap();
            file.write_all(a.owner.as_ref()).unwrap();
            file.write_all(&a.lamports.to_le_bytes()).unwrap();
            file.write_all(&(a.data.len() as u64).to_le_bytes())
                .unwrap();
            file.write_all(&a.data).unwrap();
        }
        for tx in txs {
            let data = wincode::serialize(&tx).unwrap();
            file.write_all(&(data.len() as u64).to_le_bytes()).unwrap();
            file.write_all(&data).unwrap();
        }
        file.flush().unwrap();
    }
}

pub fn run(args: &[String]) {
    match args {
        [mode, _, _, _, _] if mode == "prepare" => return prepare(args),
        [_, _] => {}
        _ => panic!("producer prepare CORPUS ROUTER ROUNDS DIR | producer FIXTURE THREADS"),
    }

    let threads: usize = args[1].parse().unwrap();
    assert!(matches!(threads, 1 | 8));
    let bytes = fs::read(&args[0]).unwrap();
    let mut b = bytes.as_slice();
    let take = |b: &mut &'_ [u8], n| b.split_off(..n).unwrap().to_vec();
    let word = |b: &mut &[u8]| u64::from_le_bytes(take(b, 8).try_into().unwrap());
    assert_eq!(take(&mut b, 8), b"SVMPROD1");
    let mut bank = Bank::new();
    let mut keys = Vec::new();
    let mut pairs = HashMap::new();
    for _ in 0..word(&mut b) {
        let flags = take(&mut b, 2);
        let key = Address::try_from(take(&mut b, 32).as_slice()).unwrap();
        let owner = Address::try_from(take(&mut b, 32).as_slice()).unwrap();
        let lamports = word(&mut b);
        let len = word(&mut b) as usize;
        let data = take(&mut b, len);
        bank.insert(
            key,
            Account {
                owner,
                lamports,
                data,
                executable: flags[1] != 0,
                rent_epoch: u64::MAX,
            }
            .into(),
        );
        if flags[0] != SHARED {
            pairs.insert(key, flags[0] as usize);
            keys.push((flags[0] as usize % threads, key));
        }
    }
    let svm = new_cold_litesvm();
    let feature_set = LiteSVM::mainnet_feature_set().runtime_features();
    for key in [Clock::id(), Rent::id(), bpf_loader_upgradeable::id()] {
        bank.insert(key, svm.get_account(&key).unwrap().into());
    }
    let graph = Arc::new(RwLock::new(Chain));
    let mut budget =
        SVMTransactionExecutionBudget::new_with_defaults(feature_set.raise_cpi_nesting_limit_to_8);
    budget.compute_unit_limit = 200000;
    let loader =
        solana_syscalls::create_program_runtime_environment(&feature_set, &budget, false, false)
            .unwrap();
    let processor =
        TransactionBatchProcessor::new(1, 0, Arc::downgrade(&graph), Some(loader.clone()));
    processor.add_builtin(
        bpf_loader_upgradeable::id(),
        ProgramCacheEntry::new_builtin(0, solana_bpf_loader_program::Entrypoint::register),
    );
    let env = TransactionProcessingEnvironment {
        feature_set,
        blockhash: [0xab; 32].into(),
        blockhash_lamports_per_signature: 5000,
        program_runtime_environments: ProgramRuntimeEnvironments::new(loader.clone(), loader),
        rent: Rent::default(),
        epoch_total_stake: 0,
        alpenglow_migration_succeeded: false,
    };
    let checks = CheckedTransactionDetails::new(
        None,
        SVMTransactionExecutionAndFeeBudgetLimits {
            budget,
            loaded_accounts_data_size_limit: 64 << 20,
            fee_details: FeeDetails::new(5000, 0),
        },
    );
    let mut shards: Vec<_> = (0..threads).map(|_| Shard(bank.clone())).collect();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .unwrap();
    let mut times = Vec::new();
    let mut cu = vec![0u64; BLOCK * BLOCKS];
    for block in 0..BLOCKS {
        let mut lanes: Vec<Vec<SanitizedTransaction>> = (0..threads).map(|_| Vec::new()).collect();
        for t in 0..BLOCK {
            let n = word(&mut b) as usize;
            let tx: Transaction = wincode::deserialize(&take(&mut b, n)).unwrap();
            assert_eq!(tx.message.recent_blockhash, env.blockhash);
            let g = block * BLOCK + t;
            let sanitized =
                SanitizedTransaction::try_from_legacy_transaction(tx, &Default::default()).unwrap();
            // A wave of 64 consecutive transactions owns 64 disjoint pairs.
            // Reject fixtures that cross the schedule's write partitions.
            for (i, key) in sanitized.message().account_keys().iter().enumerate() {
                if sanitized.message().is_writable(i) {
                    assert_eq!(pairs[key], g % PAIRS);
                } else if let Some(pair) = pairs.get(key) {
                    assert_eq!(*pair, g % PAIRS);
                }
            }
            lanes[g % threads].push(sanitized);
        }
        let bp = processor.new_from(block as u64 + 2, 0);
        bp.fill_missing_sysvar_cache_entries(&shards[0]);
        if block == 0 {
            // Preload the shared cache, discarding all transaction effects.
            for (bank, txs) in shards.iter().zip(&lanes) {
                let batch = &txs[..PAIRS / threads];
                let output = bp.load_and_execute_sanitized_transactions(
                    bank,
                    batch,
                    vec![Ok(checks.clone()); batch.len()],
                    &env,
                    &Default::default(),
                );
                assert!(output.processing_results.into_iter().all(
                    |r| matches!(r,Ok(ProcessedTransaction::Executed(e)) if e.was_successful())
                ));
            }
            reset_runtime_stats();
        }
        let start = Instant::now();
        let consumed: Vec<Vec<u64>> = pool.install(|| {
            shards
                .par_iter_mut()
                .zip(lanes.par_iter())
                .map(|(bank, txs)| {
                    let mut costs = Vec::with_capacity(txs.len());
                    for batch in txs.chunks(PAIRS / threads) {
                        let output = bp.load_and_execute_sanitized_transactions(
                            bank,
                            batch,
                            vec![Ok(checks.clone()); batch.len()],
                            &env,
                            &Default::default(),
                        );
                        assert_eq!(output.processing_results.len(), batch.len());
                        for (tx, result) in batch.iter().zip(output.processing_results) {
                            let ProcessedTransaction::Executed(exec) = result.unwrap() else {
                                panic!("transaction did not execute")
                            };
                            exec.execution_details.status.unwrap();
                            costs.push(exec.execution_details.executed_units);
                            for (i, (key, a)) in
                                exec.loaded_transaction.accounts.into_iter().enumerate()
                            {
                                if tx.message().is_writable(i) {
                                    bank.0.insert(key, a);
                                }
                            }
                        }
                    }
                    costs
                })
                .collect()
        });
        times.push(start.elapsed().as_secs_f64() * 1000.);
        for t in 0..BLOCK {
            let g = block * BLOCK + t;
            cu[g] = consumed[g % threads][t / threads];
        }
    }
    assert!(b.is_empty());
    let mut hash = Sha256::new();
    let mut totals = [0u64; 5];
    for (lane, key) in keys {
        let a = &shards[lane].0[&key];
        if a.data().len() == 128 {
            for (i, off) in [0, 8, 24, 48].into_iter().enumerate() {
                totals[i] += u64::from_le_bytes(a.data()[off..off + 8].try_into().unwrap());
            }
        } else if a.data().len() == 182 {
            let token = StateWithExtensions::<Token2022Account>::unpack(a.data()).unwrap();
            totals[4] += u64::from(
                token
                    .get_extension::<TransferFeeAmount>()
                    .unwrap()
                    .withheld_amount,
            );
        }
        hash.update(key.as_ref());
        hash.update(a.owner().as_ref());
        hash.update(a.lamports().to_le_bytes());
        hash.update(a.data());
    }
    let stats = runtime_stats();
    match stats.backend {
        "agave" => assert_eq!(stats.trjitt_invocations, 0),
        "trjitt" => assert_eq!(stats.agave_invocations, 0),
        other => panic!("invalid backend {other}"),
    }
    let total = times.iter().sum::<f64>();
    println!(
        "cu,{:?}",
        cu.chunks(BLOCK)
            .map(|b| b.iter().sum::<u64>())
            .collect::<Vec<_>>()
    );
    println!("totals,{totals:?}");
    println!("blocks,{times:?}");
    times.sort_by(f64::total_cmp);
    println!(
        "producer,{:.3},{:.1},{:.3},{:.3},{},{:x},{:x},{}",
        total,
        20000000. / total,
        percentile_ms(&times, 50, 100),
        times[18],
        cu.iter().sum::<u64>(),
        hash.finalize(),
        Sha256::digest(cu.iter().flat_map(|n| n.to_le_bytes()).collect::<Vec<_>>()),
        stats.agave_invocations + stats.trjitt_invocations
    );
}
