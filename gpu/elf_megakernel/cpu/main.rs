// Independent live-swap oracle. Each simulation borrows the same pre-bank.
// A separate funded fee payer keeps the snapshot's signer balance unchanged.
use litesvm::LiteSVM;
use rayon::prelude::*;
use solana_account::{Account, ReadableAccount};
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_message::Message;
use solana_transaction::Transaction;
use std::{
    env, fs,
    io::{BufWriter, Write},
    time::Instant,
};
fn u32at(b: &[u8], i: usize) -> usize {
    u32::from_le_bytes(b[i..i + 4].try_into().unwrap()) as usize
}
fn u64at(b: &[u8], i: usize) -> u64 {
    u64::from_le_bytes(b[i..i + 8].try_into().unwrap())
}
fn addr(b: &[u8], i: usize) -> Address {
    Address::new_from_array(b[i..i + 32].try_into().unwrap())
}
fn main() {
    let args: Vec<_> = env::args().collect();
    let buf = fs::read(&args[1]).unwrap();
    let programs = u32at(&buf, 0);
    let count = u32at(&buf, 4);
    let state = u32at(&buf, 8);
    let mut svm = LiteSVM::default()
        .with_mainnet_features()
        .with_builtins()
        .with_lamports(1_000_000_000)
        .with_sysvars()
        .with_feature_accounts()
        .with_sigverify(false)
        .with_blockhash_check(false)
        .with_transaction_history(0);
    let clock = Clock {
        slot: u64at(&buf, 20),
        epoch_start_timestamp: u64at(&buf, 28) as i64,
        epoch: u64at(&buf, 36),
        leader_schedule_epoch: u64at(&buf, 44),
        unix_timestamp: u64at(&buf, 52) as i64,
    };
    svm.set_sysvar(&clock);
    for i in 0..programs {
        let k = addr(&buf, 164 + i * 32);
        svm.add_program(k, &fs::read(format!("{}/elf/{k}.so", args[2])).unwrap())
            .unwrap();
    }
    let bank = &buf[164 + 32 * programs..];
    let packet = &bank[state..];
    let payer = Address::new_from_array([77; 32]);
    svm.set_account(
        payer,
        Account {
            lamports: 1_000_000_000,
            ..Account::default()
        },
    )
    .unwrap();
    let mut keys = vec![];
    for i in 0..count {
        let h = &bank[i * 96..];
        let k = addr(h, 0);
        keys.push(k);
        if u32at(h, 76) != 0 || u64at(h, 64) == 0 {
            continue;
        }
        let off = u32at(h, 80) * 4;
        svm.set_account(
            k,
            Account {
                lamports: u64at(h, 64),
                owner: addr(h, 32),
                data: bank[off..off + u32at(h, 72)].to_vec(),
                executable: false,
                rent_epoch: u64::MAX,
            },
        )
        .unwrap();
    }
    let accounts = (0..u32at(packet, 4))
        .map(|i| {
            let m = u32at(packet, 32 + 4 * i);
            AccountMeta {
                pubkey: keys[m & 0xffffff],
                is_signer: m & (2 << 24) != 0,
                is_writable: m & (1 << 24) != 0,
            }
        })
        .collect();
    let ix = Instruction {
        program_id: addr(&buf, 164),
        accounts,
        data: packet[192..192 + u32at(packet, 12)].to_vec(),
    };
    assert!(ix.program_id.to_string().starts_with("whirLb") && ix.data.len() == 49);
    let n: usize = args[3].parse().unwrap();
    let fee = u32at(&buf, 16) == 0;
    let amount = u64at(&ix.data, 8);
    let transactions: Vec<_> = (0..n)
        .map(|j| {
            let mut x = ix.clone();
            x.data[8..16].copy_from_slice(&(amount + j as u64).to_le_bytes());
            Transaction::new_unsigned(Message::new(&[x], Some(&payer)))
        })
        .collect();
    let mut file = BufWriter::new(fs::File::create(&args[4]).unwrap());
    for threads in [1, 8] {
        let pool = rayon::ThreadPoolBuilder::new()
            .num_threads(threads)
            .build()
            .unwrap();
        let start = Instant::now();
        let results = pool.install(|| {
            transactions
                .par_iter()
                .map(|tx| svm.simulate_transaction(tx.clone()).unwrap())
                .collect::<Vec<_>>()
        });
        let secs = start.elapsed().as_secs_f64();
        // Materialize the comparison stream after the simulation timer.
        let results = results
            .into_iter()
            .map(|r| {
                let mut out = Vec::new();
                for (i, key) in keys.iter().enumerate() {
                    let h = &bank[i * 96..];
                    if let Some((_, a)) = r
                        .post_accounts
                        .iter()
                        .find(|(k, _)| k == key && u32at(h, 76) == 0)
                    {
                        if fee && i == 7 {
                            assert_eq!(a.data().len(), 191);
                            assert_eq!(u32at(a.data(), 179), 2 + (8 << 16));
                            assert_eq!(u64at(a.data(), 183), 5000);
                        }
                        out.extend_from_slice(a.owner().as_ref());
                        out.extend(a.lamports().to_le_bytes());
                        out.extend((a.data().len() as u64).to_le_bytes());
                        out.extend(a.data());
                    } else {
                        assert!(!fee || i != 7);
                        out.extend(&h[32..72]);
                        out.extend((u32at(h, 72) as u64).to_le_bytes());
                        let off = u32at(h, 80) * 4;
                        out.extend(&bank[off..off + u32at(h, 72)]);
                    }
                }
                (r.meta.compute_units_consumed, out)
            })
            .collect::<Vec<_>>();
        let cu: u64 = results.iter().map(|r| r.0).sum();
        println!(
            "threads={threads} swaps={n} cu={cu} seconds={secs:.6} swaps/s={:.1} gcu/s={:.6}",
            n as f64 / secs,
            cu as f64 / secs / 1e9
        );
        if threads == 1 {
            if fee {
                println!(
                    "verified {} withheld units per destination for {n} swaps",
                    5000
                );
            } else {
                let reference =
                    fs::read(std::path::Path::new(&args[1]).with_extension("post")).unwrap();
                assert!(
                    results[0].1 == reference && results[0].0 == u32at(&buf, 16) as u64,
                    "captured account postimage mismatch"
                );
            }
            for (cost, row) in results {
                file.write_all(&cost.to_le_bytes()).unwrap();
                file.write_all(&row).unwrap();
            }
            file.flush().unwrap();
        } else {
            use std::io::Read;
            let mut check = std::io::BufReader::new(fs::File::open(&args[4]).unwrap());
            for (cost, row) in results {
                let mut bytes = vec![0; 8 + row.len()];
                check.read_exact(&mut bytes).unwrap();
                assert!(u64at(&bytes, 0) == cost && bytes[8..] == row);
            }
        }
    }
}
