use litesvm::LiteSVM;
use rayon::prelude::*;
use sha2::{Digest, Sha256};
use solana_account::{Account, ReadableAccount};
use solana_address::Address;
use solana_transaction::versioned::VersionedTransaction;
use std::{
    collections::{HashMap, HashSet},
    env, fs,
    time::Instant,
};

fn take<'a>(s: &mut &'a [u8], n: usize) -> &'a [u8] {
    let (a, b) = s.split_at(n);
    *s = b;
    a
}
fn var(s: &mut &[u8]) -> u64 {
    let mut x = 0;
    for i in 0..10 {
        let n = take(s, 1)[0];
        x |= ((n & 127) as u64) << (i * 7);
        if n < 128 {
            return x;
        }
    }
    panic!("bad varint")
}
fn fields(mut s: &[u8]) -> impl Iterator<Item = (u64, u64, &[u8])> {
    std::iter::from_fn(move || {
        if s.is_empty() {
            return None;
        }
        let t = var(&mut s);
        let (n, b) = match t & 7 {
            0 => (var(&mut s), &[][..]),
            1 => (
                u64::from_le_bytes(take(&mut s, 8).try_into().unwrap()),
                &[][..],
            ),
            2 => {
                let len = var(&mut s);
                (0, take(&mut s, len as usize))
            }
            _ => panic!("bad wire type {t}"),
        };
        Some((t >> 3, n, b))
    })
}
fn val(s: &[u8], tag: u64) -> u64 {
    fields(s).find(|e| e.0 == tag).unwrap().1
}
fn bytes(s: &[u8], tag: u64) -> &[u8] {
    fields(s).find(|e| e.0 == tag).unwrap().2
}
fn key(s: &[u8], tag: u64) -> Address {
    Address::try_from(bytes(s, tag)).unwrap()
}
fn word(s: &mut &[u8]) -> u32 {
    u32::from_le_bytes(take(s, 4).try_into().unwrap())
}
fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1000.
}
fn hwm() -> u64 {
    fs::read_to_string("/proc/self/status")
        .unwrap()
        .lines()
        .find(|s| s.starts_with("VmHWM"))
        .unwrap()
        .split_whitespace()
        .nth(1)
        .unwrap()
        .parse()
        .unwrap()
}
fn fingerprint(svm: &LiteSVM, key: &Address) -> [u32; 8] {
    let mut h = Sha256::new();
    h.update(key.as_ref());
    if let Some(acc) = svm.accounts_db().inner.get(key) {
        h.update(acc.lamports().to_le_bytes());
        h.update(acc.owner().as_ref());
        h.update([acc.executable() as u8]);
        h.update(acc.rent_epoch().to_le_bytes());
        h.update(acc.data());
    }
    let digest = h.finalize();
    std::array::from_fn(|i| u32::from_le_bytes(digest[i * 4..i * 4 + 4].try_into().unwrap()))
}
fn main() {
    let a: Vec<_> = env::args().collect();
    let start: u64 = a[1].parse().unwrap();
    let count: u64 = a[2].parse().unwrap();
    let repeats: usize = a[3].parse().unwrap();
    let parallel = rayon::current_num_threads() > 1;
    let root = env::var("SOLCAP_DIR").unwrap();
    let mut seen = HashSet::new();
    let mut vm = None;
    let mut queue = Vec::<[u8; 32]>::new();
    let mut parent_time = None;
    let mut parent_hash = [0; 32];
    let mut loaded = HashSet::new();
    for slot in start..start + count {
        let begin = Instant::now();
        let read = |ext: &str| fs::read(format!("{root}/block-{slot}.{ext}")).unwrap();
        let footer = read("footer");
        assert_eq!(&footer[..8], b"SOLCAP01");
        assert_eq!(footer[48], u8::from(slot == start));
        let ctx = read("blockctx");
        let bank = bytes(&ctx, 6);
        assert_eq!(val(bank, 4), slot);
        assert_eq!(val(bank, 5), slot - 1);
        let poh: [u8; 32] = bytes(bank, 10).try_into().unwrap();
        if slot == start {
            queue.extend(
                fields(bank)
                    .filter(|x| x.0 == 1)
                    .map(|x| <[u8; 32]>::try_from(bytes(x.2, 1)).unwrap()),
            );
            parent_hash.copy_from_slice(bytes(bank, 11));
            let ids: Vec<_> = fields(bytes(bank, 16)).map(|x| x.1).collect();
            let mut svm = LiteSVM::capture_features(&ids);
            svm.set_epoch_stakes(
                fields(bank)
                    .filter(|x| x.0 == 17)
                    .map(|x| (key(x.2, 1), val(x.2, 3))),
            )
            .unwrap();
            vm = Some(svm);
        }
        let svm = vm.as_mut().unwrap();
        svm.set_latest_blockhash((*queue.last().unwrap()).into());
        let mut programs = HashSet::new();
        for (_, _, b) in fields(&ctx).filter(|x| x.0 == 2) {
            let k = key(b, 1);
            let executable = val(b, 4) != 0;
            if executable && key(b, 6) != solana_sdk_ids::native_loader::ID {
                programs.insert(k);
            }
            if !seen.insert(k) {
                continue;
            }
            let acc = Account {
                lamports: val(b, 2),
                executable,
                owner: key(b, 6),
                data: bytes(b, 9).to_vec(),
                rent_epoch: u64::MAX,
            };
            svm.set_account_no_checks(k, acc.into());
        }
        svm.capture_slot(slot, slot - 1, parent_hash, parent_time);
        let mut f = &footer[49..];
        if take(&mut f, 1)[0] != 0 {
            take(&mut f, 2048);
        }
        if take(&mut f, 1)[0] != 0 {
            take(&mut f, 8);
        }
        assert_eq!(take(&mut f, 1)[0], 1);
        parent_time =
            Some((u64::from_le_bytes(take(&mut f, 8).try_into().unwrap()) / 1_000_000_000) as i64);
        let wire = read("wire");
        let mut w = &wire[..];
        assert_eq!(take(&mut w, 8), b"SVMWIRE1");
        let mut txs = Vec::new();
        while !w.is_empty() {
            let n = u16::from_le_bytes(take(&mut w, 2).try_into().unwrap());
            let raw = take(&mut w, n as usize);
            let tx: VersionedTransaction = wincode::deserialize(raw).unwrap();
            assert!(wincode::serialize(&tx).unwrap() == raw);
            txs.push(tx);
        }
        assert_eq!(fields(&ctx).filter(|x| x.0 == 1).count(), txs.len());
        drop(ctx);
        let entries = read("entries");
        let mut e = &entries[..];
        assert_eq!(take(&mut e, 8), b"SOLENT01");
        let mut batches = Vec::new();
        let mut end = 0;
        let mut last = &[][..];
        for _ in 0..word(&mut e) {
            take(&mut e, 8);
            last = take(&mut e, 32);
            let n = word(&mut e) as usize;
            if n > 0 {
                batches.push(end..end + n);
                end += n;
            }
        }
        assert!(e.is_empty() && last == poh && end == txs.len());
        let verify = Instant::now();
        txs.par_iter().for_each(|t| {
            t.verify_and_hash_message().unwrap();
        });
        let sig = ms(verify);
        let txs: Vec<_> = txs
            .into_iter()
            .map(|tx| svm.sanitize_transaction(tx, false).unwrap())
            .collect();
        let mut needed = HashSet::new();
        let entries = batches;
        let mut batches = Vec::new();
        for b in &entries {
            let mut first = b.start;
            let mut access = HashMap::new();
            for i in b.clone() {
                let tx = &txs[i];
                let msg = tx.message();
                if msg
                    .account_keys()
                    .iter()
                    .enumerate()
                    .any(|(j, k)| access.get(k).is_some_and(|&old| old || msg.is_writable(j)))
                {
                    batches.push(first..i);
                    first = i;
                    access.clear();
                }
                for (j, k) in msg.account_keys().iter().enumerate() {
                    let wr = msg.is_writable(j);
                    if let Some(old) = access.insert(*k, wr) {
                        assert!(!old && !wr, "entry conflict {slot} {b:?}");
                    }
                    if programs.contains(k) {
                        needed.insert(*k);
                    }
                }
            }
            batches.push(first..b.end);
        }
        eprintln!(
            "slot {slot} entries {} batches {}",
            entries.len(),
            batches.len()
        );
        let mut needed: Vec<_> = needed.into_iter().collect();
        needed.sort();
        for k in needed {
            if loaded.insert(k) {
                let acc = svm.get_account(&k).unwrap();
                svm.set_account(k, acc)
                    .unwrap_or_else(|e| panic!("load {k} {e:?}"));
            }
        }
        let setup = ms(begin) - sig;
        let base = (repeats > 1).then(|| svm.clone());
        for rep in 0..repeats {
            if rep > 0 {
                *svm = base.as_ref().unwrap().clone();
            }
            let mut outcomes = Vec::new();
            let export = rep == 0 && env::var_os("EXPORT").is_some();
            let mut versions = HashMap::new();
            let mut transitions = Vec::new();
            let t = Instant::now();
            for b in &batches {
                let slice = &txs[b.clone()];
                let run = |tx: &solana_transaction::sanitized::SanitizedTransaction| {
                    let hash = tx.message().recent_blockhash().to_bytes();
                    svm.capture_execute(tx, queue.iter().rev().take(151).any(|h| *h == hash))
                };
                let results: Vec<_> = if parallel && slice.len() > 1 {
                    slice.par_iter().map(run).collect()
                } else {
                    slice.iter().map(run).collect()
                };
                for (tx, (r, payer)) in slice.iter().zip(results) {
                    outcomes.push((
                        r.tx_result.clone(),
                        r.compute_units_consumed,
                        r.fee,
                        r.inner_instructions.clone(),
                        r.included,
                    ));
                    if export {
                        for k in tx.message().account_keys().iter() {
                            versions.entry(*k).or_insert_with(|| fingerprint(svm, k));
                        }
                    }
                    svm.capture_commit(tx, r, payer);
                    if export {
                        for (j, k) in tx.message().account_keys().iter().enumerate() {
                            let v = versions.get_mut(k).unwrap();
                            transitions.push(*v);
                            if tx.message().is_writable(j) {
                                *v = fingerprint(svm, k);
                            }
                            transitions.push(*v);
                        }
                    }
                }
            }
            let execute = ms(t);
            let mut digest = Sha256::new();
            let mut total = 0;
            let mut ok = 0;
            let mut excluded = 0;
            let mut schedule = Vec::<u32>::new();
            let mut keys = HashMap::new();
            let mut changes = transitions.into_iter();
            for (i, (status, cu, fee, inner, included)) in outcomes.iter().enumerate() {
                if !included {
                    excluded += 1;
                }
                if rep == 0 && env::var_os("TRACE").is_some() {
                    eprintln!("tx {i} {cu} {status:?} {included}");
                }
                total += cu;
                ok += usize::from(status.is_ok());
                digest.update(format!("{i} {status:?} {cu} {fee} {included} {inner:?}\n"));
                let m = txs[i].message();
                schedule.extend([
                    *cu as u32,
                    m.account_keys().len() as u32,
                    inner.iter().map(|v| v.len() as u32).sum(),
                    u32::from(status.is_ok()),
                ]);
                for (j, k) in m.account_keys().iter().enumerate() {
                    let next = keys.len() as u32;
                    let id = *keys.entry(*k).or_insert(next);
                    schedule.push(id * 2 + u32::from(m.is_writable(j)));
                    if export {
                        schedule.extend(changes.next().unwrap());
                        schedule.extend(changes.next().unwrap());
                    }
                }
                for (outer, calls) in inner.iter().enumerate() {
                    for call in calls {
                        schedule.push(
                            (outer as u32) << 16
                                | (call.stack_height as u32) << 8
                                | call.instruction.program_id_index as u32,
                        );
                    }
                }
            }
            if export {
                assert!(changes.next().is_none());
                let mut data = Vec::new();
                for n in [
                    slot as u32,
                    end as u32,
                    keys.len() as u32,
                    schedule.len() as u32,
                ]
                .into_iter()
                .chain(schedule)
                {
                    data.extend(n.to_le_bytes());
                }
                fs::write(format!("{slot}.sched"), data).unwrap();
            }
            let mut sorted: Vec<_> = svm.accounts_db().inner.iter().collect();
            sorted.sort_by_key(|x| *x.0);
            for (k, acc) in sorted {
                digest.update(k.as_ref());
                digest.update(acc.lamports().to_le_bytes());
                digest.update(acc.owner().as_ref());
                digest.update([acc.executable() as u8]);
                digest.update(acc.rent_epoch().to_le_bytes());
                digest.update((acc.data().len() as u64).to_le_bytes());
                digest.update(acc.data());
            }
            let stats = solana_sbpf::trjitt_jit::runtime_stats();
            println!("{slot} {rep} {end} {ok} {excluded} {total} {sig:.3} {setup:.3} {execute:.3} {} {} {} {} {:x}",stats.active_code_bytes,hwm(),stats.agave_invocations,stats.trjitt_invocations,digest.finalize());
        }
        parent_hash.copy_from_slice(&footer[16..48]);
        queue.push(poh);
    }
}
