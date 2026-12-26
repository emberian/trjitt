// Copyright 2026 The rattlesnake Authors
// SPDX-License-Identifier: Apache-2.0

//! Adapted from research/defi-braid/generator/src/workload.rs.
//! Frame the committed wires in ledger order. A conflict closes the current
//! entry. We never move a later transaction into an earlier entry.

use {
    crate::{
        EPOCH, Reference,
        parent::{BuiltParent, det_seed},
        world::sha as sha256,
    },
    serde_json::{Value, json},
    sha2::{Digest, Sha256},
    solana_pubkey::Pubkey,
    solana_transaction::versioned::VersionedTransaction,
    std::{
        collections::{BTreeSet, HashSet},
        fs::{self, File},
        io::Write,
        path::Path,
    },
};

const ROW_LEN: usize = 384;
const RECEIPT_LEN: usize = 72;
const SHRED_VERSION: u16 = 50093;

pub struct Block {
    entries: Vec<Vec<u8>>,
    pub tip: [u8; 32],
    versions: [u64; 3],
    signatures: u32,
}

fn sha256_file(p: &Path) -> String {
    let bytes = fs::read(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()));
    format!("{:x}", Sha256::digest(&bytes))
}

fn signature_merkle_root(sigs: &[[u8; 64]]) -> [u8; 32] {
    let mut level: Vec<[u8; 32]> = sigs.iter().map(|s| sha256(&[&[0u8], s])).collect();
    while level.len() > 1 {
        level = level
            .chunks(2)
            .map(|pair| sha256(&[&[1u8], &pair[0], pair.last().unwrap()]))
            .collect();
    }
    level[0]
}

fn zstd_pack_with_size(raw: &[u8]) -> Vec<u8> {
    let mut cctx = zstd::zstd_safe::CCtx::create();
    cctx.set_parameter(zstd::zstd_safe::CParameter::CompressionLevel(3))
        .unwrap();
    cctx.set_parameter(zstd::zstd_safe::CParameter::ContentSizeFlag(true))
        .unwrap();
    cctx.set_pledged_src_size(Some(raw.len() as u64)).unwrap();
    let mut out = vec![0u8; zstd::zstd_safe::compress_bound(raw.len())];
    let n = cctx.compress2(&mut out, raw).unwrap();
    out.truncate(n);
    out
}

fn encode_header_marker(parent_slot: u64, parent_block_id: &[u8; 32]) -> Vec<u8> {
    let mut b = Vec::with_capacity(54);
    b.extend_from_slice(&0u64.to_le_bytes()); // marker tag
    b.extend_from_slice(&1u16.to_le_bytes()); // VersionedBlockMarker::V1
    b.push(1u8); // BlockMarkerV1::BlockHeader
    b.extend_from_slice(&41u16.to_le_bytes()); // 1 + 8 + 32
    b.push(1u8); // VersionedBlockHeader::V1
    b.extend_from_slice(&parent_slot.to_le_bytes());
    b.extend_from_slice(parent_block_id);
    b
}

fn encode_footer_marker(bank_hash: &[u8; 32], nanos: u64) -> Vec<u8> {
    let agent = b"complected/1.0";
    let payload_len = (1 + 32 + 8 + 1 + agent.len() + 3) as u16;
    let mut b = Vec::with_capacity(13 + payload_len as usize);
    b.extend_from_slice(&0u64.to_le_bytes()); // marker tag
    b.extend_from_slice(&1u16.to_le_bytes()); // VersionedBlockMarker::V1
    b.push(0u8); // BlockMarkerV1::BlockFooter
    b.extend_from_slice(&payload_len.to_le_bytes());
    b.push(1u8); // VersionedBlockFooter::V1
    b.extend_from_slice(bank_hash);
    b.extend_from_slice(&nanos.to_le_bytes());
    b.push(agent.len() as u8);
    b.extend_from_slice(agent);
    b.extend_from_slice(&[0u8, 0u8, 0u8]); // no finalization / skip / notar reward certs
    b
}

fn join_components(parts: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&(parts.len() as u32).to_le_bytes());
    for p in parts {
        out.extend_from_slice(&(p.len() as u32).to_le_bytes());
    }
    out.resize((out.len() + 7) & !7, 0);
    for p in parts {
        out.extend_from_slice(p);
    }
    out
}

fn split_components(b: &[u8]) -> Vec<Vec<u8>> {
    let n = u32::from_le_bytes(b[0..4].try_into().unwrap()) as usize;
    let mut at = (4 + 4 * n + 7) & !7;
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let len = u32::from_le_bytes(b[4 + 4 * i..8 + 4 * i].try_into().unwrap()) as usize;
        out.push(b[at..at + len].to_vec());
        at += len;
    }
    out
}

impl Block {
    pub fn build(r: &Reference, named: &mut BTreeSet<Pubkey>) -> Self {
        let mut block = Block {
            entries: vec![],
            tip: r.blockhash().to_bytes(),
            versions: [0; 3],
            signatures: 0,
        };
        let mut seen = HashSet::new();
        let mut writers = HashSet::new();
        let mut sigs = Vec::new();
        let mut bytes = Vec::new();
        let mut input = r.txs.as_slice();
        while !input.is_empty() {
            let len = u16::from_le_bytes(input[1..3].try_into().unwrap()) as usize;
            let wire = &input[3..3 + len];
            input = &input[3 + len..];
            let tx: VersionedTransaction = wincode::deserialize(wire).unwrap();
            let msg = &tx.message;
            let keys = msg.static_account_keys();
            let h = msg.header();
            let mut locks = Vec::new();
            for (i, &k) in keys.iter().enumerate() {
                let write = if i < h.num_required_signatures as usize {
                    i < (h.num_required_signatures - h.num_readonly_signed_accounts) as usize
                } else {
                    i < keys.len() - h.num_readonly_unsigned_accounts as usize
                };
                locks.push((k, write));
            }
            block.versions[msg.address_table_lookups().is_some() as usize] += 1;
            for l in msg.address_table_lookups().unwrap_or_default() {
                let data = r.data(&l.account_key);
                for (indices, w) in [(&l.writable_indexes, true), (&l.readonly_indexes, false)] {
                    for &idx in indices {
                        let p = 56 + 32 * idx as usize;
                        locks.push((Pubkey::try_from(&data[p..p + 32]).unwrap(), w));
                    }
                }
            }
            if locks
                .iter()
                .any(|(k, w)| writers.contains(k) || (*w && seen.contains(k)))
            {
                block.finish_entry(&mut sigs, &mut bytes);
                seen.clear();
                writers.clear();
            }
            for (k, w) in locks {
                named.insert(k);
                seen.insert(k);
                if w {
                    writers.insert(k);
                }
            }
            assert_eq!(tx.signatures.len(), 1, "storm signs with the payer alone");
            sigs.push(tx.signatures[0].into());
            bytes.extend_from_slice(wire);
        }
        if !sigs.is_empty() {
            block.finish_entry(&mut sigs, &mut bytes);
        }
        block.tip = sha256(&[&block.tip]);
        assert_eq!(block.signatures, r.n_txs);
        block
    }

    fn finish_entry(&mut self, sigs: &mut Vec<[u8; 64]>, bytes: &mut Vec<u8>) {
        self.tip = sha256(&[&self.tip, &signature_merkle_root(sigs)]);
        let mut entry = 1u64.to_le_bytes().to_vec();
        entry.extend(self.tip);
        entry.extend((sigs.len() as u64).to_le_bytes());
        entry.append(bytes);
        self.entries.push(entry);
        self.signatures += sigs.len() as u32;
        sigs.clear();
    }
}

pub fn generate_blocks(
    parent: &BuiltParent,
    blocks: Vec<Block>,
    out_window: &Path,
    fixture: &Value,
) {
    let num_blocks = blocks.len();
    let mut slots_idx = Vec::with_capacity((num_blocks + 1) * ROW_LEN);
    // Row 0: parent slot row
    {
        let mut r0 = [0u8; ROW_LEN];
        r0[0..8].copy_from_slice(&parent.parent_slot.to_le_bytes());
        r0[8..16].copy_from_slice(&parent.parent_of_parent_slot.to_le_bytes());
        r0[16..20].copy_from_slice(&4u32.to_le_bytes()); // PARENT flag
        r0[72..80].copy_from_slice(&parent.parent_height.to_le_bytes());
        r0[80..88].copy_from_slice(&parent.parent_time_secs.to_le_bytes());
        r0[88..90].copy_from_slice(&parent.parent_leader_rank.to_le_bytes());
        r0[90..92].copy_from_slice(&parent.parent_leader_pub_rank.to_le_bytes());
        r0[96..128].copy_from_slice(parent.parent_leader_id.as_ref());
        r0[128..160].copy_from_slice(parent.parent_leader_vote.as_ref());
        r0[160..192].copy_from_slice(parent.parent_block_id.as_ref());
        r0[224..256].copy_from_slice(parent.parent_bank_hash.as_ref());
        r0[256..288].copy_from_slice(parent.parent_blockhash.as_ref());
        slots_idx.extend_from_slice(&r0);
    }

    let mut blocks_file = File::create(out_window.join("blocks.bin")).unwrap();
    let mut blocks_offset = 0u64;
    let mut total_txs = 0u64;
    let mut total_sigs = 0u64;
    let mut total_entries = 0u64;
    let mut total_raw_bytes = 0u64;
    let mut tx_versions = [0u64; 3]; // [legacy, v0, v1]

    let mut prev_slot = parent.parent_slot;
    let mut prev_block_id: [u8; 32] = parent.parent_block_id.to_bytes();
    for (b_idx, block) in blocks.into_iter().enumerate() {
        let slot = prev_slot + 1;
        let height = parent.parent_height + 1 + b_idx as u64;
        let nanos =
            parent.parent_time_secs as u64 * 1_000_000_000 + (b_idx as u64 + 2) * 400_000_000;
        let time_secs = (nanos / 1_000_000_000) as i64;
        let sched_rank = parent.schedule[((slot % 432_000) / 4) as usize];
        let (leader_vote, leader_id, leader_pub_rank) = parent.leaders_by_rank[sched_rank as usize];
        let header_comp = encode_header_marker(prev_slot, &prev_block_id);
        let footer_comp = encode_footer_marker(&[0; 32], nanos);
        let mut components = vec![header_comp.clone()];
        for batch in block.entries.chunks(block.entries.len().div_ceil(8).max(1)) {
            let mut data = (batch.len() as u64).to_le_bytes().to_vec();
            for entry in batch {
                data.extend(entry);
            }
            components.push(data);
        }
        components.push(footer_comp.clone());
        let chain_hash = block.tip;
        let block_sig_count = block.signatures;
        let ordered_tx_count = block.signatures;
        for (sum, n) in tx_versions.iter_mut().zip(block.versions) {
            *sum += n;
        }

        // Final tick batch: 1 entry, `num_hashes = 1`, `0` transactions
        let mut tick_batch = Vec::with_capacity(56);
        tick_batch.extend_from_slice(&1u64.to_le_bytes()); // 1 entry in batch
        tick_batch.extend_from_slice(&1u64.to_le_bytes()); // num_hashes = 1
        tick_batch.extend_from_slice(&chain_hash);
        tick_batch.extend_from_slice(&0u64.to_le_bytes()); // 0 transactions (tick)
        components.push(tick_batch);

        let block_entries = (block.entries.len() + 1) as u32;
        let raw_block = join_components(&components);
        let packed_block = zstd_pack_with_size(&raw_block);
        let block_id = det_seed("block_id", slot);

        let mut row = [0u8; ROW_LEN];
        row[0..8].copy_from_slice(&slot.to_le_bytes());
        row[8..16].copy_from_slice(&prev_slot.to_le_bytes());
        row[16..20].copy_from_slice(&2u32.to_le_bytes()); // PACKED
        row[20..24].copy_from_slice(&(components.len() as u32).to_le_bytes());
        row[24..32].copy_from_slice(&blocks_offset.to_le_bytes());
        row[32..40].copy_from_slice(&(packed_block.len() as u64).to_le_bytes());
        row[40..48].copy_from_slice(&total_txs.to_le_bytes());
        row[48..52].copy_from_slice(&ordered_tx_count.to_le_bytes());
        row[52..56].copy_from_slice(&block_entries.to_le_bytes());
        row[60..64].copy_from_slice(&block_sig_count.to_le_bytes());
        row[72..80].copy_from_slice(&height.to_le_bytes());
        row[80..88].copy_from_slice(&time_secs.to_le_bytes());
        row[88..90].copy_from_slice(&sched_rank.to_le_bytes());
        row[90..92].copy_from_slice(&leader_pub_rank.to_le_bytes());
        row[96..128].copy_from_slice(leader_id.as_ref());
        row[128..160].copy_from_slice(leader_vote.as_ref());
        row[160..192].copy_from_slice(&block_id);
        row[192..224].copy_from_slice(&prev_block_id);
        row[256..288].copy_from_slice(&chain_hash);
        row[288..292].copy_from_slice(&((header_comp.len() - 8) as u32).to_le_bytes());
        row[292..296].copy_from_slice(&((footer_comp.len() - 8) as u32).to_le_bytes());
        row[296..304].copy_from_slice(&(raw_block.len() as u64).to_le_bytes());
        slots_idx.extend_from_slice(&row);

        blocks_file.write_all(&packed_block).unwrap();
        blocks_offset += packed_block.len() as u64;
        let pad = ((8 - (blocks_offset % 8)) % 8) as usize;
        if pad > 0 {
            blocks_file.write_all(&[0u8; 8][..pad]).unwrap();
            blocks_offset += pad as u64;
        }

        total_txs += ordered_tx_count as u64;
        total_sigs += block_sig_count as u64;
        total_entries += block_entries as u64;
        total_raw_bytes += raw_block.len() as u64;

        prev_slot = slot;
        prev_block_id = block_id;
    }

    blocks_file.flush().unwrap();
    fs::write(out_window.join("slots.idx"), &slots_idx).unwrap();
    // Placeholder zeroed `receipts.bin` before stock Agave `--record` pass fills bank hashes & receipts
    fs::write(
        out_window.join("receipts.bin"),
        vec![0u8; (total_txs as usize) * RECEIPT_LEN],
    )
    .unwrap();

    write_window_json(
        out_window,
        num_blocks as u64,
        total_txs,
        0,
        total_sigs,
        0,
        total_entries,
        total_raw_bytes,
        tx_versions,
        parent.accounts_count,
        parent.accounts_absent,
        parent.accounts_bytes,
        parent.programs_count,
        parent.program_data_bytes,
        json!({"seed":fixture["seed"],"units_per_slot":fixture["units_per_slot"],"programs":fixture["programs"]}),
    );
    println!(
        "generated {num_blocks} Complected DeFi blocks: {total_txs} transactions ({total_sigs} signatures, {total_entries} entries, v0={}, legacy={})",
        tx_versions[1], tx_versions[0]
    );
}

#[allow(clippy::too_many_arguments)]
fn write_window_json(
    out_window: &Path,
    num_blocks: u64,
    transactions: u64,
    failed: u64,
    signatures: u64,
    units: u64,
    entries: u64,
    bytes_of_blocks: u64,
    tx_versions: [u64; 3],
    present_accounts: usize,
    absent_accounts: usize,
    account_bytes: u64,
    programs: usize,
    program_data_bytes: u64,
    source: Value,
) {
    let slots_bytes = fs::read(out_window.join("slots.idx")).unwrap();
    let mut leaders = std::collections::BTreeSet::new();
    for r in slots_bytes.chunks_exact(ROW_LEN).skip(1) {
        if u32::from_le_bytes(r[16..20].try_into().unwrap()) & 1 == 0 {
            leaders.insert(r[96..128].to_vec());
        }
    }

    let parent_json: Value =
        serde_json::from_slice(&fs::read(out_window.join("parent/parent.json")).unwrap()).unwrap();
    let mut files = serde_json::Map::new();
    fn walk_files(base: &Path, cur: &Path, out: &mut serde_json::Map<String, Value>) {
        let mut entries: Vec<_> = fs::read_dir(cur)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        entries.sort();
        for p in entries {
            if p.is_dir() {
                walk_files(base, &p, out);
            } else {
                let rel = p.strip_prefix(base).unwrap().to_string_lossy().into_owned();
                if rel != "window.json" && rel != "SHA256SUMS" && !rel.ends_with(".part") {
                    out.insert(rel, json!(sha256_file(&p)));
                }
            }
        }
    }
    walk_files(out_window, out_window, &mut files);

    let cut = fs::read(out_window.join("receipts.bin"))
        .unwrap()
        .chunks_exact(RECEIPT_LEN)
        .filter(|r| r[36] & 1 != 0)
        .count();
    let w = json!({
        "format": 3,
        "parent": parent_json,
        "shred_version": SHRED_VERSION,
        "epoch": EPOCH,
        "slots": num_blocks,
        "produced": num_blocks,
        "skipped": 0,
        "totals": {
            "transactions": transactions,
            "failed": failed,
            "signatures": signatures,
            "units": units,
            "entries": entries,
            "bytes_of_blocks": bytes_of_blocks,
            "leaders": leaders.len(),
            "logs_cut": cut,
            "transaction_versions": tx_versions,
        },
        "accounts": {
            "present": present_accounts,
            "absent": absent_accounts,
            "bytes": account_bytes,
            "programs": programs,
            "program_data_bytes": program_data_bytes,
        },
        "sources": {
            "blocks": source,
            "receipts": "stock Agave 4.5.1 serial replay (--record)",
            "accounts": "synthetic Alpenglow MainnetBeta parent Bank at slot 484000000 (epoch 1120)",
            "parent": "solana_runtime::snapshot_bank_utils::bank_to_full_snapshot_archive",
        },
        "files": files,
    });
    fs::write(
        out_window.join("window.json"),
        format!("{}\n", serde_json::to_string_pretty(&w).unwrap()),
    )
    .unwrap();
}

/// Injects stock Agave 4.5.1's recorded bank hashes, leaders, and 72-byte receipts into
/// `blocks.bin` (re-packing each zstd frame), `slots.idx`, `receipts.bin`, `window.json`, and `SHA256SUMS`.
pub fn finalize_window(out_window: &Path, record_path: &Path) {
    let mut rows = fs::read(out_window.join("slots.idx")).expect("slots.idx");
    let old_blocks = fs::read(out_window.join("blocks.bin")).expect("blocks.bin");
    let record = fs::read(record_path).expect("record file");
    let w_old: Value =
        serde_json::from_slice(&fs::read(out_window.join("window.json")).unwrap()).unwrap();

    let count = rows.chunks_exact(ROW_LEN).skip(1).count();
    assert_eq!(rows.len(), (count + 1) * ROW_LEN);
    assert_eq!(w_old["slots"], count);
    let (banks, receipts) = record.split_at(96 * count);
    let total_txs = receipts.len() / RECEIPT_LEN;

    assert_eq!(
        record.len(),
        96 * count + RECEIPT_LEN * w_old["totals"]["transactions"].as_u64().unwrap() as usize
    );
    assert!(
        !out_window.join("SHA256SUMS").exists(),
        "window already finalized"
    );
    let mut new_blocks = File::create(out_window.join("blocks.bin.part")).unwrap();
    let mut new_offset = 0u64;
    let mut total_failed = 0u64;
    let mut total_units = 0u64;
    let mut min_block_cu = u64::MAX;
    let mut max_block_cu = 0u64;

    for (r, bank) in rows
        .chunks_exact_mut(ROW_LEN)
        .skip(1)
        .zip(banks.chunks_exact(96))
    {
        let (hash, leader) = bank.split_at(32);
        let old_at = u64::from_le_bytes(r[24..32].try_into().unwrap()) as usize;
        let old_len = u64::from_le_bytes(r[32..40].try_into().unwrap()) as usize;
        let raw_len = u64::from_le_bytes(r[296..304].try_into().unwrap()) as usize;

        let raw = zstd::bulk::decompress(&old_blocks[old_at..old_at + old_len], raw_len)
            .expect("decompress block");
        let mut parts = split_components(&raw);
        let footer_idx = parts.len() - 2;
        parts[footer_idx][14..46].copy_from_slice(hash);
        let updated_raw = join_components(&parts);
        assert_eq!(updated_raw.len(), raw_len);
        let packed = zstd_pack_with_size(&updated_raw);

        let first_tx = u64::from_le_bytes(r[40..48].try_into().unwrap()) as usize;
        let n_tx = u32::from_le_bytes(r[48..52].try_into().unwrap()) as usize;
        let block_recs = &receipts[first_tx * RECEIPT_LEN..(first_tx + n_tx) * RECEIPT_LEN];

        let mut failed = 0u32;
        let mut units = 0u64;
        let mut fee_only = 0u32;
        for rec in block_recs.chunks_exact(RECEIPT_LEN) {
            if rec[0] != 0 {
                failed += 1;
            }
            if (u32::from_le_bytes(rec[36..40].try_into().unwrap()) & 6) != 0 {
                fee_only += 1;
            }
            units += u32::from_le_bytes(rec[32..36].try_into().unwrap()) as u64;
        }
        assert_eq!(
            fee_only, 0,
            "unexpected FeesOnly transaction in Complected DeFi block"
        );

        r[24..32].copy_from_slice(&new_offset.to_le_bytes());
        r[32..40].copy_from_slice(&(packed.len() as u64).to_le_bytes());
        r[56..60].copy_from_slice(&failed.to_le_bytes());
        r[64..72].copy_from_slice(&units.to_le_bytes());
        assert_eq!(
            &r[96..160],
            leader,
            "recorded leader disagrees with schedule"
        );
        assert_ne!(hash, &[0; 32], "missing bank hash");
        r[224..256].copy_from_slice(hash);

        new_blocks.write_all(&packed).unwrap();
        new_offset += packed.len() as u64;
        let pad = ((8 - (new_offset % 8)) % 8) as usize;
        if pad > 0 {
            new_blocks.write_all(&[0u8; 8][..pad]).unwrap();
            new_offset += pad as u64;
        }

        total_failed += failed as u64;
        total_units += units;
        min_block_cu = min_block_cu.min(units);
        max_block_cu = max_block_cu.max(units);
    }
    new_blocks.flush().unwrap();
    fs::rename(
        out_window.join("blocks.bin.part"),
        out_window.join("blocks.bin"),
    )
    .unwrap();
    fs::write(out_window.join("slots.idx"), &rows).unwrap();
    fs::write(out_window.join("receipts.bin"), receipts).unwrap();

    let tv = w_old["totals"]["transaction_versions"].as_array().unwrap();
    let tx_versions = [
        tv[0].as_u64().unwrap(),
        tv[1].as_u64().unwrap(),
        tv[2].as_u64().unwrap(),
    ];
    write_window_json(
        out_window,
        count as u64,
        total_txs as u64,
        total_failed,
        w_old["totals"]["signatures"].as_u64().unwrap(),
        total_units,
        w_old["totals"]["entries"].as_u64().unwrap(),
        w_old["totals"]["bytes_of_blocks"].as_u64().unwrap(),
        tx_versions,
        w_old["accounts"]["present"].as_u64().unwrap() as usize,
        w_old["accounts"]["absent"].as_u64().unwrap() as usize,
        w_old["accounts"]["bytes"].as_u64().unwrap(),
        w_old["accounts"]["programs"].as_u64().unwrap() as usize,
        w_old["accounts"]["program_data_bytes"].as_u64().unwrap(),
        w_old["sources"]["blocks"].clone(),
    );

    let meta = out_window.join("window.json");
    let w: Value = serde_json::from_slice(&fs::read(&meta).unwrap()).unwrap();
    let mut sums = String::new();
    for (rel, digest) in w["files"].as_object().unwrap() {
        sums.push_str(&format!("{}  {rel}\n", digest.as_str().unwrap()));
    }
    sums.push_str(&format!("{}  window.json\n", sha256_file(&meta)));
    fs::write(out_window.join("SHA256SUMS"), &sums).unwrap();

    println!(
        "finalized {count} blocks: {total_txs} transactions ({total_failed} failed = {:.1}%), total CU = {total_units} (avg {:.2}M CU/block, min {:.2}M, max {:.2}M)",
        100.0 * (total_failed as f64) / (total_txs.max(1) as f64),
        (total_units as f64) / ((count.max(1) as f64) * 1e6),
        (min_block_cu as f64) / 1e6,
        (max_block_cu as f64) / 1e6,
    );
}
