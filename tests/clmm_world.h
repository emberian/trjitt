/* SPDX-License-Identifier: Apache-2.0
 * clmm_world.h
 * A file of captured mainnet transactions with the accounts and programs they name, for `clmm_batch_conformance.c`:
 *
 *   "CLMMWLD1", n_accounts, n_programs, n_txs, 0 (u32 each); clock, rent, epoch schedule (48 bytes each);
 *   programs: key, u64 length, ELF; accounts: key, owner, u64 lamports, u64 length, u32 executable, u32 0, data;
 *   transactions: u64 slot, u32 index in the block, u32 version (0 legacy, 1 v0, 2 v1), the three header bytes, u8 n_keys,
 *   u32 unit limit, heap (v1 messages), n_instructions, n_lookups, keys, instructions (u32 program, n_accounts,
 *   n_data, the bytes) and lookups (key, u32 n_writable, n_readonly, the bytes). Everything is padded to 8 bytes.
 */
#ifndef CLMM_WORLD_H
#define CLMM_WORLD_H
#include "trjitt_sim_engine.h"
#include "lean_svm_jit.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct CwTx { TrjittSimTx tx; uint64_t slot; uint32_t index, version; } CwTx;
typedef struct ClmmWorld {
    uint8_t *file; size_t len;
    TrjittSimSnapshot *snap;            /* sealed; its clock is that of the parent of the first block */
    TrjittSimAccountUpdate *accts; uint32_t n_accts;
    CwTx *txs; uint32_t n_txs;
    TrjittSimClock clock;
} ClmmWorld;

static uint32_t cw_u32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static uint64_t cw_u64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

/* `extra`: more accounts to put into the snapshot. */
static int clmm_world_load(ClmmWorld *w, const char *path, uint32_t jit_mode, const TrjittSimAccountUpdate *extra, size_t n_extra) {
    memset(w, 0, sizeof(*w));
    FILE *f = fopen(path, "rb");
    if (!f) return -1;
    fseek(f, 0, SEEK_END); w->len = (size_t)ftell(f); rewind(f);
    w->file = (uint8_t *)malloc(w->len + 8U);
    if (!w->file || fread(w->file, 1, w->len, f) != w->len || memcmp(w->file, "CLMMWLD1", 8) != 0) { fclose(f); return -1; }
    fclose(f);
    const uint8_t *p = w->file + 8;
    w->n_accts = cw_u32(p); const uint32_t n_prog = cw_u32(p + 4); w->n_txs = cw_u32(p + 8);
    p += 16;
    const uint8_t *clk = p, *rent = p + 48, *es = p + 96;
    p += 144;
    memcpy(&w->clock, clk, 40);
    TrjittSimSnapshot *s = w->snap = trjitt_sim_snapshot_new(w->clock.slot, w->clock.slot + 150U);
    if (!s) return -1;
    trjitt_sim_snapshot_set_clock(s, &w->clock);
    TrjittSimRent r = { cw_u64(rent), 0.0, rent[16] };
    memcpy(&r.exemption_threshold, rent + 8, 8);
    trjitt_sim_snapshot_set_rent(s, &r);
    TrjittSimEpochSchedule e = { cw_u64(es), cw_u64(es + 8), es[16], cw_u64(es + 17), cw_u64(es + 25) };
    trjitt_sim_snapshot_set_epoch_schedule(s, &e);
    for (uint32_t i = 0; i < n_prog; i++) {
        const uint64_t n = cw_u64(p + 32);
        if (trjitt_sim_snapshot_add_program(s, p, p + 40, n, jit_mode) != 0) return -2;
        p += 40 + ((n + 7) & ~7ULL);
    }
    w->accts = (TrjittSimAccountUpdate *)calloc(w->n_accts, sizeof(*w->accts));
    for (uint32_t i = 0; i < w->n_accts; i++) {
        const uint64_t n = cw_u64(p + 72);
        TrjittSimAccountUpdate *a = &w->accts[i];
        *a = (TrjittSimAccountUpdate){ .pubkey = p, .owner = p + 32, .lamports = cw_u64(p + 64), .data = p + 88, .data_len = n,
                                       .rent_epoch = UINT64_MAX, .executable = (uint8_t)cw_u32(p + 80) };
        if (trjitt_sim_snapshot_add_account(s, a->pubkey, a->owner, a->lamports, a->data, n, a->executable, a->rent_epoch) != 0) return -3;
        /* a lookup table: 56 bytes, then the addresses */
        if (n >= 56U && (n - 56U) % 32U == 0U && cw_u32(a->data) == 1U && a->owner[0] == 0x02 && a->owner[1] == 0x77 && !a->executable)
            trjitt_sim_snapshot_add_alt(s, a->pubkey, (const uint8_t (*)[32])(a->data + 56), (uint32_t)((n - 56U) / 32U));
        p += 88 + ((n + 7) & ~7ULL);
    }
    for (size_t i = 0; i < n_extra; i++)
        trjitt_sim_snapshot_add_account(s, extra[i].pubkey, extra[i].owner, extra[i].lamports, extra[i].data, extra[i].data_len, extra[i].executable, extra[i].rent_epoch);
    trjitt_sim_snapshot_seal(s);
    w->txs = (CwTx *)calloc(w->n_txs, sizeof(CwTx));
    for (uint32_t i = 0; i < w->n_txs; i++) {
        CwTx *t = &w->txs[i];
        const uint8_t *q = p;
        t->slot = cw_u64(q); t->index = cw_u32(q + 8); t->version = cw_u32(q + 12);
        t->tx.num_required_signatures = q[16]; t->tx.num_readonly_signed = q[17]; t->tx.num_readonly_unsigned = q[18];
        const uint32_t nk = q[19], nix = cw_u32(q + 28), nl = cw_u32(q + 32);
        t->tx.static_accounts_len = (uint8_t)nk;
        if (t->version == 2U) { t->tx.host_rules = TRJITT_SIM_HOST_LIMITS; t->tx.cu_limit = cw_u32(q + 20); t->tx.heap_bytes = cw_u32(q + 24) ? cw_u32(q + 24) : 32768U; }
        q += 36;
        t->tx.static_accounts = (const uint8_t (*)[32])q; q += 32U * nk;
        TrjittSimCompiledIx *ix = (TrjittSimCompiledIx *)calloc(nix, sizeof(*ix));
        t->tx.instructions = ix; t->tx.instructions_len = nix;
        for (uint32_t k = 0; k < nix; k++) {
            ix[k].program_id_index = (uint8_t)cw_u32(q); ix[k].accounts_len = cw_u32(q + 4); ix[k].data_len = cw_u32(q + 8);
            q += 12; ix[k].accounts = q; q += ix[k].accounts_len; ix[k].data = q; q += ix[k].data_len;
        }
        if (nl) {
            TrjittSimAltLookup *l = (TrjittSimAltLookup *)calloc(nl, sizeof(*l));
            t->tx.address_table_lookups = l; t->tx.address_table_lookups_len = nl;
            for (uint32_t k = 0; k < nl; k++) {
                memcpy(l[k].account_key, q, 32); l[k].writable_count = cw_u32(q + 32); l[k].readonly_count = cw_u32(q + 36);
                q += 40; l[k].writable_indexes = q; q += l[k].writable_count; l[k].readonly_indexes = q; q += l[k].readonly_count;
            }
        }
        p += ((size_t)(q - p) + 7U) & ~(size_t)7U;
    }
    return p == w->file + w->len ? 0 : -4;
}
#endif
