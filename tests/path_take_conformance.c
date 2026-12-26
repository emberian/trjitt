/* SPDX-License-Identifier: Apache-2.0 */
/*
 * path_take_conformance.c
 * Results that wait (`trjitt_path_run_receipt`, `trjitt_path_take`) against execution in full.
 *
 *   path_take_conformance ELF_DIR ROUNDS FIXTURE.bin...
 *   path_take_conformance --self-test      (synthetic receipts and recorded paths, no fixtures)
 *
 * The path of each captured transaction is recorded. In every round it leaves a receipt on the captured accounts, which must not change. Then something
 * happens to the accounts: bytes of their data, lamports, token amounts, and words that the receipt says are only moved, up or down. The receipt is taken on
 * what is there now, and the engine executes the transaction in full on the same: if the receipt stood, outcome, compute units and every byte of every account have to be
 * the engine's. If it did not, nothing may have changed.
 *
 * The rule has to have been of use, or the test fails: receipts that stood although an account they name had changed, some with a word that moved, and
 * some that did not stand. As a control some receipts are taken with the claim that nothing changed; if the engine never disagreed with these, the comparison could not
 * tell a wrong result from a right one.
 *
 * Every receipt is taken twice, each time with a copy of its own of receipt and accounts: by `trjitt_path_take`, and by
 * `trjitt_path_take_chunks`, which is told the changed chunks. Unless the claim is a lie, both must say the same, and leave the same.
 *
 *   TAKE_SEED (1)
 */
#define _GNU_SOURCE
#include "../sim/pool_fission_internal.h"
#include "lean_svm_jit.h"
#include "sim_test_util.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_AC TRJITT_SIM_MAX_TX_ACCOUNTS
static uint64_t rs = 1ULL;
static uint64_t rnd(void) { uint64_t z = (rs += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }

typedef struct Prog { uint8_t key[32]; TrjittSimProgram *p; } Prog;
static Prog progs[512];
static uint32_t n_progs;
static TrjittSimProgram *prog_of(TrjittSimProgramStore *st, const char *dir, const uint8_t key[32]) {
    for (uint32_t i = 0U; i < n_progs; i++) if (memcmp(progs[i].key, key, 32U) == 0) return progs[i].p;
    char b58[45], path[1024];
    trjitt_sim_base58_encode32(key, b58);
    snprintf(path, sizeof(path), "%s/%s.so", dir, b58);
    TrjittSimProgram *p = NULL;
    FILE *f = fopen(path, "rb");
    if (f) {
        fseek(f, 0, SEEK_END);
        const long n = ftell(f);
        rewind(f);
        uint8_t *b = (uint8_t *)malloc((size_t)n);
        if (b && fread(b, 1, (size_t)n, f) == (size_t)n) (void)trjitt_sim_program_store_get(st, b, (uint64_t)n, LEAN_SVM_MODE_QUICK, &p);
        free(b);
        fclose(f);
    }
    if (n_progs == 512U) { fprintf(stderr, "too many programs\n"); exit(2); }
    memcpy(progs[n_progs].key, key, 32U);
    progs[n_progs++].p = p;
    return p;
}
static int writable(const TrjittSimTx *t, uint32_t a) {
    const uint32_t ns = t->num_required_signatures;
    return a < ns - t->num_readonly_signed || (a >= ns && a < (uint32_t)t->static_accounts_len - t->num_readonly_unsigned);
}

typedef struct Acct { uint8_t *mem; uint64_t len; uint8_t owner[32]; uint8_t exec; } Acct;      /* lamports, then data */
static void copy(uint8_t *const *to, const Acct *from, uint32_t n) { for (uint32_t a = 0U; a < n; a++) memcpy(to[a], from[a].mem, 8U + (size_t)from[a].len); }

/* Is `m`, on which a result was put, what the engine made of `was`? */
static const char *differs(const TrjittSimTx *tx, const Acct *ac, uint8_t *const *was, uint8_t *const *m, const TrjittPathOutcome *o, const TrjittSimResult *r) {
    if (o->err.kind != r->err.kind || o->err.ix_index != r->err.ix_index || o->err.custom_code != r->err.custom_code) return "outcome";
    if (o->units_consumed != r->units_consumed) return "compute units";
    uint32_t q = 0U;
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
        const uint8_t *lam = was[a], *data = was[a] + 8;
        if (writable(tx, a) && r->post_accounts) {
            const TrjittSimAccountPost *p = &r->post_accounts[q++];
            if (!p->exists) { if (*(const uint64_t *)(const void *)m[a] != 0ULL) return "lamports"; continue; }
            if (p->data_len != ac[a].len || memcmp(p->owner, ac[a].owner, 32U) != 0) return "form";
            lam = (const uint8_t *)&p->lamports; data = p->data;
        }
        if (memcmp(m[a], lam, 8U) != 0) return "lamports";
        if (ac[a].len && memcmp(m[a] + 8, data, (size_t)ac[a].len) != 0) return "data";
    }
    return NULL;
}

/* ---- synthetic unit tests for trjitt_path_take_chunks ---- */

typedef struct WriteRec { uint32_t account; uint64_t offset, len; uint8_t bytes[16]; } WriteRec;
typedef struct WriteLog { uint32_t n; WriteRec rec[8]; } WriteLog;
static void log_write_cb(void *user, uint32_t account, uint64_t offset, const void *bytes, uint64_t len) {
    WriteLog *w = (WriteLog *)user;
    if (w->n < 8U) {
        WriteRec *e = &w->rec[w->n++];
        e->account = account; e->offset = offset; e->len = len;
        if (len <= sizeof(e->bytes)) memcpy(e->bytes, bytes, (size_t)len);
    }
}

typedef struct TestReceiptSpec {
    const TrjittPathForm *forms; uint32_t n_form;
    const TrjittPathBytes *reads; const uint8_t *read_data; uint32_t n_read, read_data_len;
    const TrjittPathMove *moves; uint32_t n_move;
    const TrjittPathBytes *stores; const uint8_t *store_data; uint32_t n_store, store_data_len;
    const TrjittPathAdjust *adjusts; uint32_t n_adjust;
} TestReceiptSpec;

static void build_test_receipt(TrjittPathReceipt *r, const TestReceiptSpec *sp) {
    memset(r, 0, sizeof(*r));
    uint8_t *base = (uint8_t *)r;
    size_t off = sizeof(*r);
    r->n_form = sp->n_form; r->form = (uint32_t)off;
    if (sp->n_form) memcpy(base + off, sp->forms, sp->n_form * sizeof(TrjittPathForm));
    off += sp->n_form * sizeof(TrjittPathForm);

    r->n_read = sp->n_read; r->read = (uint32_t)off;
    off += sp->n_read * sizeof(TrjittPathBytes);

    r->n_move = sp->n_move; r->move = (uint32_t)off;
    if (sp->n_move) memcpy(base + off, sp->moves, sp->n_move * sizeof(TrjittPathMove));
    off += sp->n_move * sizeof(TrjittPathMove);

    r->n_store = sp->n_store; r->store = (uint32_t)off;
    off += sp->n_store * sizeof(TrjittPathBytes);

    r->n_adjust = sp->n_adjust; r->adjust = (uint32_t)off;
    off += sp->n_adjust * sizeof(TrjittPathAdjust);

    const uint32_t read_base = (uint32_t)off;
    if (sp->read_data_len) memcpy(base + read_base, sp->read_data, sp->read_data_len);
    off = (off + sp->read_data_len + 7U) & ~(size_t)7U;

    const uint32_t store_base = (uint32_t)off;
    if (sp->store_data_len) memcpy(base + store_base, sp->store_data, sp->store_data_len);
    off += sp->store_data_len;

    TrjittPathBytes *re = (TrjittPathBytes *)(void *)(base + r->read);
    for (uint32_t i = 0U; i < sp->n_read; i++) { re[i] = sp->reads[i]; re[i].at += read_base; }
    TrjittPathBytes *st = (TrjittPathBytes *)(void *)(base + r->store);
    for (uint32_t i = 0U; i < sp->n_store; i++) { st[i] = sp->stores[i]; st[i].at += store_base; }
    TrjittPathAdjust *aj = (TrjittPathAdjust *)(void *)(base + r->adjust);
    for (uint32_t i = 0U; i < sp->n_adjust; i++) { aj[i] = sp->adjusts[i]; aj[i].at += store_base; }
    r->size = (uint32_t)off;
}

static int test_take_chunks_synthetic(void) {
    uint64_t fail = 0ULL;
    #define CHK(cond, msg) do { if (!(cond)) { fprintf(stderr, "[path_take_chunks] FAIL: %s\n", (msg)); fail++; } } while (0)

    /* 1. Canonical chunk shift & range mask parity with WaveState (shift=2 for <=256 B, 3 for <=512 B, ..., 6 for <=4096 B). */
    CHK(trjitt_path_chunk_shift(0ULL) == 2U, "shift(0)==2");
    CHK(trjitt_path_chunk_shift(82ULL) == 2U, "shift(82)==2");
    CHK(trjitt_path_chunk_shift(165ULL) == 2U, "shift(165)==2");
    CHK(trjitt_path_chunk_shift(256ULL) == 2U, "shift(256)==2");
    CHK(trjitt_path_chunk_shift(257ULL) == 3U, "shift(257)==3");
    CHK(trjitt_path_chunk_shift(4096ULL) == 6U, "shift(4096)==6");
    CHK(trjitt_path_chunk_shift(4097ULL) == 7U, "shift(4097)==7");
    CHK(trjitt_path_chunk_shift(8192ULL) == 7U, "shift(8192)==7");
    CHK(trjitt_path_chunk_shift(10485760ULL) == 18U, "shift(10MiB)==18");
    CHK(trjitt_path_chunk_range_mask(36ULL, 8ULL, 2U) == ((1ULL << 9) | (1ULL << 10)), "mask(36,8,2)==bits9..10");
    CHK(trjitt_path_chunk_range_mask(64ULL, 8ULL, 2U) == ((1ULL << 16) | (1ULL << 17)), "mask(64,8,2)==bits16..17");
    CHK(trjitt_path_chunk_range_mask(60ULL, 8ULL, 6U) == 3ULL, "mask(60,8,6)==bits0..1");
    CHK(trjitt_path_chunk_range_mask(0ULL, 256ULL, 2U) == UINT64_MAX, "mask(0,256,2)==all");
    CHK(trjitt_path_chunk_range_mask(0ULL, 4096ULL, 6U) == UINT64_MAX, "mask(0,4096,6)==all");

    uint64_t rbuf[256];
    TrjittPathReceipt *r = (TrjittPathReceipt *)(void *)rbuf;
    uint8_t owner0[32]; memset(owner0, 0x11, 32U);
    uint8_t owner1[32]; memset(owner1, 0x22, 32U);
    const uint64_t none_same[2] = { 0ULL, 0ULL };

    /* 2. Disjoint dirty chunk skips ac[1].data completely (ac[1].data == NULL + write callback). */
    {
        const TrjittPathForm forms[2] = {
            { .data_len = 82ULL, .account = 0U, .executable = 0U },
            { .data_len = 256ULL, .account = 1U, .executable = 0U },
        };
        TrjittPathForm forms_m[2] = { forms[0], forms[1] };
        memcpy(forms_m[0].owner, owner0, 32U);
        memcpy(forms_m[1].owner, owner1, 32U);
        const uint8_t rd_bytes[4] = { 0U, 0U, 0U, 0U };
        const TrjittPathBytes reads[1] = { { .offset = 128ULL, .account = 1U, .len = 4U, .at = 0U } };
        const uint64_t val77 = 77ULL;
        const TrjittPathBytes stores[1] = { { .offset = 128ULL, .account = 1U, .len = 8U, .at = 0U } };
        const TestReceiptSpec sp = { forms_m, 2U, reads, rd_bytes, 1U, 4U, NULL, 0U, stores, (const uint8_t *)&val77, 1U, 8U, NULL, 0U };
        build_test_receipt(r, &sp);
        uint64_t lam0 = 1000ULL, lam1 = 2000ULL;
        const TrjittPathAccount ac[2] = {
            { .lamports = &lam0, .data = NULL, .owner = owner0, .data_len = 82ULL, .program = NULL, .executable = 0U },
            { .lamports = &lam1, .data = NULL, .owner = owner1, .data_len = 256ULL, .program = NULL, .executable = 0U },
        };
        const uint64_t dirty[2] = { 0ULL, 1ULL << 48 }; /* chunk 48 (192..195) dirty at shift=2; read is chunk 32 (128..131) */
        WriteLog wl; memset(&wl, 0, sizeof(wl));
        uint32_t why = UINT32_MAX;
        const int ok = trjitt_path_take_chunks(r, none_same, dirty, ac, log_write_cb, &wl, &why);
        CHK(ok == 1, "disjoint dirty chunk hit with NULL data pointer");
        CHK(wl.n == 1U && wl.rec[0].account == 1U && wl.rec[0].offset == 128ULL && wl.rec[0].len == 8U, "disjoint write callback record");
        uint64_t wrote = 0ULL; memcpy(&wrote, wl.rec[0].bytes, 8U);
        CHK(wrote == 77ULL, "disjoint write value == 77");
        CHK(r->size == 0U && trjitt_path_take_chunks(r, none_same, dirty, ac, log_write_cb, &wl, &why) == 0, "receipt cannot be taken twice");
    }

    /* 3. Mint supply at byte 36 (chunks 9..10 at shift=2) + read at byte 45 (chunk 11): hit + underflow/read rejects. */
    {
        TrjittPathForm form = { .data_len = 82ULL, .account = 0U, .executable = 0U };
        memcpy(form.owner, owner0, 32U);
        const uint8_t rd_init = 1U;
        const TrjittPathBytes reads[1] = { { .offset = 45ULL, .account = 0U, .len = 1U, .at = 0U } };
        const TrjittPathMove moves[1] = { { .offset = 36ULL, .found = 1000ULL, .least = 6ULL, .most = UINT64_MAX, .account = 0U } };
        const uint64_t base_post = 995ULL; /* burn 5 */
        const TrjittPathBytes stores[1] = { { .offset = 36ULL, .account = 0U, .len = 8U, .at = 0U } };
        const TrjittPathAdjust adjusts[1] = { { .at = 0U, .move = 0U } };
        const TestReceiptSpec sp = { &form, 1U, reads, &rd_init, 1U, 1U, moves, 1U, stores, (const uint8_t *)&base_post, 1U, 8U, adjusts, 1U };

        /* 3a: in-room hit (supply 1000 -> 1007, byte 45 unchanged, unrelated byte 70 = 0xAB preserved). */
        uint8_t data[82]; memset(data, 0, sizeof(data));
        uint64_t sup = 1007ULL; memcpy(data + 36, &sup, 8U); data[45] = 1U; data[70] = 0xABU;
        uint64_t lam = 1461600ULL;
        const TrjittPathAccount ac[1] = { { .lamports = &lam, .data = data, .owner = owner0, .data_len = 82ULL } };
        const uint64_t dirty[1] = { (1ULL << 9) | (1ULL << 10) | (1ULL << 11) | (1ULL << 17) };
        build_test_receipt(r, &sp);
        uint32_t why = UINT32_MAX;
        CHK(trjitt_path_take_chunks(r, none_same, dirty, ac, NULL, NULL, &why) == 1, "mint supply off36 in-room hit");
        uint64_t got_sup = 0ULL; memcpy(&got_sup, data + 36, 8U);
        CHK(got_sup == 1002ULL && data[45] == 1U && data[70] == 0xABU, "mint supply adjusted to 1002 and rest preserved");

        /* 3b: out-of-room reject (supply = 4 < least 6). */
        sup = 4ULL; memcpy(data + 36, &sup, 8U);
        build_test_receipt(r, &sp);
        why = UINT32_MAX;
        CHK(trjitt_path_take_chunks(r, none_same, dirty, ac, NULL, NULL, &why) == 0 && why == 0U, "mint supply off36 below-room rejected");
        memcpy(&got_sup, data + 36, 8U);
        CHK(got_sup == 4ULL && r->size != 0U, "rejected off36 take leaves account untouched");

        /* 3c: read byte 45 mutated in dirty chunk 11 -> rejected. */
        sup = 1007ULL; memcpy(data + 36, &sup, 8U); data[45] = 0U;
        build_test_receipt(r, &sp);
        why = UINT32_MAX;
        CHK(trjitt_path_take_chunks(r, none_same, dirty, ac, NULL, NULL, &why) == 0 && why == 0U, "mutated read byte in dirty chunk rejected");
        memcpy(&got_sup, data + 36, 8U);
        CHK(got_sup == 1007ULL, "rejected read take leaves supply untouched");
    }

    /* 4. SPL Token amount at byte 64 (chunks 16..17 at shift=2) with clean header read ([0, 64), chunks 0..15) + upper-bound room reject. */
    {
        TrjittPathForm form = { .data_len = 165ULL, .account = 0U, .executable = 0U };
        memcpy(form.owner, owner0, 32U);
        uint8_t hdr64[64]; memset(hdr64, 0x5A, 64U);
        const TrjittPathBytes reads[1] = { { .offset = 0ULL, .account = 0U, .len = 64U, .at = 0U } };
        const TrjittPathMove moves[1] = { { .offset = 64ULL, .found = 1000ULL, .least = 1ULL, .most = UINT64_MAX - 7ULL, .account = 0U } };
        const uint64_t base_post = 1007ULL; /* credit +7 */
        const TrjittPathBytes stores[1] = { { .offset = 64ULL, .account = 0U, .len = 8U, .at = 0U } };
        const TrjittPathAdjust adjusts[1] = { { .at = 0U, .move = 0U } };
        const TestReceiptSpec sp = { &form, 1U, reads, hdr64, 1U, 64U, moves, 1U, stores, (const uint8_t *)&base_post, 1U, 8U, adjusts, 1U };

        uint8_t data[165]; memset(data, 0x5A, 64U); memset(data + 64, 0, 101U);
        uint64_t amt = 2500ULL; memcpy(data + 64, &amt, 8U);
        uint64_t lam = 2039280ULL;
        const TrjittPathAccount ac[1] = { { .lamports = &lam, .data = data, .owner = owner0, .data_len = 165ULL } };
        const uint64_t dirty[1] = { (1ULL << 16) | (1ULL << 17) }; /* amount chunks 16..17 dirty, header chunks 0..15 clean */
        build_test_receipt(r, &sp);
        uint32_t why = UINT32_MAX;
        CHK(trjitt_path_take_chunks(r, none_same, dirty, ac, NULL, NULL, &why) == 1, "token amount off64 in-room hit");
        uint64_t got_amt = 0ULL; memcpy(&got_amt, data + 64, 8U);
        CHK(got_amt == 2507ULL, "token amount off64 adjusted to 2507");

        /* Out-of-room above most (overflow guard). */
        amt = UINT64_MAX - 3ULL; memcpy(data + 64, &amt, 8U);
        build_test_receipt(r, &sp);
        why = UINT32_MAX;
        CHK(trjitt_path_take_chunks(r, none_same, dirty, ac, NULL, NULL, &why) == 0 && why == 0U, "token amount off64 above-room rejected");
        memcpy(&got_amt, data + 64, 8U);
        CHK(got_amt == UINT64_MAX - 3ULL, "rejected off64 take leaves amount untouched");
    }

    /* 5. Cross-chunk u64 at byte 60 ([60, 68) spanning chunks 15 and 16 at shift=2). */
    {
        TrjittPathForm form = { .data_len = 128ULL, .account = 0U, .executable = 0U };
        memcpy(form.owner, owner0, 32U);
        const TrjittPathMove moves[1] = { { .offset = 60ULL, .found = 500ULL, .least = 100ULL, .most = 900ULL, .account = 0U } };
        const uint64_t base_post = 510ULL; /* +10 */
        const TrjittPathBytes stores[1] = { { .offset = 60ULL, .account = 0U, .len = 8U, .at = 0U } };
        const TrjittPathAdjust adjusts[1] = { { .at = 0U, .move = 0U } };
        const TestReceiptSpec sp = { &form, 1U, NULL, NULL, 0U, 0U, moves, 1U, stores, (const uint8_t *)&base_post, 1U, 8U, adjusts, 1U };

        uint8_t data[128]; memset(data, 0, sizeof(data));
        uint64_t v = 800ULL; memcpy(data + 60, &v, 8U);
        uint64_t lam = 1000ULL;
        const TrjittPathAccount ac[1] = { { .lamports = &lam, .data = data, .owner = owner0, .data_len = 128ULL } };
        const uint64_t dirty_c16[1] = { 1ULL << 16 }; /* only chunk 16 marked dirty; still overlaps [60, 68) (chunks 15..16) */
        build_test_receipt(r, &sp);
        uint32_t why = UINT32_MAX;
        CHK(trjitt_path_take_chunks(r, none_same, dirty_c16, ac, NULL, NULL, &why) == 1, "cross-chunk off60 in-room hit");
        uint64_t got = 0ULL; memcpy(&got, data + 60, 8U);
        CHK(got == 810ULL, "cross-chunk off60 adjusted to 810");

        v = 950ULL; memcpy(data + 60, &v, 8U);
        build_test_receipt(r, &sp);
        why = UINT32_MAX;
        CHK(trjitt_path_take_chunks(r, none_same, dirty_c16, ac, NULL, NULL, &why) == 0 && why == 0U, "cross-chunk off60 out-of-room rejected");
    }

    /* 6. Lamports are NEVER skipped even when dirty_chunks[a] == 0ULL. */
    {
        TrjittPathForm form = { .data_len = 64ULL, .account = 0U, .executable = 0U };
        memcpy(form.owner, owner0, 32U);
        const uint64_t want_lam = 5000ULL;
        const TrjittPathBytes reads[1] = { { .offset = TRJITT_PATH_LAMPORTS, .account = 0U, .len = 8U, .at = 0U } };
        const TestReceiptSpec sp_rd = { &form, 1U, reads, (const uint8_t *)&want_lam, 1U, 8U, NULL, 0U, NULL, NULL, 0U, 0U, NULL, 0U };
        uint64_t lam = 4999ULL;
        const TrjittPathAccount ac[1] = { { .lamports = &lam, .data = NULL, .owner = owner0, .data_len = 64ULL } };
        const uint64_t zero_dirty[1] = { 0ULL };
        build_test_receipt(r, &sp_rd);
        uint32_t why = UINT32_MAX;
        CHK(trjitt_path_take_chunks(r, none_same, zero_dirty, ac, NULL, NULL, &why) == 0 && why == 0U, "lamports read checked despite dirty_chunks==0");

        const uint8_t rd_b = 0x33U;
        const TrjittPathBytes data_read[1] = { { .offset = 8ULL, .account = 0U, .len = 1U, .at = 0U } };
        const TrjittPathMove lam_move[1] = { { .offset = TRJITT_PATH_LAMPORTS, .found = 5000ULL, .least = 1000ULL, .most = 10000ULL, .account = 0U } };
        const uint64_t lam_post = 4900ULL; /* -100 */
        const TrjittPathBytes lam_store[1] = { { .offset = TRJITT_PATH_LAMPORTS, .account = 0U, .len = 8U, .at = 0U } };
        const TrjittPathAdjust lam_adj[1] = { { .at = 0U, .move = 0U } };
        const TestReceiptSpec sp_mv = { &form, 1U, data_read, &rd_b, 1U, 1U, lam_move, 1U, lam_store, (const uint8_t *)&lam_post, 1U, 8U, lam_adj, 1U };

        lam = 500ULL;
        build_test_receipt(r, &sp_mv);
        why = UINT32_MAX;
        CHK(trjitt_path_take_chunks(r, none_same, zero_dirty, ac, log_write_cb, NULL, &why) == 0 && why == 0U, "lamports move out-of-room rejected despite dirty_chunks==0");

        lam = 6000ULL;
        WriteLog wl; memset(&wl, 0, sizeof(wl));
        build_test_receipt(r, &sp_mv);
        why = UINT32_MAX;
        CHK(trjitt_path_take_chunks(r, none_same, zero_dirty, ac, log_write_cb, &wl, &why) == 1, "lamports move in-room hit with dirty_chunks==0 and NULL data");
        uint64_t got_lam = 0ULL; memcpy(&got_lam, wl.rec[0].bytes, 8U);
        CHK(wl.n == 1U && wl.rec[0].offset == TRJITT_PATH_LAMPORTS && got_lam == 5900ULL, "lamports adjusted to 5900");
    }

    #undef CHK
    if (fail) {
        printf("[path_take_chunks] synthetic FAILED (%" PRIu64 " failures)\n", fail);
        return 1;
    }
    printf("[path_take_chunks] synthetic PASS (disjoint 0-read hit, off36/off64/cross-chunk rooms, lamports invariance)\n");
    return 0;
}

/* Feed untrusted lengths directly to the word decoder. The path allocator
 * normally returns zeroed memory lasting until the store is freed. */
typedef struct FootArena { uint64_t words[256]; size_t used; } FootArena;
static void *foot_alloc(void *arg, size_t n) {
    FootArena *a = arg;
    const size_t at = a->used;
    a->used += (n + 7U) / 8U;
    assert(a->used <= sizeof(a->words) / sizeof(a->words[0]));
    return a->words + at;
}

static void test_window_decoder(void) {
    const FxLog log = { .words = FX_LOG_AT / 8U };
    const FxTapeX x = { .log = &log };
    const uint64_t len[FX_SLOTS] = { 0x1000000ULL }, fixed[2] = { 0ULL, 0ULL };
    const uint64_t bad[][2] = {
        { 8U, 0U }, { 8U, 4097U }, { 8U, UINT64_MAX }, { 8U, (1ULL << 32) + 8U },
        { 0xFFFFFFU, 2U }, { 7U, 2U }, { FX_AT(FX_SLOTS, 0U), 1U }
    };
    for (size_t i = 0; i < sizeof(bad) / sizeof(bad[0]); i++) {
        FootArena a = { 0 };
        const uint64_t w[] = { 1, 1, 0, 0, 0, 0, bad[i][0], bad[i][1] };
        assert(!fx_foot_new(w, 8U, &x, len, fixed, foot_alloc, &a));
    }
    FootArena a = { 0 };
    const uint64_t edges[] = { 1, 2, 0, 0, 0, 0, 7, 1, 0xFFF000, 4096 };
    const FxFoot *f = fx_foot_new(edges, 10U, &x, len, fixed, foot_alloc, &a);
    assert(f && f->n_read == 2U && f->read[0].off == 0U && f->read[0].len == 8U && f->read[1].len == 4096U);
    /* Each input fits the limit, but the merged read needs a larger receipt. */
    uint64_t words[6 + 2 * 16] = { 1, 16 };
    for (size_t i = 0; i < 16U; i++) {
        words[6 + 2 * i] = 8U + 4096U * i;
        words[7 + 2 * i] = 4096U;
    }
    FootArena large = { 0 };
    f = fx_foot_new(words, 38U, &x, len, fixed, foot_alloc, &large);
    assert(f && f->n_read == 1U && f->read_bytes == 65536U && f->read[0].len == 65536U);
    uint64_t buf[8192 + 64] = { 0 }, left[2] = { 0 };
    TrjittPathReceipt *r = (TrjittPathReceipt *)(void *)buf;
    static const uint8_t data[65536 + 8] = { 0 }, owner[32] = { 0 };
    const FxSlots slots = { .at = { data } };
    const TrjittPathAccount ac = { .owner = owner, .data_len = 65536U };
    assert(!fx_receipt(f, &log, left, &slots, &ac, 1U, NULL, r, 65536U) && !r->size);
    assert(fx_receipt(f, &log, left, &slots, &ac, 1U, NULL, r, sizeof(buf)));
    assert(r->size > 65536U && r->whole[0] == 0ULL && r->whole[1] == 0ULL);
    puts("[path_take_chunks] footprint decoder and receipt capacity PASS");
}

/* Record an actual RANGE/LOADX. The two fixed stores bound the window on
 * either side. Recording at index 1 gives a negative lower displacement. */
static void test_recorded_window(uint32_t span) {
    const uint32_t len = span == 32U ? 4096U : 8192U;
    const uint32_t end = 64U + span;
    const uint8_t code[] = {
        I(0x71, 3, 1, 96, 0),          /* first account's data[0] */
        I(0x57, 3, 0, 0, 3),
        I(0x67, 3, 0, 0, 3),
        I(0x0f, 3, 1, 0, 0),
        I(0x79, 4, 3, 96 + 64, 0),     /* data[64 + 8 * (data[0] & 3)] */
        I(0x7b, 1, 4, 96 + 56, 0),
        I(0x7b, 1, 4, 96 + end, 0),
        I(0xb7, 0, 0, 0, 0),
        I(0x95, 0, 0, 0, 0),
    };
    size_t elf_len;
    uint8_t *elf = build_v3_elf(code, sizeof(code), &elf_len);
    TrjittSimProgramStore *programs = trjitt_sim_program_store_new();
    TrjittSimProgram *program = NULL;
    assert(trjitt_sim_program_store_get(programs, elf, elf_len, LEAN_SVM_MODE_QUICK, &program) == 0);
    free(elf);
    const Key payer = key_fill(0x41), state = key_fill(0x42), prog = key_fill(0x43);
    TIx ix = { .prog = prog };
    ix_acct(&ix, state, KF_W);
    TTx t;
    compile_tx(&t, payer, &ix, 1U);
    t.tx.host_rules = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE;
    t.tx.heap_bytes = 32768U;
    t.tx.cu_limit = 200000U;
    uint8_t data[8192] = { 1U }, expected[8192];
    for (uint32_t i = 0U; i < 4U; i++) wr64(data + 64U + 8U * i, 1000ULL + i);
    TrjittSimSnapshot *snap = trjitt_sim_snapshot_new(1000U, 1150U);
    add_acct(snap, payer, SYSTEM_ID, 1000000000ULL, NULL, 0U);
    add_acct(snap, state, prog, 1000000000ULL, data, len);
    assert(trjitt_sim_snapshot_add_program_ref(snap, prog.b, program) == 0);
    assert(trjitt_sim_snapshot_seal(snap) == 0);
    TrjittSimClock clock;
    assert(trjitt_sim_snapshot_get_clock(snap, &clock) == 0);
    TrjittSimAccountView view[3];
    TrjittPathAccount ac[3];
    for (uint32_t a = 0U; a < 3U; a++) {
        assert(trjitt_sim_snapshot_get_account(snap, t.keys[a], &view[a]) == 0);
        ac[a] = (TrjittPathAccount){ .lamports = &view[a].lamports, .data = a == 1U ? data : NULL, .owner = view[a].owner,
                                     .data_len = view[a].data_len, .program = a == 2U ? program : NULL, .executable = view[a].executable };
    }
    TrjittSimOptions opt = { .replace_recent_blockhash = 1U, .lamports_per_signature = UINT64_MAX };
    TrjittPathStore *ps = trjitt_path_store_new(&opt, 0U, 4U);
    const int64_t id = trjitt_path_record(ps, snap, &t.tx, ac);
    if (id < 0) fprintf(stderr, "recording window of %u bytes failed: %" PRId64 "\n", span, id);
    assert(id >= 0);
    trjitt_path_publish(ps, (uint32_t)id, 0U);
    TrjittPathStats stats;
    trjitt_path_stats(ps, &stats);
    assert(stats.windows == 1U);
    uint64_t buf[8192];
    TrjittPathReceipt *r = (TrjittPathReceipt *)(void *)buf;
    assert(trjitt_path_run_receipt(ps, &t.tx, ac, &clock, r, sizeof(buf)) == 1);
    assert(r->out.err.kind == TRJITT_SIM_OK);
    const uint32_t size = r->size;
    assert(!trjitt_path_run_receipt(ps, &t.tx, ac, &clock, r, size - 1U));
    const uint64_t same[2] = { 5ULL, 0ULL };  /* only state (1) changes, program (2) is always whole */
    /* For 32 bytes, 320 is in chunk 5. Both 72 and 104 are in chunk 1,
     * but only 72 is in the read. Check both endpoints and untouched bytes too. */
    const uint32_t changes[] = { 320U, 72U, 104U, 16U, 64U, end - 1U, end, end + 256U };
    for (uint32_t i = 0U; i < sizeof(changes) / sizeof(changes[0]); i++) {
        const uint32_t off = changes[i];
        for (int chunks = 0; chunks <= 1; chunks++) {
            memcpy(data, view[1].data, len);
            assert(trjitt_path_run_receipt(ps, &t.tx, ac, &clock, r, size) == 1);
            assert(r->whole[0] == (span <= 4096U ? 4ULL : 6ULL) && r->whole[1] == 0ULL);
            if (span <= 4096U) {
                const TrjittPathBytes *re = (const TrjittPathBytes *)(const void *)((const uint8_t *)r + r->read);
                uint32_t found = 0U;
                for (uint32_t j = 0U; j < r->n_read; j++) if (re[j].account == 1U && re[j].offset == 64U && re[j].len == span) found++;
                assert(found == 1U);
            }
            data[off] ^= 1U;
            memcpy(expected, data, len);
            const int stands = span <= 4096U && (off < 64U || off >= end);
            if (stands) {
                TrjittPathAccount sequential[3] = { ac[0], ac[1], ac[2] };
                sequential[1].data = expected;
                TrjittPathOutcome out;
                assert(trjitt_path_run(ps, &t.tx, sequential, &clock, &out) == 1);
                assert(out.err.kind == TRJITT_SIM_OK && out.units_consumed == r->out.units_consumed);
                assert(rd64(expected + 56U) == 1001ULL && rd64(expected + end) == 1001ULL);
            }
            const uint64_t dirty[3] = { 0ULL, 1ULL << (off >> trjitt_path_chunk_shift(len)), 0ULL };
            uint32_t why = UINT32_MAX;
            const int ok = chunks ? trjitt_path_take_chunks(r, same, dirty, ac, NULL, NULL, &why)
                                  : trjitt_path_take(r, same, ac, NULL, NULL, &why);
            assert(ok == stands && (ok ? r->size == 0U : why == 1U && r->size == size));
            assert(memcmp(data, expected, len) == 0);
        }
    }
    trjitt_path_store_free(ps);
    trjitt_sim_snapshot_free(snap);
    trjitt_sim_program_release(program);
    trjitt_sim_program_store_free(programs);
    printf("[path_take_chunks] recorded %u-byte LOADX window PASS\n", span);
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--self-test") == 0) {
        if (test_take_chunks_synthetic() != 0) return 1;
        test_window_decoder();
        test_recorded_window(32U);
        test_recorded_window(4096U);
        test_recorded_window(4097U);
        return 0;
    }
    if (argc < 4) { fprintf(stderr, "usage: path_take_conformance ELF_DIR ROUNDS FIXTURE.bin... | path_take_conformance --self-test\n"); return 2; }
    if (test_take_chunks_synthetic() != 0) return 1;
    const uint32_t rounds = (uint32_t)strtoul(argv[2], NULL, 10);
    if (getenv("TAKE_SEED")) rs = strtoull(getenv("TAKE_SEED"), NULL, 10);
    static const uint8_t CB[4] = { 3, 6, 70, 111 };
    TrjittSimProgramStore *st = trjitt_sim_program_store_new();
    TrjittSimOptions o;
    memset(&o, 0, sizeof(o));
    o.replace_recent_blockhash = 1U; o.lamports_per_signature = UINT64_MAX;
    TrjittPathStore *ps = trjitt_path_store_new(&o, 0U, 0U);
    static uint64_t receipt[1U << 17], receipt2[1U << 17];
    uint64_t pairs = 0ULL, pairs_stood = 0ULL, pairs_fell = 0ULL;
    static TrjittSimResult res;
    uint64_t paths = 0ULL, none = 0ULL, stood = 0ULL, stood_changed = 0ULL, moved = 0ULL, fell = 0ULL, fell_same = 0ULL, bad = 0ULL, control = 0ULL, control_bad = 0ULL, take_ns = 0ULL, run_ns = 0ULL, bytes = 0ULL, moves = 0ULL, reads = 0ULL;
    uint64_t by_kind[4][3] = {{0}}, pinned = 0ULL;
    for (int f = 3; f < argc; f++) {
        TrjittSimLoadedFixture fix;
        if (trjitt_sim_load_live_fixture(argv[f], argv[1], LEAN_SVM_MODE_QUICK, &fix) != 0) { printf("cannot load %s\n", argv[f]); return 2; }
        TrjittSimTx tx = fix.tx;
        const uint32_t n = tx.static_accounts_len;
        TrjittSimClock clock;
        { uint8_t h[64]; FILE *x = fopen(argv[f], "rb"); if (!x || fread(h, 1, 64, x) != 64U) return 2; fclose(x); memcpy(&clock, h + 20, 40U); }
        uint32_t limit = 0U, others = 0U;
        tx.heap_bytes = 32768U;
        for (uint32_t k = 0U; k < tx.instructions_len; k++) {
            const TrjittSimCompiledIx *c = &tx.instructions[k];
            if (memcmp(tx.static_accounts[c->program_id_index], CB, 4U) != 0) { others++; continue; }
            if (c->data_len >= 5U && c->data[0] == 2U) memcpy(&limit, c->data + 1, 4U);
            if (c->data_len >= 5U && c->data[0] == 1U) memcpy(&tx.heap_bytes, c->data + 1, 4U);
        }
        tx.cu_limit = limit ? limit : fix.default_cu_limit ? fix.default_cu_limit : 200000U * others;
        if (tx.cu_limit > 1400000U) tx.cu_limit = 1400000U;
        tx.host_rules = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE;
        Acct ac[MAX_AC];
        uint8_t *now[MAX_AC], *put[MAX_AC], *put2[MAX_AC];   /* put, there: for the engine that is looked at closely; put2, there2: for the other */
        TrjittPathAccount here[MAX_AC], there[MAX_AC], there2[MAX_AC];
        TrjittSimAccountUpdate up[MAX_AC];
        for (uint32_t a = 0U; a < n; a++) {
            TrjittSimAccountView v;
            memset(&v, 0, sizeof(v)); memset(&ac[a], 0, sizeof(ac[a]));
            if (trjitt_sim_snapshot_get_account(fix.snapshot, tx.static_accounts[a], &v) == 0) memcpy(ac[a].owner, v.owner, 32U);
            ac[a].len = v.data_len; ac[a].exec = v.executable;
            ac[a].mem = (uint8_t *)calloc(1U, 16U + (size_t)v.data_len); now[a] = (uint8_t *)malloc(16U + (size_t)v.data_len); put[a] = (uint8_t *)malloc(16U + (size_t)v.data_len); put2[a] = (uint8_t *)malloc(16U + (size_t)v.data_len);
            memcpy(ac[a].mem, &v.lamports, 8U);
            if (v.data_len) memcpy(ac[a].mem + 8, v.data, (size_t)v.data_len);
            int runs = v.executable != 0U;
            for (uint32_t k = 0U; k < tx.instructions_len; k++) runs |= tx.instructions[k].program_id_index == a;
            here[a] = (TrjittPathAccount){ .lamports = (uint64_t *)(void *)ac[a].mem, .data = ac[a].mem + 8, .owner = ac[a].owner, .data_len = ac[a].len, .program = runs ? prog_of(st, argv[1], tx.static_accounts[a]) : NULL, .executable = ac[a].exec };
            there[a] = here[a]; there[a].lamports = (uint64_t *)(void *)put[a]; there[a].data = put[a] + 8;
            there2[a] = here[a]; there2[a].lamports = (uint64_t *)(void *)put2[a]; there2[a].data = put2[a] + 8;
            up[a] = (TrjittSimAccountUpdate){ .pubkey = tx.static_accounts[a], .owner = ac[a].owner, .data = now[a] + 8, .data_len = ac[a].len, .rent_epoch = UINT64_MAX, .executable = ac[a].exec };
            memcpy(&up[a].lamports, ac[a].mem, 8U);
        }
        copy(now, ac, n);
        TrjittSimSnapshot *snap = trjitt_sim_snapshot_derive_delta(fix.snapshot, up, n);
        if (!snap || trjitt_sim_snapshot_set_clock(snap, &clock) != 0 || trjitt_sim_snapshot_seal(snap) != 0) { printf("no snapshot\n"); return 2; }
        TrjittPathReceipt *r = (TrjittPathReceipt *)(void *)receipt;
        const int64_t id = trjitt_path_record(ps, snap, &tx, here);
        if (id >= 0) trjitt_path_publish(ps, (uint32_t)id, 0U);
        trjitt_sim_snapshot_free(snap);
        if (!trjitt_path_run_receipt(ps, &tx, here, &clock, r, sizeof(receipt))) { none++; if (id >= 0) { bad++; printf("%s: a path, but no receipt\n", argv[f]); } continue; }
        if (trjitt_path_run_receipt(ps, &tx, here, &clock, r, r->size - 1U)) { bad++; printf("%s: a receipt larger than its room\n", argv[f]); }
        paths++;
        for (uint32_t q = 0U; q < rounds; q++) {
            copy(now, ac, n);
            const uint64_t t0 = now_ns();
            if (!trjitt_path_run_receipt(ps, &tx, here, &clock, r, sizeof(receipt))) { bad++; printf("%s: no receipt in round %u\n", argv[f], q); break; }
            run_ns += now_ns() - t0;
            for (uint32_t a = 0U; a < n; a++) if (memcmp(now[a], ac[a].mem, 8U + (size_t)ac[a].len) != 0) { bad++; printf("%s: the run changed an account\n", argv[f]); }
            bytes += r->size; reads += r->n_read; moves += r->n_move;
            const TrjittPathMove *mo = (const TrjittPathMove *)(const void *)((const uint8_t *)r + r->move);
            for (uint32_t i = 0U; i < r->n_move; i++) pinned += mo[i].least == mo[i].most;
            uint32_t m = (uint32_t)(rnd() % 5U), kind = UINT32_MAX;
            const int one = m == 4U;     /* a single balance, by a little, as other transactions change it */
            for (m = one ? 1U : m; m; m--) {
                uint32_t a = (uint32_t)(rnd() % n);
                uint64_t at = 0ULL, v;        /* a word to be larger or smaller; 0: the lamports */
                const uint32_t what = (uint32_t)(rnd() % 6U);
                if (what < 3U && r->n_move) { const TrjittPathMove *x = &mo[rnd() % r->n_move]; a = x->account; at = x->offset == TRJITT_PATH_LAMPORTS ? 0ULL : 8ULL + x->offset; }
                else if (what == 3U) at = 72ULL;
                if (one) {
                    uint32_t c = 0U;
                    for (uint32_t i = 0U; i < r->n_move; i++) if (mo[i].offset == TRJITT_PATH_LAMPORTS || (mo[i].offset == 64ULL && ac[mo[i].account].len >= 165U)) if (rnd() % ++c == 0U) { a = mo[i].account; at = mo[i].offset == TRJITT_PATH_LAMPORTS ? 0ULL : 72ULL; }
                    if (!c) continue;
                    memcpy(&v, now[a] + at, 8U);
                    const uint64_t d = 1ULL + rnd() % (v / 1000ULL + 1ULL);
                    const int less = rnd() % 2U && d < v;
                    if (!v) continue;
                    v = less ? v - d : v + d;
                    memcpy(now[a] + at, &v, 8U);
                    kind = (at ? 2U : 0U) + (uint32_t)less;
                    continue;
                }
                if (here[a].program || ac[a].exec) continue;
                if (what == 5U) { if (ac[a].len) now[a][8U + rnd() % ac[a].len] ^= (uint8_t)(1U << (rnd() % 8U)); continue; }
                if (at && at + 8ULL > 8ULL + ac[a].len) continue;
                memcpy(&v, now[a] + at, 8U);
                if (!at && !v) continue;            /* an account that is not there */
                const uint64_t d = 1ULL + rnd() % ((rnd() % 2U) ? 1000ULL : 1000000000ULL);
                if (rnd() % 4U) v += (rnd() % 16U) ? d : UINT64_MAX / 2U; else if (at || v > d) v -= d;
                memcpy(now[a] + at, &v, 8U);
            }
            uint64_t same[2] = { 0ULL, 0ULL };
            uint64_t dirty_chunks[MAX_AC];
            memset(dirty_chunks, 0, sizeof(dirty_chunks));
            int changed = 0, by_move = 0;
            const int lie = rnd() % 8U == 0U;
            for (uint32_t a = 0U; a < n; a++) {
                const int eq = memcmp(now[a], ac[a].mem, 8U + (size_t)ac[a].len) == 0;
                changed |= !eq;
                if (lie || (eq && (((r->whole[a >> 6] >> (a & 63U)) & 1ULL) || rnd() % 2U))) same[a >> 6] |= 1ULL << (a & 63U);
                if (!eq && ac[a].len) {
                    const uint32_t sh = trjitt_path_chunk_shift(ac[a].len);
                    for (uint64_t off = 0ULL; off < ac[a].len; off++) {
                        if (now[a][8U + off] != ac[a].mem[8U + off]) dirty_chunks[a] |= trjitt_path_chunk_range_mask(off, 1ULL, sh);
                    }
                }
                memcpy(&up[a].lamports, now[a], 8U);
                memcpy(put[a], now[a], 8U + (size_t)ac[a].len);
                memcpy(put2[a], now[a], 8U + (size_t)ac[a].len);
            }
            for (uint32_t i = 0U; i < r->n_move; i++) by_move |= memcmp(now[mo[i].account] + (mo[i].offset == TRJITT_PATH_LAMPORTS ? 0ULL : 8ULL + mo[i].offset), &mo[i].found, 8U) != 0;
            snap = trjitt_sim_snapshot_derive_delta(fix.snapshot, up, n);
            if (!snap || trjitt_sim_snapshot_set_clock(snap, &clock) != 0 || trjitt_sim_snapshot_seal(snap) != 0) { printf("no snapshot\n"); return 2; }
            TrjittSimWorker *wk = trjitt_sim_worker_new(snap);
            uint8_t req[MAX_AC][32];
            uint32_t n_req = 0U;
            for (uint32_t a = 0U; a < n; a++) if (writable(&tx, a)) memcpy(req[n_req++], tx.static_accounts[a], 32U);
            TrjittSimOptions oo = o;
            oo.requested_accounts = (const uint8_t (*)[32])req; oo.requested_accounts_len = n_req;
            trjitt_sim_result_clear(&res);
            if (trjitt_sim_transaction(wk, &tx, &oo, &res) != 0) { printf("engine\n"); return 2; }
            uint32_t why = UINT32_MAX;
            const int use_chunks = (q & 1U) == 0U;
            TrjittPathReceipt *r2 = (TrjittPathReceipt *)(void *)receipt2;
            memcpy(r2, r, r->size);
            const uint64_t t1 = now_ns();
            const int ok = use_chunks
                ? trjitt_path_take_chunks(r, same, dirty_chunks, there, NULL, NULL, &why)
                : trjitt_path_take(r, same, there, NULL, NULL, &why);
            take_ns += now_ns() - t1;
            uint32_t why2 = UINT32_MAX;
            const int ok2 = use_chunks
                ? trjitt_path_take(r2, same, there2, NULL, NULL, &why2)
                : trjitt_path_take_chunks(r2, same, dirty_chunks, there2, NULL, NULL, &why2);
            if (!lie) {
                const char *d = ok != ok2 ? "stands for one only" : why != why2 ? "is refused for another account" :
                                memcmp(&r->out, &r2->out, sizeof(r->out)) != 0 || r->size != r2->size ? "is left otherwise" : NULL;
                for (uint32_t a = 0U; a < n && !d; a++) if (memcmp(put[a], put2[a], 8U + (size_t)ac[a].len) != 0) d = "leaves other accounts";
                pairs++; pairs_stood += (uint64_t)ok; pairs_fell += (uint64_t)!ok;
                if (d) { bad++; if (bad < 20ULL) printf("%s round %u: the receipt %s (with chunks: %d %u, without: %d %u)\n", argv[f], q, d,
                                                        use_chunks ? ok : ok2, use_chunks ? why : why2, use_chunks ? ok2 : ok, use_chunks ? why2 : why); }
            }
            if (kind < 4U && !lie) { by_kind[kind][0]++; by_kind[kind][1] += (uint64_t)ok; }
            if (ok) {
                const char *d = differs(&tx, ac, now, put, &r->out, &res);
                if (lie) { control++; control_bad += d != NULL; }
                else {
                    stood++; stood_changed += (uint64_t)changed; moved += (uint64_t)by_move;
                    if (d) { bad++; if (bad < 20ULL) printf("%s round %u: %s differs\n", argv[f], q, d); }
                }
                if (trjitt_path_take_chunks(r, same, dirty_chunks, there, NULL, NULL, NULL)) { bad++; printf("a receipt taken twice\n"); }
            } else {
                fell++;
                if (!changed) { bad++; printf("%s round %u: nothing changed, and account %u is not as it was\n", argv[f], q, why); }
                for (uint32_t a = 0U; a < n; a++) if (memcmp(put[a], now[a], 8U + (size_t)ac[a].len) != 0) { bad++; printf("%s round %u: refused, but it stored\n", argv[f], q); break; }
                /* how often a run at its turn stays on the path all the same */
                TrjittPathOutcome out;
                const int held = trjitt_path_run(ps, &tx, there, &clock, &out);
                fell_same += (uint64_t)held;
                if (kind < 4U) by_kind[kind][2] += (uint64_t)held;
            }
            trjitt_sim_worker_free(wk);
            trjitt_sim_snapshot_free(snap);
        }
        for (uint32_t a = 0U; a < n; a++) { free(ac[a].mem); free(now[a]); free(put[a]); free(put2[a]); }
    }
    const double runs = (double)(stood + fell + control) + 1e-9;
    printf("%" PRIu64 " paths, %" PRIu64 " transactions without; %.0f reads, %.1f words that move, %.0f bytes a receipt; %.2f us to run and write it, %.3f us to take it\n", paths, none, (double)reads / runs, (double)moves / runs, (double)bytes / runs, (double)run_ns / 1e3 / runs, (double)take_ns / 1e3 / runs);
    printf("%" PRIu64 " stood, %" PRIu64 " of them with a changed account, %" PRIu64 " with a moved word; %" PRIu64 " did not stand, on %" PRIu64 " of these accounts the path holds; control: %" PRIu64 " of %" PRIu64 " taken unseen are wrong\n", stood, stood_changed, moved, fell, fell_same, control_bad, control);
    static const char *const KIND[4] = { "more lamports", "fewer lamports", "a larger token amount", "a smaller token amount" };
    for (uint32_t k = 0U; k < 4U; k++) printf("%s in one account: %" PRIu64 " of %" PRIu64 " stood; of the others the path holds %" PRIu64 " times\n", KIND[k], by_kind[k][1], by_kind[k][0], by_kind[k][2]);
    printf("%.1f words a receipt have no room\n", (double)pinned / runs);
    TrjittPathStats s;
    trjitt_path_stats(ps, &s);
    printf("%.1f ms to record, %.1f of it the checker\n", (double)s.record_ns / 1e6 / (double)(s.n_recorded + s.n_given_up), (double)s.certify_ns / 1e6 / (double)(s.n_recorded + s.n_given_up));
    printf("%" PRIu64 " receipts taken with chunks and without: %" PRIu64 " stood, %" PRIu64 " did not\n", pairs, pairs_stood, pairs_fell);
    if (!pairs_stood || !pairs_fell || !stood_changed || !moved || !fell || !control_bad) { bad++; printf("the rule was not put to the test\n"); }
    printf("%s\n", bad ? "FAILED" : "0 differences");
    return bad != 0ULL;
}
