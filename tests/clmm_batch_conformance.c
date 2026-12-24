/* SPDX-License-Identifier: Apache-2.0
 * clmm_batch_conformance.c
 * `trjitt_fission_clmm_run` against executing the same transactions one after another.
 *
 *   clmm_batch_conformance WORLD.wld [PER_POOL [SEED]]
 *   clmm_batch_conformance --fixtures ELF_DIR FIXTURE.bin...
 *
 * WORLD.wld (`clmm_world.h`) holds every transaction of 192 consecutive mainnet blocks that calls Whirlpool or Raydium
 * CLMM at top level, the accounts they name as they were before the first of the blocks, and the programs. Two tests:
 *
 *   real      the captured transactions in their order, on the accounts as captured, block by block (each block a batch, the clock of
 *             its slot, the seconds at five slots each) and all of them as one batch. What other transactions of the
 *             blocks did in between is missing, so prices are near those of the chain and not the same.
 *   derived   for every captured pool the module can take, PER_POOL (512) swaps of new users on it, as v1 and v2
 *             instructions, both ways, amounts over five decades, some with price limits, minimum outputs about where
 *             they will be, users who cannot pay, transfers beside the swap, tight unit limits, several swaps of one user, and
 *             transactions that are not to be reduced: exact output, a wrong account, another instruction. A batch per pool, and one of all pools
 *             in turns.
 *
 * Each batch runs `state_only` and confirmed. The reference is `trjitt_sim_transaction_with_state` on carried state.
 * Compared: outcome (with instruction and custom code) and fee of every transaction, compute units where they are
 * given, and owner, lamports, length and every data byte of every account any transaction names.
 *
 *   CLMM_THREADS (4)    CLMM_ONLY (real, derived)    CLMM_VERBOSE (0)
 *   CLMM_MIN_UNITS (0: the module's default)
 *   CLMM_HOST (0; 1: full executions go through a caller's function)
 *   CLMM_STATE_ONLY (0; 1: leave out the confirmed runs)
 *   CLMM_BREAK (0; 1: change one byte of what the batch leaves, which has to be noticed. 2: take programs for the known ones
 *               whose image has another hash: nothing may be reduced)
 *   CLMM_BENCH (0; K: time PER_POOL swaps on the busiest pool of each venue, best of K)
 */
#define _GNU_SOURCE
#include "../sim/pool_fission_clmm_batch.h"
#include "../sim/pool_fission_internal.h"
#include "clmm_world.h"

#include <inttypes.h>
#include <math.h>
#include <time.h>

static uint64_t now_ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec; }
static uint64_t rs = 1;
static uint64_t rnd(void) { uint64_t z = (rs += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static double unit(void) { return (double)(rnd() >> 11) * 0x1p-53; }
static uint32_t env_u(const char *n, uint32_t d) { const char *v = getenv(n); return v ? (uint32_t)strtoul(v, NULL, 10) : d; }

/* ---- the reference */
typedef struct Acc { uint8_t key[32], owner[32]; uint64_t lamports, len, cap; uint8_t *data; uint8_t exec, set; } Acc;
typedef struct Bank { Acc *a; uint32_t n, cap, *tab, mask; const TrjittSimSnapshot *snap; } Bank;
static Bank bank_new(const TrjittSimSnapshot *s, uint32_t keys) {
    Bank b = { .cap = keys + 1U, .snap = s };
    uint32_t slots = 64; while (slots < 2U * keys) slots *= 2U;
    b.mask = slots - 1U; b.a = calloc(b.cap, sizeof(Acc)); b.tab = calloc(slots, 4);
    if (!b.a || !b.tab) exit(2);
    return b;
}
static void bank_free(Bank *b) { for (uint32_t i = 0; i < b->n; i++) free(b->a[i].data); free(b->a); free(b->tab); }
static Acc *bank_get(Bank *b, const uint8_t *key) {
    uint64_t h; memcpy(&h, key + 3, 8); h *= 0x9E3779B97F4A7C15ULL;
    uint32_t i = (uint32_t)(h >> 40) & b->mask;
    for (; b->tab[i]; i = (i + 1U) & b->mask) if (!memcmp(b->a[b->tab[i] - 1U].key, key, 32)) return &b->a[b->tab[i] - 1U];
    Acc *a = &b->a[b->n++]; b->tab[i] = b->n;
    memcpy(a->key, key, 32);
    TrjittSimAccountView v;
    if (trjitt_sim_snapshot_get_account(b->snap, key, &v) == 0) {
        memcpy(a->owner, v.owner, 32); a->lamports = v.lamports; a->len = v.data_len; a->exec = v.executable;
        if (a->len && !a->exec) { a->cap = a->len; a->data = malloc(a->len); memcpy(a->data, v.data, a->len); }
    }
    return a;
}
typedef struct Out { TrjittSimErr err; uint64_t units, fee; } Out;
static uint64_t ref_ns;
static TrjittSimOptions sim_opts;
static void ref_run(Bank *b, const TrjittSimTx *txs, size_t n, Out *out) {
    TrjittSimWorker *w = trjitt_sim_worker_new(b->snap);
    TrjittSimResult *r = calloc(1, sizeof *r);
    if (!w || !r) exit(2);
    for (size_t i = 0; i < n; i++) {
        TrjittSimTx t = { 0 };
        TrjittSimErr e = { 0 };
        if (trjitt_sim_tx_resolve(b->snap, &txs[i], &t, NULL, &e) != 0) { out[i] = (Out){ e, 0, 0 }; continue; }
        TrjittSimAccountUpdate st[TRJITT_SIM_MAX_TX_ACCOUNTS]; size_t ns = 0;
        for (uint32_t k = 0; k < t.static_accounts_len; k++) {
            const Acc *a = bank_get(b, t.static_accounts[k]);
            if (!a->exec && a->set) st[ns++] = (TrjittSimAccountUpdate){ a->key, a->owner, a->lamports, a->data, a->len, UINT64_MAX, 0 };
        }
        TrjittSimOptions o = sim_opts;
        o.requested_accounts = t.static_accounts; o.requested_accounts_len = t.static_accounts_len;
        trjitt_sim_result_clear(r);
        const uint64_t t0 = now_ns();
        if (trjitt_sim_transaction_with_state(w, &t, &o, st, ns, r) != 0 || r->err.kind == TRJITT_SIM_ERR_ENGINE || r->err.kind == TRJITT_SIM_ERR_OVERLAY_CAPACITY) { printf("the engine cannot run transaction %zu\n", i); exit(2); }
        ref_ns += now_ns() - t0;
        out[i] = (Out){ r->err, r->units_consumed, r->fee_lamports };
        for (uint32_t k = 0; k < r->post_account_count; k++) {
            const TrjittSimAccountPost *p = &r->post_accounts[k];
            Acc *a = bank_get(b, p->pubkey);
            if (a->exec) continue;
            a->set = 1; a->lamports = p->exists ? p->lamports : 0; a->len = a->lamports ? p->data_len : 0;
            memcpy(a->owner, p->owner, 32);
            if (a->cap < a->len) { free(a->data); a->cap = a->len; a->data = malloc(a->len); }
            if (a->len) memcpy(a->data, p->data, a->len);
        }
        trjitt_sim_tx_resolve_free(&t);
    }
    trjitt_sim_worker_free(w); trjitt_sim_result_clear(r); free(r);
}

/* ---- a caller that executes in full itself, with workers of its own */
typedef struct Host { const TrjittSimSnapshot *snap; const TrjittSimTx *txs; TrjittSimWorker *wk[64]; TrjittSimResult *res[64]; } Host;
static int host_execute(void *user, uint32_t thread, size_t tx, const TrjittSimAccountUpdate *state, size_t n_state, TrjittFissionRun *out) {
    Host *h = (Host *)user;
    TrjittSimTx t = { 0 };
    TrjittSimOptions o = sim_opts;
    uint8_t req[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
    uint32_t n = 0;
    if (!h->wk[thread]) { h->wk[thread] = trjitt_sim_worker_new(h->snap); h->res[thread] = calloc(1, sizeof(TrjittSimResult)); }
    if (trjitt_sim_tx_resolve(h->snap, &h->txs[tx], &t, NULL, &out->err) != 0) return 0;
    for (uint32_t a = 0, ns = t.num_required_signatures; a < t.static_accounts_len; a++) if (a < ns - t.num_readonly_signed || (a >= ns && a < (uint32_t)t.static_accounts_len - t.num_readonly_unsigned)) memcpy(req[n++], t.static_accounts[a], 32);
    o.requested_accounts = (const uint8_t (*)[32])req; o.requested_accounts_len = n;
    TrjittSimResult *r = h->res[thread];
    trjitt_sim_result_clear(r);
    const int rc = trjitt_sim_transaction_with_state(h->wk[thread], &t, &o, state, n_state, r);
    trjitt_sim_tx_resolve_free(&t);
    if (rc) return -1;
    out->err = r->err; out->units_consumed = r->units_consumed; out->fee_lamports = r->fee_lamports; out->tag = (uint32_t)tx + 1U;
    if (r->post_accounts) { out->n_post = n; memcpy(out->post, r->post_accounts, n * sizeof out->post[0]); }
    return 0;
}

/* ---- both */
typedef struct Sum { uint64_t batches, tx, swaps, reduced, failed, confirmed, full, predicted, wrong, exec, diff, why[TRJITT_CLMM_FULL_COUNT], max_units, ok_reduced; } Sum;
static Sum sums[2];
static int verbose, breaking, one_way, hosted;
static uint32_t threads, min_units;

static uint64_t compare(const char *name, Bank *b, const TrjittSimTx *txs, size_t n, const Out *ref, int state_only) {
    TrjittClmmImage odd[4];
    TrjittClmmOptions o = { .threads = threads, .state_only = (uint32_t)state_only, .min_units = min_units, .sim = sim_opts };
    if (breaking == 2) {
        size_t c; const TrjittClmmImage *im = trjitt_fission_clmm_images(&c);
        for (size_t i = 0; i < 4; i++) { odd[i] = im[i]; if (im[i].kind < TRJITT_CLMM_IMAGE_TOKEN) odd[i].elf_sha256[i] ^= 1; }
        o.images = odd; o.n_images = 4;
    }
    Host host = { .snap = b->snap, .txs = txs };
    if (hosted) { o.execute = host_execute; o.execute_user = &host; }
    TrjittClmmBatch *q = trjitt_fission_clmm_run(b->snap, txs, n, &o);
    for (int k = 0; k < 64; k++) if (host.wk[k]) { trjitt_sim_worker_free(host.wk[k]); trjitt_sim_result_clear(host.res[k]); free(host.res[k]); }
    if (!q) { printf("%s: the batch gave up\n", name); return 1; }
    const TrjittClmmTxResult *r = trjitt_fission_clmm_results(q);
    TrjittClmmStats st;
    trjitt_fission_clmm_stats(q, &st);
    Sum *z = &sums[!state_only];
    uint64_t bad = 0;
    for (size_t i = 0; i < n; i++) {
        const int same = r[i].err.kind == ref[i].err.kind && r[i].fee_lamports == ref[i].fee &&
            (ref[i].err.kind < 10U || r[i].err.ix_index == ref[i].err.ix_index) && (ref[i].err.kind != 10U || r[i].err.custom_code == ref[i].err.custom_code) &&
            (!r[i].units_known || r[i].units_consumed == ref[i].units) && (!hosted || !r[i].units_known || r[i].tag == (uint32_t)i + 1U || ref[i].err.kind < 10U);
        if (r[i].how == TRJITT_CLMM_HOW_REDUCED && ref[i].units > z->max_units) z->max_units = ref[i].units;
        if (r[i].how == TRJITT_CLMM_HOW_REDUCED && ref[i].err.kind == 0) z->ok_reduced++;
        if (r[i].how != TRJITT_CLMM_HOW_REDUCED && !r[i].units_known) bad++;
        if (!same && bad++ < 5U) printf("%s %s tx %zu: %s/%s, error %u/%u/%u where execution has %u/%u/%u, fee %" PRIu64 "/%" PRIu64 ", units %" PRIu64 "/%" PRIu64 "\n", name, state_only ? "state" : "confirmed",
            i, r[i].how == 0 ? "reduced" : r[i].how == 1 ? "confirmed" : "full", trjitt_fission_clmm_full_name(r[i].why), r[i].err.kind, r[i].err.ix_index, r[i].err.custom_code,
            ref[i].err.kind, ref[i].err.ix_index, ref[i].err.custom_code, r[i].fee_lamports, ref[i].fee, r[i].units_consumed, ref[i].units);
        if (verbose > 1) printf("  %s tx %zu how %u %s err %u/%u ix %u\n", state_only ? "s" : "c", i, r[i].how, trjitt_fission_clmm_full_name(r[i].why), ref[i].err.kind, ref[i].err.custom_code, ref[i].err.ix_index);
    }
    /* every account any transaction names */
    const TrjittSimAccountUpdate *ch;
    const size_t nc = trjitt_fission_clmm_changed_accounts(q, &ch);
    Bank got = bank_new(b->snap, b->n + (uint32_t)nc);
    for (size_t i = 0; i < nc; i++) {
        Acc *a = bank_get(&got, ch[i].pubkey);
        a->lamports = ch[i].lamports; a->len = ch[i].lamports ? ch[i].data_len : 0; memcpy(a->owner, ch[i].owner, 32);
        free(a->data); a->data = malloc(a->len + 1U); if (a->len) memcpy(a->data, ch[i].data, a->len);
    }
    if (breaking == 1 && nc) {
        size_t k = rnd() % nc;
        for (size_t c = 0; c < nc && !ch[k].data_len; c++) k = (k + 1U) % nc;
        Acc *a = bank_get(&got, ch[k].pubkey);
        if (a->len) a->data[rnd() % a->len] ^= (uint8_t)(1U << rnd() % 8U); else a->lamports ^= 1U;
    }
    for (uint32_t i = 0; i < b->n; i++) {
        const Acc *a = &b->a[i], *g = bank_get(&got, a->key);
        if (a->exec) continue;
        const int same = a->lamports == g->lamports && (!a->lamports || (a->len == g->len && !memcmp(a->owner, g->owner, 32) && (!a->len || !memcmp(a->data, g->data, a->len))));
        if (same) continue;
        if (bad++ < 8U) {
            char k[45]; trjitt_sim_base58_encode32(a->key, k);
            printf("%s %s: account %s differs: lamports %" PRIu64 " for %" PRIu64 ", length %" PRIu64 " for %" PRIu64 ", bytes", name, state_only ? "state" : "confirmed", k, g->lamports, a->lamports, g->len, a->len);
            for (uint64_t x = 0, c = 0; x < a->len && x < g->len && c < 12; x++) if (a->data[x] != g->data[x]) { printf(" %" PRIu64, x); c++; }
            printf("\n");
        }
    }
    bank_free(&got);
    z->batches++; z->tx += n; z->swaps += st.n_swaps; z->reduced += st.n_reduced; z->failed += st.n_failed; z->confirmed += st.n_confirmed; z->full += st.n_full;
    z->predicted += st.n_predicted; z->wrong += st.n_wrong; z->exec += st.n_executions; z->diff += bad;
    for (uint32_t i = 0; i < TRJITT_CLMM_FULL_COUNT; i++) z->why[i] += st.why[i];
    if (verbose) printf("%-28s %-9s %5zu tx, %5" PRIu64 " reduced, %5" PRIu64 " confirmed, %4" PRIu64 " full, %" PRIu64 " predicted, %" PRIu64 " wrong, %" PRIu64 " differ\n", name, state_only ? "state" : "confirmed", n, st.n_reduced, st.n_confirmed, st.n_full, st.n_predicted, st.n_wrong, bad);
    trjitt_fission_clmm_free(q);
    return bad;
}
static uint32_t keys_of(const TrjittSimTx *t, size_t n) { uint32_t k = 0; for (size_t i = 0; i < n; i++) { k += t[i].static_accounts_len; for (uint32_t l = 0; l < t[i].address_table_lookups_len; l++) k += t[i].address_table_lookups[l].writable_count + t[i].address_table_lookups[l].readonly_count; } return k; }
static uint64_t both(const char *name, const TrjittSimSnapshot *s, const TrjittSimTx *txs, size_t n, Bank *keep, Out *ref) {
    Bank b = bank_new(s, keys_of(txs, n));
    ref_run(&b, txs, n, ref);
    const uint64_t bad = compare(name, &b, txs, n, ref, 1) + (one_way ? 0 : compare(name, &b, txs, n, ref, 0));
    if (keep) *keep = b; else bank_free(&b);
    return bad;
}
static void report(const char *what) {
    for (int m = 0; m < 2 - one_way; m++) {
        const Sum *z = &sums[m];
        printf("%s, %s: %" PRIu64 " batches, %" PRIu64 " transactions, %" PRIu64 " with a swap: ", what, m ? "confirmed" : "state only", z->batches, z->tx, z->swaps);
        if (!m) printf("%" PRIu64 " reduced (%" PRIu64 " succeed, %" PRIu64 " fail their minimum; at most %" PRIu64 " units when executed), ", z->reduced, z->ok_reduced, z->failed, z->max_units);
        else printf("%" PRIu64 " confirmed side by side, %" PRIu64 " predicted, %" PRIu64 " wrongly, %" PRIu64 " executions, ", z->confirmed, z->predicted, z->wrong, z->exec);
        printf("%" PRIu64 " in full, %" PRIu64 " differences\n  in full:", z->full, z->diff);
        for (uint32_t i = 0; i < TRJITT_CLMM_FULL_COUNT; i++) if (z->why[i]) printf(" %s %" PRIu64 ",", trjitt_fission_clmm_full_name(i), z->why[i]);
        printf("\n");
    }
    memset(sums, 0, sizeof sums);
}

/* ---- the captured transactions */
static uint64_t real(ClmmWorld *w) {
    uint64_t bad = 0;
    TrjittSimTx *t = calloc(w->n_txs, sizeof *t); Out *ref = calloc(w->n_txs, sizeof *ref);
    for (uint32_t i = 0; i < w->n_txs; i++) t[i] = w->txs[i].tx;
    TrjittSimSnapshot *s = NULL;
    for (uint32_t i = 0; i < w->n_txs;) {
        uint32_t n = 1;
        while (i + n < w->n_txs && w->txs[i + n].slot == w->txs[i].slot) n++;
        if (!s) s = trjitt_sim_snapshot_derive_delta(w->snap, NULL, 0);
        TrjittSimClock c = w->clock;
        c.slot = w->txs[i].slot; c.unix_timestamp += (int64_t)((c.slot - w->clock.slot) / 5U);
        trjitt_sim_snapshot_set_clock(s, &c); trjitt_sim_snapshot_seal(s);
        char name[64]; snprintf(name, sizeof name, "block %" PRIu64, w->txs[i].slot);
        Bank b;
        bad += both(name, s, t + i, n, &b, ref + i);
        TrjittSimAccountUpdate *u = calloc(b.n, sizeof *u); size_t nu = 0;
        for (uint32_t k = 0; k < b.n; k++) if (b.a[k].set) u[nu++] = (TrjittSimAccountUpdate){ b.a[k].key, b.a[k].owner, b.a[k].lamports, b.a[k].data, b.a[k].len, UINT64_MAX, 0 };
        TrjittSimSnapshot *next = trjitt_sim_snapshot_derive_delta(s, u, nu);
        free(u); bank_free(&b); trjitt_sim_snapshot_free(s);
        s = next; i += n;
    }
    trjitt_sim_snapshot_free(s);
    uint32_t ok = 0; for (uint32_t i = 0; i < w->n_txs; i++) ok += ref[i].err.kind == 0;
    printf("captured: %u transactions, %u succeed\n", w->n_txs, ok);
    report("captured, by block");
    bad += both("all captured", w->snap, t, w->n_txs, NULL, ref);
    report("captured, one batch");
    free(t); free(ref);
    return bad;
}

/* ---- derived ones */
typedef unsigned __int128 u128;
static uint32_t g32(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static u128 g128(const uint8_t *p) { u128 v; memcpy(&v, p, 16); return v; }
static void p64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }

typedef struct Keys { uint8_t whirl[32], ray[32], token[32], token22[32], memo[32], budget[32], system[32], wsol[32]; } Keys;
static Keys K;
static void b58(const char *s, uint8_t out[32]) {
    static const char A[] = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    memset(out, 0, 32);
    for (; *s; s++) { uint32_t c = (uint32_t)(strchr(A, *s) - A); for (int i = 31; i >= 0; i--) { c += 58U * out[i]; out[i] = (uint8_t)c; c >>= 8; } }
}
static void keys_init(void) {
    b58("whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc", K.whirl); b58("CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK", K.ray);
    b58("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA", K.token); b58("TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb", K.token22);
    b58("MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr", K.memo); b58("ComputeBudget111111111111111111111111111111", K.budget);
    b58("So11111111111111111111111111111111111111112", K.wsol);
}
static void pda(const uint8_t *seed, uint32_t n, const uint8_t *prog, uint8_t out[32]) { for (int b = 255; b > 0; b--) { const uint8_t x = (uint8_t)b; if (fx_pda_derive(seed, n, &x, prog, out)) return; } }

typedef struct PoolRef {
    const TrjittSimAccountUpdate *acct;
    int ray; int32_t spacing, tick;
    int t22_a, t22_b; const uint8_t *va_data, *vb_data; uint64_t va_len, vb_len;
    uint8_t mint_a[32], mint_b[32], vault_a[32], vault_b[32], third[32], cfg[32];    /* third: oracle or observation */
    uint8_t arrays[2][3][32]; uint32_t n_arrays[2];
    const uint8_t *ext; const uint8_t *ext_data;       /* Raydium: the bitmap beyond the pool's own */
    double sqrtp, liq, fee; uint32_t captured;
} PoolRef;
static int find_acct(const ClmmWorld *w, const uint8_t *k) { for (uint32_t i = 0; i < w->n_accts; i++) if (!memcmp(w->accts[i].pubkey, k, 32)) return (int)i; return -1; }
static int32_t floor_div(int32_t a, int32_t b) { return a / b - (a % b != 0 && (a < 0) != (b < 0)); }

/* The pool, if the tests can write a swap for it. */
static int pool_ref(const ClmmWorld *w, uint32_t i, PoolRef *p) {
    const TrjittSimAccountUpdate *a = &w->accts[i];
    const uint8_t *d = a->data;
    memset(p, 0, sizeof *p);
    p->acct = a;
    if (a->data_len == 653U && !memcmp(a->owner, K.whirl, 32)) {
        p->spacing = (int32_t)(g32(d + 41) & 0xFFFFU); p->tick = (int32_t)g32(d + 81);
        memcpy(p->mint_a, d + 101, 32); memcpy(p->vault_a, d + 133, 32); memcpy(p->mint_b, d + 181, 32); memcpy(p->vault_b, d + 213, 32);
        p->fee = (g32(d + 45) & 0xFFFFU) * 1e-6; p->liq = (double)g128(d + 49); p->sqrtp = (double)g128(d + 65) * 0x1p-64;
        uint8_t s[80]; memcpy(s, "oracle", 6); memcpy(s + 6, a->pubkey, 32); pda(s, 38, K.whirl, p->third);
        const int32_t span = 88 * p->spacing, base = floor_div(p->tick, span) * span;
        for (int dir = 0; dir < 2; dir++) for (int n = 0; n < 3; n++) {
            char num[16];
            const int l = snprintf(num, sizeof num, "%d", base + (dir ? 1 : -1) * n * span);
            memcpy(s, "tick_array", 10); memcpy(s + 10, a->pubkey, 32); memcpy(s + 42, num, (size_t)l);
            pda(s, 42U + (uint32_t)l, K.whirl, p->arrays[dir][n]); p->n_arrays[dir]++;
        }
    } else if (a->data_len == 1544U && !memcmp(a->owner, K.ray, 32)) {
        p->ray = 1; p->spacing = (int32_t)(g32(d + 235) & 0xFFFFU); p->tick = (int32_t)g32(d + 269);
        memcpy(p->cfg, d + 9, 32); memcpy(p->mint_a, d + 73, 32); memcpy(p->mint_b, d + 105, 32); memcpy(p->vault_a, d + 137, 32); memcpy(p->vault_b, d + 169, 32); memcpy(p->third, d + 201, 32);
        p->liq = (double)g128(d + 237); p->sqrtp = (double)g128(d + 253) * 0x1p-64;
        const int c = find_acct(w, p->cfg);
        if (c < 0 || find_acct(w, p->third) < 0) return -1;
        p->fee = g32(w->accts[c].data + 47) * 1e-6;
        /* the pool's bitmap says which tick arrays there are */
        for (uint32_t k = 0; k < w->n_accts; k++) if (w->accts[k].data_len == 1832U && !memcmp(w->accts[k].owner, K.ray, 32) && !memcmp(w->accts[k].data + 8, a->pubkey, 32)) { p->ext = w->accts[k].pubkey; p->ext_data = w->accts[k].data; }
        const int32_t end = p->ext ? 512 * 15 : 512;
        for (int dir = 0; dir < 2; dir++) for (int32_t x = floor_div(p->tick, 60 * p->spacing); x >= -end && x < end && p->n_arrays[dir] < 3U; x += dir ? 1 : -1) {
            const int32_t o = x & 511, g = x >= 0 ? x / 512 - 1 : 14 + (-x - 1) / 512 - 1;
            const uint8_t *map = x >= -512 && x < 512 ? d + 904 + ((x + 512) >> 3) : p->ext_data + 40 + 64 * g + (o >> 3);
            if (!(*map >> (o & 7) & 1)) continue;
            const int32_t st = x * 60 * p->spacing;
            uint8_t s[80]; memcpy(s, "tick_array", 10); memcpy(s + 10, a->pubkey, 32); for (int k = 0; k < 4; k++) s[42 + k] = (uint8_t)((uint32_t)st >> (24 - 8 * k));
            pda(s, 46, K.ray, p->arrays[dir][p->n_arrays[dir]]);
            if (find_acct(w, p->arrays[dir][p->n_arrays[dir]]) < 0) break;
            p->n_arrays[dir]++;
        }
        if (!p->n_arrays[0] && !p->n_arrays[1]) return -1;
    } else return -1;
    if (find_acct(w, p->vault_a) < 0 || find_acct(w, p->vault_b) < 0) return -1;
    if (p->liq == 0.0) return -1;
    const TrjittSimAccountUpdate *va = &w->accts[find_acct(w, p->vault_a)], *vb = &w->accts[find_acct(w, p->vault_b)];
    p->t22_a = !memcmp(va->owner, K.token22, 32); p->t22_b = !memcmp(vb->owner, K.token22, 32);
    p->va_data = va->data; p->va_len = va->data_len; p->vb_data = vb->data; p->vb_len = vb->data_len;
    if (p->va_len > 256U || p->vb_len > 256U) return -1;
    for (uint32_t t = 0; t < w->n_txs; t++) for (uint32_t k = 0; k < w->txs[t].tx.static_accounts_len; k++) p->captured += !memcmp(w->txs[t].tx.static_accounts[k], a->pubkey, 32);
    return 0;
}

typedef struct DTx { uint8_t keys[40][32]; uint8_t idx[4][32]; uint8_t data[4][56]; TrjittSimCompiledIx ix[6]; } DTx;
typedef struct Msg { const uint8_t *k[40]; uint8_t sig[40], w[40]; uint32_t n; } Msg;
static uint32_t msg_add(Msg *m, const uint8_t *k, int sig, int w) {
    for (uint32_t i = 0; i < m->n; i++) if (!memcmp(m->k[i], k, 32)) { m->sig[i] |= (uint8_t)sig; m->w[i] |= (uint8_t)w; return i; }
    m->k[m->n] = k; m->sig[m->n] = (uint8_t)sig; m->w[m->n] = (uint8_t)w; return m->n++;
}
enum { ODD_NONE, ODD_EXACT_OUT, ODD_ORACLE, ODD_VAULT, ODD_MEMO, ODD_READONLY_POOL, ODD_FOREIGN_ARRAY, ODD_NO_ARRAYS, ODD_POOR, ODD_FROZEN, ODD_DELEGATE, ODD_WRONG_MINT, ODD_VAULT_AS_OUT, ODD_COUNT };

typedef struct World2 { TrjittSimAccountUpdate *up; size_t n_up; uint8_t *blob; DTx *d; TrjittSimTx *tx; size_t n; const PoolRef *first; size_t np; } World2;
#define USER_BYTES (4U * 32U + 2U * 256U)
static const uint8_t tips[4][32] = { { 200, 1 }, { 200, 2 }, { 200, 3 }, { 200, 4 } };

/* With the extensions the vault has. */
static void token_account(uint8_t *d, const uint8_t *like, uint64_t len, const uint8_t *mint, const uint8_t *owner, uint64_t amount, uint64_t *lamports) {
    memcpy(d, like, len); memset(d, 0, 165);
    memcpy(d, mint, 32); memcpy(d + 32, owner, 32); p64(d + 64, amount); d[108] = 1;
    *lamports = 2039280U;
    if (!memcmp(mint, K.wsol, 32)) { d[109] = 1; p64(d + 113, 2039280U); *lamports += amount; }
}
/* Swap `i` of the batch, by user `u`; `fresh`: make the user's accounts. */
static void swap_make(World2 *x, const ClmmWorld *w, const PoolRef *p, size_t i, size_t u, int fresh, int honest) {
    DTx *t = &x->d[i];
    uint8_t *ub = x->blob + u * USER_BYTES, *user = ub, *ta = ub + 32, *tb = ub + 64, *da = ub + 128, *db = da + 256;
    int buy = (int)(rnd() & 1U);
    if (p->ray && !p->n_arrays[buy]) buy = !buy;
    int odd = honest || rnd() % 8U ? ODD_NONE : 1 + (int)(rnd() % (ODD_COUNT - 1U));
    if (!honest && x->np > 1U && rnd() % 16U == 0U) odd = ODD_FOREIGN_ARRAY;
    const double f = pow(10.0, honest ? -6.5 - 1.5 * unit() : -7.0 + 4.5 * unit()), pr = p->sqrtp * p->sqrtp;
    double am = buy ? p->liq * p->sqrtp * f : p->liq / p->sqrtp * f;
    if (am > 1e18) am = 1e18;
    uint64_t amount = (uint64_t)am + rnd() % 3U;
    if (!honest && rnd() % 24U == 0U) amount = rnd() % 4U;
    double out = (double)amount * (1.0 - p->fee) * (buy ? 1.0 / pr : pr);
    uint64_t min_out = honest ? 1U : rnd() % 5U < 2U ? (uint64_t)(out * (1.0 + 2e-3 * (unit() - 0.6))) : rnd() % 3U ? 1U : 0U;
    u128 limit = 0;
    if (!honest && rnd() % 8U == 0U) limit = (u128)((double)g128(p->acct->data + (p->ray ? 253 : 65)) * (1.0 + (buy ? 1 : -1) * 2e-4 * (unit() - 0.25)));
    if (fresh) {
        uint64_t r[12]; for (int k = 0; k < 12; k++) r[k] = rnd();
        memcpy(user, r, 96);
        uint64_t la, lb, have = odd == ODD_POOR ? amount / 2U : !honest && rnd() % 4U == 0U ? amount + amount / 2U : 1ULL << 62;      /* some have enough for one swap */
        token_account(da, p->va_data, p->va_len, odd == ODD_WRONG_MINT ? p->mint_b : p->mint_a, user, buy ? 5 : have, &la); token_account(db, p->vb_data, p->vb_len, p->mint_b, user, buy ? have : 7, &lb);
        if (odd == ODD_FROZEN) da[108] = 2;
        if (odd == ODD_DELEGATE) { da[72] = db[72] = 1; memcpy(da + 76, user, 32); memcpy(db + 76, user, 32); p64(da + 121, amount); p64(db + 121, amount); }
        TrjittSimAccountUpdate *q = x->up + x->n_up;
        q[0] = (TrjittSimAccountUpdate){ user, K.system, 1000000000U + rnd() % 1000000000U, NULL, 0, UINT64_MAX, 0 };
        q[1] = (TrjittSimAccountUpdate){ ta, p->t22_a ? K.token22 : K.token, la, da, p->va_len, UINT64_MAX, 0 };
        q[2] = (TrjittSimAccountUpdate){ tb, p->t22_b ? K.token22 : K.token, lb, db, p->vb_len, UINT64_MAX, 0 };
        x->n_up += 3;
    }
    const int v2 = honest || p->t22_a || p->t22_b ? 1 : (int)(rnd() & 1U);
    const uint8_t *in = buy ? tb : ta, *ou = buy ? ta : tb, *vi = buy ? p->vault_b : p->vault_a, *vo = buy ? p->vault_a : p->vault_b;
    if (odd == ODD_VAULT) { const uint8_t *s = vi; vi = vo; vo = s; }
    if (odd == ODD_VAULT_AS_OUT) ou = vo;
    const uint8_t *arr[3]; uint32_t na = p->n_arrays[buy];
    for (uint32_t k = 0; k < na; k++) arr[k] = p->arrays[buy][k];
    if (odd == ODD_NO_ARRAYS) for (uint32_t k = 0; k < na; k++) arr[k] = tips[k % 4U];
    if (odd == ODD_FOREIGN_ARRAY) {     /* of another pool of the batch, or any */
        const PoolRef *q = x->first + (size_t)(rnd() % x->np);
        const uint8_t *o = q != p && q->ray == p->ray && q->n_arrays[buy] ? q->arrays[buy][0] : NULL;
        for (uint32_t k = (uint32_t)(rnd() % w->n_accts), c = 0; !o && c < w->n_accts; c++, k = (k + 1U) % w->n_accts) if (w->accts[k].data_len > 2000U && !memcmp(w->accts[k].owner, p->acct->owner, 32)) o = w->accts[k].pubkey;
        if (o) arr[na - 1U] = o;
    }
    const uint8_t *third = odd == ODD_ORACLE ? tips[0] : p->third;

    Msg m = { 0 };
    uint8_t *ia[4]; uint32_t il[4], nix = 0; const uint8_t *prog[4]; uint32_t dl[4];
    uint8_t pos[4][32];
#define ACC(k, s, wr) do { pos[nix][il[nix]++] = (uint8_t)msg_add(&m, (k), (s), (wr)); } while (0)
    msg_add(&m, user, 1, 1);
    memset(il, 0, sizeof il);
    /* ComputeBudget */
    if (honest || rnd() % 4U) {
        t->data[nix][0] = 2; const uint32_t units = honest || rnd() % 5U ? 200000U + (uint32_t)(rnd() % 400000U) : 30000U + (uint32_t)(rnd() % 40000U);
        memcpy(t->data[nix] + 1, &units, 4); dl[nix] = 5; prog[nix] = K.budget; nix++;
        if (rnd() & 1U) { t->data[nix][0] = 3; p64(t->data[nix] + 1, rnd() % 100000U); dl[nix] = 9; prog[nix] = K.budget; nix++; }
    }
    if (odd == ODD_MEMO) { memcpy(t->data[nix], "hello", 5); dl[nix] = 5; prog[nix] = K.memo; nix++; }
    /* the swap */
    uint8_t *d = t->data[nix];
    static const uint8_t V1[8] = { 0xf8, 0xc6, 0x9e, 0x91, 0xe1, 0x75, 0x87, 0xc8 }, V2[8] = { 0x2b, 0x04, 0xed, 0x0b, 0x1a, 0xc9, 0x1e, 0x62 };
    memcpy(d, v2 ? V2 : V1, 8); p64(d + 8, amount); p64(d + 16, odd == ODD_EXACT_OUT ? UINT64_MAX >> 2 : min_out); memcpy(d + 24, &limit, 16); d[40] = odd != ODD_EXACT_OUT;
    const int wp = odd != ODD_READONLY_POOL;
    if (p->ray) {
        prog[nix] = K.ray; dl[nix] = 41;
        ACC(user, 1, 1); ACC(p->cfg, 0, 0); ACC(p->acct->pubkey, 0, wp); ACC(in, 0, 1); ACC(ou, 0, 1); ACC(vi, 0, 1); ACC(vo, 0, 1); ACC(third, 0, 1); ACC(K.token, 0, 0);
        if (v2) { ACC(K.token22, 0, 0); ACC(K.memo, 0, 0); ACC(buy ? p->mint_b : p->mint_a, 0, 0); ACC(buy ? p->mint_a : p->mint_b, 0, 0); }
        /* the first kind of swap has a place for one tick array */
        const int ext_first = p->ext && (v2 || rnd() % 5U == 0U);
        if (ext_first) ACC(p->ext, 0, 1);
        for (uint32_t k = 0; k < na; k++) { ACC(arr[k], 0, 1); if (p->ext && !ext_first && k == 0U) ACC(p->ext, 0, 1); }
    } else {
        prog[nix] = K.whirl; d[41] = !buy;
        const uint8_t *ua = buy ? ou : in, *ubb = buy ? in : ou, *va = buy ? vo : vi, *vb = buy ? vi : vo;
        if (v2) { ACC(p->t22_a ? K.token22 : K.token, 0, 0); ACC(p->t22_b ? K.token22 : K.token, 0, 0); ACC(K.memo, 0, 0); ACC(user, 1, 1); ACC(p->acct->pubkey, 0, wp); ACC(p->mint_a, 0, 0); ACC(p->mint_b, 0, 0);
                  ACC(ua, 0, 1); ACC(va, 0, 1); ACC(ubb, 0, 1); ACC(vb, 0, 1); d[42] = 0; dl[nix] = 43; }
        else { ACC(K.token, 0, 0); ACC(user, 1, 1); ACC(p->acct->pubkey, 0, wp); ACC(ua, 0, 1); ACC(va, 0, 1); ACC(ubb, 0, 1); ACC(vb, 0, 1); dl[nix] = 42; }
        for (uint32_t k = 0; k < 3U; k++) ACC(arr[k], 0, 1);
        ACC(third, 0, 1);
    }
    nix++;
    if (!honest && rnd() % 4U == 0U && nix < 4U) {      /* a transfer beside it, sometimes of more than there is */
        t->data[nix][0] = 2; p64(t->data[nix] + 4, rnd() % 32U ? rnd() % 100000U : 1ULL << 60); dl[nix] = 12; prog[nix] = K.system;
        ACC(user, 1, 1); ACC(tips[rnd() % 4U], 0, 1); nix++;
    }
    uint32_t pi[4]; for (uint32_t k = 0; k < nix; k++) pi[k] = msg_add(&m, prog[k], 0, 0);
    uint32_t at[40], n = 0; uint8_t h[3] = { 0, 0, 0 };
    for (int g = 0; g < 4; g++) for (uint32_t k = 0; k < m.n; k++) if ((m.sig[k] ? (m.w[k] ? 0 : 1) : (m.w[k] ? 2 : 3)) == g) { at[k] = n; memcpy(t->keys[n++], m.k[k], 32); h[0] += g < 2; h[1] += g == 1; h[2] += g == 3; }
    for (uint32_t k = 0; k < nix; k++) {
        ia[k] = t->idx[k]; for (uint32_t j = 0; j < il[k]; j++) ia[k][j] = (uint8_t)at[pos[k][j]];
        t->ix[k] = (TrjittSimCompiledIx){ (uint8_t)at[pi[k]], ia[k], il[k], t->data[k], dl[k] };
    }
    x->tx[i] = (TrjittSimTx){ .num_required_signatures = h[0], .num_readonly_signed = h[1], .num_readonly_unsigned = h[2], .static_accounts_len = (uint8_t)n,
                              .static_accounts = (const uint8_t (*)[32])t->keys, .instructions = t->ix, .instructions_len = nix };
#undef ACC
}
/* A captured pool with something changed that the captured ones do not show: `kind` 1: a Whirlpool that pays a reward;
 * 2: a Raydium pool whose price is next to a tick with limit orders; 3: a Whirlpool whose price is at the upper end of a tick array. A new list of accounts with its data in `data`, or NULL. */
static TrjittSimAccountUpdate *pool_changed(ClmmWorld *w, uint32_t i, int kind, uint8_t *data) {
    const TrjittSimAccountUpdate *a = &w->accts[i];
    const uint64_t now = (uint64_t)w->clock.unix_timestamp;
    if (kind == 1 && a->data_len == 653U && !memcmp(a->owner, K.whirl, 32)) {
        memcpy(data, a->data, 653);
        for (int k = 0; k < 2; k++) {
            uint8_t *q = data + 269 + 128 * k;
            const u128 e = ((u128)rnd() << 64 | rnd()) >> (rnd() % 90U), g = (u128)rnd() << 64 | rnd();
            memcpy(q, K.wsol, 32); memcpy(q + 96, &e, 16); memcpy(q + 112, &g, 16);
        }
        p64(data + 261, now - rnd() % 1000000U);
    } else if (kind == 2 && a->data_len == 1544U && !memcmp(a->owner, K.ray, 32)) {
        int32_t at[64]; uint32_t n = 0;
        for (uint32_t k = 0; k < w->n_accts; k++) {
            const TrjittSimAccountUpdate *t = &w->accts[k];
            if (t->data_len != 10240U || memcmp(t->owner, K.ray, 32) || memcmp(t->data + 8, a->pubkey, 32)) continue;
            for (uint32_t j = 0; j < 60U; j++) { uint64_t o; memcpy(&o, t->data + 44 + 168 * j + 124, 8); if (o && n < 64U) at[n++] = (int32_t)g32(t->data + 44 + 168 * j); }
        }
        if (!n) return NULL;
        memcpy(data, a->data, 1544);
        const int32_t t = at[rnd() % n] + (rnd() & 1U ? 3 : -3);
        uint64_t pr[2]; trjitt_fission_clmm_tick_price(TRJITT_CLMM_IMAGE_RAYDIUM, t, pr);
        memcpy(data + 253, pr, 16); memcpy(data + 269, &t, 4);
    } else if (kind == 3 && a->data_len == 653U && !memcmp(a->owner, K.whirl, 32)) {
        memcpy(data, a->data, 653);
        const int32_t sp = (int32_t)(g32(data + 41) & 0xFFFFU), span = 88 * sp, t = (floor_div((int32_t)g32(data + 81), span) + 1) * span - 1 - (int32_t)(rnd() % (uint64_t)(2 * sp));
        uint64_t pr[2]; trjitt_fission_clmm_tick_price(TRJITT_CLMM_IMAGE_WHIRLPOOL, t, pr);
        memcpy(data + 65, pr, 16); memcpy(data + 81, &t, 4);
    } else return NULL;
    TrjittSimAccountUpdate *l = malloc(w->n_accts * sizeof *l);
    if (!l) exit(2);
    memcpy(l, w->accts, w->n_accts * sizeof *l);
    l[i].data = data;
    return l;
}
static World2 world2(const ClmmWorld *w, const PoolRef *p, size_t np, size_t n, int honest, TrjittSimSnapshot **snap) {
    World2 x = { .n = n, .first = p, .np = np };
    x.up = calloc(3U * n + 8U + np, sizeof *x.up); x.blob = calloc(n, USER_BYTES); x.d = calloc(n, sizeof *x.d); x.tx = calloc(n, sizeof *x.tx);
    if (!x.up || !x.blob || !x.d || !x.tx) exit(2);
    for (int k = 0; k < 4; k++) x.up[x.n_up++] = (TrjittSimAccountUpdate){ tips[k], K.system, 5000000000U, NULL, 0, UINT64_MAX, 0 };
    size_t *user = malloc(n * sizeof *user);
    if (!user) exit(2);
    for (size_t i = 0; i < n; i++) {
        user[i] = !honest && i >= np && rnd() % 6U == 0U ? user[i - np] : i;        /* or the one of the last swap on this pool */
        swap_make(&x, w, &p[i % np], i, user[i], user[i] == i, honest);
    }
    free(user);
    for (size_t k = 0; k < np; k++) x.up[x.n_up++] = *p[k].acct;
    *snap = trjitt_sim_snapshot_derive_delta(w->snap, x.up, x.n_up);
    TrjittSimClock c = w->clock; c.slot += 5; c.unix_timestamp += 1 + (int64_t)(rnd() % 40U);     /* rewards accrue, observations fall due */
    if (!*snap || trjitt_sim_snapshot_set_clock(*snap, &c) || trjitt_sim_snapshot_seal(*snap)) exit(2);
    return x;
}
static void world2_free(World2 *x) { free(x->up); free(x->blob); free(x->d); free(x->tx); }

static uint64_t derived(ClmmWorld *w, size_t n) {
    PoolRef *p = calloc(w->n_accts, sizeof *p); size_t np = 0, venue[2] = { 0, 0 };
    Out *ref = calloc(n * 64U, sizeof *ref);
    uint64_t bad = 0;
    for (uint32_t i = 0; i < w->n_accts; i++) if (pool_ref(w, i, &p[np]) == 0) { venue[p[np].ray]++; np++; }
    printf("derived: %zu Whirlpool and %zu Raydium pools\n", venue[0], venue[1]);
    for (size_t k = 0; k < np; k++) {
        TrjittSimSnapshot *s;
        World2 x = world2(w, &p[k], 1, n, 0, &s);
        char key[45], name[64]; trjitt_sim_base58_encode32(p[k].acct->pubkey, key);
        snprintf(name, sizeof name, "%s %.8s", p[k].ray ? "ray" : "whirl", key);
        bad += both(name, s, x.tx, n, NULL, ref);
        trjitt_sim_snapshot_free(s); world2_free(&x);
    }
    report("derived, by pool");
    /* Raydium's vaults hold what its prices need elsewhere, or a swap fails: both are compared */
    for (int kind = 1; kind <= 3; kind++) {
        for (uint32_t i = 0; i < w->n_accts; i++) {
            uint8_t data[1544]; PoolRef q;
            TrjittSimAccountUpdate *old = w->accts, *l = pool_changed(w, i, kind, data);
            if (!l) continue;
            w->accts = l;
            if (pool_ref(w, i, &q) == 0) {
                TrjittSimSnapshot *s; World2 x = world2(w, &q, 1, n, 0, &s);
                char key[45], name[64]; trjitt_sim_base58_encode32(q.acct->pubkey, key);
                snprintf(name, sizeof name, "changed %d %.8s", kind, key);
                bad += both(name, s, x.tx, n, NULL, ref);
                trjitt_sim_snapshot_free(s); world2_free(&x);
            }
            w->accts = old; free(l);
        }
        report(kind == 1 ? "derived, Whirlpools made to pay rewards" : kind == 2 ? "derived, Raydium pools moved to a limit order" : "derived, Whirlpools moved to the end of a tick array");
    }
    TrjittSimSnapshot *s;
    World2 x = world2(w, p, np, n * 4U, 0, &s);
    bad += both("all pools in turns", s, x.tx, x.n, NULL, ref);
    report("derived, all pools in turns");
    trjitt_sim_snapshot_free(s); world2_free(&x); free(p); free(ref);
    return bad;
}

/* Fixtures of single transactions (gpu/elf_megakernel/capture.py): each as captured, then 128 times with nothing but its swap, by the
 * captured user, over other amounts. */
static uint64_t fixtures(const char *elf, char **f, int nf) {
    uint64_t bad = 0;
    enum { N = 129 };
    static TrjittSimTx t[N]; static uint8_t d[N][64]; static TrjittSimCompiledIx ix[N][2]; static Out ref[N];
    for (int i = 0; i < nf; i++) {
        TrjittSimLoadedFixture x;
        if (trjitt_sim_load_live_fixture(f[i], elf, LEAN_SVM_MODE_QUICK, &x) != 0) { printf("%s: cannot load\n", f[i]); return 1; }
        size_t n = 1;
        t[0] = x.tx;
        for (uint32_t k = 0; k < x.tx.instructions_len; k++) {
            const TrjittSimCompiledIx *c = &x.tx.instructions[k];
            const uint8_t *prog = x.tx.static_accounts[c->program_id_index];
            if (memcmp(prog, K.whirl, 32) && memcmp(prog, K.ray, 32)) continue;
            if (c->data_len > 64U || c->data[0] != 0x2b || c->data[1] != 0x04) continue;
            uint64_t amount; memcpy(&amount, c->data + 8, 8);
            for (; n < N; n++) {
                memcpy(d[n], c->data, c->data_len); p64(d[n] + 8, (uint64_t)((double)amount * pow(10.0, -3.0 + 3.0 * unit()))); p64(d[n] + 16, 1); memset(d[n] + 24, 0, 16);
                ix[n][0] = *c; ix[n][0].data = d[n];
                t[n] = x.tx; t[n].instructions = ix[n]; t[n].instructions_len = 1; t[n].host_rules = TRJITT_SIM_HOST_LIMITS; t[n].cu_limit = 400000; t[n].heap_bytes = 32768;
            }
        }
        bad += both(f[i], x.snapshot, t, n, NULL, ref);
        uint32_t ok = 0; for (size_t k = 0; k < n; k++) ok += ref[k].err.kind == 0;
        printf("%s: as captured%s, error %u, %u of %zu succeed\n", f[i], n > 1 ? " and 128 of its swap" : " (no swap)", ref[0].err.kind, ok, n);
        report("  fixture");
        trjitt_sim_loaded_fixture_free(&x);
    }
    return bad;
}

static void bench(ClmmWorld *w, size_t n, uint32_t rounds) {
    PoolRef best[2] = { 0 }, q;
    for (uint32_t i = 0; i < w->n_accts; i++) if (pool_ref(w, i, &q) == 0 && q.n_arrays[0] && q.n_arrays[1] && (!best[q.ray].acct || q.captured > best[q.ray].captured)) {
        /* one the module takes */
        TrjittSimSnapshot *s; World2 x = world2(w, &q, 1, 64, 1, &s);
        TrjittClmmOptions o = { .state_only = 1 }; TrjittClmmStats st = { 0 };
        TrjittClmmBatch *b = trjitt_fission_clmm_run(s, x.tx, 64, &o);
        trjitt_fission_clmm_stats(b, &st); trjitt_fission_clmm_free(b); trjitt_sim_snapshot_free(s); world2_free(&x);
        if (st.n_reduced > 50U) best[q.ray] = q;
    }
    for (int v = 0; v < 2; v++) {
        if (!best[v].acct) { printf("no pool for venue %d\n", v); continue; }
        TrjittSimSnapshot *s; World2 x = world2(w, &best[v], 1, n, 1, &s);
        Out *ref = calloc(n, sizeof *ref);
        char key[45]; trjitt_sim_base58_encode32(best[v].acct->pubkey, key);
        uint64_t t_ref = UINT64_MAX;
        for (uint32_t r = 0; r < rounds; r++) { Bank b = bank_new(s, keys_of(x.tx, n)); ref_ns = 0; ref_run(&b, x.tx, n, ref); if (ref_ns < t_ref) t_ref = ref_ns; bank_free(&b); }
        uint64_t units = 0; for (size_t i = 0; i < n; i++) units += ref[i].units;
        printf("%s %s, %zu swaps of %zu users, %.0f units each: by the reference in order %.2f us per swap\n", v ? "Raydium" : "Whirlpool", key, n, n, (double)units / (double)n, (double)t_ref / 1e3 / (double)n);
        static const TrjittClmmImage none = { { 0 }, 0 };
        for (int m = 0; m < 3; m++) for (uint32_t t = 1; t <= (m ? threads : 1U); t *= 2U) {     /* 0: nothing reduced or predicted */
            TrjittClmmStats b0 = { .total_ns = UINT64_MAX };
            for (uint32_t r = 0; r < rounds; r++) {
                TrjittClmmOptions o = { .threads = t, .state_only = m < 2, .images = m ? NULL : &none, .n_images = !m };
                TrjittClmmStats st;
                TrjittClmmBatch *b = trjitt_fission_clmm_run(s, x.tx, n, &o);
                trjitt_fission_clmm_stats(b, &st); trjitt_fission_clmm_free(b);
                if (st.total_ns < b0.total_ns) b0 = st;
            }
            printf("  %-10s %2u threads: %7.3f us per swap (prepare %.3f, reduce %.3f, execute %.3f), %" PRIu64 " reduced, %" PRIu64 " confirmed, %" PRIu64 " in full\n", m == 0 ? "in full" : m == 1 ? "state only" : "confirmed", t,
                   (double)b0.total_ns / 1e3 / (double)n, (double)b0.prepare_ns / 1e3 / (double)n, (double)b0.reduce_ns / 1e3 / (double)n, (double)b0.execute_ns / 1e3 / (double)n, b0.n_reduced, b0.n_confirmed, b0.n_full);
        }
        free(ref); trjitt_sim_snapshot_free(s); world2_free(&x);
    }
}

/* The prices of ticks and the ticks of prices agree with each other. */
static uint64_t ticks(void) {
    uint64_t bad = 0;
    for (uint32_t v = TRJITT_CLMM_IMAGE_WHIRLPOOL; v <= TRJITT_CLMM_IMAGE_RAYDIUM; v++) {
        uint64_t last[2] = { 0, 0 };
        for (int32_t t = -443636; t <= 443636; t += t % 97 == 0 || t < -443600 ? 1 : 1 + (int32_t)(rnd() % 40U)) {
            uint64_t p[2], q[2]; trjitt_fission_clmm_tick_price(v, t, p);
            u128 x = (u128)p[1] << 64 | p[0];
            if (x <= ((u128)last[1] << 64 | last[0]) || trjitt_fission_clmm_price_tick(v, p) != t) bad++;
            x--; q[0] = (uint64_t)x; q[1] = (uint64_t)(x >> 64);
            if (t > -443636 && trjitt_fission_clmm_price_tick(v, q) != t - 1) bad++;
            memcpy(last, p, 16);
        }
    }
    uint64_t p[2]; trjitt_fission_clmm_tick_price(TRJITT_CLMM_IMAGE_RAYDIUM, 443636, p);
    if (p[1] != 4294886577ULL || p[0] != 0x845c1aa94e69579bULL) bad++;      /* Raydium's MAX_SQRT_PRICE_X64 */
    trjitt_fission_clmm_tick_price(TRJITT_CLMM_IMAGE_WHIRLPOOL, 443636, p);
    if (p[1] != 4294886577ULL || p[0] != 0x35bb7f32a81b33afULL) bad++;      /* Whirlpool's MAX_SQRT_PRICE_X64 */
    printf("ticks and prices: %" PRIu64 " wrong\n", bad);
    return bad;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s WORLD.wld [PER_POOL [SEED]]\n", argv[0]); return 2; }
    const size_t n = argc > 2 ? strtoull(argv[2], NULL, 0) : 512U;
    rs = argc > 3 ? strtoull(argv[3], NULL, 0) : 1U;
    verbose = (int)env_u("CLMM_VERBOSE", 0); threads = env_u("CLMM_THREADS", 4); breaking = (int)env_u("CLMM_BREAK", 0); one_way = (int)env_u("CLMM_STATE_ONLY", 0); hosted = (int)env_u("CLMM_HOST", 0); min_units = env_u("CLMM_MIN_UNITS", 0);
    const char *only = getenv("CLMM_ONLY");
    keys_init();
    uint64_t bad = ticks();
    if (!strcmp(argv[1], "--fixtures") && argc > 3) {
        rs = 1;
        bad += fixtures(argv[2], argv + 3, argc - 3);
        printf("%s: %" PRIu64 " differences\n", bad ? "FAIL" : "PASS", bad);
        return bad != 0;
    }
    ClmmWorld w;
    const int e = clmm_world_load(&w, argv[1], LEAN_SVM_MODE_QUICK, NULL, 0);
    if (e) { fprintf(stderr, "%s: cannot load (%d)\n", argv[1], e); return 2; }
    const uint32_t rounds = env_u("CLMM_BENCH", 0);
    if (rounds) { bench(&w, n, rounds); return 0; }
    if (!only || !strcmp(only, "real")) bad += real(&w);
    if (!only || !strcmp(only, "derived")) bad += derived(&w, n);
    printf("%s: %" PRIu64 " differences\n", bad ? "FAIL" : "PASS", bad);
    return bad != 0;
}
