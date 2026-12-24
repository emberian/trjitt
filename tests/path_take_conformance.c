/* SPDX-License-Identifier: Apache-2.0 */
/*
 * path_take_conformance.c
 * Results that wait (`trjitt_path_run_receipt`, `trjitt_path_take`) against execution in full.
 *
 *   path_take_conformance ELF_DIR ROUNDS FIXTURE.bin...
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
 *   TAKE_SEED (1)
 */
#define _GNU_SOURCE
#include "../sim/pool_fission_internal.h"
#include "lean_svm_jit.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_AC TRJITT_SIM_MAX_TX_ACCOUNTS
static uint64_t rs = 1ULL;
static uint64_t rnd(void) { uint64_t z = (rs += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static uint64_t now_ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec; }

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

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: path_take_conformance ELF_DIR ROUNDS FIXTURE.bin...\n"); return 2; }
    const uint32_t rounds = (uint32_t)strtoul(argv[2], NULL, 10);
    if (getenv("TAKE_SEED")) rs = strtoull(getenv("TAKE_SEED"), NULL, 10);
    static const uint8_t CB[4] = { 3, 6, 70, 111 };
    TrjittSimProgramStore *st = trjitt_sim_program_store_new();
    TrjittSimOptions o;
    memset(&o, 0, sizeof(o));
    o.replace_recent_blockhash = 1U; o.lamports_per_signature = UINT64_MAX;
    TrjittPathStore *ps = trjitt_path_store_new(&o, 0U, 0U);
    static uint64_t receipt[1U << 17];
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
        uint8_t *now[MAX_AC], *put[MAX_AC];
        TrjittPathAccount here[MAX_AC], there[MAX_AC];
        TrjittSimAccountUpdate up[MAX_AC];
        for (uint32_t a = 0U; a < n; a++) {
            TrjittSimAccountView v;
            memset(&v, 0, sizeof(v)); memset(&ac[a], 0, sizeof(ac[a]));
            if (trjitt_sim_snapshot_get_account(fix.snapshot, tx.static_accounts[a], &v) == 0) memcpy(ac[a].owner, v.owner, 32U);
            ac[a].len = v.data_len; ac[a].exec = v.executable;
            ac[a].mem = (uint8_t *)calloc(1U, 16U + (size_t)v.data_len); now[a] = (uint8_t *)malloc(16U + (size_t)v.data_len); put[a] = (uint8_t *)malloc(16U + (size_t)v.data_len);
            memcpy(ac[a].mem, &v.lamports, 8U);
            if (v.data_len) memcpy(ac[a].mem + 8, v.data, (size_t)v.data_len);
            int runs = v.executable != 0U;
            for (uint32_t k = 0U; k < tx.instructions_len; k++) runs |= tx.instructions[k].program_id_index == a;
            here[a] = (TrjittPathAccount){ .lamports = (uint64_t *)(void *)ac[a].mem, .data = ac[a].mem + 8, .owner = ac[a].owner, .data_len = ac[a].len, .program = runs ? prog_of(st, argv[1], tx.static_accounts[a]) : NULL, .executable = ac[a].exec };
            there[a] = here[a]; there[a].lamports = (uint64_t *)(void *)put[a]; there[a].data = put[a] + 8;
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
            int changed = 0, by_move = 0;
            const int lie = rnd() % 8U == 0U;
            for (uint32_t a = 0U; a < n; a++) {
                const int eq = memcmp(now[a], ac[a].mem, 8U + (size_t)ac[a].len) == 0;
                changed |= !eq;
                if (lie || (eq && (((r->whole[a >> 6] >> (a & 63U)) & 1ULL) || rnd() % 2U))) same[a >> 6] |= 1ULL << (a & 63U);
                memcpy(&up[a].lamports, now[a], 8U);
                memcpy(put[a], now[a], 8U + (size_t)ac[a].len);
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
            const uint64_t t1 = now_ns();
            const int ok = trjitt_path_take(r, same, there, NULL, NULL, &why);
            take_ns += now_ns() - t1;
            if (kind < 4U && !lie) { by_kind[kind][0]++; by_kind[kind][1] += (uint64_t)ok; }
            if (ok) {
                const char *d = differs(&tx, ac, now, put, &r->out, &res);
                if (lie) { control++; control_bad += d != NULL; }
                else {
                    stood++; stood_changed += (uint64_t)changed; moved += (uint64_t)by_move;
                    if (d) { bad++; if (bad < 20ULL) printf("%s round %u: %s differs\n", argv[f], q, d); }
                }
                if (trjitt_path_take(r, same, there, NULL, NULL, NULL)) { bad++; printf("a receipt taken twice\n"); }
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
        for (uint32_t a = 0U; a < n; a++) { free(ac[a].mem); free(now[a]); free(put[a]); }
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
    if (!stood_changed || !moved || !fell || !control_bad) { bad++; printf("the rule was not put to the test\n"); }
    printf("%s\n", bad ? "FAILED" : "0 differences");
    return bad != 0ULL;
}
