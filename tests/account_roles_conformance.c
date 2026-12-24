/* SPDX-License-Identifier: Apache-2.0 */
/*
 * account_roles_conformance.c
 * `trjitt_certify_account_roles` against execution in full.
 *
 *   account_roles_conformance ELF_DIR CERT... -- FIXTURE.bin...
 *
 * A CERT is a certificate as the recorder leaves it in TRJITT_FISSION_CERT_DUMP, a FIXTURE the captured transaction it was recorded
 * from. They belong together when they name the same accounts and end the same way: transactions on the same accounts can be on different
 * paths, and a failing one keeps what another moves. The transaction is executed by the engine on its own accounts, and
 * again with more in one balance after the other:
 *   - a balance that moves: the same outcome and compute units, and the same accounts, but for as much more in that balance;
 *   - an account that is kept: as it was.
 * The balances of the other accounts are raised too. There the outcome may change, and the test counts how often it does: if it never
 * did, the test could not tell a wrong role from a right one.
 */
#define _GNU_SOURCE
#include "../sim/pool_fission_internal.h"
#include "lean_svm_jit.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_AC TRJITT_SIM_MAX_TX_ACCOUNTS
static uint64_t rs = 1U;
static uint64_t rnd(void) { uint64_t z = (rs += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }

typedef struct Cert { const char *path; uint8_t keys[MAX_AC][32]; TrjittAccountRole role[MAX_AC]; uint32_t n; uint64_t result; } Cert;

static uint8_t *slurp(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    *len = (size_t)ftell(f);
    rewind(f);
    uint8_t *b = (uint8_t *)malloc(*len + 8U);
    if (b && fread(b, 1, *len, f) != *len) { free(b); b = NULL; }
    fclose(f);
    return b;
}

/* Programs: their number, then length and bytes of each, padded. Then the words. 1: accepted. */
static int read_cert(const char *path, Cert *c) {
    size_t len = 0U;
    uint8_t *b = slurp(path, &len);
    if (!b) return -1;
    uint64_t n = 0ULL, l = 0ULL;
    size_t o = 8U;
    TrjittCertProgram *ps[64];
    memcpy(&n, b, 8U);
    if (n > 64ULL) return -1;
    for (uint64_t i = 0ULL; i < n; i++) {
        memcpy(&l, b + o, 8U);
        ps[i] = trjitt_certify_program(b + o + 8U, l);
        if (!ps[i]) return -1;
        o += 8U + (size_t)((l + 7ULL) / 8ULL * 8ULL);
    }
    const uint64_t n_words = (len - o) / 8U;
    uint64_t *w = (uint64_t *)malloc((size_t)n_words * 8U);
    memcpy(w, b + o, (size_t)n_words * 8U);
    c->path = path;
    c->result = w[3];
    c->n = (uint32_t)w[14];     /* behind the rent sysvar; the accounts start behind the seven counts (sim/pool_fission_cert.c) */
    if (c->n > MAX_AC) return -1;
    for (uint32_t a = 0U; a < c->n; a++) memcpy(c->keys[a], &w[21U + 12U * a + 4U], 32U);
    const int rc = trjitt_certify_account_roles(ps, (uint32_t)n, w, n_words, c->role, c->n);
    for (uint64_t i = 0ULL; i < n; i++) trjitt_certify_program_free(ps[i]);
    free(w);
    free(b);
    return rc;
}

static int writable(const TrjittSimTx *t, uint32_t a) {
    const uint32_t ns = t->num_required_signatures;
    return a < ns - t->num_readonly_signed || (a >= ns && a < (uint32_t)t->static_accounts_len - t->num_readonly_unsigned);
}

typedef struct State { uint8_t *mem[MAX_AC]; uint64_t len[MAX_AC]; uint8_t owner[MAX_AC][32]; uint8_t exec[MAX_AC]; } State;   /* lamports, then data */

static int run(const TrjittSimLoadedFixture *fix, const TrjittSimClock *clock, const State *s, TrjittSimResult *res) {
    const uint32_t n = fix->tx.static_accounts_len;
    TrjittSimAccountUpdate up[MAX_AC];
    uint8_t req[MAX_AC][32];
    uint32_t q = 0U;
    for (uint32_t a = 0U; a < n; a++) {
        up[a] = (TrjittSimAccountUpdate){.pubkey = fix->tx.static_accounts[a], .owner = s->owner[a], .data = s->mem[a] + 8, .data_len = s->len[a], .rent_epoch = UINT64_MAX, .executable = s->exec[a]};
        memcpy(&up[a].lamports, s->mem[a], 8U);
        if (writable(&fix->tx, a)) memcpy(req[q++], fix->tx.static_accounts[a], 32U);
    }
    TrjittSimSnapshot *snap = trjitt_sim_snapshot_derive_delta(fix->snapshot, up, n);
    if (!snap || trjitt_sim_snapshot_set_clock(snap, clock) != 0 || trjitt_sim_snapshot_seal(snap) != 0) return -1;
    TrjittSimWorker *wk = trjitt_sim_worker_new(snap);
    TrjittSimOptions o;
    memset(&o, 0, sizeof(o));
    o.replace_recent_blockhash = 1U;
    o.lamports_per_signature = UINT64_MAX;      /* the captures are taken after fee collection */
    o.default_cu_limit = fix->default_cu_limit;
    o.requested_accounts = (const uint8_t (*)[32])req; o.requested_accounts_len = q;
    trjitt_sim_result_clear(res);
    const int rc = trjitt_sim_transaction(wk, &fix->tx, &o, res);
    trjitt_sim_worker_free(wk);
    trjitt_sim_snapshot_free(snap);
    return rc;
}

/* `b` is `a`, with `d` more in the word at `at` of writable account `acct`. at 0: the lamports; 72: the amount. */
static const char *differs(const TrjittSimTx *tx, const TrjittSimResult *a, const TrjittSimResult *b, uint32_t acct, uint32_t at, uint64_t d) {
    if (a->err.kind != b->err.kind || a->err.ix_index != b->err.ix_index || a->err.custom_code != b->err.custom_code) return "outcome";
    if (a->units_consumed != b->units_consumed) return "compute units";
    if (!a->post_accounts || !b->post_accounts) return a->post_accounts == b->post_accounts ? NULL : "accounts";
    uint32_t q = 0U;
    for (uint32_t i = 0U; i < tx->static_accounts_len; i++) {
        if (!writable(tx, i)) continue;
        const TrjittSimAccountPost *x = &a->post_accounts[q], *y = &b->post_accounts[q];
        q++;
        if (x->exists != y->exists || x->data_len != y->data_len || memcmp(x->owner, y->owner, 32U) != 0) return "form";
        if (y->lamports != x->lamports + ((i == acct && at == 0U) ? d : 0ULL)) return "lamports";
        if (i == acct && at != 0U) {
            uint64_t u, v;
            memcpy(&u, x->data + 64, 8U); memcpy(&v, y->data + 64, 8U);
            if (v != u + d || memcmp(x->data, y->data, 64U) != 0 || memcmp(x->data + 72, y->data + 72, (size_t)x->data_len - 72U) != 0) return "amount";
        } else if (x->data_len && memcmp(x->data, y->data, (size_t)x->data_len) != 0) return "data";
    }
    return NULL;
}

int main(int argc, char **argv) {
    int split = 2;
    while (split < argc && strcmp(argv[split], "--") != 0) split++;
    if (argc < 5 || split >= argc - 1) { fprintf(stderr, "usage: account_roles_conformance ELF_DIR CERT... -- FIXTURE.bin...\n"); return 2; }
    const uint32_t n_cert = (uint32_t)(split - 2);
    Cert *cert = (Cert *)calloc(n_cert, sizeof(Cert));
    uint32_t refused = 0U, pairs = 0U;
    for (uint32_t i = 0U; i < n_cert; i++) if (read_cert(argv[2 + i], &cert[i]) != 1) { cert[i].n = 0U; refused++; }
    uint64_t moved = 0ULL, bad = 0ULL, kept = 0ULL, other = 0ULL, other_changed = 0ULL, by_role[5] = {0};
    static TrjittSimResult base, more;
    for (int f = split + 1; f < argc; f++) {
        TrjittSimLoadedFixture fix;
        if (trjitt_sim_load_live_fixture(argv[f], argv[1], LEAN_SVM_MODE_QUICK, &fix) != 0) { printf("cannot load %s\n", argv[f]); return 2; }
        const uint32_t n = fix.tx.static_accounts_len;
        TrjittSimClock clock;
        { uint8_t h[64]; FILE *x = fopen(argv[f], "rb"); if (!x || fread(h, 1, 64, x) != 64U) return 2; fclose(x); memcpy(&clock, h + 20, 40U); }
        State s;
        memset(&s, 0, sizeof(s));
        for (uint32_t a = 0U; a < n; a++) {
            TrjittSimAccountView v;
            memset(&v, 0, sizeof(v));
            if (trjitt_sim_snapshot_get_account(fix.snapshot, fix.tx.static_accounts[a], &v) == 0) memcpy(s.owner[a], v.owner, 32U);
            s.mem[a] = (uint8_t *)calloc(1U, 16U + (size_t)v.data_len);
            memcpy(s.mem[a], &v.lamports, 8U);
            if (v.data_len) memcpy(s.mem[a] + 8, v.data, (size_t)v.data_len);
            s.len[a] = v.data_len; s.exec[a] = v.executable;
        }
        if (run(&fix, &clock, &s, &base) != 0) { printf("engine\n"); return 2; }
        const Cert *c = NULL;
        for (uint32_t i = 0U; i < n_cert && !c; i++) {
            if (cert[i].n == n && memcmp(cert[i].keys, fix.tx.static_accounts, (size_t)n * 32U) == 0 && (cert[i].result == 0ULL) == (base.err.kind == 0)) c = &cert[i];
        }
        pairs += c != NULL;
        uint32_t q = 0U;
        for (uint32_t a = 0U; c && a < n; a++) {
            if (!writable(&fix.tx, a)) continue;
            const TrjittSimAccountPost *post = base.post_accounts ? &base.post_accounts[q] : NULL;
            q++;
            const uint32_t role = c->role[a].role;
            by_role[role < 5U ? role : 0U]++;
            if (role == TRJITT_ROLE_KEPT && post) {
                uint64_t lam;
                memcpy(&lam, s.mem[a], 8U);
                kept++;
                if (lam && (post->lamports != lam || post->data_len != s.len[a] || (post->data_len && memcmp(post->data, s.mem[a] + 8, (size_t)post->data_len) != 0))) { bad++; printf("%s: account %u is not kept\n", argv[f], a); }
            }
            for (uint32_t at = 0U; at <= 72U; at += 72U) {
                const int moves = (at == 0U) ? (role == TRJITT_ROLE_LAMPORTS || role == TRJITT_ROLE_BOTH) : (role == TRJITT_ROLE_AMOUNT || role == TRJITT_ROLE_BOTH);
                uint64_t was, after = 0ULL;
                if (s.exec[a] || (at && (s.len[a] < 165U))) continue;
                memcpy(&was, s.mem[a] + at, 8U);
                if (at == 0U && !was) continue;
                if (post && at == 0U) after = post->lamports;
                if (post && at && post->data_len >= 72U) memcpy(&after, post->data + 64, 8U);
                if (moves && was < (at ? c->role[a].min_amount : c->role[a].min_lamports)) continue;
                for (uint32_t k = 0U; k < 4U; k++) {
                    /* a little, some, a lot, and as much as fits */
                    const uint64_t room = UINT64_MAX - (was > after ? was : after);
                    uint64_t d = (k == 0U) ? 1ULL : (k == 1U) ? rnd() % 1000000000ULL : (k == 2U) ? rnd() >> 4 : room;
                    if (at == 0U && k == 3U) d = rnd() >> 8;    /* the engine sums lamports in 64 bits */
                    if (d > room) d = room;
                    const uint64_t v = was + d;
                    memcpy(s.mem[a] + at, &v, 8U);
                    if (run(&fix, &clock, &s, &more) != 0) { printf("engine\n"); return 2; }
                    memcpy(s.mem[a] + at, &was, 8U);
                    const char *what = differs(&fix.tx, &base, &more, a, at, d);
                    if (moves) { moved++; if (what) { bad++; printf("%s: account %u, %s, %" PRIu64 " more: another %s\n", argv[f], a, at ? "amount" : "lamports", d, what); } }
                    else { other++; other_changed += what != NULL; }
                }
            }
        }
        for (uint32_t a = 0U; a < n; a++) free(s.mem[a]);
        trjitt_sim_loaded_fixture_free(&fix);
    }
    printf("%u certificates, %u refused; %u transactions. Writable accounts: %" PRIu64 " exclusive, %" PRIu64 " kept, %" PRIu64 " lamports, %" PRIu64 " amount, %" PRIu64 " both\n",
        n_cert, refused, pairs, by_role[0], by_role[1], by_role[2], by_role[3], by_role[4]);
    printf("%" PRIu64 " runs with more in a balance that moves, %" PRIu64 " accounts kept, %" PRIu64 " differences; without a role %" PRIu64 " of %" PRIu64 " runs came out differently\n", moved, kept, bad, other_changed, other);
    free(cert);
    return (bad || !moved || !other_changed) ? 1 : 0;
}
