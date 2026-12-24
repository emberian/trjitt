/* SPDX-License-Identifier: Apache-2.0 */
/*
 * call_path_conformance.c
 * Synthesized traces of single calls (`trjitt_path_run_call`) against execution in full.
 *
 *   call_path_conformance ELF_DIR ROUNDS FIXTURE.bin...
 *
 * Every captured transaction is executed once, and every program it enters is noted, with the state it is entered in: the
 * transaction's own instructions and whatever they call, at any depth. Each of these is then a call of its own
 * (TRJITT_SIM_HOST_CALL): it is executed in full by the engine, and by a synthesized trace if one holds. Outcome, units, return data, the
 * calls it makes and every byte of every account have to be the same. When none holds its path is recorded, and has to hold then, with
 * exactly the units it takes and not with one less, with room for exactly the calls it makes and not for one less. Every call is looked up
 * once more by a host that writes itself (`TrjittPathCall.write`): its accounts are read-only pages with nothing readable before them, so that
 * a store or a read out of place is a fault; a path that does not hold must not write, and what one writes has to give the same accounts. All fixtures share one
 * store, so most calls run on what another transaction left there. ROUNDS times more, bytes of accounts and instruction data are changed first.
 *
 * What the calls at height 1 come to, one after the other, has to be what the transaction came to. So a call by itself is what it is
 * inside of a transaction.
 *
 *   CALLS_SEED (1)   CALLS_HEAP (32768)   CALLS_UNPROVED (0: paths that may be given up because the checker does not accept them)
 *   CALLS_BREAK (0; 1: a byte of what paths return or leave is changed, which the test has to notice)
 *   CALLS_SPIN (0: so many runs of every call on its path and in full, and the times)
 */
#define _GNU_SOURCE
#include "../sim/pool_fission_internal.h"
#include "lean_svm_jit.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

static uint64_t now_ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec; }
static uint64_t rs = 1ULL;
static uint64_t rnd(void) { uint64_t z = (rs += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static uint32_t env_u(const char *n, uint32_t d) { const char *v = getenv(n); return v ? (uint32_t)strtoul(v, NULL, 10) : d; }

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

/* A call: the message `tx` over accounts of its own. */
typedef struct Call {
    TrjittSimTx tx;
    TrjittSimCompiledIx ix;
    uint32_t height, n;
    uint8_t  keys[TRJITT_SIM_MAX_TX_ACCOUNTS][32], owner[TRJITT_SIM_MAX_TX_ACCOUNTS][32], exec[TRJITT_SIM_MAX_TX_ACCOUNTS], refs[TRJITT_SIM_MAX_IX_ACCOUNTS];
    uint8_t *mem[TRJITT_SIM_MAX_TX_ACCOUNTS], *data;
    uint64_t len[TRJITT_SIM_MAX_TX_ACCOUNTS];
} Call;
static Call *calls;
static uint32_t n_calls, no_signer, cap_calls;
static const TrjittSimSnapshot *whole_snap;
static uint32_t heap_bytes;

/* The guest's bytes at `va`, as a program would read them. */
static int peek(const TrjittNativeCtx *c, uint64_t va, uint8_t *out, uint64_t n) {
    while (n) {
        const uint8_t *p = NULL;
        uint64_t m = 0ULL;
        if (va >= 0x400000000ULL && va - 0x400000000ULL < c->input_len) { p = c->input_ptr + (va - 0x400000000ULL); m = c->input_len - (va - 0x400000000ULL); }
        for (uint64_t i = 0ULL; !p && i < c->ext_regions_count; i++) {
            const TrjittExtRegion *r = &c->ext_regions_ptr[i];
            if (va >= r->vm_addr && va - r->vm_addr < r->len && r->host_ptr) { p = r->host_ptr + (va - r->vm_addr); m = r->len - (va - r->vm_addr); }
        }
        if (!p) return -1;
        if (m > n) m = n;
        memcpy(out, p, (size_t)m);
        out += m; va += m; n -= m;
    }
    return 0;
}

static int note(void *user, TrjittSimFrameInfo *fi) {
    (void)user;
    /* the engine starts a frame over when it stored outside a window: what was noted of it goes */
    for (uint32_t i = 0U; i < n_calls; i++) {
        const Call *q = &calls[i];
        if (q->height != fi->depth || q->tx.cu_limit != (uint32_t)fi->ctx->cu || memcmp(q->keys[q->ix.program_id_index], fi->program_id, 32U) != 0) continue;
        for (uint32_t j = i; j < n_calls; j++) { for (uint32_t k = 0U; k < calls[j].n; k++) free(calls[j].mem[k]); free(calls[j].data); }
        n_calls = i;
    }
    if (n_calls == cap_calls) { cap_calls = cap_calls ? 2U * cap_calls : 64U; calls = (Call *)realloc(calls, cap_calls * sizeof(Call)); }
    Call *c = &calls[n_calls];
    memset(c, 0, sizeof(*c));
    uint8_t at[TRJITT_SIM_MAX_IX_ACCOUNTS];
    uint32_t cnt[4] = { 0U, 0U, 0U, 0U };
    int have = 0;
    for (uint32_t k = 0U; k < 4U; k++) for (uint32_t i = 0U; i < fi->n_accts; i++) {
        const TrjittSimFrameAcct *a = &fi->accts[i];
        if (a->is_dup || (a->is_signer ? 0U : 2U) + (a->is_writable ? 0U : 1U) != k) continue;
        const uint32_t q = c->n++;
        cnt[k]++; at[i] = (uint8_t)q;
        memcpy(c->keys[q], a->hdr + 8, 32U); memcpy(c->owner[q], a->hdr + 40, 32U); memcpy(&c->len[q], a->hdr + 80, 8U);
        c->exec[q] = a->executable;
        c->mem[q] = (uint8_t *)calloc(1U, 16U + (size_t)c->len[q]);
        memcpy(c->mem[q], a->hdr + 72, 8U);
        if (peek(fi->ctx, a->data_va, c->mem[q] + 8, c->len[q]) != 0) { printf("cannot read an account\n"); exit(2); }
        if (memcmp(c->keys[q], fi->program_id, 32U) == 0) { have = 1; c->ix.program_id_index = (uint8_t)q; }
    }
    if (!have) {
        const uint32_t q = c->n++;
        TrjittSimAccountView v;
        memset(&v, 0, sizeof(v));
        (void)trjitt_sim_snapshot_get_account(whole_snap, fi->program_id, &v);
        cnt[3]++; c->ix.program_id_index = (uint8_t)q;
        memcpy(c->keys[q], fi->program_id, 32U); memcpy(c->owner[q], v.owner, 32U);
        c->len[q] = v.data_len; c->exec[q] = v.executable;
        c->mem[q] = (uint8_t *)calloc(1U, 16U + (size_t)v.data_len);
        memcpy(c->mem[q], &v.lamports, 8U); if (v.data_len) memcpy(c->mem[q] + 8, v.data, (size_t)v.data_len);
    }
    for (uint32_t i = 0U; i < fi->n_accts; i++) c->refs[i] = at[fi->accts[i].is_dup ? fi->accts[i].dup_of : i];
    c->data = (uint8_t *)malloc(fi->ix_len + 1U);
    memcpy(c->data, fi->ix_data, fi->ix_len);
    c->ix.accounts_len = fi->n_accts; c->ix.data_len = fi->ix_len;
    c->height = fi->depth;
    c->tx.num_required_signatures = (uint8_t)(cnt[0] + cnt[1]); c->tx.num_readonly_signed = (uint8_t)cnt[1]; c->tx.num_readonly_unsigned = (uint8_t)cnt[3];
    c->tx.static_accounts_len = (uint8_t)c->n; c->tx.instructions_len = 1U;
    c->tx.cu_limit = (uint32_t)fi->ctx->cu; c->tx.heap_bytes = heap_bytes;
    c->tx.host_rules = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE | TRJITT_SIM_HOST_CALL(fi->depth);
    n_calls++;
    return -1;
}
static void at_home(Call *c) { c->ix.accounts = c->refs; c->ix.data = c->data; c->tx.instructions = &c->ix; c->tx.static_accounts = (const uint8_t (*)[32])c->keys; }

typedef struct Tally { uint64_t calls, held, inner, inner_held, failed, bad, returned, recorded, unproved, given_up, changed, changed_held, path_ns, full_ns, spun, placed, untouched, runs, wrote, in_accounts; uint64_t by_height[10], bails[128]; } Tally;
static Tally T;
static uint32_t spoil;

static const char *differs(const Call *c, uint8_t *const *mem, const TrjittPathOutcome *o, const TrjittPathCall *r, const TrjittSimResult *res) {
    if (o->err.kind != res->err.kind || o->err.custom_code != res->err.custom_code) return "outcome";
    if (o->units_consumed != res->units_consumed) return "units";
    if (r->n_calls != res->inner_ix_count) return "calls";
    const uint32_t len = res->err.kind == TRJITT_SIM_OK && res->return_data.present ? res->return_data.len : 0U;
    if (r->ret_len != len || (len && (memcmp(r->ret, res->return_data.data, len) != 0 || memcmp(r->ret_program, res->return_data.program_id, 32U) != 0))) return "return data";
    for (uint32_t a = 0U; a < c->n; a++) {
        const TrjittSimAccountPost *p = &res->post_accounts[a];
        const uint64_t lam = p->exists ? p->lamports : 0ULL;
        if (memcmp(mem[a], &lam, 8U) != 0 || (lam && (p->data_len != c->len[a] || (p->data_len && memcmp(mem[a] + 8, p->data, (size_t)p->data_len) != 0)))) return "an account";
    }
    return NULL;
}

/* A host that writes itself. */
typedef struct Host { const Call *c; uint8_t *to[TRJITT_SIM_MAX_TX_ACCOUNTS]; uint64_t runs, bytes; int bad; } Host;
static void host_write(void *user, uint32_t a, uint64_t off, const void *bytes, uint64_t len) {
    Host *h = (Host *)user;
    h->runs++; h->bytes += len;
    if (a >= h->c->n || !len) { h->bad = 1; return; }
    if (off == TRJITT_PATH_LAMPORTS) { if (len != 8U) h->bad = 1; else memcpy(h->to[a], bytes, 8U); return; }
    if (off > h->c->len[a] || h->c->len[a] - off < len) { h->bad = 1; return; }
    memcpy(h->to[a] + 8U + off, bytes, len);
}
/* The same lookup on accounts that cannot be written. `was`: whether a path held and what it gave, in `cp`. */
static const char *in_place(TrjittPathStore *ps, const Call *c, const TrjittPathAccount *like, const TrjittSimClock *clock, int was, const TrjittPathOutcome *o, uint8_t *const *cp) {
    static TrjittPathCall r;
    const size_t page = (size_t)sysconf(_SC_PAGESIZE);
    TrjittPathAccount ac[TRJITT_SIM_MAX_TX_ACCOUNTS];
    uint8_t *map[TRJITT_SIM_MAX_TX_ACCOUNTS];
    size_t size[TRJITT_SIM_MAX_TX_ACCOUNTS];
    uint64_t *lam = (uint64_t *)mmap(NULL, page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    Host h = { .c = c };
    const char *what = NULL;
    if (lam == MAP_FAILED) return "no memory";
    for (uint32_t a = 0U; a < c->n; a++) {
        const size_t n = ((size_t)c->len[a] + page - 1U) & ~(page - 1U);
        size[a] = n + 2U * page;
        map[a] = (uint8_t *)mmap(NULL, size[a], PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        if (map[a] == MAP_FAILED || (n && mprotect(map[a] + page, n, PROT_READ | PROT_WRITE) != 0)) { printf("no memory\n"); exit(2); }
        ac[a] = like[a];
        memcpy(&lam[a], c->mem[a], 8U);
        ac[a].lamports = &lam[a]; ac[a].data = c->len[a] ? map[a] + page : NULL;
        if (n) { memcpy(ac[a].data, c->mem[a] + 8, (size_t)c->len[a]); (void)mprotect(ac[a].data, n, PROT_READ); }
        h.to[a] = (uint8_t *)malloc(16U + (size_t)c->len[a]);
        memcpy(h.to[a], c->mem[a], 8U + (size_t)c->len[a]);
    }
    (void)mprotect(lam, page, PROT_READ);
    TrjittPathOutcome out;
    r.room = 63U; r.write = host_write; r.user = &h;
    const int held = trjitt_path_run_call(ps, &c->tx, ac, NULL, clock, NULL, &r, &out);
    if (held != was) what = "with accounts in place: whether a path holds";
    else if (!held && h.runs) what = "with accounts in place: a path that does not hold writes; that";
    else if (h.bad) what = "with accounts in place: a write out of bounds; it";
    else if (held && (out.units_consumed != o->units_consumed || out.err.kind != o->err.kind || out.path != o->path)) what = "with accounts in place: outcome";
    for (uint32_t a = 0U; a < c->n; a++) {
        if (held && !what && memcmp(h.to[a], cp[a], 8U + (size_t)c->len[a]) != 0) what = "with accounts in place: an account";
        T.in_accounts += held ? 8U + c->len[a] : 0U;
        free(h.to[a]); (void)munmap(map[a], size[a]);
    }
    (void)munmap(lam, page);
    if (held) { T.placed++; T.runs += h.runs; T.wrote += h.bytes; } else T.untouched++;
    return what;
}

/* One call on the accounts as `c` has them. `next`: what the engine leaves of them goes there. */
static int one(TrjittPathStore *ps, TrjittSimProgramStore *st, const char *dir, const TrjittSimClock *clock, const TrjittSimOptions *o, Call *c, int changed, const char *name, uint32_t spin, TrjittSimResult *res) {
    at_home(c);
    TrjittSimAccountUpdate up[TRJITT_SIM_MAX_TX_ACCOUNTS];
    TrjittPathAccount ac[TRJITT_SIM_MAX_TX_ACCOUNTS];
    uint8_t *cp[TRJITT_SIM_MAX_TX_ACCOUNTS];
    for (uint32_t a = 0U; a < c->n; a++) {
        up[a] = (TrjittSimAccountUpdate){ .pubkey = c->keys[a], .owner = c->owner[a], .data = c->mem[a] + 8, .data_len = c->len[a], .rent_epoch = UINT64_MAX, .executable = c->exec[a] };
        memcpy(&up[a].lamports, c->mem[a], 8U);
        cp[a] = (uint8_t *)malloc(16U + (size_t)c->len[a]);
        memcpy(cp[a], c->mem[a], 8U + (size_t)c->len[a]);
        ac[a] = (TrjittPathAccount){ .lamports = (uint64_t *)(void *)cp[a], .data = cp[a] + 8, .owner = c->owner[a], .data_len = c->len[a], .program = c->exec[a] ? prog_of(st, dir, c->keys[a]) : NULL, .executable = c->exec[a] };
    }
    #define BACK() do { for (uint32_t a_ = 0U; a_ < c->n; a_++) memcpy(cp[a_], c->mem[a_], 8U + (size_t)c->len[a_]); } while (0)
    TrjittSimSnapshot *snap = trjitt_sim_snapshot_derive_delta(whole_snap, up, c->n);
    if (!snap || trjitt_sim_snapshot_set_clock(snap, clock) != 0 || trjitt_sim_snapshot_seal(snap) != 0) { printf("no snapshot\n"); return -1; }
    TrjittSimWorker *w = trjitt_sim_worker_new(snap);
    TrjittSimOptions oo = *o;
    oo.requested_accounts = (const uint8_t (*)[32])c->keys; oo.requested_accounts_len = c->n;
    trjitt_sim_result_clear(res);
    if (!w || trjitt_sim_transaction(w, &c->tx, &oo, res) != 0) { printf("engine\n"); return -1; }
    static TrjittPathCall r;
    TrjittPathOutcome out;
    r.room = 63U;
    int h = trjitt_path_run_call(ps, &c->tx, ac, NULL, clock, NULL, &r, &out);
    if (!h) { const char *why = in_place(ps, c, ac, clock, 0, &out, cp); if (why) { T.bad++; printf("%s: %s differs\n", name, why); } }
    if (changed) { T.changed++; T.changed_held += (uint64_t)h; }
    else { T.calls++; T.held += (uint64_t)h; if (c->height > 1U) { T.inner++; T.inner_held += (uint64_t)h; } T.by_height[c->height]++; T.failed += res->err.kind != TRJITT_SIM_OK; T.returned += res->return_data.present && res->return_data.len; }
    if (!h && !changed) {
        for (uint32_t a = 0U; a < c->n; a++) if (memcmp(cp[a], c->mem[a], 8U + (size_t)c->len[a]) != 0) { T.bad++; printf("%s: a path that did not hold has changed an account\n", name); }
        const int64_t id = trjitt_path_record(ps, snap, &c->tx, ac);
        if (id < 0) { T.given_up++; T.unproved += id == -(int64_t)TRJITT_PATH_BAIL_UNPROVED; T.bails[-id & 127]++; }
        else {
            T.recorded++;
            r.room = 63U;
            if (!trjitt_path_try_call(ps, (uint32_t)id, &c->tx, ac, clock, &r, &out)) { T.bad++; printf("%s: the path just recorded does not hold\n", name); }
            else {
                BACK();
                trjitt_path_publish(ps, (uint32_t)id, 0U);
                h = trjitt_path_run_call(ps, &c->tx, ac, NULL, clock, NULL, &r, &out);
                if (!h) { T.bad++; printf("%s: the path just published does not hold\n", name); }
            }
        }
    }
    if (h) {
        const char *why = in_place(ps, c, ac, clock, 1, &out, cp);
        if (why) { T.bad++; printf("%s: height %u: %s differs\n", name, c->height, why); }
        if (spoil && r.ret_len) r.ret[r.ret_len - 1U] ^= 1U; else if (spoil) cp[0][8U * (c->len[0] != 0ULL)] ^= 1U;
        const char *what = differs(c, cp, &out, &r, res);
        if (what) { T.bad++; if (T.bad < 20U) printf("%s: height %u: %s differs (error %u/%u, %" PRIu64 " units, %u calls, %u returned; executed %u/%u, %" PRIu64 ", %u, %u)\n", name, c->height, what, out.err.kind, out.err.custom_code, out.units_consumed, r.n_calls, r.ret_len,
                                             res->err.kind, res->err.custom_code, res->units_consumed, res->inner_ix_count, res->return_data.len); }
        /* no more and no less */
        const uint32_t limit = c->tx.cu_limit, made = r.n_calls, units = (uint32_t)out.units_consumed;
        TrjittPathOutcome o2;
        BACK(); c->tx.cu_limit = units;
        if (!trjitt_path_run_call(ps, &c->tx, ac, NULL, clock, NULL, &r, &o2)) { T.bad++; printf("%s: does not hold with the units it takes\n", name); }
        BACK(); c->tx.cu_limit = units - 1U;
        if (trjitt_path_run_call(ps, &c->tx, ac, NULL, clock, NULL, &r, &o2)) { T.bad++; printf("%s: holds with a unit less than it takes\n", name); }
        c->tx.cu_limit = limit; r.room = made;
        BACK();
        if (!trjitt_path_run_call(ps, &c->tx, ac, NULL, clock, NULL, &r, &o2)) { T.bad++; printf("%s: does not hold with room for its calls\n", name); }
        if (made) { BACK(); r.room = made - 1U; if (trjitt_path_run_call(ps, &c->tx, ac, NULL, clock, NULL, &r, &o2)) { T.bad++; printf("%s: holds without room for its calls\n", name); } }
        /* another height is another structure, and a transaction is none of them */
        BACK(); r.room = 63U;
        const uint32_t rules = c->tx.host_rules;
        c->tx.host_rules = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE;
        if (trjitt_path_run_call(ps, &c->tx, ac, NULL, clock, NULL, &r, &o2)) { T.bad++; printf("%s: a transaction is taken for a call\n", name); }
        c->tx.host_rules = rules;
        if (trjitt_path_run(ps, &c->tx, ac, clock, &o2)) { T.bad++; printf("%s: a call is taken for a transaction\n", name); }
        if (spin && !changed) {
            uint64_t best = UINT64_MAX, full = UINT64_MAX;
            for (uint32_t i = 0U; i < spin; i++) { BACK(); const uint64_t t0 = now_ns(); (void)trjitt_path_run_call(ps, &c->tx, ac, NULL, clock, NULL, &r, &o2); const uint64_t t = now_ns() - t0; if (t < best) best = t; }
            TrjittSimOptions bare = *o;
            static TrjittSimResult r2;
            for (uint32_t i = 0U; i < spin; i++) { trjitt_sim_result_clear(&r2); const uint64_t t0 = now_ns(); (void)trjitt_sim_transaction(w, &c->tx, &bare, &r2); const uint64_t t = now_ns() - t0; if (t < full) full = t; }
            T.path_ns += best; T.full_ns += full; T.spun++;
            char b58[45];
            trjitt_sim_base58_encode32(c->keys[c->ix.program_id_index], b58);
            printf("spin %-44s height %u calls %2u units %7u path %6" PRIu64 " ns full %7" PRIu64 " ns\n", b58, c->height, made, units, best, full);
        }
    }
    trjitt_sim_worker_free(w); trjitt_sim_snapshot_free(snap);
    for (uint32_t a = 0U; a < c->n; a++) free(cp[a]);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: call_path_conformance ELF_DIR ROUNDS FIXTURE.bin...\n"); return 2; }
    const uint32_t rounds = (uint32_t)strtoul(argv[2], NULL, 10), spin = env_u("CALLS_SPIN", 0U);
    rs = env_u("CALLS_SEED", 1U); spoil = env_u("CALLS_BREAK", 0U);
    TrjittSimProgramStore *st = trjitt_sim_program_store_new();
    TrjittSimOptions o;
    memset(&o, 0, sizeof(o));
    o.replace_recent_blockhash = 1U; o.lamports_per_signature = UINT64_MAX;
    TrjittPathStore *ps = trjitt_path_store_new(&o, 1U, 0U);
    o.collect_inner_ixs = 1U; o.collect_return_data = 1U;
    static TrjittSimResult res, whole;
    for (int f = 3; f < argc; f++) {
        TrjittSimLoadedFixture fix;
        if (trjitt_sim_load_live_fixture(argv[f], argv[1], LEAN_SVM_MODE_QUICK, &fix) != 0) { printf("cannot load %s\n", argv[f]); return 2; }
        TrjittSimClock clock;
        { uint8_t h[64]; FILE *x = fopen(argv[f], "rb"); if (!x || fread(h, 1, 64, x) != 64U) return 2; fclose(x); memcpy(&clock, h + 20, 40U); }
        heap_bytes = env_u("CALLS_HEAP", 32768U);
        uint32_t limit = 0U, others = 0U, budget = 0U;
        for (uint32_t k = 0U; k < fix.tx.instructions_len; k++) {
            const TrjittSimCompiledIx *c = &fix.tx.instructions[k];
            if (memcmp(fix.tx.static_accounts[c->program_id_index], (const uint8_t[4]){ 3, 6, 70, 111 }, 4U) != 0) { others++; continue; }
            budget++;
            if (c->data_len >= 5U && c->data[0] == 2U) memcpy(&limit, c->data + 1, 4U);
            if (c->data_len >= 5U && c->data[0] == 1U) memcpy(&heap_bytes, c->data + 1, 4U);
        }
        if (!limit) limit = fix.default_cu_limit ? fix.default_cu_limit : 200000U * others;
        TrjittSimTx tx = fix.tx;
        tx.host_rules = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE; tx.cu_limit = limit > 1400000U ? 1400000U : limit; tx.heap_bytes = heap_bytes;
        whole_snap = fix.snapshot; n_calls = 0U;
        TrjittSimWorker *w = trjitt_sim_worker_new(fix.snapshot);
        const TrjittSimExecHooks hooks = { NULL, note, NULL };
        trjitt_sim_worker_set_exec_hooks(w, &hooks);
        TrjittSimOptions oo = o;
        oo.requested_accounts = tx.static_accounts; oo.requested_accounts_len = tx.static_accounts_len;
        trjitt_sim_result_clear(&whole);
        if (trjitt_sim_transaction(w, &tx, &oo, &whole) != 0) { printf("engine\n"); return 2; }
        trjitt_sim_worker_free(w);
        uint64_t units = 150ULL * budget;
        uint32_t top = 0U;
        int failed = 0, system = 0;
        for (uint32_t i = 0U; i < n_calls; i++) {
            Call *c = &calls[i];
            if (c->tx.num_required_signatures == 0U) { no_signer++; if (c->height == 1U) system = 1; continue; }
            if (one(ps, st, argv[1], &clock, &o, c, 0, argv[f], spin, &res) != 0) return 2;
            if (c->height == 1U) {
                uint32_t nx = i + 1U;
                while (nx < n_calls && calls[nx].height != 1U) nx++;
                const uint64_t took = nx < n_calls ? c->tx.cu_limit - (uint64_t)calls[nx].tx.cu_limit : res.units_consumed;
                if (nx < n_calls && (took < res.units_consumed || (took - res.units_consumed) % 150ULL)) {
                    char b58[45];
                    trjitt_sim_base58_encode32(c->keys[c->ix.program_id_index], b58);
                    T.bad++;
                    printf("%s: %s, data %02x.. of %u bytes, takes %" PRIu64 " units by itself and %" PRIu64 " in the transaction\n", argv[f], b58, c->ix.data_len ? c->data[0] : 0U, c->ix.data_len, res.units_consumed, took);
                }
                units += res.units_consumed; top++; failed |= res.err.kind != TRJITT_SIM_OK;
                /* the next instruction finds what this one left */
                for (uint32_t j = i + 1U; j < n_calls; j++) {
                    if (calls[j].height != 1U) continue;
                    for (uint32_t a = 0U; a < c->n; a++) for (uint32_t b = 0U; b < calls[j].n; b++) if (memcmp(c->keys[a], calls[j].keys[b], 32U) == 0) {
                        const TrjittSimAccountPost *p = &res.post_accounts[a];
                        const uint64_t lam = p->exists ? p->lamports : 0ULL;
                        if (memcmp(calls[j].mem[b], &lam, 8U) != 0 || (lam && (p->data_len != calls[j].len[b] || (p->data_len && memcmp(calls[j].mem[b] + 8, p->data, (size_t)p->data_len) != 0)))) system = 1;    /* the System program may have been in between */
                    }
                    break;
                }
            }
            for (uint32_t q = 0U; q < rounds; q++) {
                Call m = *c;
                uint8_t *kept[TRJITT_SIM_MAX_TX_ACCOUNTS];
                for (uint32_t a = 0U; a < c->n; a++) { kept[a] = (uint8_t *)malloc(16U + (size_t)c->len[a]); memcpy(kept[a], c->mem[a], 8U + (size_t)c->len[a]); m.mem[a] = kept[a]; }
                m.data = (uint8_t *)malloc(c->ix.data_len + 1U); memcpy(m.data, c->data, c->ix.data_len);
                for (uint32_t z = 1U + (uint32_t)(rnd() % 2U); z; z--) {
                    const uint32_t a = (uint32_t)(rnd() % m.n);
                    if (rnd() % 2U && m.ix.data_len) m.data[rnd() % m.ix.data_len] ^= (uint8_t)(1U << (rnd() % 8U));
                    else if (!m.exec[a] && m.len[a]) m.mem[a][8U + rnd() % m.len[a]] ^= (uint8_t)(1U << (rnd() % 8U));
                    else if (!m.exec[a]) m.mem[a][0] ^= 1U;
                }
                if (one(ps, st, argv[1], &clock, &o, &m, 1, argv[f], 0U, &res) != 0) return 2;
                for (uint32_t a = 0U; a < c->n; a++) free(kept[a]);
                free(m.data);
            }
        }
        /* builtins that the transaction calls itself are not among the calls: 150 units each */
        uint64_t rest = whole.units_consumed - units;
        if (whole.units_consumed < units || rest % 150ULL || rest / 150ULL + top + budget > tx.instructions_len || failed != (whole.err.kind != TRJITT_SIM_OK)) {
            if (!system || whole.units_consumed < units) { T.bad++; printf("%s: its calls take %" PRIu64 " units, the transaction %" PRIu64 "\n", argv[f], units, whole.units_consumed); }
        }
        for (uint32_t i = 0U; i < n_calls; i++) { for (uint32_t a = 0U; a < calls[i].n; a++) free(calls[i].mem[a]); free(calls[i].data); }
    }
    TrjittPathStats s;
    trjitt_path_stats(ps, &s);
    printf("%" PRIu64 " calls of programs (by height:", T.calls);
    for (uint32_t h = 1U; h < 10U; h++) if (T.by_height[h]) printf(" %u: %" PRIu64, h, T.by_height[h]);
    printf("), %" PRIu64 " on a path of another call or transaction; of %" PRIu64 " that a program made: %" PRIu64 "; %" PRIu64 " fail, %" PRIu64 " return data, %u without a signer left out\n", T.held, T.inner, T.inner_held, T.failed, T.returned, no_signer);
    printf("%" PRIu64 " paths recorded in %.1f ms each (%.1f certified), %" PRIu64 " given up:", T.recorded, T.recorded ? (double)s.record_ns / 1e6 / (double)(T.recorded + T.given_up) : 0.0, T.recorded ? (double)s.certify_ns / 1e6 / (double)(T.recorded + T.given_up) : 0.0, T.given_up);
    for (uint32_t b = 0U; b < 128U; b++) if (T.bails[b]) printf(" reason %u: %" PRIu64, b, T.bails[b]);
    printf("\n%" PRIu64 " changed calls, %" PRIu64 " on a path\n", T.changed, T.changed_held);
    printf("%" PRIu64 " calls on read-only accounts: %" PRIu64 " runs of %" PRIu64 " bytes written, of %" PRIu64 " bytes that the accounts have; nothing in %" PRIu64 " that did not hold\n", T.placed, T.runs, T.wrote, T.in_accounts, T.untouched);
    if (T.spun) printf("%" PRIu64 " calls: %.0f ns on a path, %.0f in full\n", T.spun, (double)T.path_ns / (double)T.spun, (double)T.full_ns / (double)T.spun);
    const int ok = T.bad == 0ULL && T.unproved <= env_u("CALLS_UNPROVED", 0U) && T.recorded;
    printf("%s: %" PRIu64 " differences\n", ok ? "PASS" : "FAIL", T.bad);
    return ok ? 0 : 1;
}
