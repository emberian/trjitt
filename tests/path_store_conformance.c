/*
 * path_store_conformance.c
 * Kept paths (`TrjittPathStore`) against execution in full.
 *
 *   path_store_conformance ELF_DIR ROUNDS FIXTURE.bin...
 *
 * All fixtures share one store. Each captured transaction is run ROUNDS times on its own accounts,
 * every run on what the last one left, the clock moving on. From the third run on, bytes of the
 * accounts, of the instruction data, of the lamports and of the clock are changed at random before some
 * runs, and now and then an address; what such a run started from is put back after it. Every run is executed in full as well, by the engine on a
 * snapshot of the same state; when a kept path holds, outcome, compute units, fee and every byte of
 * every account have to be the same. When none holds, the path is recorded, and has to hold then.
 *
 *   PATHS_SEED (1)   PATHS_MUTATE (60: per cent of runs with changes)
 *   PATHS_SPIN (0; run the last state this many times more on the path, and print the time)
 *   PATHS_BREAK (0; 1: change one byte of what the paths leave, which the test has to notice)
 *   PATHS_SHARED (0; 1: the store for several processes (`trjitt_path_store_new_shared`). At the end its
 *                 code is searched for addresses that only this process has.)
 *   PATHS_INTERPRET (0; 1: paths are recorded from programs that were decoded and not compiled
 *                 (`TRJITT_SIM_MODE_INTERPRET`), which a transaction without hooks cannot run)
 *   PATHS_HOST (0; 1: limits are given and the fee is taken by the host (`TRJITT_SIM_HOST_*`). They are
 *                 the ones the transaction asks for, which has to make no difference; then the limit
 *                 and the ComputeBudget instructions change as well)
 *   PATHS_UNPROVED (0; paths that may be given up because the certificate checker does not accept them, reason 103)
 */
#define _GNU_SOURCE
#include "../sim/pool_fission.h"
#include "lean_svm_jit.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/mman.h>
#include <unistd.h>

/* The memory of a shared store, where another process could map it too. */
#define SHARED_DATA 0x2A0000000000ULL
#define SHARED_SIZE (256ULL << 20)
#define SHARED_CODE (SHARED_DATA + SHARED_SIZE)
#define SHARED_CALLS (SHARED_CODE + SHARED_SIZE)
static TrjittPathStore *shared_store(const TrjittSimOptions *o) {
    static int fd = -1;
    static uint8_t *w;
    TrjittPathRegion r = { (void *)SHARED_DATA, SHARED_SIZE, NULL, (void *)SHARED_CODE, SHARED_SIZE, (const void **)SHARED_CALLS };
    if (fd < 0) {
        fd = memfd_create("paths", 0);
        if (fd < 0 || ftruncate(fd, (off_t)(2U * SHARED_SIZE)) != 0) return NULL;
        w = (uint8_t *)mmap(NULL, SHARED_SIZE, PROT_READ | PROT_WRITE, MAP_SHARED, fd, (off_t)SHARED_SIZE);
        if (w == MAP_FAILED ||
            mmap(r.data, SHARED_SIZE, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED_NOREPLACE, fd, 0) != r.data ||
            mmap(r.code_x, SHARED_SIZE, PROT_READ | PROT_EXEC, MAP_SHARED | MAP_FIXED_NOREPLACE, fd, (off_t)SHARED_SIZE) != r.code_x ||
            mmap((void *)SHARED_CALLS, 4096U, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) != (void *)SHARED_CALLS) return NULL;
    }
    r.code_w = w;
    return trjitt_path_store_new_shared(o, 0U, 0U, &r);
}
/* 64-bit constants of the code (movabs) that are addresses in this process but not in the shared memory. */
static uint64_t shared_leaks(void) {
    static struct { uint64_t lo, hi; } m[4096];
    uint32_t n = 0U;
    char line[512];
    FILE *f = fopen("/proc/self/maps", "r");
    while (f && n < 4096U && fgets(line, sizeof(line), f)) {
        if (sscanf(line, "%" SCNx64 "-%" SCNx64, &m[n].lo, &m[n].hi) == 2 && !(m[n].lo >= SHARED_DATA && m[n].lo <= SHARED_CALLS)) n++;
    }
    if (f) fclose(f);
    const uint8_t *c = (const uint8_t *)SHARED_CODE;
    uint64_t end = SHARED_SIZE, leaks = 0ULL, words = 0ULL;
    while (end && !c[end - 1U]) end--;
    for (uint64_t i = 2ULL; i + 8U <= end; i++) {
        uint64_t v;
        if ((c[i - 2U] & 0xFEU) != 0x48U || (c[i - 1U] & 0xF8U) != 0xB8U) continue;
        words++;
        memcpy(&v, c + i, 8U);
        for (uint32_t k = 0U; k < n; k++) if (v >= m[k].lo && v < m[k].hi) { leaks++; if (leaks < 5U) printf("code at %" PRIu64 " names %#" PRIx64 "\n", i, v); }
    }
    printf("%" PRIu64 " bytes of shared code, %" PRIu64 " constants, %u mappings of this process: %" PRIu64 " addresses\n", end, words, n, leaks);
    return leaks + (end == 0ULL);
}

static uint64_t now_ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec; }
static uint64_t rs = 1ULL;
static uint64_t rnd(void) { uint64_t z = (rs += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static uint32_t env_u(const char *n, uint32_t d) { const char *v = getenv(n); return v ? (uint32_t)strtoul(v, NULL, 10) : d; }

typedef struct Prog { uint8_t key[32]; TrjittSimProgram *p; } Prog;
static Prog progs[512];
static uint32_t n_progs;

static uint32_t prog_mode = LEAN_SVM_MODE_QUICK;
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
        if (b && fread(b, 1, (size_t)n, f) == (size_t)n) (void)trjitt_sim_program_store_get(st, b, (uint64_t)n, prog_mode, &p);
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

static void add_stats(TrjittPathStats *sum, TrjittPathStore *ps) {
    TrjittPathStats s;
    trjitt_path_stats(ps, &s);
    sum->n_recorded += s.n_recorded; sum->n_given_up += s.n_given_up; sum->n_unproved += s.n_unproved;
    sum->record_ns += s.record_ns; sum->certify_ns += s.certify_ns; sum->ops += s.ops; sum->windows += s.windows;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: path_store_conformance ELF_DIR ROUNDS FIXTURE.bin...\n"); return 2; }
    const uint32_t rounds = (uint32_t)strtoul(argv[2], NULL, 10), mutate = env_u("PATHS_MUTATE", 60U), brk = env_u("PATHS_BREAK", 0U), spin = env_u("PATHS_SPIN", 0U), shared = env_u("PATHS_SHARED", 0U);
    rs = env_u("PATHS_SEED", 1U);
    const uint32_t interpret = env_u("PATHS_INTERPRET", 0U), host = env_u("PATHS_HOST", 0U);
    if (interpret) prog_mode = TRJITT_SIM_MODE_INTERPRET;
    TrjittSimProgramStore *st = trjitt_sim_program_store_new();
    TrjittSimOptions o;
    memset(&o, 0, sizeof(o));
    o.replace_recent_blockhash = 1U;
    o.lamports_per_signature = UINT64_MAX;      /* the captures are taken after fee collection */
    TrjittPathStore *ps = NULL;
    uint32_t cu_limit = 0U;
    static TrjittSimResult res;
    TrjittPathStats s = { 0 };      /* of all stores */
    uint64_t runs = 0ULL, held = 0ULL, held_changed = 0ULL, bad = 0ULL, fresh = 0ULL, failed_held = 0ULL, path_ns = 0ULL, full_ns = 0ULL, bails[128] = { 0 }, uncovered = 0ULL;
    int refused = 0;
    for (int f = 3; f < argc; f++) {
        TrjittSimLoadedFixture fix;
        if (trjitt_sim_load_live_fixture(argv[f], argv[1], LEAN_SVM_MODE_QUICK, &fix) != 0) { printf("cannot load %s\n", argv[f]); return 2; }
        if (!ps || fix.default_cu_limit != cu_limit) {
            o.default_cu_limit = cu_limit = fix.default_cu_limit;       /* an option: fixed for the life of a store */
            if (ps) { add_stats(&s, ps); trjitt_path_store_free(ps); }
            ps = shared ? shared_store(&o) : trjitt_path_store_new(&o, 0U, 0U);
            if (!ps) { printf("no store\n"); return 2; }
        }
        const uint32_t n = fix.tx.static_accounts_len;
        static const uint8_t CB[4] = { 3, 6, 70, 111 };
        TrjittSimClock clock;
        { uint8_t h[64]; FILE *x = fopen(argv[f], "rb"); if (!x || fread(h, 1, 64, x) != 64U) return 2; fclose(x); memcpy(&clock, h + 20, 40U); }
        uint8_t (*keys)[32] = (uint8_t (*)[32])malloc((size_t)n * 32U);
        memcpy(keys, fix.tx.static_accounts, (size_t)n * 32U);
        TrjittSimTx tx = fix.tx;
        tx.static_accounts = (const uint8_t (*)[32])keys;
        TrjittSimCompiledIx *ix = (TrjittSimCompiledIx *)malloc(tx.instructions_len * sizeof(*ix));
        for (uint32_t k = 0U; k < tx.instructions_len; k++) {
            ix[k] = fix.tx.instructions[k];
            uint8_t *d = (uint8_t *)malloc(ix[k].data_len + 1U);
            memcpy(d, ix[k].data, ix[k].data_len);
            ix[k].data = d;
        }
        tx.instructions = ix;
        uint32_t own_limit = 0U;
        uint64_t last_units = 32ULL;
        if (host) {
            uint32_t others = 0U;
            tx.heap_bytes = 32768U;
            for (uint32_t k = 0U; k < tx.instructions_len; k++) {
                if (memcmp(tx.static_accounts[ix[k].program_id_index], CB, 4U) != 0) { others++; continue; }
                if (ix[k].data_len >= 5U && ix[k].data[0] == 2U) memcpy(&own_limit, ix[k].data + 1, 4U);
                if (ix[k].data_len >= 5U && ix[k].data[0] == 1U) memcpy(&tx.heap_bytes, ix[k].data + 1, 4U);
            }
            if (!own_limit) own_limit = cu_limit ? cu_limit : 200000U * others;
            if (own_limit > 1400000U) own_limit = 1400000U;
            tx.cu_limit = own_limit;
            tx.host_rules = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE;
        }
        TrjittPathAccount ac[TRJITT_SIM_MAX_TX_ACCOUNTS], cp[TRJITT_SIM_MAX_TX_ACCOUNTS];
        uint8_t owners[TRJITT_SIM_MAX_TX_ACCOUNTS][32], *was[TRJITT_SIM_MAX_TX_ACCOUNTS];
        uint8_t (*was_keys)[32] = (uint8_t (*)[32])malloc((size_t)n * 32U), *was_ix[TRJITT_SIM_MAX_TX_ACCOUNTS];
        memset(ac, 0, sizeof(ac));
        for (uint32_t a = 0U; a < n; a++) {
            TrjittSimAccountView v;
            memset(&v, 0, sizeof(v));
            memset(owners[a], 0, 32U);
            if (trjitt_sim_snapshot_get_account(fix.snapshot, keys[a], &v) == 0) memcpy(owners[a], v.owner, 32U);
            ac[a].mem = (uint8_t *)calloc(1U, 8U + (size_t)v.data_len + 8U);
            memcpy(ac[a].mem, &v.lamports, 8U);
            if (v.data_len) memcpy(ac[a].mem + 8, v.data, (size_t)v.data_len);
            ac[a].owner = owners[a]; ac[a].data_len = v.data_len; ac[a].executable = v.executable;
            if (v.executable) ac[a].program = prog_of(st, argv[1], keys[a]);
            for (uint32_t k = 0U; k < tx.instructions_len; k++) if (ix[k].program_id_index == a) ac[a].program = prog_of(st, argv[1], keys[a]);
            cp[a] = ac[a];
            was[a] = (uint8_t *)malloc(8U + (size_t)v.data_len + 8U);
            cp[a].mem = (uint8_t *)malloc(8U + (size_t)v.data_len + 8U);
        }
        for (uint32_t r = 0U; r < rounds; r++) {
            int changed = 0;
            if (r) { clock.slot += rnd() % 3U; clock.unix_timestamp += (int64_t)(rnd() % 2U); }
            if (r > 1U && rnd() % 100U < mutate) {
                changed = 1;
                for (uint32_t a = 0U; a < n; a++) memcpy(was[a], ac[a].mem, 8U + (size_t)ac[a].data_len);
                memcpy(was_keys, keys, (size_t)n * 32U);
                for (uint32_t k = 0U; k < tx.instructions_len; k++) { was_ix[k] = (uint8_t *)malloc(ix[k].data_len + 1U); memcpy(was_ix[k], ix[k].data, ix[k].data_len); }
                if (host && rnd() % 4U == 0U) {     /* just enough, or not quite */
                    tx.cu_limit = (uint32_t)last_units + (uint32_t)(rnd() % 64U) - 32U;
                    if (tx.cu_limit > own_limit) tx.cu_limit = own_limit;
                }
                for (uint32_t m = 1U + (uint32_t)(rnd() % 3U); m; m--) switch (rnd() % 8U) {
                    case 0: case 1: case 2: {
                        TrjittSimCompiledIx *c = &ix[rnd() % tx.instructions_len];
                        if (c->data_len && (host || memcmp(keys[c->program_id_index], CB, 4U) != 0)) ((uint8_t *)(uintptr_t)c->data)[rnd() % c->data_len] ^= (uint8_t)(1U << (rnd() % 8U));
                        break;
                    }
                    case 3: case 4: case 5: {
                        const uint32_t a = (uint32_t)(rnd() % n);
                        if (ac[a].program || ac[a].executable || !ac[a].data_len) break;
                        const uint64_t at = (rnd() % 2U) ? rnd() % ac[a].data_len : rnd() % (ac[a].data_len < 256U ? ac[a].data_len : 256U);
                        ac[a].mem[8U + at] ^= (uint8_t)(1U << (rnd() % 8U));
                        break;
                    }
                    case 6: {
                        const uint32_t a = (uint32_t)(rnd() % n);
                        uint64_t l;
                        memcpy(&l, ac[a].mem, 8U);
                        if (ac[a].program || ac[a].executable || !l) break;
                        l += rnd() % 1000000U;
                        memcpy(ac[a].mem, &l, 8U);
                        break;
                    }
                    default: {
                        clock.slot += rnd() % 1000U; clock.unix_timestamp += (int64_t)(rnd() % 4000U);
                        const uint32_t a = (uint32_t)(rnd() % n);
                        if (!ac[a].program && !ac[a].executable && rnd() % 4U == 0U) keys[a][rnd() % 32U] ^= (uint8_t)(1U + rnd() % 255U);
                        break;
                    }
                }
            }
            TrjittSimAccountUpdate up[TRJITT_SIM_MAX_TX_ACCOUNTS];
            for (uint32_t a = 0U; a < n; a++) {
                up[a] = (TrjittSimAccountUpdate){ .pubkey = keys[a], .owner = owners[a], .data = ac[a].mem + 8, .data_len = ac[a].data_len, .rent_epoch = UINT64_MAX, .executable = ac[a].executable };
                memcpy(&up[a].lamports, ac[a].mem, 8U);
                memcpy(cp[a].mem, ac[a].mem, 8U + (size_t)ac[a].data_len);
            }
            TrjittSimSnapshot *snap = trjitt_sim_snapshot_derive_delta(fix.snapshot, up, n);
            if (!snap || trjitt_sim_snapshot_set_clock(snap, &clock) != 0 || trjitt_sim_snapshot_seal(snap) != 0) { printf("no snapshot\n"); return 2; }
            TrjittSimWorker *wk = trjitt_sim_worker_new(snap);
            uint8_t req[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
            uint32_t n_req = 0U;
            for (uint32_t a = 0U; a < n; a++) if (writable(&tx, a)) memcpy(req[n_req++], keys[a], 32U);
            TrjittSimOptions oo = o;
            oo.requested_accounts = (const uint8_t (*)[32])req; oo.requested_accounts_len = n_req;
            trjitt_sim_result_clear(&res);
            uint64_t t0 = now_ns();
            if (trjitt_sim_transaction(wk, &tx, &oo, &res) != 0) { printf("engine\n"); return 2; }
            full_ns += now_ns() - t0;
            if (res.units_consumed > 32ULL && tx.cu_limit == own_limit) last_units = res.units_consumed;
            if (host && r == 0U) {      /* as its own instructions have it */
                static TrjittSimResult own;
                TrjittSimTx t = tx;
                t.host_rules = 0U;
                trjitt_sim_result_clear(&own);
                TrjittSimWorker *w3 = trjitt_sim_worker_new(snap);
                if (trjitt_sim_transaction(w3, &t, &oo, &own) != 0 || own.err.kind != res.err.kind || own.units_consumed != res.units_consumed) { bad++; printf("%s: not what its own limits give\n", argv[f]); }
                trjitt_sim_worker_free(w3);
            }
            TrjittPathOutcome out;
            int is_new = 0;
            t0 = now_ns();
            int h = trjitt_path_run(ps, &tx, cp, &clock, &out);
            if (h) path_ns += now_ns() - t0;
            runs++;
            if (h) { held++; held_changed += (uint64_t)changed; failed_held += res.err.kind != TRJITT_SIM_OK; }
            else {
                TrjittSimSnapshot *from = snap;
                if (interpret) {
                    from = trjitt_sim_snapshot_derive_delta(fix.snapshot, up, n);
                    if (!from || trjitt_sim_snapshot_set_clock(from, &clock) != 0) { printf("no snapshot\n"); return 2; }
                    for (uint32_t a = 0U; a < n; a++) if (cp[a].program && trjitt_sim_snapshot_add_program_ref(from, keys[a], cp[a].program) != 0) { printf("no program\n"); return 2; }
                    if (trjitt_sim_snapshot_seal(from) != 0) { printf("no snapshot\n"); return 2; }
                    if (!refused) {     /* nothing but a hook can run it */
                        static TrjittSimResult no;
                        TrjittSimWorker *w2 = trjitt_sim_worker_new(from);
                        trjitt_sim_result_clear(&no);
                        if (trjitt_sim_transaction(w2, &tx, &oo, &no) != 0 || no.err.kind != TRJITT_SIM_ERR_ENGINE) { bad++; printf("%s run %u: ran a program that was not compiled (%u)\n", argv[f], r, no.err.kind); }
                        trjitt_sim_worker_free(w2);
                        refused = 1;
                    }
                }
                const int64_t id = trjitt_path_record(ps, from, &tx, cp);
                if (interpret) trjitt_sim_snapshot_free(from);
                if (id < 0) bails[(-id) & 127]++;
                else {
                    fresh++; is_new = 1;
                    trjitt_path_publish(ps, (uint32_t)id, 7U);
                    h = trjitt_path_run(ps, &tx, cp, &clock, &out);
                    if (!h && shared) { trjitt_path_drop(ps, (uint32_t)id); uncovered++; }     /* a callee did what its native code leaves to an interpreter */
                    else if (!h || out.path != (uint32_t)id) { bad++; printf("%s run %u: the path just recorded does not hold\n", argv[f], r); }
                }
            }
            if (h && brk) cp[0].mem[0] ^= 1U;
            /* take over what the engine says, and compare */
            uint32_t q = 0U;
            const char *what = NULL;
            if (h && (out.err.kind != res.err.kind || out.err.ix_index != res.err.ix_index || out.err.custom_code != res.err.custom_code)) what = "outcome";
            if (h && out.units_consumed != res.units_consumed) what = "compute units";
            if (h && out.fee_lamports != res.fee_lamports) what = "fee";
            int shape_changed = 0;
            for (uint32_t a = 0U; a < n; a++) {
                if (writable(&tx, a) && res.post_accounts) {
                    const TrjittSimAccountPost *pa = &res.post_accounts[q++];
                    const uint64_t lam = pa->exists ? pa->lamports : 0ULL;
                    if ((pa->exists ? pa->data_len : 0ULL) != ac[a].data_len || (pa->exists && memcmp(pa->owner, owners[a], 32U) != 0)) { shape_changed = 1; if (h) what = "form"; continue; }
                    memcpy(ac[a].mem, &lam, 8U);
                    if (pa->data_len) memcpy(ac[a].mem + 8, pa->data, (size_t)pa->data_len);
                }
                if (h && memcmp(cp[a].mem, ac[a].mem, 8U + (size_t)ac[a].data_len) != 0) what = "an account";
            }
            if (what) { bad++; if (bad < 20U) printf("%s run %u%s%s: %s differs (path %u; %" PRIu64 " units, executed %" PRIu64 "; error %u, executed %u)\n", argv[f], r, changed ? ", changed" : "", is_new ? ", just recorded" : "", what, out.path, out.units_consumed, res.units_consumed, out.err.kind, res.err.kind); }
            trjitt_sim_worker_free(wk);
            trjitt_sim_snapshot_free(snap);
            if (changed) {
                for (uint32_t a = 0U; a < n; a++) memcpy(ac[a].mem, was[a], 8U + (size_t)ac[a].data_len);
                memcpy(keys, was_keys, (size_t)n * 32U);
                if (host) tx.cu_limit = own_limit;
                for (uint32_t k = 0U; k < tx.instructions_len; k++) { memcpy((uint8_t *)(uintptr_t)ix[k].data, was_ix[k], ix[k].data_len); free(was_ix[k]); }
            } else if (shape_changed) break;
        }
        if (spin) {
            TrjittPathOutcome out;
            uint64_t ok = 0ULL, sum = 0ULL;
            for (uint32_t a = 0U; a < n; a++) memcpy(cp[a].mem, ac[a].mem, 8U + (size_t)ac[a].data_len);
            const uint64_t t0 = now_ns();
            for (uint32_t i = 0U; i < spin; i++) { ok += (uint64_t)trjitt_path_run(ps, &tx, cp, &clock, &out); sum += out.units_consumed; }
            printf("%u runs in a row, %" PRIu64 " on a path: %.3f us each (%" PRIu64 " units)\n", spin, ok, (double)(now_ns() - t0) / 1e3 / (double)spin, sum / spin);
        }
        /* the store's paths name this fixture's programs: it stays */
    }
    add_stats(&s, ps);
    printf("%" PRIu64 " runs, %" PRIu64 " on a kept path (%" PRIu64 " after changes, %" PRIu64 " that fail), %" PRIu64 " paths recorded; %.2f us on a path, %.1f us in full; %.0f operations a tape, %" PRIu64 " windows, %.2f ms to record",
           runs, held, held_changed, failed_held, fresh, held ? (double)path_ns / 1e3 / (double)held : 0.0, (double)full_ns / 1e3 / (double)runs,
           s.n_recorded ? (double)s.ops / (double)s.n_recorded : 0.0, s.windows, s.n_recorded + s.n_given_up ? (double)s.record_ns / 1e6 / (double)(s.n_recorded + s.n_given_up) : 0.0);
    for (uint32_t k = 0U; k < 128U; k++) if (bails[k]) printf("; reason %u: %" PRIu64, k, bails[k]);
    printf("\n");
    printf("%" PRIu64 " paths certified by Lean, %" PRIu64 " refused, %.1f ms each\n", s.n_recorded, s.n_unproved,
           s.n_recorded + s.n_unproved ? (double)s.certify_ns / 1e6 / (double)(s.n_recorded + s.n_unproved) : 0.0);
    if (s.n_unproved > env_u("PATHS_UNPROVED", 0U)) { bad++; printf("too many refused\n"); }
    if (shared) {
        printf("%" PRIu64 " recorded paths dropped because native code does not cover them\n", uncovered);
        bad += shared_leaks() + (uncovered > fresh / 8U);
    }
    printf("%s\n", bad ? "FAILED" : "0 differences");
    return bad != 0ULL;
}
