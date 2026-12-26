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
 *   PATHS_SPIN (0; run the last state this many times more on the path, and print the time;
 *                 with PATHS_USERS: the second and the third user in turn)
 *   PATHS_BREAK (0; 1: change one byte of what the paths leave, which the test has to notice)
 *   PATHS_SHARED (0; 1: the store for several processes (`trjitt_path_store_new_shared`). At the end its
 *                 code is searched for addresses that only this process has.)
 *   PATHS_CODE_MIB (256; the memory for code of a shared store; a validator gives 32, see `FD_EXEC_FISSION_CODE_SZ` in emberdancer)
 *   PATHS_JOINED (0; so many times at least paths of one structure have to have been joined to run as one)
 *   PATHS_INTERPRET (0; 1: paths are recorded from programs that were decoded and not compiled
 *                 (`TRJITT_SIM_MODE_INTERPRET`), which a transaction without hooks cannot run)
 *   PATHS_HOST (0; 1: limits are given and the fee is taken by the host (`TRJITT_SIM_HOST_*`). They are
 *                 the ones the transaction asks for, which has to make no difference; then the limit
 *                 and the ComputeBudget instructions change as well)
 *   PATHS_USERS (0; K: another test, of paths that are recorded from one user and run by others. Every fixture's transaction
 *                 is sent by K users: the signers' addresses are new, every address of the transaction that is derived
 *                 from one that changed is derived again, and all of them are exchanged wherever an account or an
 *                 instruction holds them. Every user has another limit of compute units, his ComputeBudget
 *                 instructions elsewhere and his accounts in another order, as a wallet sorts them; every second one sends a
 *                 version 0 message with a lookup table. The first user's transaction is recorded, and every one that no
 *                 path holds for. A user whose limit is one unit less than the transaction takes, and one who names an
 *                 address derived with a lower bump, are among them. One store for all fixtures.
 *                 PATHS_ORDER=1 leaves the messages as they are but for the addresses)
 *   PATHS_MEMO (0; 1: every run is made twice, on a copy without and then with a memo (`trjitt_path_run_memo`), which has to
 *                 make no difference; 2: with stamps for the accounts too, some of which are only marked dirty where they changed; 3: with stamps
 *                 that do not say when an account has changed, which the test has to notice; 4: stamps as with 2 that go on after a path
 *                 wrote, and no memo: for the prologue of the proved code, which has to have used them. With FX_PRE_CHECK defined it evaluates
 *                 what a stamp answered as well)
 *   PATHS_NONCE (0; 1, with PATHS_HOST: every run is made once more as a message with a durable nonce, which begins with an instruction that the
 *                 host has done (TRJITT_SIM_HOST_NONCE). It has to come out the same, one instruction later and 150 units dearer; and without that instruction not at all)
 *   PATHS_ENTRIES (4; how many entries the memo has)
 *   PATHS_UNPROVED (0; paths that may be given up because the certificate checker does not accept them, reason 103)
 */
#define _GNU_SOURCE
#include "../sim/pool_fission_internal.h"
#include "lean_svm_jit.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/mman.h>
#include <unistd.h>

/* An account in one piece: its lamports, then its data. */
#define MEM(a_) ((uint8_t *)(a_).lamports)
static void mem_is(TrjittPathAccount *a, uint8_t *m) { a->lamports = (uint64_t *)(void *)m; a->data = m + 8; }

/* The memory of a shared store, where another process could map it too. */
#define SHARED_DATA 0x2A0000000000ULL
#define SHARED_SIZE (256ULL << 20)
#define SHARED_CODE (SHARED_DATA + SHARED_SIZE)
#define SHARED_CALLS (SHARED_CODE + SHARED_SIZE)
static uint32_t env_u(const char *n, uint32_t d);
#if !defined(__linux__)
static TrjittPathStore *shared_store(const TrjittSimOptions *o) { (void)o; return NULL; }
#else
static TrjittPathStore *shared_store(const TrjittSimOptions *o) {
    static int fd = -1;
    static uint8_t *w;
    TrjittPathRegion r = { (void *)SHARED_DATA, SHARED_SIZE, NULL, (void *)SHARED_CODE, (size_t)env_u("PATHS_CODE_MIB", 256U) << 20, (const void **)SHARED_CALLS };
    if (r.code_size > SHARED_SIZE) return NULL;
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
#endif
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

static const uint8_t CB[4] = { 3, 6, 70, 111 };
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

static uint32_t joined;
static void add_stats(TrjittPathStats *sum, TrjittPathStore *ps) {
    TrjittPathStats s;
    joined += fx_paths_joined(ps);
    trjitt_path_stats(ps, &s);
    sum->n_recorded += s.n_recorded; sum->n_given_up += s.n_given_up; sum->n_unproved += s.n_unproved;
    sum->record_ns += s.record_ns; sum->certify_ns += s.certify_ns; sum->ops += s.ops; sum->windows += s.windows;
}

/* ---- with a memo ---- */
/* The accounts as they were seen last, by address, and what they are called. */
typedef struct Named { uint8_t key[32], owner[32], *mem; uint64_t len; TrjittPathStamp s; } Named;
static Named named[4096];
static uint64_t next_version = 1ULL, memo_bad;
static uint32_t memo_mode;
static TrjittPathMemo *memo;
static uint64_t env_n(const char *name, uint64_t d) { const char *v = getenv(name); return v ? strtoull(v, NULL, 10) : d; }
static Named *named_at(const uint8_t key[32]) {
    uint32_t h = 0U;
    for (uint32_t k = 0U; k < 32U; k++) h = h * 31U + key[k];
    for (uint32_t i = 0U; i < 4096U; i++) { Named *q = &named[(h + i) & 4095U]; if (!q->mem || memcmp(q->key, key, 32U) == 0) return q; }
    printf("too many accounts\n"); exit(2);
}
static void named_keep(Named *q, const uint8_t key[32], const TrjittPathAccount *a) {
    memcpy(q->key, key, 32U); memcpy(q->owner, a->owner, 32U);
    q->mem = (uint8_t *)realloc(q->mem, 8U + (size_t)a->data_len); q->len = a->data_len;
    memcpy(q->mem, MEM(*a), 8U + (size_t)a->data_len);
}
static uint64_t differing(const uint8_t *x, const uint8_t *y, uint64_t n) { uint64_t m = 0ULL; for (uint64_t i = 0ULL; i < n; i++) if (x[i] != y[i]) m |= 1ULL << (i / 8U & 63U); return m; }

/* ---- as a message with a nonce ---- */
static uint64_t nonce_runs, nonce_held, nonce_bad;
static void as_nonce(TrjittPathStore *ps, const TrjittSimTx *tx, const TrjittPathAccount *before, const TrjittPathAccount *after, const TrjittSimClock *clock, int held, const TrjittPathOutcome *want) {
    static const uint8_t SYSTEM[32] = { 0 }, ADVANCE[4] = { 4, 0, 0, 0 };
    const uint32_t n = tx->static_accounts_len, ro = tx->num_readonly_unsigned, at = n - ro;   /* the nonce goes behind the last writable account */
    if (n + 3U > TRJITT_SIM_MAX_TX_ACCOUNTS || tx->instructions_len >= 64U) return;
    static uint8_t keys[TRJITT_SIM_MAX_TX_ACCOUNTS][32], refs[64][256], nonce[88], sysvar[16], sys[16], owner[32];
    TrjittPathAccount ac[TRJITT_SIM_MAX_TX_ACCOUNTS];
    TrjittSimCompiledIx ix[64];
    TrjittSimTx t = *tx;
    uint32_t sy = 0U;
    while (sy < n && memcmp(tx->static_accounts[sy], SYSTEM, 32U) != 0) sy++;
    #define TO(a_) ((uint8_t)((a_) < at ? (a_) : (a_) + 1U))
    for (uint32_t a = 0U; a < n; a++) {
        memcpy(keys[TO(a)], tx->static_accounts[a], 32U); ac[TO(a)] = before[a];
        mem_is(&ac[TO(a)], (uint8_t *)malloc(8U + (size_t)before[a].data_len)); memcpy(MEM(ac[TO(a)]), MEM(before[a]), 8U + (size_t)before[a].data_len);
    }
    memset(ac + at, 0, sizeof(ac[0])); memset(ac + n + 1U, 0, 2U * sizeof(ac[0]));
    memset(keys[at], 0xA1, 32U); memset(keys[n + 1U], 0xA2, 32U); memset(keys[n + 2U], 0, 32U);
    mem_is(&ac[at], nonce); ac[at].data_len = 80U; ac[at].owner = owner; *ac[at].lamports = 1500000U;
    mem_is(&ac[n + 1U], sysvar); ac[n + 1U].owner = owner; mem_is(&ac[n + 2U], sys); ac[n + 2U].owner = owner; ac[n + 2U].executable = 1U;
    const uint8_t adv[3] = { (uint8_t)at, (uint8_t)(n + 1U), 0U };
    ix[0] = (TrjittSimCompiledIx){ .program_id_index = sy < n ? TO(sy) : (uint8_t)(n + 2U), .accounts = adv, .accounts_len = 3U, .data = ADVANCE, .data_len = 4U };
    for (uint32_t k = 0U; k < tx->instructions_len; k++) {
        ix[k + 1U] = tx->instructions[k]; ix[k + 1U].program_id_index = TO(tx->instructions[k].program_id_index);
        for (uint32_t q = 0U; q < tx->instructions[k].accounts_len; q++) refs[k][q] = TO(tx->instructions[k].accounts[q]);
        ix[k + 1U].accounts = refs[k];
    }
    t.static_accounts = (const uint8_t (*)[32])keys; t.static_accounts_len = (uint8_t)(n + (sy < n ? 2U : 3U)); t.num_readonly_unsigned = (uint8_t)(ro + (sy < n ? 1U : 2U));
    t.instructions = ix; t.instructions_len = tx->instructions_len + 1U; t.cu_limit = tx->cu_limit + 150U; t.host_rules |= TRJITT_SIM_HOST_NONCE;
    TrjittPathOutcome out;
    memset(&out, 0, sizeof(out));
    const int h = trjitt_path_run(ps, &t, ac, clock, &out);
    int bad = h != held;
    if (h && held) {
        bad |= out.err.kind != want->err.kind || out.units_consumed != want->units_consumed + 150U || (out.err.kind == TRJITT_SIM_IX_ERR_CUSTOM && (out.err.ix_index != want->err.ix_index + 1U || out.err.custom_code != want->err.custom_code));
        for (uint32_t a = 0U; a < n; a++) bad |= memcmp(MEM(ac[TO(a)]), MEM(after[a]), 8U + (size_t)after[a].data_len) != 0;
        bad |= *ac[at].lamports != 1500000U;
    }
    ix[0].data = SYSTEM;        /* an instruction that is no such advance: no path may leave it out */
    bad |= trjitt_path_run(ps, &t, ac, clock, &out) != 0;
    for (uint32_t a = 0U; a < n; a++) free(MEM(ac[TO(a)]));
    #undef TO
    nonce_runs++; nonce_held += (uint64_t)h;
    if (bad) { nonce_bad++; if (nonce_bad < 10U) printf("with a nonce: another result (%d, %d)\n", h, held); }
}

static int path_run_memo(TrjittPathStore *ps, const TrjittSimTx *tx, const TrjittPathAccount *ac, const TrjittSimClock *clock, TrjittPathOutcome *out);
static int path_run(TrjittPathStore *ps, const TrjittSimTx *tx, const TrjittPathAccount *ac, const TrjittSimClock *clock, TrjittPathOutcome *out) {
    static int on = -1;
    if (on < 0) on = env_u("PATHS_NONCE", 0U) != 0U;
    if (!on || !(tx->host_rules & TRJITT_SIM_HOST_FEE)) return path_run_memo(ps, tx, ac, clock, out);
    TrjittPathAccount cp[TRJITT_SIM_MAX_TX_ACCOUNTS];
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) { cp[a] = ac[a]; mem_is(&cp[a], (uint8_t *)malloc(8U + (size_t)ac[a].data_len)); memcpy(MEM(cp[a]), MEM(ac[a]), 8U + (size_t)ac[a].data_len); }
    const int h = path_run_memo(ps, tx, ac, clock, out);
    as_nonce(ps, tx, cp, ac, clock, h, out);
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) free(MEM(cp[a]));
    return h;
}
static int path_run_memo(TrjittPathStore *ps, const TrjittSimTx *tx, const TrjittPathAccount *ac, const TrjittSimClock *clock, TrjittPathOutcome *out) {
    static void *mem;
    if (!mem) {
        memo_mode = (uint32_t)env_n("PATHS_MEMO", 0U);
        const size_t size = trjitt_path_memo_footprint((uint32_t)env_n("PATHS_ENTRIES", 4U));
        if (posix_memalign(&mem, 64U, size) != 0) exit(2);
        memo = trjitt_path_memo_init(mem, size);
    }
    if (!memo_mode) return trjitt_path_run(ps, tx, ac, clock, out);
    const uint32_t n = tx->static_accounts_len;
    TrjittPathAccount cp[TRJITT_SIM_MAX_TX_ACCOUNTS];
    TrjittPathStamp st[TRJITT_SIM_MAX_TX_ACCOUNTS];
    for (uint32_t a = 0U; a < n; a++) {
        cp[a] = ac[a]; mem_is(&cp[a], (uint8_t *)malloc(8U + (size_t)ac[a].data_len));
        memcpy(MEM(cp[a]), MEM(ac[a]), 8U + (size_t)ac[a].data_len);
        Named *q = named_at(tx->static_accounts[a]);
        const int same_form = q->mem && q->len == ac[a].data_len && memcmp(q->owner, ac[a].owner, 32U) == 0;
        const uint64_t d = same_form ? differing(q->mem, MEM(ac[a]), 8U + q->len) : UINT64_MAX;
        if (memo_mode != 3U || !q->s.version) {
            if (!same_form || !q->s.version || (d && (next_version & 1U))) q->s = (TrjittPathStamp){ next_version++, 0ULL };
            else { q->s.dirty |= d; next_version += d != 0ULL; }
        }
        named_keep(q, tx->static_accounts[a], &ac[a]);
        st[a] = q->s;
    }
    TrjittPathOutcome want;
    memset(&want, 0, sizeof(want)); memset(out, 0, sizeof(*out));
    const int h = trjitt_path_run(ps, tx, cp, clock, &want), g = trjitt_path_run_memo(ps, tx, ac, memo_mode > 1U ? st : NULL, clock, memo, out);
    int differs = h != g || (h && (memcmp(&want.err, &out->err, sizeof(want.err)) != 0 || want.units_consumed != out->units_consumed || want.wrote[0] != out->wrote[0] || want.wrote[1] != out->wrote[1]));
    for (uint32_t a = 0U; a < n; a++) {
        Named *q = named_at(tx->static_accounts[a]);
        if (memcmp(MEM(cp[a]), MEM(ac[a]), 8U + (size_t)ac[a].data_len) != 0) differs = 1;
        /* what the stamps say of what the path wrote */
        if (memo_mode > 1U && st[a].version && (st[a].version != q->s.version || (differing(q->mem, MEM(ac[a]), 8U + q->len) & ~st[a].dirty))) differs = 1;
        if (memo_mode == 4U) q->s.dirty |= differing(q->mem, MEM(ac[a]), 8U + q->len);
        else q->s = st[a];
        named_keep(q, tx->static_accounts[a], &ac[a]);
        free(MEM(cp[a]));
    }
    if (differs) { memo_bad++; if (memo_bad < 10U) printf("with a memo: another result (%d, %d)\n", h, g); }
    return g;
}
/* the end of a test: did a memo ever make a difference? */
static uint64_t memo_verdict(void) {
    if (nonce_runs) printf("with a nonce: %" PRIu64 " runs, %" PRIu64 " on a path; %" PRIu64 " differ\n", nonce_runs, nonce_held, nonce_bad);
    if (nonce_bad || (env_u("PATHS_NONCE", 0U) && !nonce_held)) return 1ULL;
    if (!memo_mode) return 0ULL;
    if (memo_mode == 4U) {
        uint64_t asked, known;
        fx_pre_counts(&asked, &known);
        printf("stamps: %" PRIu64 " runs asked them, %" PRIu64 " knew the answer; %" PRIu64 " differ from a run without\n", asked, known, memo_bad);
        return memo_bad + (asked && !known);
    }
    TrjittPathMemoStats m;
    trjitt_path_memo_stats(memo, &m);
    printf("memo: %" PRIu64 " runs, %" PRIu64 " with all words as before, %" PRIu64 " with some; %" PRIu64 " differ from a run without\n", m.n_run, m.n_known, m.n_part, memo_bad);
    return memo_bad;
}

/* ---- two users in turn ---- */
typedef struct Kept2 { TrjittSimTx tx; TrjittPathAccount ac[TRJITT_SIM_MAX_TX_ACCOUNTS]; uint8_t *pre[TRJITT_SIM_MAX_TX_ACCOUNTS]; } Kept2;
static void *dup_of(const void *p, size_t n) { void *q = malloc(n + 1U); if (n) memcpy(q, p, n); return q; }
/* `tx` on `ac`, whose accounts were `pre` (by the account's memory) before it ran */
static void keep2(Kept2 *k, const TrjittSimTx *tx, const TrjittPathAccount *ac, uint8_t *const *mem, uint8_t *const *pre) {
    k->tx = *tx;
    k->tx.static_accounts = (const uint8_t (*)[32])dup_of(tx->static_accounts, (size_t)tx->static_accounts_len * 32U);
    TrjittSimCompiledIx *ix = (TrjittSimCompiledIx *)dup_of(tx->instructions, tx->instructions_len * sizeof(*ix));
    for (uint32_t i = 0U; i < tx->instructions_len; i++) { ix[i].accounts = (uint8_t *)dup_of(ix[i].accounts, ix[i].accounts_len); ix[i].data = (uint8_t *)dup_of(ix[i].data, ix[i].data_len); }
    k->tx.instructions = ix; k->tx.address_table_lookups_len = 0U;
    for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
        const size_t n = 8U + (size_t)ac[a].data_len;
        uint32_t q = 0U;
        while (mem[q] != MEM(ac[a])) q++;
        k->ac[a] = ac[a]; k->ac[a].owner = (uint8_t *)dup_of(ac[a].owner, 32U);
        k->pre[a] = (uint8_t *)dup_of(pre[q], n); mem_is(&k->ac[a], (uint8_t *)malloc(n + 8U));
    }
}
static void in_turn(TrjittPathStore *ps, const Kept2 k[2], const TrjittSimClock *clock, uint32_t spin) {
    static void *mem;
    if (!mem && posix_memalign(&mem, 64U, trjitt_path_memo_footprint(64U)) != 0) return;
    uint64_t best[2] = { UINT64_MAX, UINT64_MAX }, ok = 0ULL, n = 0ULL;
    TrjittPathOutcome out;
    for (uint32_t q = 0U; q < spin / 20U; q++) {
        TrjittPathMemo *m = (q & 1U) ? trjitt_path_memo_init(mem, trjitt_path_memo_footprint(64U)) : NULL;
        for (uint32_t w = 0U; w < 2U; w++) for (uint32_t a = 0U; a < k[w].tx.static_accounts_len; a++) memcpy(MEM(k[w].ac[a]), k[w].pre[a], 8U + (size_t)k[w].ac[a].data_len);
        for (uint32_t w = 0U; w < 2U; w++) (void)trjitt_path_run_memo(ps, &k[w].tx, k[w].ac, NULL, clock, m, &out);
        const uint64_t t0 = now_ns();
        for (uint32_t i = 0U; i < 10U; i++) for (uint32_t w = 0U; w < 2U; w++, n++) ok += (uint64_t)trjitt_path_run_memo(ps, &k[w].tx, k[w].ac, NULL, clock, m, &out);
        const uint64_t t = now_ns() - t0;
        if (t < best[q & 1U]) best[q & 1U] = t;
    }
    printf("two users in turn, %" PRIu64 " of %" PRIu64 " on a path: %.0f ns each, %.0f with a memo\n", ok, n, (double)best[0] / 20.0, (double)best[1] / 20.0);
}

/* ---- other users ---------------------------------------------------------------------------------------- */

/* An address of the transaction as the runtime derives it: seeds are literal bytes and other addresses, `of` with
 * positions in the transaction. */
typedef struct Derived { uint8_t lit, n, of[3], program, bump, target; } Derived;
static const char *const LIT[] = { "", "user_volume_accumulator", "creator-vault", "creator_vault", "pool-authority", "position", "open_orders", "user", "user_stats", "referral", "token_account", "global_volume_accumulator", "vault" };
#define N_LIT (sizeof(LIT) / sizeof(LIT[0]))

static int derive_at(const uint8_t (*keys)[32], const Derived *d, uint8_t bump, uint8_t out[32]) {
    uint8_t msg[256];
    uint32_t n = (uint32_t)strlen(LIT[d->lit]);
    memcpy(msg, LIT[d->lit], n);
    for (uint32_t k = 0U; k < d->n; k++) { memcpy(msg + n, keys[d->of[k]], 32U); n += 32U; }
    return fx_pda_derive(msg, n, &bump, keys[d->program], out);
}
static int derive(const uint8_t (*keys)[32], const Derived *d, int from, uint8_t out[32]) {
    for (int b = from; b > 0; b--) if (derive_at(keys, d, (uint8_t)b, out)) return b;
    return 0;
}
/* How the addresses of a transaction derive from each other, found by trying: a literal and up to two addresses, or three
 * (a token account: owner, token program, mint). `may`: programs. */
static uint32_t find_derived(const uint8_t (*keys)[32], uint32_t n, const uint8_t *may, Derived *out, uint32_t cap) {
    uint32_t m = 0U;
    uint8_t h[32];
    for (uint32_t p = 0U; p < n; p++) {
        if (!may[p]) continue;
        for (uint32_t lit = 0U; lit < N_LIT; lit++) for (uint32_t cnt = 1U; cnt <= (lit ? 2U : 3U); cnt++) for (uint32_t i = 0U; i < n; i++)
            for (uint32_t j = 0U; j < (cnt > 1U ? n : 1U); j++) for (uint32_t k = 0U; k < (cnt > 2U ? n : 1U); k++) {
                if (cnt > 2U && !may[j]) continue;      /* the token program is the middle one */
                const Derived d = { (uint8_t)lit, (uint8_t)cnt, { (uint8_t)i, (uint8_t)j, (uint8_t)k }, (uint8_t)p, 0U, 0U };
                for (int b = 255; b > 252; b--) {
                    const int ok = derive_at(keys, &d, (uint8_t)b, h);
                    uint32_t t = 0U;
                    while (t < n && memcmp(keys[t], h, 32U) != 0) t++;
                    if (ok && t < n && m < cap) { out[m] = d; out[m].bump = (uint8_t)b; out[m++].target = (uint8_t)t; }
                    if (ok) break;
                }
            }
    }
    return m;
}
static void exchange(uint8_t *p, size_t n, const uint8_t from[32], const uint8_t to[32]) {
    for (size_t i = 0U; i + 32U <= n; i++) if (p[i] == from[0] && memcmp(p + i, from, 32U) == 0) { memcpy(p + i, to, 32U); i += 31U; }
}

typedef struct UserStats { uint64_t runs, held, ok, held_ok, recorded, bad, low, low_held, spoof, spoof_held, spoof_same, v0, derived, fixtures, all_held, bails[128]; } UserStats;

/* `users` users send the fixture's transaction. */
static int run_users(TrjittPathStore *ps, const TrjittSimLoadedFixture *fix, const TrjittSimClock *clock, TrjittSimProgramStore *st, const char *dir, const TrjittSimOptions *o,
                     uint32_t users, uint32_t own_limit, uint32_t heap, UserStats *u, const char *name) {
    const TrjittSimTx *src = &fix->tx;
    const uint32_t n = src->static_accounts_len, ns = src->num_required_signatures;
    uint8_t may[TRJITT_SIM_MAX_TX_ACCOUNTS] = { 0 }, owner[TRJITT_SIM_MAX_TX_ACCOUNTS][32], *data[TRJITT_SIM_MAX_TX_ACCOUNTS];
    TrjittSimAccountView v[TRJITT_SIM_MAX_TX_ACCOUNTS];
    static Derived d[256];
    uint32_t n_ref = 0U;
    memset(v, 0, sizeof(v)); memset(owner, 0, sizeof(owner));
    for (uint32_t a = 0U; a < n; a++) {
        if (trjitt_sim_snapshot_get_account(fix->snapshot, src->static_accounts[a], &v[a]) == 0) memcpy(owner[a], v[a].owner, 32U);
        may[a] = v[a].executable != 0U;
    }
    for (uint32_t k = 0U; k < src->instructions_len; k++) { may[src->instructions[k].program_id_index] = 1U; n_ref += src->instructions[k].accounts_len; }
    const uint32_t nd = find_derived(src->static_accounts, n, may, d, 256U);
    u->fixtures++;
    uint64_t units = 0ULL, before = u->held;
    static TrjittSimResult res;
    for (uint32_t w = 0U; w < users + 2U; w++) {
        const int low = w == users, spoof = w == users + 1U;
        uint8_t keys[TRJITT_SIM_MAX_TX_ACCOUNTS][32];
        memcpy(keys, src->static_accounts, (size_t)n * 32U);
        uint8_t changed[TRJITT_SIM_MAX_TX_ACCOUNTS] = { 0 };
        if (w) for (uint32_t a = 0U; a < ns; a++) { for (uint32_t k = 0U; k < 32U; k++) keys[a][k] = (uint8_t)rnd(); changed[a] = 1U; }
        /* what derives from what changed, until nothing more does */
        int spoofed = 0;
        for (int again = 1; again;) {
            again = 0;
            for (uint32_t i = 0U; i < nd; i++) {
                int from = 0;
                if (changed[d[i].target]) continue;
                for (uint32_t k = 0U; k < d[i].n; k++) from |= changed[d[i].of[k]];
                if (!from) continue;
                const int b = derive((const uint8_t (*)[32])keys, &d[i], 255, keys[d[i].target]);
                if (spoof && !spoofed) { (void)derive((const uint8_t (*)[32])keys, &d[i], b - 1, keys[d[i].target]); spoofed = 1; }
                changed[d[i].target] = 1U; again = 1; u->derived += !spoof && w == 1U;
            }
        }
        if (spoof && !spoofed) continue;
        /* the accounts, and the message in an order of its own */
        uint8_t order[TRJITT_SIM_MAX_TX_ACCOUNTS], to[TRJITT_SIM_MAX_TX_ACCOUNTS];
        for (uint32_t a = 0U; a < n; a++) order[a] = (uint8_t)a;
        if (!env_u("PATHS_ORDER", 0U)) for (uint32_t a = n - 1U; w && a > 1U; a--) {
            const uint32_t q = 1U + (uint32_t)(rnd() % a);
            const uint8_t x = order[a], y = order[q];
            if ((x < ns) == (y < ns) && writable(src, x) == writable(src, y)) { order[a] = y; order[q] = x; }
        }
        uint8_t kept_keys[TRJITT_SIM_MAX_TX_ACCOUNTS][32], own[TRJITT_SIM_MAX_TX_ACCOUNTS][32], *cp[TRJITT_SIM_MAX_TX_ACCOUNTS];
        TrjittPathAccount ac[TRJITT_SIM_MAX_TX_ACCOUNTS];
        TrjittSimAccountUpdate up[TRJITT_SIM_MAX_TX_ACCOUNTS];
        uint32_t cb = UINT32_MAX;
        for (uint32_t a = 0U; a < n; a++) {
            const uint32_t s = order[a];
            to[s] = (uint8_t)a;
            memcpy(kept_keys[a], keys[s], 32U); memcpy(own[a], owner[s], 32U);
            if (memcmp(keys[s], CB, 4U) == 0) cb = a;
            data[a] = (uint8_t *)calloc(1U, 16U + (size_t)v[s].data_len);
            memcpy(data[a], &v[s].lamports, 8U);
            if (v[s].data_len) memcpy(data[a] + 8, v[s].data, (size_t)v[s].data_len);
            if (!may[s]) for (uint32_t q = 0U; q < n; q++) if (changed[q]) exchange(data[a] + 8, (size_t)v[s].data_len, src->static_accounts[q], keys[q]);
            cp[a] = (uint8_t *)malloc(16U + (size_t)v[s].data_len);
            memcpy(cp[a], data[a], 8U + (size_t)v[s].data_len);
            ac[a] = (TrjittPathAccount){ .lamports = (uint64_t *)(void *)cp[a], .data = cp[a] + 8, .owner = own[a], .data_len = v[s].data_len, .program = may[s] ? prog_of(st, dir, keys[s]) : NULL, .executable = v[s].executable };
            up[a] = (TrjittSimAccountUpdate){ .pubkey = kept_keys[a], .owner = own[a], .lamports = v[s].lamports, .data = data[a] + 8, .data_len = v[s].data_len, .rent_epoch = UINT64_MAX, .executable = v[s].executable };
        }
        static const uint8_t price[9] = { 3, 7 };
        TrjittSimCompiledIx *ix = (TrjittSimCompiledIx *)calloc((size_t)src->instructions_len * 2U + 2U, sizeof(*ix));
        uint8_t *refs = (uint8_t *)malloc(n_ref + 1U), *r = refs, *ixd[256];
        uint32_t m = 0U, n_ixd = 0U;
        for (uint32_t k = 0U; k <= src->instructions_len; k++) {
            if (w && cb != UINT32_MAX && !env_u("PATHS_ORDER", 0U) && rnd() % 3U == 0U) ix[m++] = (TrjittSimCompiledIx){ .program_id_index = (uint8_t)cb, .data = price, .data_len = 9U };
            if (k == src->instructions_len) break;
            const TrjittSimCompiledIx *c = &src->instructions[k];
            if (w && !env_u("PATHS_ORDER", 0U) && memcmp(src->static_accounts[c->program_id_index], CB, 4U) == 0) continue;
            uint8_t *x = ixd[n_ixd++] = (uint8_t *)malloc(c->data_len + 1U);
            memcpy(x, c->data, c->data_len);
            for (uint32_t q = 0U; q < n; q++) if (changed[q]) exchange(x, c->data_len, src->static_accounts[q], keys[q]);
            ix[m] = (TrjittSimCompiledIx){ .program_id_index = to[c->program_id_index], .accounts = r, .accounts_len = c->accounts_len, .data = x, .data_len = c->data_len };
            for (uint32_t q = 0U; q < c->accounts_len; q++) *r++ = to[c->accounts[q]];
            m++;
        }
        TrjittSimTx tx = *src;
        tx.static_accounts = (const uint8_t (*)[32])kept_keys; tx.instructions = ix; tx.instructions_len = m;
        tx.signatures = NULL; tx.signatures_len = 0U; tx.message_bytes = NULL; tx.message_bytes_len = 0U;
        tx.host_rules = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE; tx.heap_bytes = heap;
        tx.cu_limit = (w == 0U) ? own_limit : (uint32_t)units + 40000U + (uint32_t)(rnd() % 1000000U);      /* room for bumps and ComputeBudget instructions */
        TrjittSimSnapshot *snap = trjitt_sim_snapshot_derive_delta(fix->snapshot, up, n);
        /* every second user looks accounts up that are no signers and no programs */
        TrjittSimTx msg = tx, whole = { 0 };
        TrjittSimAltLookup lu = { .account_key = { 0xA1 } };
        uint8_t table[TRJITT_SIM_MAX_TX_ACCOUNTS][32], idx[TRJITT_SIM_MAX_TX_ACCOUNTS], at[TRJITT_SIM_MAX_TX_ACCOUNTS], v0_keys[TRJITT_SIM_MAX_TX_ACCOUNTS][32], *v0_refs = NULL, pos[TRJITT_SIM_MAX_TX_ACCOUNTS];
        TrjittSimCompiledIx *v0_ix = NULL;
        const int v0 = (w & 1U) != 0U;
        TrjittPathAccount rac[TRJITT_SIM_MAX_TX_ACCOUNTS];
        memcpy(rac, ac, sizeof(rac));
        if (v0) {
            uint32_t k0 = 0U, ro = 0U, q0 = 0U;
            uint8_t look[TRJITT_SIM_MAX_TX_ACCOUNTS];
            for (uint32_t a = 0U; a < n; a++) { look[a] = a >= ns && !may[order[a]] && !changed[order[a]]; if (!look[a]) { memcpy(v0_keys[k0], kept_keys[a], 32U); at[a] = (uint8_t)k0++; ro += a >= ns && !writable(&tx, a); } }
            msg.static_accounts = (const uint8_t (*)[32])v0_keys; msg.static_accounts_len = (uint8_t)k0; msg.num_readonly_unsigned = (uint8_t)ro;
            for (int wr = 1; wr >= 0; wr--) {
                if (wr) lu.writable_indexes = idx; else lu.readonly_indexes = idx + q0;
                for (uint32_t a = 0U; a < n; a++) if (look[a] && writable(&tx, a) == wr) { memcpy(table[q0], kept_keys[a], 32U); idx[q0] = (uint8_t)q0; q0++; at[a] = (uint8_t)k0++; if (wr) lu.writable_count++; else lu.readonly_count++; }
            }
            v0_ix = (TrjittSimCompiledIx *)malloc((size_t)m * sizeof(*v0_ix) + 1U);
            uint8_t *q = v0_refs = (uint8_t *)malloc(n_ref + 1U);
            for (uint32_t k = 0U; k < m; k++) { v0_ix[k] = ix[k]; v0_ix[k].program_id_index = at[ix[k].program_id_index]; v0_ix[k].accounts = q; for (uint32_t e = 0U; e < ix[k].accounts_len; e++) *q++ = at[ix[k].accounts[e]]; }
            msg.instructions = v0_ix; msg.address_table_lookups = &lu; msg.address_table_lookups_len = 1U;
            if (!q0 || !snap || trjitt_sim_snapshot_add_alt(snap, lu.account_key, (const uint8_t (*)[32])table, q0) != 0) { printf("%s: no lookup table\n", name); return -1; }
            u->v0++;
        }
        if (!snap || trjitt_sim_snapshot_set_clock(snap, clock) != 0 || trjitt_sim_snapshot_seal(snap) != 0) { printf("%s: no snapshot\n", name); return -1; }
        const TrjittSimTx *path_tx = &tx;
        if (v0) {
            if (trjitt_sim_tx_resolve(snap, &msg, &whole, pos, NULL) != 0) { printf("%s: cannot be resolved\n", name); return -1; }
            for (uint32_t a = 0U; a < n; a++) rac[pos[at[a]]] = ac[a];
            path_tx = &whole;
        }
        TrjittSimWorker *wk = trjitt_sim_worker_new(snap);
        TrjittSimOptions oo = *o;
        oo.requested_accounts = (const uint8_t (*)[32])kept_keys; oo.requested_accounts_len = n;
        trjitt_sim_result_clear(&res);
        if (trjitt_sim_transaction(wk, &msg, &oo, &res) != 0) { printf("%s: engine\n", name); return -1; }
        if (low) {      /* the same again with one unit too few */
            tx.cu_limit = msg.cu_limit = whole.cu_limit = (uint32_t)res.units_consumed - 1U;
            trjitt_sim_result_clear(&res);
            if (trjitt_sim_transaction(wk, &msg, &oo, &res) != 0) return -1;
        }
        if (w == 0U) units = res.units_consumed;
        TrjittPathOutcome out;
        int h = path_run(ps, path_tx, rac, clock, &out);
        if (low) { u->low++; u->low_held += (uint64_t)h; }
        else if (spoof) { u->spoof++; u->spoof_held += (uint64_t)h; u->spoof_same += res.err.kind == TRJITT_SIM_OK; }
        else {
            const int ok = res.err.kind == TRJITT_SIM_OK;
            if (w) { u->runs++; u->ok += (uint64_t)ok; u->held += (uint64_t)h; u->held_ok += (uint64_t)(h && ok); }
            if (!h) {
                const int64_t id = trjitt_path_record(ps, snap, path_tx, rac);
                if (id < 0) u->bails[(-id) & 127]++;
                else {
                    u->recorded++;
                    trjitt_path_publish(ps, (uint32_t)id, 0U);
                    h = path_run(ps, path_tx, rac, clock, &out);
                    if (!h) { u->bad++; printf("%s user %u: the path just recorded does not hold\n", name, w); }
                }
            }
        }
        if (env_u("PATHS_SPIN", 0U) && !low && !spoof && (w == 1U || w == 2U)) {
            static Kept2 two[2];
            static uint32_t have;
            if (w == 1U) have = 0U;
            if (h) { keep2(&two[w - 1U], path_tx, rac, cp, data); have++; }
            if (w == 2U && have == 2U) in_turn(ps, two, clock, env_u("PATHS_SPIN", 0U));
        }
        const char *what = NULL;
        if (h && (out.err.kind != res.err.kind || out.err.ix_index != res.err.ix_index || out.err.custom_code != res.err.custom_code)) what = "outcome";
        else if (h && out.units_consumed != res.units_consumed) what = "compute units";
        for (uint32_t a = 0U; h && a < n; a++) {
            const TrjittSimAccountPost *pa = &res.post_accounts[a];
            const uint64_t lam = pa->exists ? pa->lamports : 0ULL;
            if (memcmp(cp[a], &lam, 8U) != 0 || (lam && (pa->data_len != ac[a].data_len || (pa->data_len && memcmp(cp[a] + 8, pa->data, (size_t)pa->data_len) != 0)))) what = "an account";
        }
        if (what) { u->bad++; printf("%s user %u: %s differs (error %u/%u, %" PRIu64 " units; executed %u/%u, %" PRIu64 ")\n", name, w, what, out.err.kind, out.err.ix_index, out.units_consumed, res.err.kind, res.err.ix_index, res.units_consumed); }
        trjitt_sim_tx_resolve_free(&whole);
        trjitt_sim_worker_free(wk); trjitt_sim_snapshot_free(snap);
        for (uint32_t a = 0U; a < n; a++) { free(data[a]); free(cp[a]); }
        for (uint32_t k = 0U; k < n_ixd; k++) free(ixd[k]);
        free(ix); free(refs); free(v0_ix); free(v0_refs);
    }
    u->all_held += u->held - before == users - 1U;
    return 0;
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
    const uint32_t users = env_u("PATHS_USERS", 0U);
    static UserStats us;
    for (int f = 3; f < argc; f++) {
        TrjittSimLoadedFixture fix;
        if (trjitt_sim_load_live_fixture(argv[f], argv[1], LEAN_SVM_MODE_QUICK, &fix) != 0) { printf("cannot load %s\n", argv[f]); return 2; }
        if (!ps || fix.default_cu_limit != cu_limit) {
            o.default_cu_limit = cu_limit = fix.default_cu_limit;       /* an option: fixed for the life of a store */
            if (ps) { add_stats(&s, ps); trjitt_path_store_free(ps); }
            ps = shared ? shared_store(&o) : trjitt_path_store_new(&o, 0U, 0U);
            if ((env_u("PATHS_MEMO", 0U) && env_u("PATHS_MEMO", 0U) != 4U) || spin) trjitt_path_store_unproved_memos(ps);
            if (!ps) { printf("no store\n"); return 2; }
        }
        const uint32_t n = fix.tx.static_accounts_len;
        TrjittSimClock clock;
        { uint8_t h[64]; FILE *x = fopen(argv[f], "rb"); if (!x || fread(h, 1, 64, x) != 64U) return 2; fclose(x); memcpy(&clock, h + 20, 40U); }
        if (users) {
            uint32_t limit = 0U, heap = 32768U, others = 0U;
            for (uint32_t k = 0U; k < fix.tx.instructions_len; k++) {
                const TrjittSimCompiledIx *c = &fix.tx.instructions[k];
                if (memcmp(fix.tx.static_accounts[c->program_id_index], CB, 4U) != 0) { others++; continue; }
                if (c->data_len >= 5U && c->data[0] == 2U) memcpy(&limit, c->data + 1, 4U);
                if (c->data_len >= 5U && c->data[0] == 1U) memcpy(&heap, c->data + 1, 4U);
            }
            if (!limit) limit = cu_limit ? cu_limit : 200000U * others;
            if (run_users(ps, &fix, &clock, st, argv[1], &o, users, limit, heap, &us, argv[f]) != 0) return 2;
            continue;
        }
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
            mem_is(&ac[a], (uint8_t *)calloc(1U, 8U + (size_t)v.data_len + 8U));
            memcpy(MEM(ac[a]), &v.lamports, 8U);
            if (v.data_len) memcpy(MEM(ac[a]) + 8, v.data, (size_t)v.data_len);
            ac[a].owner = owners[a]; ac[a].data_len = v.data_len; ac[a].executable = v.executable;
            if (v.executable) ac[a].program = prog_of(st, argv[1], keys[a]);
            for (uint32_t k = 0U; k < tx.instructions_len; k++) if (ix[k].program_id_index == a) ac[a].program = prog_of(st, argv[1], keys[a]);
            cp[a] = ac[a];
            was[a] = (uint8_t *)malloc(8U + (size_t)v.data_len + 8U);
            mem_is(&cp[a], (uint8_t *)malloc(8U + (size_t)v.data_len + 8U));
        }
        for (uint32_t r = 0U; r < rounds; r++) {
            int changed = 0;
            if (r) { clock.slot += rnd() % 3U; clock.unix_timestamp += (int64_t)(rnd() % 2U); }
            if (r > 1U && rnd() % 100U < mutate) {
                changed = 1;
                for (uint32_t a = 0U; a < n; a++) memcpy(was[a], MEM(ac[a]), 8U + (size_t)ac[a].data_len);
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
                        MEM(ac[a])[8U + at] ^= (uint8_t)(1U << (rnd() % 8U));
                        break;
                    }
                    case 6: {
                        const uint32_t a = (uint32_t)(rnd() % n);
                        uint64_t l;
                        memcpy(&l, MEM(ac[a]), 8U);
                        if (ac[a].program || ac[a].executable || !l) break;
                        l += rnd() % 1000000U;
                        memcpy(MEM(ac[a]), &l, 8U);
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
                up[a] = (TrjittSimAccountUpdate){ .pubkey = keys[a], .owner = owners[a], .data = MEM(ac[a]) + 8, .data_len = ac[a].data_len, .rent_epoch = UINT64_MAX, .executable = ac[a].executable };
                memcpy(&up[a].lamports, MEM(ac[a]), 8U);
                memcpy(MEM(cp[a]), MEM(ac[a]), 8U + (size_t)ac[a].data_len);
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
            int h = path_run(ps, &tx, cp, &clock, &out);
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
                    h = path_run(ps, &tx, cp, &clock, &out);
                    if (!h && shared) { trjitt_path_drop(ps, (uint32_t)id); uncovered++; }     /* a callee did what its native code leaves to an interpreter */
                    else if (!h || out.path != (uint32_t)id) { bad++; printf("%s run %u: the path just recorded does not hold\n", argv[f], r); }
                }
            }
            if (h && brk) MEM(cp[0])[0] ^= 1U;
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
                    memcpy(MEM(ac[a]), &lam, 8U);
                    if (pa->data_len) memcpy(MEM(ac[a]) + 8, pa->data, (size_t)pa->data_len);
                }
                if (h && memcmp(MEM(cp[a]), MEM(ac[a]), 8U + (size_t)ac[a].data_len) != 0) what = "an account";
            }
            if (what) { bad++; if (bad < 20U) printf("%s run %u%s%s: %s differs (path %u; %" PRIu64 " units, executed %" PRIu64 "; error %u, executed %u)\n", argv[f], r, changed ? ", changed" : "", is_new ? ", just recorded" : "", what, out.path, out.units_consumed, res.units_consumed, out.err.kind, res.err.kind); }
            trjitt_sim_worker_free(wk);
            trjitt_sim_snapshot_free(snap);
            if (changed) {
                for (uint32_t a = 0U; a < n; a++) memcpy(MEM(ac[a]), was[a], 8U + (size_t)ac[a].data_len);
                memcpy(keys, was_keys, (size_t)n * 32U);
                if (host) tx.cu_limit = own_limit;
                for (uint32_t k = 0U; k < tx.instructions_len; k++) { memcpy((uint8_t *)(uintptr_t)ix[k].data, was_ix[k], ix[k].data_len); free(was_ix[k]); }
            } else if (shape_changed) break;
        }
        if (spin) {
            TrjittPathOutcome out;
            uint64_t ok = 0ULL, sum = 0ULL;
            for (uint32_t a = 0U; a < n; a++) memcpy(MEM(cp[a]), MEM(ac[a]), 8U + (size_t)ac[a].data_len);
            static void *mem;
            if (!mem && posix_memalign(&mem, 64U, trjitt_path_memo_footprint(64U)) != 0) return 2;
            TrjittPathStamp stamps[TRJITT_SIM_MAX_TX_ACCOUNTS];
            for (uint32_t a = 0U; a < n; a++) stamps[a] = (TrjittPathStamp){ 1ULL + a, 0ULL };
            uint64_t best[3] = { UINT64_MAX, UINT64_MAX, UINT64_MAX };
            /* in turn, the best of many short stretches: other work on the machine only ever adds */
            for (uint32_t q = 0U; q < 60U; q++) {
                const uint32_t k = q % 3U;
                TrjittPathMemo *m = k ? trjitt_path_memo_init(mem, trjitt_path_memo_footprint(64U)) : NULL;
                for (uint32_t a = 0U; a < n; a++) { memcpy(MEM(cp[a]), MEM(ac[a]), 8U + (size_t)ac[a].data_len); stamps[a].dirty = 0ULL; }
                (void)trjitt_path_run_memo(ps, &tx, cp, k == 2U ? stamps : NULL, &clock, m, &out);
                const uint64_t t0 = now_ns();
                for (uint32_t i = 0U; i < spin / 60U; i++) { ok += (uint64_t)trjitt_path_run_memo(ps, &tx, cp, k == 2U ? stamps : NULL, &clock, m, &out); sum += out.units_consumed; }
                const uint64_t t = now_ns() - t0;
                if (t < best[k]) best[k] = t;
            }
            const double per = 1.0 / (double)(spin / 60U);
            printf("%u runs in a row, %" PRIu64 " on a path: %.0f ns each, %.0f with a memo, %.0f with stamps\n", spin / 60U * 60U, ok, (double)best[0] * per, (double)best[1] * per, (double)best[2] * per);
        }
        /* the store's paths name this fixture's programs: it stays */
    }
    add_stats(&s, ps);
    bad += memo_verdict(); us.bad += memo_mode ? memo_bad : 0ULL;
    if (users) {
        printf("%" PRIu64 " transactions, each from %u users: %" PRIu64 " runs by another user than the first (%" PRIu64 " succeed), %" PRIu64 " on a kept path (%" PRIu64 " succeed); %" PRIu64 " paths recorded, all of %" PRIu64 " transactions' users on them; %" PRIu64 " derived addresses, %" PRIu64 " v0 messages",
               us.fixtures, users, us.runs, us.ok, us.held, us.held_ok, us.recorded, us.all_held, us.derived, us.v0);
        for (uint32_t k = 0U; k < 128U; k++) if (us.bails[k]) printf("; reason %u: %" PRIu64, k, us.bails[k]);
        printf("\none unit too few: %" PRIu64 " runs, %" PRIu64 " on a path. An address of a lower bump: %" PRIu64 " runs, %" PRIu64 " succeed, %" PRIu64 " on a path\n", us.low, us.low_held, us.spoof, us.spoof_same, us.spoof_held);
        printf("%" PRIu64 " paths certified by Lean, %" PRIu64 " refused\n%s\n", s.n_recorded, s.n_unproved, us.bad ? "FAILED" : "0 differences");
        return us.bad != 0ULL;
    }
    printf("%" PRIu64 " runs, %" PRIu64 " on a kept path (%" PRIu64 " after changes, %" PRIu64 " that fail), %" PRIu64 " paths recorded; %.2f us on a path, %.1f us in full; %.0f operations a tape, %" PRIu64 " windows, %.2f ms to record",
           runs, held, held_changed, failed_held, fresh, held ? (double)path_ns / 1e3 / (double)held : 0.0, (double)full_ns / 1e3 / (double)runs,
           s.n_recorded ? (double)s.ops / (double)s.n_recorded : 0.0, s.windows, s.n_recorded + s.n_given_up ? (double)s.record_ns / 1e6 / (double)(s.n_recorded + s.n_given_up) : 0.0);
    for (uint32_t k = 0U; k < 128U; k++) if (bails[k]) printf("; reason %u: %" PRIu64, k, bails[k]);
    printf("\n");
    printf("%" PRIu64 " paths certified by Lean, %" PRIu64 " refused, %.1f ms each\n", s.n_recorded, s.n_unproved,
           s.n_recorded + s.n_unproved ? (double)s.certify_ns / 1e6 / (double)(s.n_recorded + s.n_unproved) : 0.0);
    if (s.n_unproved > env_u("PATHS_UNPROVED", 0U)) { bad++; printf("too many refused\n"); }
    {
        printf("%u times paths of one structure were joined\n", joined);
        if (joined < env_u("PATHS_JOINED", 0U)) { bad++; printf("too few\n"); }
    }
    if (shared) {
        printf("%" PRIu64 " recorded paths dropped because native code does not cover them\n", uncovered);
        bad += shared_leaks() + (uncovered > fresh / 8U);
    }
    printf("%s\n", bad ? "FAILED" : "0 differences");
    return bad != 0ULL;
}
