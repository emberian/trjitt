/*
 * sim/bench_static_summary.c
 * Scheduler benchmark for the static contract summary (`trjitt_host_analyze_elf`,
 * include/trjitt_host.h) on an unmodified SPL Token image and one recorded entry shape of
 * its TransferChecked instruction (accounts: source, mint, destination, authority).
 *
 * The program is analyzed once for the shape. Its summary then drives two scheduling
 * decisions that an account-lock scheduler cannot make from the transaction alone:
 *
 *   A. Lock downgrade. N transfers between disjoint token accounts all name one mint, and
 *      every transaction declares the mint writable. Declared locks make the batch one
 *      chain. The summary's `never_writes_mask` has the mint's bit, so its write lock is
 *      treated as a read lock and the transfers run on T threads.
 *
 *   B. Sub-account lanes. N transfers pay into one token account D while N native lamport
 *      credits also target D. Every transaction write-locks D. The summary says the program
 *      neither reads D's lamports (`unobserved_lamports_mask`) nor writes outside data bytes
 *      [write_lo, write_hi), so the transfers and the credits run as two concurrent lanes
 *      on separate copies of D and are merged field-wise.
 *
 * Each parallel result is compared byte for byte with the serial execution in declared
 * order. Two controls check that the comparison can fail and that the guard is consulted:
 *
 *   C1. downgrading the SOURCE account (which the summary does not offer) on a batch that
 *       shares one source must produce a different final state;
 *   C2. a transaction whose shape differs from the analyzed one (different instruction
 *       length) is not covered: `shape_matches` rejects it and it keeps its declared locks.
 *
 * Build and run from the repository root:
 *   cc -std=c11 -O2 -Wall -Wextra -pthread -Iinclude sim/bench_static_summary.c \
 *      -L.lake/build/lib -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o bench_static_summary
 *   ./bench_static_summary <spl_token.so> <transfer_checked.shape> [transactions] [threads]
 *
 * The shape file is the `trjitt-analyze` input format (see Trjitt/Analysis/Cli.lean).
 */
#define _GNU_SOURCE
#include "lean_svm_jit.h"
#include "trjitt_host.h"

#include <inttypes.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define DIE(...) do { fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); exit(1); } while (0)

static uint64_t rd64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static void wr64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static uint64_t now_ns(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
}
static uint8_t *slurp(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb"); if (!f) DIE("cannot open %s", path);
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    uint8_t *b = malloc((size_t)n + 1);
    if (!b || fread(b, 1, (size_t)n, f) != (size_t)n) DIE("cannot read %s", path);
    fclose(f); *len = (size_t)n; return b;
}

/* Spread threads over the CPUs this process may use. Isolated cores have no load balancing,
   so without this every thread stays on the CPU that created it. */
static int g_cpus[256], g_ncpu;
static void cpus_init(void) {
#ifdef __linux__
    cpu_set_t set;
    if (sched_getaffinity(0, sizeof set, &set) == 0)
        for (int c = 0; c < CPU_SETSIZE && g_ncpu < 256; c++)
            if (CPU_ISSET(c, &set)) g_cpus[g_ncpu++] = c;
#else
    (void)g_cpus;
#endif
}
static void pin_thread(pthread_t th, unsigned idx) {
#ifdef __linux__
    if (g_ncpu == 0) return;
    cpu_set_t set; CPU_ZERO(&set); CPU_SET(g_cpus[idx % (unsigned)g_ncpu], &set);
    pthread_setaffinity_np(th, sizeof set, &set);
#else
    (void)th; (void)idx;
#endif
}

/* ---- entry shape ---- */
#define MAX_ACCTS 64
typedef struct {
    uint64_t regs[11], stack_len, heap_len, input_len;
    const uint8_t *input, *mask;
    uint32_t n;
    uint64_t hdr[MAX_ACCTS], dup[MAX_ACCTS], data_len[MAX_ACCTS];
    uint64_t ix_off, ix_len;
} Shape;

static Shape parse_shape(const uint8_t *b, size_t len) {
    Shape s; memset(&s, 0, sizeof s);
    if (len < 8 + 14 * 8 || memcmp(b, "TSHAPE01", 8) != 0) DIE("bad shape file");
    for (int i = 0; i < 11; i++) s.regs[i] = rd64(b + 8 + 8 * i);
    s.stack_len = rd64(b + 8 + 88); s.heap_len = rd64(b + 8 + 96); s.input_len = rd64(b + 8 + 104);
    const uint8_t *p = b + 8 + 112;
    s.input = p; s.mask = p + s.input_len;
    const uint8_t *t = p + 4 * s.input_len;
    s.n = (uint32_t)rd64(t); s.ix_off = rd64(t + 8); s.ix_len = rd64(t + 16);
    if (s.n > MAX_ACCTS) DIE("too many accounts");
    for (uint32_t i = 0; i < s.n; i++) {
        s.hdr[i] = rd64(t + 24 + 32 * i); s.dup[i] = rd64(t + 32 + 32 * i);
        s.data_len[i] = rd64(t + 40 + 32 * i);
    }
    return s;
}

/* ---- account store ----
 * A stored account is the per-call payload of its serialized record: key, owner and lamports
 * (record bytes [8, 80)) followed by the data bytes. */
#define REC_MAX (72 + 256)
typedef struct { uint8_t b[REC_MAX]; uint32_t data_len; } Account;
#define LAMPORTS(a) ((a)->b + 64)
#define DATA(a) ((a)->b + 72)

typedef struct {
    uint32_t acct[4];       /* store index of source, mint, destination, authority */
    uint8_t  writable[4];   /* declared write locks */
    uint64_t amount;
    uint32_t ix_len;        /* instruction length of this transaction */
    uint32_t native;        /* 1: native lamport credit of `amount` to acct[2] */
} Tx;

typedef struct {
    const LeanSvmCompiledProgram *prog;
    const Shape *sh;
    uint8_t *stack, *heap, *input;
} Worker;

static Worker worker_new(const LeanSvmCompiledProgram *prog, const Shape *sh) {
    Worker w = { prog, sh, calloc(1, sh->stack_len), calloc(1, sh->heap_len), malloc(sh->input_len) };
    if (!w.stack || !w.heap || !w.input) DIE("out of memory");
    /* The input image is serialized once; a transaction rewrites the account records and the
       amount, which are the only input bytes this instruction writes (`written_bytes`). */
    memcpy(w.input, sh->input, sh->input_len);
    for (uint64_t i = 0; i < sh->heap_len; i += 4096) w.heap[i] = 0;
    for (uint64_t i = 0; i < sh->stack_len; i += 4096) w.stack[i] = 0;
    return w;
}

/* Run one transaction against `store`. `wr[k]` says whether account k is written back. */
static int exec_tx(Worker *w, const Tx *tx, Account *store, const uint8_t wr[4]) {
    const Shape *sh = w->sh;
    if (tx->native) {
        Account *d = &store[tx->acct[2]];
        wr64(LAMPORTS(d), rd64(LAMPORTS(d)) + tx->amount);
        return 0;
    }
    for (int k = 0; k < 4; k++) {
        const Account *a = &store[tx->acct[k]];
        memcpy(w->input + sh->hdr[k] + 8, a->b, 72);
        memcpy(w->input + sh->hdr[k] + 88, DATA(a), a->data_len);
    }
    wr64(w->input + sh->ix_off + 1, tx->amount);
    memset(w->stack, 0, sh->stack_len < 16384 ? sh->stack_len : 16384);
    TrjittNativeCtx ctx; memset(&ctx, 0, sizeof ctx);
    memcpy(ctx.regs, sh->regs, sizeof ctx.regs);
    ctx.cu = 200000;
    ctx.stack_ptr = ctx.stack_wptr = w->stack; ctx.stack_len = ctx.stack_wlen = sh->stack_len;
    ctx.heap_ptr = ctx.heap_wptr = w->heap; ctx.heap_len = ctx.heap_wlen = sh->heap_len;
    ctx.input_ptr = ctx.input_wptr = w->input; ctx.input_len = ctx.input_wlen = sh->input_len;
    int64_t rc = trjitt_host_exec_program(w->prog, &ctx);
    if (rc != 0 || ctx.regs[0] != 0) return 1;
    for (int k = 0; k < 4; k++) {
        if (!wr[k]) continue;
        Account *a = &store[tx->acct[k]];
        memcpy(a->b, w->input + sh->hdr[k] + 8, 72);
        memcpy(DATA(a), w->input + sh->hdr[k] + 88, a->data_len);
    }
    return 0;
}

/* ---- the guard: does a transaction have the analyzed shape? ---- */
/* SPL Token account: `is_native` is a COption<u64> at data offset 109; its 4-byte tag is 0 for
 * an ordinary (non-wrapped-SOL) token account. The refined shape pins it. */
#define IS_NATIVE_OFF 109U
#define IS_NATIVE_LEN 4U

static int shape_matches(const Shape *sh, const Tx *tx, const Account *store) {
    if (tx->native || tx->ix_len != sh->ix_len) return 0;
    for (int k = 0; k < 4; k++)
        if (store[tx->acct[k]].data_len != sh->data_len[k]) return 0;
    /* bytes the refined shape fixes beyond the layout: both token accounts are not native */
    for (int k = 0; k < 4; k += 2)
        if (memcmp(DATA(&store[tx->acct[k]]) + IS_NATIVE_OFF,
                   sh->input + sh->hdr[k] + 88 + IS_NATIVE_OFF, IS_NATIVE_LEN) != 0) return 0;
    return 1;
}

/* Effective write locks: declared locks, minus accounts the summary proves never written. */
static void effective_locks(const Shape *sh, const trjitt_contract_summary_t *sum, const Tx *tx,
                            const Account *store, int use_summary, uint8_t out[4]) {
    int covered = use_summary && sum->certified && shape_matches(sh, tx, store);
    for (int k = 0; k < 4; k++)
        out[k] = tx->writable[k] && !(covered && ((sum->never_writes_mask >> k) & 1));
}

/* ---- conflict components by union-find over write-locked accounts ---- */
static uint32_t uf_find(uint32_t *p, uint32_t x) { while (p[x] != x) { p[x] = p[p[x]]; x = p[x]; } return x; }

typedef struct {
    Worker w; const Tx *txs; const uint8_t (*locks)[4]; Account *store;
    const uint32_t *order; uint32_t begin, end; int failed;
} Job;
static void *job_main(void *arg) {
    Job *j = arg;
    for (uint32_t i = j->begin; i < j->end; i++) {
        uint32_t t = j->order[i];
        j->failed |= exec_tx(&j->w, &j->txs[t], j->store, j->locks[t]);
    }
    return NULL;
}

/* Execute `txs` under `locks`: transactions in one conflict component keep their order and one
 * thread; components are spread over `threads` threads. Returns the wall time. */
static uint64_t run_batch(const LeanSvmCompiledProgram *prog, const Shape *sh, const Tx *txs,
                          uint32_t n, const uint8_t (*locks)[4], Account *store, uint32_t n_acct,
                          uint32_t threads, uint32_t *components, int *failed) {
    /* Two transactions conflict when both touch an account that some transaction of the batch
       write-locks. Accounts nobody writes impose no order. */
    uint32_t *parent = malloc(n * sizeof *parent), *last = malloc(n_acct * sizeof *last);
    uint8_t *has_writer = calloc(n_acct, 1);
    for (uint32_t i = 0; i < n; i++) parent[i] = i;
    for (uint32_t a = 0; a < n_acct; a++) last[a] = UINT32_MAX;
    for (uint32_t i = 0; i < n; i++)
        for (int k = 0; k < 4; k++)
            if (locks[i][k] && !(txs[i].native && k != 2)) has_writer[txs[i].acct[k]] = 1;
    for (uint32_t i = 0; i < n; i++)
        for (int k = 0; k < 4; k++) {
            uint32_t a = txs[i].acct[k];
            if ((txs[i].native && k != 2) || !has_writer[a]) continue;
            if (last[a] != UINT32_MAX) parent[uf_find(parent, i)] = uf_find(parent, last[a]);
            last[a] = i;
        }
    /* order transactions by component, stable inside a component */
    uint32_t *comp_id = malloc(n * sizeof *comp_id), *order = malloc(n * sizeof *order);
    uint32_t ncomp = 0, *root_to = malloc(n * sizeof *root_to);
    for (uint32_t i = 0; i < n; i++) root_to[i] = UINT32_MAX;
    for (uint32_t i = 0; i < n; i++) {
        uint32_t r = uf_find(parent, i);
        if (root_to[r] == UINT32_MAX) root_to[r] = ncomp++;
        comp_id[i] = root_to[r];
    }
    uint32_t *count = calloc(ncomp + 1, sizeof *count);
    for (uint32_t i = 0; i < n; i++) count[comp_id[i] + 1]++;
    for (uint32_t c = 0; c < ncomp; c++) count[c + 1] += count[c];
    uint32_t *fill = malloc((ncomp + 1) * sizeof *fill);
    memcpy(fill, count, (ncomp + 1) * sizeof *fill);
    for (uint32_t i = 0; i < n; i++) order[fill[comp_id[i]]++] = i;
    *components = ncomp;

    uint32_t nthr = threads < ncomp ? threads : ncomp; if (nthr == 0) nthr = 1;
    Job *jobs = calloc(nthr, sizeof *jobs); pthread_t *th = calloc(nthr, sizeof *th);
    uint32_t c0 = 0;
    for (uint32_t t = 0; t < nthr; t++) {
        uint32_t c1 = (uint32_t)(((uint64_t)ncomp * (t + 1)) / nthr);
        jobs[t] = (Job){ worker_new(prog, sh), txs, locks, store, order, count[c0], count[c1], 0 };
        c0 = c1;
    }
    uint64_t t0 = now_ns();
    pin_thread(pthread_self(), 0);
    for (uint32_t t = 1; t < nthr; t++) {
        pthread_create(&th[t], NULL, job_main, &jobs[t]);
        pin_thread(th[t], t);
    }
    job_main(&jobs[0]);
    for (uint32_t t = 1; t < nthr; t++) pthread_join(th[t], NULL);
    uint64_t dt = now_ns() - t0;
    *failed = 0;
    for (uint32_t t = 0; t < nthr; t++) {
        *failed |= jobs[t].failed;
        free(jobs[t].w.stack); free(jobs[t].w.heap); free(jobs[t].w.input);
    }
    free(parent); free(last); free(has_writer); free(comp_id); free(order);
    free(root_to); free(count); free(fill); free(jobs); free(th);
    return dt;
}

static Account account_from_shape(const Shape *sh, int k) {
    Account a; memset(&a, 0, sizeof a);
    if (sh->data_len[k] > 256) DIE("account data too large for this benchmark");
    a.data_len = (uint32_t)sh->data_len[k];
    memcpy(a.b, sh->input + sh->hdr[k] + 8, 72);
    memcpy(DATA(&a), sh->input + sh->hdr[k] + 88, a.data_len);
    return a;
}

int main(int argc, char **argv) {
    if (argc < 3) DIE("usage: %s <spl_token.so> <transfer_checked.shape> [transactions] [threads]", argv[0]);
    uint32_t n = argc > 3 ? (uint32_t)strtoul(argv[3], NULL, 10) : 4096;
    uint32_t threads = argc > 4 ? (uint32_t)strtoul(argv[4], NULL, 10) : 8;
    cpus_init();
    size_t elf_len, shape_len;
    uint8_t *elf = slurp(argv[1], &elf_len), *shape_bytes = slurp(argv[2], &shape_len);
    Shape sh = parse_shape(shape_bytes, shape_len);
    if (sh.n != 4 || sh.ix_len < 9 || sh.input[sh.ix_off] != 12)
        DIE("expected a 4-account TransferChecked shape (instruction tag 12)");
    for (int k = 0; k < 4; k++) if (sh.dup[k] != 0xFF) DIE("duplicate accounts are not supported here");
    /* The benchmark's token accounts are ordinary ones: clear `is_native` (tag and value) in
       the template if the recorded accounts were wrapped SOL. */
    uint8_t *tin = malloc(sh.input_len);
    memcpy(tin, sh.input, sh.input_len);
    int was_native = 0;
    for (int k = 0; k < 4; k += 2) {
        for (uint32_t b = 0; b < 12; b++) {
            was_native |= tin[sh.hdr[k] + 88 + IS_NATIVE_OFF + b] != 0;
            tin[sh.hdr[k] + 88 + IS_NATIVE_OFF + b] = 0;
        }
    }
    sh.input = tin;
    printf("template: %u accounts, input %" PRIu64 " bytes, %d usable CPUs%s\n", sh.n, sh.input_len, g_ncpu,
           was_native ? " (recorded token accounts were wrapped SOL; is_native cleared)" : "");

    LeanSvmCompiledProgram *prog = NULL;
    if (lean_svm_jit_compile_program(elf, elf_len, &prog) != 0 || !prog) DIE("compile failed");

    /* ---- analyze once ---- */
    TrjittNativeCtx tctx; memset(&tctx, 0, sizeof tctx);
    memcpy(tctx.regs, sh.regs, sizeof tctx.regs);
    tctx.stack_len = sh.stack_len; tctx.heap_len = sh.heap_len;
    tctx.input_ptr = (uint8_t *)sh.input; tctx.input_len = sh.input_len;
    trjitt_account_slot_t slots[4];
    for (int k = 0; k < 4; k++) slots[k] = (trjitt_account_slot_t){ sh.hdr[k], sh.data_len[k] };
    /* Two shapes: the recorded one (every account data byte varies per call), and a refined
       one that additionally fixes `is_native = None` on the two token accounts, which rules
       out the wrapped-SOL path that moves lamports. The guard checks the same bytes. */
    if (sh.data_len[0] != 165 || sh.data_len[2] != 165) DIE("expected 165-byte token accounts");
    uint8_t *mask2 = malloc(sh.input_len);
    memcpy(mask2, sh.mask, sh.input_len);
    for (int k = 0; k < 4; k += 2)
        for (uint32_t b = 0; b < IS_NATIVE_LEN; b++) mask2[sh.hdr[k] + 88 + IS_NATIVE_OFF + b] = 0;
    trjitt_contract_summary_t sum0, sum;
    int64_t arc = trjitt_host_analyze_elf(elf, elf_len, &tctx, sh.mask, slots, 4, 0, &sum0);
    if (arc == 0) arc = trjitt_host_analyze_elf(elf, elf_len, &tctx, mask2, slots, 4, 0, &sum);
    if (arc != 0) DIE("trjitt_host_analyze_elf failed: %" PRId64, arc);
    const trjitt_contract_summary_t *both[2] = { &sum0, &sum };
    for (int v = 0; v < 2; v++) {
        const trjitt_contract_summary_t *q = both[v];
        printf("%s: certified=%u max_cu=%" PRIu64 " never_writes=0x%" PRIx64
               " unobserved_lamports=0x%" PRIx64 " unobserved_spl_amount=0x%" PRIx64
               " read_bytes=%" PRIu64 " written_bytes=%" PRIu64 " steps=%" PRIu64
               " forks=%" PRIu64 " analysis=%.1f us\n",
               v == 0 ? "recorded shape" : "refined shape (is_native = None)", q->certified,
               q->max_cu, q->never_writes_mask, q->unobserved_lamports_mask,
               q->unobserved_spl_amount_mask, q->read_bytes, q->written_bytes, q->steps, q->forks,
               q->analysis_ns / 1e3);
    }
    for (int k = 0; k < 4; k++)
        printf("  account %d: data_len=%" PRIu64 " write span [%u, %u)\n", k, sh.data_len[k],
               sum.write_lo[k], sum.write_hi[k]);
    if (!sum.certified) DIE("the shape is not certified (refusal %u/%u at pc %" PRIu64 ")",
                            sum.refusal_kind, sum.refusal_why, sum.refusal_pc);
    uint64_t q0 = now_ns(); volatile uint64_t acc = 0;
    for (int i = 0; i < 10000000; i++) acc += (sum.never_writes_mask >> (i & 3)) & 1;
    printf("summary query: %.2f ns\n", (now_ns() - q0) / 1e7);

    int ok = 1;
    /* ================= A. lock downgrade on a falsely write-locked mint ================= */
    {
        uint32_t n_acct = 2 * n + 2;
        Account *base = malloc(n_acct * sizeof *base);
        for (uint32_t j = 0; j < n; j++) { base[2 * j] = account_from_shape(&sh, 0); base[2 * j + 1] = account_from_shape(&sh, 2); }
        base[2 * n] = account_from_shape(&sh, 1); base[2 * n + 1] = account_from_shape(&sh, 3);
        Tx *txs = calloc(n, sizeof *txs);
        for (uint32_t j = 0; j < n; j++)
            txs[j] = (Tx){ { 2 * j, 2 * n, 2 * j + 1, 2 * n + 1 }, { 1, 1, 1, 0 }, 1, (uint32_t)sh.ix_len, 0 };
        uint8_t (*decl)[4] = malloc(n * sizeof *decl), (*down)[4] = malloc(n * sizeof *down);
        for (uint32_t j = 0; j < n; j++) {
            effective_locks(&sh, &sum, &txs[j], base, 0, decl[j]);
            effective_locks(&sh, &sum, &txs[j], base, 1, down[j]);
        }
        size_t bytes = n_acct * sizeof *base;
        Account *s_decl = malloc(bytes), *s_down = malloc(bytes), *s_warm = malloc(bytes);
        memcpy(s_decl, base, bytes); memcpy(s_down, base, bytes); memcpy(s_warm, base, bytes);
        uint32_t c_decl = 0, c_down = 0, c_w; int f1 = 0, f2 = 0, fw;
        run_batch(prog, &sh, txs, n, (const uint8_t (*)[4])down, s_warm, n_acct, threads, &c_w, &fw);
        /* best of 7 interleaved rounds, each from the batch-start accounts */
        uint64_t t_decl = UINT64_MAX, t_down = UINT64_MAX;
        for (int round = 0; round < 7; round++) {
            int fa, fb;
            memcpy(s_decl, base, bytes); memcpy(s_down, base, bytes);
            uint64_t a = run_batch(prog, &sh, txs, n, (const uint8_t (*)[4])decl, s_decl, n_acct, threads, &c_decl, &fa);
            uint64_t b = run_batch(prog, &sh, txs, n, (const uint8_t (*)[4])down, s_down, n_acct, threads, &c_down, &fb);
            if (a < t_decl) t_decl = a;
            if (b < t_down) t_down = b;
            f1 |= fa; f2 |= fb;
        }
        int same = memcmp(s_decl, s_down, bytes) == 0;
        int moved = rd64(DATA(&s_decl[0]) + 64) + 1 == rd64(DATA(&base[0]) + 64) &&
                    rd64(DATA(&s_decl[1]) + 64) == rd64(DATA(&base[1]) + 64) + 1;
        printf("A lock downgrade: %u transfers, %u threads\n"
               "  declared locks:   %u component(s), %.3f ms (%.0f ns/tx)\n"
               "  summary locks:    %u component(s), %.3f ms (%.0f ns/tx), speedup %.2fx\n"
               "  final accounts identical: %s; balances moved: %s; failures: %d\n",
               n, threads, c_decl, t_decl / 1e6, (double)t_decl / n, c_down, t_down / 1e6,
               (double)t_down / n, (double)t_decl / (double)t_down, same ? "yes" : "NO",
               moved ? "yes" : "NO", f1 | f2);
        ok &= same && moved && !(f1 | f2) && c_decl == 1 && c_down == n;

        /* C2: a transaction of another shape keeps its declared locks */
        Tx other = txs[0]; other.ix_len = (uint32_t)sh.ix_len + 1;
        uint8_t lk[4]; effective_locks(&sh, &sum, &other, base, 1, lk);
        printf("  control C2 (different instruction length): covered=%d, mint lock kept=%d\n",
               shape_matches(&sh, &other, base), lk[1]);
        ok &= !shape_matches(&sh, &other, base) && lk[1] == 1;

        /* C1: an unjustified downgrade of a shared SOURCE account must be visible */
        uint32_t m = n < 256 ? n : 256;
        Tx *shared = calloc(m, sizeof *shared);
        for (uint32_t j = 0; j < m; j++)
            shared[j] = (Tx){ { 0, 2 * n, 2 * j + 1, 2 * n + 1 }, { 1, 1, 1, 0 }, 1, (uint32_t)sh.ix_len, 0 };
        uint8_t (*good)[4] = malloc(m * sizeof *good), (*bad)[4] = malloc(m * sizeof *bad);
        for (uint32_t j = 0; j < m; j++) {
            effective_locks(&sh, &sum, &shared[j], base, 1, good[j]);
            memcpy(bad[j], good[j], 4); bad[j][0] = 0;
        }
        Account *s_good = malloc(bytes), *s_bad = malloc(bytes);
        memcpy(s_good, base, bytes); memcpy(s_bad, base, bytes);
        uint32_t cg, cb; int fg, fb;
        run_batch(prog, &sh, shared, m, (const uint8_t (*)[4])good, s_good, n_acct, threads, &cg, &fg);
        run_batch(prog, &sh, shared, m, (const uint8_t (*)[4])bad, s_bad, n_acct, threads, &cb, &fb);
        int differs = memcmp(s_good, s_bad, bytes) != 0;
        printf("  control C1 (source downgraded without a certificate, %u transfers from one source):"
               " summary offers it: %s; result differs from the sound schedule: %s\n",
               m, ((sum.never_writes_mask >> 0) & 1) ? "YES" : "no", differs ? "yes" : "NO");
        ok &= differs && !((sum.never_writes_mask >> 0) & 1) && cg == 1;
    }

    /* ================= B. sub-account lanes from unobserved lamports ================= */
    {
        int lam_unobserved = (sum.unobserved_lamports_mask >> 2) & 1;
        uint32_t lo = sum.write_lo[2], hi = sum.write_hi[2];
        uint32_t n_acct = n + 3;                 /* n sources, D, mint, authority */
        uint32_t D = n, MINT = n + 1, AUTH = n + 2;
        Account *base = malloc(n_acct * sizeof *base);
        for (uint32_t j = 0; j < n; j++) base[j] = account_from_shape(&sh, 0);
        base[D] = account_from_shape(&sh, 2); base[MINT] = account_from_shape(&sh, 1);
        base[AUTH] = account_from_shape(&sh, 3);
        Tx *txs = calloc(2 * n, sizeof *txs);
        for (uint32_t j = 0; j < n; j++) {
            txs[2 * j] = (Tx){ { j, MINT, D, AUTH }, { 1, 0, 1, 0 }, 1, (uint32_t)sh.ix_len, 0 };
            txs[2 * j + 1] = (Tx){ { 0, 0, D, 0 }, { 0, 0, 1, 0 }, 5000 + j, 0, 1 };
        }
        size_t bytes = n_acct * sizeof *base;
        Account *serial = malloc(bytes), *lane_vm = malloc(bytes), *lane_native = malloc(bytes);
        memcpy(serial, base, bytes); memcpy(lane_vm, base, bytes); memcpy(lane_native, base, bytes);
        uint8_t wr[4] = { 1, 0, 1, 0 };
        Worker w = worker_new(prog, &sh);
        uint64_t t0 = now_ns(); int fail = 0;
        for (uint32_t i = 0; i < 2 * n; i++) fail |= exec_tx(&w, &txs[i], serial, wr);
        uint64_t t_serial = now_ns() - t0;
        printf("B sub-account lanes: %u transfers into one account + %u lamport credits to it\n"
               "  summary: lamports of the destination unobserved: %s; data write span [%u, %u)\n",
               n, n, lam_unobserved ? "yes" : "no", lo, hi);
        if (lam_unobserved && hi <= sh.data_len[2]) {
            /* lane 1: transfers (VM); lane 2: credits (native); both from the batch-start D */
            Tx *vm = calloc(n, sizeof *vm), *nat = calloc(n, sizeof *nat);
            for (uint32_t j = 0; j < n; j++) { vm[j] = txs[2 * j]; nat[j] = txs[2 * j + 1]; }
            uint8_t (*lk)[4] = malloc(n * sizeof *lk);
            for (uint32_t j = 0; j < n; j++) memcpy(lk[j], wr, 4);
            uint32_t *order = malloc(n * sizeof *order);
            for (uint32_t j = 0; j < n; j++) order[j] = j;
            Job j1 = { worker_new(prog, &sh), vm, (const uint8_t (*)[4])lk, lane_vm, order, 0, n, 0 };
            Job j2 = { worker_new(prog, &sh), nat, (const uint8_t (*)[4])lk, lane_native, order, 0, n, 0 };
            pthread_t th;
            uint64_t t1 = now_ns();
            pthread_create(&th, NULL, job_main, &j2);
            pin_thread(th, 1);
            job_main(&j1);
            pthread_join(th, NULL);
            /* merge: lamports from the native lane, everything else from the VM lane */
            memcpy(LAMPORTS(&lane_vm[D]), LAMPORTS(&lane_native[D]), 8);
            uint64_t t_lanes = now_ns() - t1;
            int same = memcmp(serial, lane_vm, bytes) == 0;
            printf("  one chain (declared locks): %.3f ms; two lanes + merge: %.3f ms, speedup %.2fx\n"
                   "  final accounts identical: %s; failures: %d\n",
                   t_serial / 1e6, t_lanes / 1e6, (double)t_serial / (double)t_lanes,
                   same ? "yes" : "NO", fail | j1.failed | j2.failed);
            ok &= same && !(fail | j1.failed | j2.failed);
        } else {
            printf("  not offered by the summary: the batch keeps one chain\n");
            ok = 0;
        }
    }
    lean_svm_jit_free_program(prog);
    printf(ok ? "PASS\n" : "FAIL\n");
    return ok ? 0 : 1;
}
