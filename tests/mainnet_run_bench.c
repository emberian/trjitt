// SPDX-License-Identifier: Apache-2.0
/* mainnet_run_bench: what recorded mainnet calls cost inside compiled programs, on the machine it runs on.
 *   mainnet_run_bench ELF_DIR RUN_FILE...          (the run files of kind_run_replay)
 * All calls of all programs are run in one shuffled order, so programs take the instruction cache from each other as they do in a block. Every way of
 * compiling runs the same calls, pass by pass in turn. Memory is put back between calls outside of the clock. The result, the units and every byte of
 * the input region must be those of the first way, or the call counts as WRONG.
 *   MODES    quick,full,order,kinds,exact    (default quick,full,order). order: Full with the blocks laid out by a profile of every other run, measured on
 *            all. kinds: Full that makes synthesized traces for itself. exact: the interpreter of the formal semantics, one pass.
 *   OTHER    this program linked with another build of the library. Both run at the same time and take turns, pass by pass: on a busy machine nothing
 *            else can be compared. The other one's table comes second.
 *   REGIONS  0: the input is one region. 1: every account's data is an entry of a region table, as validators map it. (default 1; kinds and exact: 0)
 *   THREADS  that compile (default 6). PASSES (default 24), RUNS the most runs of one program (default 24), EACH=1 prints a line for each program.
 * Calls into other programs are answered by a stand-in that takes 1,000 units and changes nothing; calls that fail because of it are left out.
 * `program ns` leaves out the time in system calls other than the memory calls; the crossing itself is counted. Times are means over
 * the faster half of the passes of each call. On a Mac the instructions and cycles of the thread are printed too: the least of the passes, without those
 * of putting memory back. */
#define main kind_run_replay_main
#include "kind_run_replay.c"
#undef main
#include "elf_image.h"
#include <pthread.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <pthread/qos.h>
int thread_selfcounts(int type, void *buf, size_t nbytes);
static void counts(uint64_t c[2]) { c[0] = c[1] = 0U; (void)thread_selfcounts(1, c, 16U); }
#else
static void counts(uint64_t c[2]) { c[0] = c[1] = 0U; }
#endif

#if defined(__aarch64__)
static inline uint64_t tick(void) { uint64_t v; __asm__ volatile("isb\n mrs %0, cntvct_el0" : "=r"(v)); return v; }
static double tick_ns(void) { uint64_t f; __asm__ volatile("mrs %0, cntfrq_el0" : "=r"(f)); return 1e9 / (double)f; }
#else
static inline uint64_t tick(void) { return (uint64_t)now(); }
static double tick_ns(void) { return 1.0; }
#endif

enum { MODES = 5, QUICK = 0, FULL, ORDER, KINDS, EXACT };
static const char *const NAME[MODES] = { "quick", "full", "order", "kinds", "exact" };
typedef struct { uint8_t pid[32], *elf; uint64_t elf_len; LoadedProgram p; TrjittHostProgram *as[MODES]; TrjittBlockProfile *seen; char name[12]; int runs; double ns[MODES]; } Prog;
typedef struct { uint32_t at, len; } Span;
typedef struct {
    Prog *g; const Run *r; TrjittExtRegion *map; uint32_t n_map;
    Span *in, *st, *hp; uint32_t n_in, n_st, n_hp;       /* what a run writes */
    uint8_t *want; uint64_t r0; int64_t cu; uint32_t exit;
} Call;

static TrjittHostCtx hc; static uint64_t outside; static int split; static uint8_t *input;
static int64_t callback(TrjittNativeCtx *c) {
    const uint64_t t = tick();
    if (!c->fault_kind && (c->syscall_id == 0xa22b9c85U || c->syscall_id == 0xd7449092U)) {     /* a call into another program: it takes 1,000 units and does nothing */
        if (c->cu < 1000) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 0; }
        c->cu -= 1000; c->regs[0] = 0U; trjitt_host_regions_unchanged(c); outside += tick() - t; return 0;
    }
    if (split) { c->input_ptr = input; c->input_len = buf_len; }
    const int64_t r = answer(c);
    if (split) { c->input_ptr = NULL; c->input_len = 0U; }
    switch (c->syscall_id) { case 0x717cc4a3U: case 0x434371f8U: case 0x3770fb22U: case 0x5fdcde31U: break; default: outside += tick() - t; }
    return r;
}
static void put_back(const Call *k) {
    for (uint32_t i = 0; i < k->n_in; i++) memcpy(buf + k->in[i].at, k->r->in + k->in[i].at, k->in[i].len);
    for (uint32_t i = 0; i < k->n_st; i++) memset(stack + k->st[i].at, 0, k->st[i].len);
    for (uint32_t i = 0; i < k->n_hp; i++) memset(heap + k->hp[i].at, 0, k->hp[i].len);
}
static TrjittNativeCtx *context(const Call *k, int mapped, int leaf) {
    const Run *r = k->r; TrjittNativeCtx *c = &hc.native; heap_len = r->heap; memcpy(rent, r->rent, 24U); calls = 0;
    vm.level = 0; vm.lv[0].pid = r->pid; vm.ret_n = 0U;     /* return data names the program that set it */
    memset(&hc, 0, offsetof(TrjittNativeCtx, region_guess)); memset((char *)&hc + sizeof(TrjittNativeCtx), 0, sizeof(hc) - sizeof(TrjittNativeCtx));
    c->regs[1] = 0x400000000ULL; c->regs[2] = r->r2; c->regs[10] = 0x200001000ULL; c->cu = (int64_t)r->units;
    c->stack_ptr = c->stack_wptr = stack; c->stack_len = c->stack_wlen = STACK; c->heap_ptr = c->heap_wptr = heap; c->heap_len = c->heap_wlen = heap_len;
    c->rodata_ptr = k->g->p.rodata; c->rodata_len = k->g->p.rodata_len; c->rodata_vaddr = k->g->p.rodata_vaddr; c->syscall_trampoline = callback; split = mapped;
    if (mapped) { c->ext_regions_ptr = k->map; c->ext_regions_count = k->n_map; trjitt_host_guess_regions(c); (void)trjitt_host_enable_region_mem(&hc, 10U, 250U); }
    else { c->input_ptr = c->input_wptr = buf; c->input_len = c->input_wlen = r->n; if (leaf) (void)trjitt_host_enable_inline_mem_ctx(&hc); }
    return c;
}
/* The input is in a buffer of its own for each call: memory a call finds in the cache is what the calls before it left there. */
static void use(const Call *k, uint8_t *mine) { (void)k; buf = input = mine; }

static uint32_t spans(Span **out, const uint8_t *a, const uint8_t *b, uint64_t n) {
    uint32_t c = 0; Span *s = NULL; static const uint8_t zero[64];
    for (uint64_t i = 0; i < n; i += 64U) {
        const uint32_t l = (uint32_t)(n - i < 64U ? n - i : 64U);
        if (!memcmp(a + i, b ? b + i : zero, l)) continue;
        if (c && s[c - 1U].at + s[c - 1U].len == i) { s[c - 1U].len += l; continue; }
        s = realloc(s, (c + 1U) * sizeof(*s)); s[c++] = (Span){ (uint32_t)i, l };
    }
    *out = s; return c;
}
/* The pieces of the input a validator maps: what is in front of an account's data, the data with its room to grow, and so on. */
static void pieces(Call *k, uint8_t *base) {
    const uint8_t *in = k->r->in; uint64_t at = 8U, from = 0U; const uint64_t n = rd(in);
    k->map = calloc(2U * n + 1U, sizeof(*k->map)); k->n_map = 0U;
    #define PIECE(lo, hi) do { if ((hi) > (lo)) { k->map[k->n_map] = (TrjittExtRegion){ 0x400000000ULL + (lo), (hi) - (lo), base + (lo), TRJITT_EXT_REGION_WRITABLE, k->n_map }; k->n_map++; } } while (0)
    for (uint64_t i = 0; i < n; i++) {
        if (in[at] != 0xFFU) { at += 8U; continue; }
        const uint64_t dl = rd(in + at + 80U), d = at + 88U, e = d + dl + SLACK + (8U - dl % 8U) % 8U;
        PIECE(from, d); PIECE(d, e); from = e; at = e + 8U;
    }
    PIECE(from, k->r->n);
}
static void address(const uint8_t *k, char *out, size_t most) {
    static const char A[] = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"; uint8_t d[45] = {0}; int n = 0, z = 0;
    while (z < 32 && !k[z]) z++;
    for (int i = z; i < 32; i++) { uint32_t c = k[i]; for (int j = 0; j < n || c; j++) { if (j == n) n++; c += 256U * d[j]; d[j] = (uint8_t)(c % 58U); c /= 58U; } }
    size_t o = 0; for (int i = 0; i < z && o + 1U < most; i++) out[o++] = '1';
    for (int i = n; i-- > 0 && o + 1U < most;) out[o++] = A[d[i]];
    out[o] = 0;
}
/* Where a call stands when it has used `u` units. */
static uint64_t stands(Call *k, int64_t u) {
    TrjittNativeCtx *c = context(k, 0, 0); c->cu = u; (void)trjitt_host_exec(k->g->as[FULL], c);
    memcpy(buf, k->r->in, k->r->n); memset(stack, 0, STACK); memset(heap, 0, k->r->heap);     /* a run cut short leaves what a whole run would have put back itself */
    return c->exit_code == TRJITT_HOST_EXIT_OOC ? c->halt_pc : UINT64_MAX;
}
static int64_t target(const uint8_t *i) { int16_t o; memcpy(&o, i + 2, 2U); return o; }
static int64_t wide(const uint8_t *i) { int32_t o; memcpy(&o, i + 4, 4U); return o; }
/* The blocks a call enters. With a budget of u units it stops in front of the instruction it cannot pay for. From there to the next jump or call the way is
 * known, and what a system call takes is found by halving. */
static void trace(Call *k) {
    const uint8_t *t = k->g->p.text; const uint64_t slots = k->g->p.text_len / 8U; uint8_t *lead = calloc(slots + 1U, 1U); uint32_t *s = malloc(4U * (slots + 1U)), n = 0;
    for (uint64_t i = 0; i < slots; i++) {
        const uint8_t op = t[8U * i], c = op & 7U; if (op == 0x18U) { i++; continue; } if (c != 5U && c != 6U) continue;
        lead[i + 1U] = 1U; const int64_t to = (int64_t)i + 1 + (op == 0x85U ? wide(t + 8U * i) : target(t + 8U * i));
        if (op != 0x95U && op != 0x8dU && to >= 0 && to < (int64_t)slots && !(op == 0x85U && t[8U * i + 1U] >> 4 != 1U)) lead[to] = 1U;
    }
    const int64_t used = (int64_t)k->r->units - k->cu;
    for (int64_t u = 0; u < used;) {
        uint64_t pc = stands(k, u); if (pc >= slots) break;
        for (int first = 1;; first = 0) {
            const uint8_t op = t[8U * pc], c = op & 7U; if ((first || lead[pc]) && lead[pc] != 2U) { lead[pc] = 2U; s[n++] = (uint32_t)pc; }
            u++; if (op != 0x18U && (c == 5U || c == 6U)) break;
            pc += op == 0x18U ? 2U : 1U; if (pc >= slots) break;
        }
        if (pc < slots && t[8U * pc] == 0x85U && t[8U * pc + 1U] >> 4 != 1U) {      /* a system call: the least budget that gets past it */
            int64_t lo = u - 1, step = 1; while (lo + step < used && stands(k, lo + step) == pc) { lo += step; step *= 2; }
            int64_t hi = lo + step < used ? lo + step : used; while (hi - lo > 1) { const int64_t m = lo + (hi - lo) / 2; if (stands(k, m) == pc) lo = m; else hi = m; }
            u = hi;
        }
    }
    if (n) (void)trjitt_profile_add_run(k->g->seen, k->r->tag[0], s, n);
    free(lead); free(s);
}
static int build(const Prog *g, uint32_t flags, const TrjittBlockOrder *o, TrjittHostProgram **out) {
    const TrjittHostConfig c = { .text_vaddr = g->p.text_vaddr, .max_call_depth = 64U, .flags = flags, .order = o };
    return trjitt_host_compile_with_config(g->p.text, g->p.text_len, g->p.entry_pc, g->p.sbpf_ver, &c, out) == 0;
}
/* Compile what is asked of every program, on a few threads. */
static struct { Prog *g; int n, on[MODES], next, failed; double ns[MODES]; uint64_t bytes[MODES]; pthread_mutex_t lock; } work = { .lock = PTHREAD_MUTEX_INITIALIZER };
static void *compiles(void *unused) {
    (void)unused;
    for (;;) {
        pthread_mutex_lock(&work.lock); const int at = work.next++; pthread_mutex_unlock(&work.lock);
        if (at >= work.n * MODES) return NULL;
        Prog *g = &work.g[at / MODES]; const int m = at % MODES; if (!work.on[m] || g->as[m] || !g->p.text) continue;
        uint32_t *s = NULL; TrjittBlockOrder o = {0};
        if (m == ORDER) { const int64_t n = trjitt_profile_order(g->seen, NULL, 0U); s = malloc(4U * (size_t)(n + 1)); o = (TrjittBlockOrder){ s, (uint64_t)trjitt_profile_order(g->seen, s, (uint64_t)n) }; }
        const double t = now(); const int ok = build(g, m == QUICK ? TRJITT_HOST_FLAG_QUICK : m == EXACT ? TRJITT_HOST_FLAG_EXEC_SEMANTICS : 0U, m == ORDER ? &o : NULL, &g->as[m]); const double d = now() - t;
        if (!ok) { g->as[m] = NULL; fprintf(stderr, "%s: does not compile as %s\n", g->name, NAME[m]); }
        pthread_mutex_lock(&work.lock); if (ok) { work.ns[m] += d; if (m != EXACT) work.bytes[m] += trjitt_host_code_len(g->as[m]); } else work.failed++; pthread_mutex_unlock(&work.lock);
        free(s);
    }
}
static void compile_all(Prog *g, int n, const int on[MODES], int threads) {
    pthread_t t[64]; work.g = g; work.n = n; work.next = 0; work.failed = 0; memcpy(work.on, on, sizeof(work.on)); if (threads > 64) threads = 64;
    pthread_attr_t a; pthread_attr_init(&a); pthread_attr_setstacksize(&a, 256U << 20);       /* the compiler recurses deeply for large programs; 512 KiB, as on a Mac, is too little */
    for (int i = 0; i < threads; i++) pthread_create(&t[i], &a, compiles, NULL);
    for (int i = 0; i < threads; i++) pthread_join(t[i], NULL);
}
/* Taking turns with another process: wait for the word, give it. */
static int turn_in = -1, turn_out = -1;
static void my_turn(void) { char c; if (turn_in >= 0 && read(turn_in, &c, 1U) != 1) turn_in = -1; }
static void your_turn(void) { if (turn_out >= 0 && write(turn_out, "t", 1U) != 1) turn_out = -1; }

/* This host keeps nothing of a system call, so there is nothing to take back. */
static void *mark(TrjittNativeCtx *c) { (void)c; return NULL; }
static void rollback(TrjittNativeCtx *c, void *m) { (void)c; (void)m; }

static int by_time(const void *a, const void *b) { const double x = *(const double *)a, y = *(const double *)b; return (x > y) - (x < y); }
static double trimmed(double *t, int n) { qsort(t, (size_t)n, sizeof(*t), by_time); const int m = n - n / 2; double s = 0; for (int i = 0; i < m; i++) s += t[i]; return s / m; }
static int setting(const char *name, int other) { const char *v = getenv(name); return v ? atoi(v) : other; }

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "mainnet_run_bench ELF_DIR RUN_FILE...\n"); return 2; }
#ifdef __APPLE__
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
    const char *want = getenv("MODES") ? getenv("MODES") : "quick,full,order"; int on[MODES]; for (int m = 0; m < MODES; m++) on[m] = strstr(want, NAME[m]) != NULL;
    const int passes = setting("PASSES", 24), most = setting("RUNS", 24), regions = setting("REGIONS", 1), each = setting("EACH", 0);
    stack = aligned_alloc(4096U, STACK); heap = aligned_alloc(4096U, 1U << 20); memset(stack, 0, STACK); memset(heap, 0, 1U << 20);
    Prog *G = calloc((size_t)argc, sizeof(*G)); int ng = 0; Call *K = calloc((size_t)argc, sizeof(*K)); uint8_t **mine = calloc((size_t)argc, sizeof(*mine)); int nk = 0; long wrong[MODES] = {0}, bad = 0;
    if (getenv("TURNS")) (void)sscanf(getenv("TURNS"), "%d,%d", &turn_in, &turn_out);
    else if (getenv("OTHER")) {
        int go[2], back[2]; if (pipe(go) || pipe(back)) return 1;
        const pid_t child = fork(); if (child < 0) return 1;
        if (child) { turn_in = back[0]; turn_out = go[1]; close(go[0]); close(back[1]); }
        else { char t[64]; snprintf(t, sizeof(t), "%d,%d", go[0], back[1]); close(go[1]); close(back[0]); setenv("TURNS", t, 1); execv(getenv("OTHER"), argv); perror(getenv("OTHER")); _exit(1); }
    }
    const double t0 = now(); Run **R = calloc((size_t)argc, sizeof(*R)); int nr = 0; const int threads = setting("THREADS", 6);
    for (int i = 2; i < argc; i++) {
        Run *r = calloc(1U, sizeof(*r)); if (!load(r, argv[i]) || r->heap > (1U << 20)) continue;
        Prog *g = NULL; for (int j = 0; j < ng && !g; j++) if (!memcmp(G[j].pid, r->pid, 32U)) g = &G[j];
        if (!g) {
            g = &G[ng++]; memcpy(g->pid, r->pid, 32U); address(r->pid, g->name, 9U); char path[4200], hex[65]; for (int j = 0; j < 32; j++) snprintf(hex + 2 * j, 3U, "%02x", r->pid[j]);
            snprintf(path, sizeof(path), "%s/%s", argv[1], hex); g->elf = slurp(path, &g->elf_len); g->seen = trjitt_profile_new();
            const char *e = g->elf ? load_program(g->elf, g->elf_len, &g->p) : "no file"; if (e) { g->p.text = NULL; fprintf(stderr, "%s: %s\n", g->name, e); }
        }
        r->kind = (int)(g - G); if (g->runs++ >= most) { free(r->in); free(r); continue; }
        R[nr++] = r;
    }
    for (int j = 0; j < ng; j++) G[j].runs = 0;
    const int first[MODES] = { [FULL] = 1 }; compile_all(G, ng, first, threads);
    for (int i = 0; i < nr; i++) {
        const Run *r = R[i]; Prog *g = &G[r->kind]; if (!g->as[FULL]) continue;
        Call *k = &K[nk]; k->g = g; k->r = r; mine[nk] = aligned_alloc(4096U, (r->n + 8191U) & ~4095ULL); memcpy(mine[nk], r->in, r->n); use(k, mine[nk]); buf_len = r->n;
        TrjittNativeCtx *c = context(k, 0, 0); (void)trjitt_host_exec(g->as[FULL], c);
        k->r0 = c->regs[0]; k->cu = c->cu; k->exit = c->exit_code; k->want = malloc(r->n); memcpy(k->want, buf, r->n);
        k->n_in = spans(&k->in, buf, r->in, r->n); k->n_st = spans(&k->st, stack, NULL, STACK); k->n_hp = spans(&k->hp, heap, NULL, r->heap); put_back(k);
        if (k->exit != TRJITT_HOST_EXIT_OK || k->r0 != 0U) { free(mine[nk]); free(k->want); memset(k, 0, sizeof(*k)); continue; }   /* the stand-in for inner calls led it astray */
        pieces(k, mine[nk]); g->runs++; nk++;
    }
    fprintf(stderr, "%d calls of %d programs, first way ready after %.1f s\n", nk, ng, (now() - t0) / 1e9);
    if (on[ORDER]) for (int i = 0; i < nk; i += 2) { use(&K[i], mine[i]); buf_len = K[i].r->n; trace(&K[i]); }
    compile_all(G, ng, on, threads); if (work.failed) return 1;
    if (on[KINDS]) for (int j = 0; j < ng; j++) if (G[j].as[KINDS]) {
        static const uint8_t clock_id[32] = {6,167,213,23,24,199,116,201,40,86,99,152,105,29,94,182,139,94,184,163,155,75,109,92,115,85,91,33}, zero[40];
        static const uint8_t rent_id[32] = {6,167,213,23,25,44,92,81,33,140,201,76,61,74,241,127,88,218,238,8,155,161,253,68,227,219,217,138};
        TrjittKindSysvar v[2]; memcpy(v[0].key, rent_id, 32U); v[0].data = K[0].r->rent; v[0].len = 17U; memcpy(v[1].key, clock_id, 32U); v[1].data = zero; v[1].len = 40U;
        const TrjittKindsConfig cfg = { .sysvars = v, .n_sysvars = 2U, .mark = mark, .rollback = rollback, .elf = G[j].elf, .elf_len = G[j].elf_len, .zeroed_stack_and_heap = 1, .max_kinds = 256U, .tag_bytes = (uint32_t)setting("TAG", 8) };
        if (trjitt_host_enable_kinds(G[j].as[KINDS], &cfg) != 0) return 1;
    }
    if (nk == 0) { fprintf(stderr, "no call to run\n"); return 2; }
    if (!getenv("TURNS")) { signal(SIGPIPE, SIG_IGN); } else { signal(SIGPIPE, SIG_IGN); your_turn(); }     /* the other one is ready: the first turn is the parent's */
    int *turn = malloc((size_t)nk * sizeof(*turn)); for (int i = 0; i < nk; i++) turn[i] = i;
    for (int i = nk; i > 1; i--) { const int j = rand() % i, x = turn[i - 1]; turn[i - 1] = turn[j]; turn[j] = x; }
    if (on[KINDS]) {    /* learn, build, try, decide */
        const double until = now() + 1e9 * setting("LEARN", 25);
        for (int q = 0; now() < until; q++) { uint32_t open = 0; for (int i = 0; i < nk; i++) { use(&K[i], mine[i]); buf_len = K[i].r->n; (void)trjitt_host_exec(K[i].g->as[KINDS], context(&K[i], 0, 0)); put_back(&K[i]); }
            for (int j = 0; j < ng; j++) if (G[j].runs) { TrjittKindsStats s; (void)trjitt_host_kinds_stats(G[j].as[KINDS], &s, NULL, 0U); open += s.undecided; } if (!open && q > 40) break; }
    }
    fprintf(stderr, "all ready after %.1f s\n", (now() - t0) / 1e9);
    double *T = calloc((size_t)(MODES * nk * passes), sizeof(double)), *O = calloc((size_t)(MODES * nk * passes), sizeof(double)); uint64_t C[MODES + 1][2]; memset(C, 255, sizeof(C)); const double unit = tick_ns();
    for (int q = 0; q < passes; q++) for (int m = 0; m <= MODES; m++) {
        if (m < MODES && (!on[m] || (m == EXACT && q))) continue;
        uint64_t a[2], b[2]; my_turn(); counts(a);
        for (int i = 0; i < nk; i++) {
            const Call *k = &K[turn[i]]; use(k, mine[turn[i]]); buf_len = k->r->n; TrjittNativeCtx *c = context(k, regions && m != KINDS && m != EXACT, m != KINDS && m != EXACT);
            if (m == MODES) { __asm__ volatile("" : : "r"(c) : "memory"); put_back(k); continue; }
            outside = 0U; const uint64_t t = tick(); (void)trjitt_host_exec(k->g->as[m], c); const uint64_t d = tick() - t;
            T[(m * nk + turn[i]) * passes + q] = (double)d * unit; O[(m * nk + turn[i]) * passes + q] = (double)(d - outside) * unit;
            const int ok = c->regs[0] == k->r0 && c->cu == k->cu && c->exit_code == k->exit; wrong[m] += !ok || ((q == 0 || q == passes - 1) && memcmp(buf, k->want, k->r->n)); put_back(k);
        }
        counts(b); your_turn(); for (int x = 0; x < 2; x++) if (b[x] - a[x] < C[m][x]) C[m][x] = b[x] - a[x];
    }
    long insns = 0; for (int i = 0; i < nk; i++) insns += (long)((int64_t)K[i].r->units - K[i].cu);
    printf("%d calls of %d programs, %ld units a pass, %s, %d passes\n%-9s %12s %12s %12s %12s %10s %9s %6s\n", nk, ng, insns, regions ? "accounts in a region table" : "one input region", passes, "", "program ns", "call ns", "instructions", "cycles", "code KiB", "build ms", "WRONG");
    for (int m = 0; m < MODES; m++) {
        if (!on[m]) continue;
        double all = 0, own = 0; const int n = m == EXACT ? 1 : passes;
        for (int i = 0; i < nk; i++) { all += trimmed(&T[(m * nk + i) * passes], n); const double o = trimmed(&O[(m * nk + i) * passes], n); own += o; K[i].g->ns[m] += o; }
        #define PER(x) ((double)C[m][x] - (double)C[MODES][x]) / nk
        printf("%-9s %12.1f %12.1f %12.0f %12.0f %10.0f %9.0f %6ld\n", NAME[m], own / nk, all / nk, PER(0), PER(1), (double)work.bytes[m] / 1024.0, work.ns[m] / 1e6, wrong[m]); bad += wrong[m];
    }
    if (each) for (int j = 0; j < ng; j++) if (G[j].runs) { printf("%-9s %3d calls", G[j].name, G[j].runs); for (int m = 0; m < MODES; m++) if (on[m]) printf("  %s %9.1f", NAME[m], G[j].ns[m] / G[j].runs); printf("\n"); }
    if (on[KINDS]) for (int j = 0; j < ng; j++) if (G[j].runs) {
        TrjittKindsStats t; TrjittKindStats k[256]; const uint32_t n = trjitt_host_kinds_stats(G[j].as[KINDS], &t, k, 256U); printf("%-9s %u keys: %u on, %u off, %u undecided", G[j].name, t.keys, t.on, t.off, t.undecided);
        for (uint32_t i = 0; i < n && i < 256U; i++) if (k[i].state == TRJITT_KINDS_ON) printf("; %u -> %u ns", k[i].program_ns, k[i].kind_ns);
        printf("\n");
    }
    printf("WRONG %ld\n", bad); fflush(stdout); if (turn_out >= 0) close(turn_out); while (wait(NULL) > 0) { }
    return bad != 0;
}
