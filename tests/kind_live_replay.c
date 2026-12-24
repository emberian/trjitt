// SPDX-License-Identifier: Apache-2.0
/* kind_live_replay: programs that make their own kinds (`trjitt_host_enable_kinds`), on recorded mainnet runs.
 *   kind_live_replay ELF_DIR RUN_FILE...
 * All runs of one program go through one handle again and again, while it learns, builds, tries and decides. After every single call the result, the
 * units, the exit code, the whole input region and the number of system calls that a host would see (logs and the like, with `mark` and `rollback`) must be
 * those of a handle without kinds, and with KIND_CALLS the accounts that called programs left. The same with a bit of the input changed, and from four threads at
 * once, and through `trjitt_host_exec_program` and `trjitt_host_exec_tracked`. Then handles are freed while their kinds are being made. KIND_CALLS and KIND_REGIONS: `kind_host.h`. The last lines are the cost of a call that does nothing, without kinds and with a table that has nothing for it. */
#define main kind_run_replay_main
#include "kind_run_replay.c"
#undef main
#include "elf_image.h"
#include <pthread.h>

enum { THREADS = 4, MOST = 512 };
typedef struct { TrjittHostProgram *live, *ref; LoadedProgram p; const uint8_t *elf; uint64_t elf_len; const Run *run[MOST]; int n; uint8_t *want_in[MOST]; uint64_t want_r0[MOST], want_seen[MOST], want_left[MOST]; LeanSvmCompiledProgram *whole; int tracked; int64_t want_cu[MOST]; int64_t want_rc[MOST]; uint32_t want_exit[MOST]; } Prog;
static _Thread_local uint64_t seen;    /* what the host would have to take back */

static int64_t host_call(TrjittNativeCtx *c) {
    switch (c->fault_kind ? 0U : c->syscall_id) {
    case 0x207559bdU: case 0x5c2a3178U: case 0x52ba5096U: case 0x7ef088caU: case 0x7317b434U: case 0xa226d3ebU: seen++; break;
    default: break;
    }
    return answer(c);
}
static void *mark(TrjittNativeCtx *c) { (void)c; return (void *)(uintptr_t)seen; }
static _Thread_local const uint8_t *now_in;
static void rollback(TrjittNativeCtx *c, void *m) { take_back(c, now_in); seen = (uint64_t)(uintptr_t)m; }
enum { WHOLE = 1, TRACKED = 2 };
static long past_end;                  /* bytes of the stack behind the end that a tracked run gave */

static double call(const Prog *g, const TrjittHostProgram *h, const Run *r, const uint8_t *in, TrjittNativeCtx *c, int64_t *rc) {
    ready(c, r, in); seen = 0U; now_in = in;
    c->syscall_trampoline = host_call; c->rodata_ptr = g->p.rodata; c->rodata_len = g->p.rodata_len; c->rodata_vaddr = g->p.rodata_vaddr;
    const double t0 = now(); uint64_t end = STACK;
    if (h == g->live && g->tracked == WHOLE) *rc = trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)g->whole, c);
    else if (h == g->live && g->tracked == TRACKED && trjitt_host_exec_tracked(h, c, &end)) { *rc = c->exit_code == UINT32_MAX ? -10 : (int64_t)c->exit_code; for (uint64_t i = end; i < STACK; i++) past_end += stack[i] != 0U; }
    else *rc = trjitt_host_exec(h, c);
    const double t1 = now(); regions_close(c); return t1 - t0;
}
static int agrees(const Prog *g, int j, const TrjittNativeCtx *c, int64_t rc) {
    return rc == g->want_rc[j] && c->regs[0] == g->want_r0[j] && c->cu == g->want_cu[j] && c->exit_code == g->want_exit[j] && seen == g->want_seen[j] && bank_hash() == g->want_left[j] && !memcmp(buf, g->want_in[j], g->run[j]->n);
}
static TrjittKindsConfig config(const Prog *g, int back) {
    static const uint8_t clock_id[32] = {6,167,213,23,24,199,116,201,40,86,99,152,105,29,94,182,139,94,184,163,155,75,109,92,115,85,91,33}, zero[40];
    static const uint8_t rent_id[32] = {6,167,213,23,25,44,92,81,33,140,201,76,61,74,241,127,88,218,238,8,155,161,253,68,227,219,217,138};
    static TrjittKindSysvar v[2]; memcpy(v[0].key, rent_id, 32U); v[0].data = g->run[0]->rent; v[0].len = 17U; memcpy(v[1].key, clock_id, 32U); v[1].data = zero; v[1].len = 40U;
    return (TrjittKindsConfig){ .elf = g->elf, .elf_len = g->elf_len, .sysvars = v, .n_sysvars = 2U, .zeroed_stack_and_heap = 1, .mark = back ? mark : NULL, .rollback = back ? rollback : NULL, .tag_bytes = getenv("TAG") ? (uint32_t)atoi(getenv("TAG")) : 0U };
}
static int compile(const Prog *g, TrjittHostProgram **out) {
    const TrjittHostConfig c = { .text_vaddr = g->p.text_vaddr, .max_call_depth = 64U };
    return trjitt_host_compile_with_config(g->p.text, g->p.text_len, g->p.entry_pc, g->p.sbpf_ver, &c, out) == 0;
}

typedef struct { const Prog *g; long wrong; unsigned seed; } Job;
static void *hammer(void *a) {
    Job *j = a; TrjittNativeCtx c; int64_t rc;
    for (int i = 0; i < 400; i++) { const int k = (int)((j->seed = j->seed * 1103515245U + 12345U) >> 8) % j->g->n; (void)call(j->g, j->g->live, j->g->run[k], j->g->run[k]->in, &c, &rc); j->wrong += !agrees(j->g, k, &c, rc); }
    return NULL;
}
static const char *const STATE[] = { "learns", "builds", "trial", "ON", "off" }, *const REASON[] = { "", "slower", "effects", "large", "few", "refused" };

static double nothing(TrjittHostProgram *h, uint8_t *in, uint64_t n) {
    TrjittNativeCtx c; double best = 1e18;
    if (!stack) { stack = page_alloc(STACK); heap = page_alloc(HEAP_MOST); }
    memset(stack, 0, STACK); memset(&c, 0, sizeof(c)); c.stack_ptr = c.stack_wptr = stack; c.stack_len = c.stack_wlen = STACK; c.heap_ptr = c.heap_wptr = heap; c.heap_len = c.heap_wlen = 32768U;
    c.input_ptr = c.input_wptr = in; c.input_len = c.input_wlen = n; c.syscall_trampoline = host_call;
    for (int q = 0; q < 7; q++) {
        const double t = now();
        for (int i = 0; i < 100000; i++) { c.regs[0] = 0U; c.regs[1] = 0x400000000ULL; c.regs[10] = 0x200001000ULL; c.cu = 1000; (void)trjitt_host_exec(h, &c); }
        const double d = (now() - t) / 1e5; if (d < best) best = d;
    }
    return best;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "kind_live_replay ELF_DIR RUN_FILE...\n"); return 2; }
    /* The programs see a clock that the library is not told of (`config` says zeros): what it learns with has to be what the runs saw. */
    { const uint64_t now_[5] = { 484198500ULL, 1797700000ULL, 1120ULL, 1121ULL, 1797855000ULL }; memcpy(clock_now, now_, sizeof(now_)); }
    elf_dir = argv[1]; with_calls = getenv("KIND_CALLS") != NULL; with_regions = getenv("KIND_REGIONS") != NULL;
    Run *R = calloc((size_t)argc, sizeof(Run)); int nr = 0; long wrong = 0, total = 0;
    for (int i = 2; i < argc; i++) if (load(&R[nr], argv[i])) nr++;
    const double begun = now(), limit = 1e9 * (getenv("SECONDS") ? atof(getenv("SECONDS")) : 20.0);
    for (int i = 0; i < nr; i++) {
        if (R[i].kind >= 0) continue;
        Prog *g = calloc(1U, sizeof(*g)); char path[4200], hex[65]; TrjittNativeCtx c; int64_t rc;
        for (int j = 0; j < 32; j++) snprintf(hex + 2 * j, 3U, "%02x", R[i].pid[j]);
        snprintf(path, sizeof(path), "%s/%s", argv[1], hex);
        g->elf = slurp(path, &g->elf_len);
        for (int j = i; j < nr; j++) if (R[j].kind < 0 && !memcmp(R[j].pid, R[i].pid, 32U)) { R[j].kind = i; if (g->n < MOST) g->run[g->n++] = &R[j]; }
        const char *e = g->elf ? load_program(g->elf, g->elf_len, &g->p) : "no file";
        if (e || !compile(g, &g->ref) || !compile(g, &g->live)) { printf("%.8s: %s\n", hex, e ? e : "does not compile"); continue; }
        const TrjittKindsConfig cfg = config(g, 1), none = config(g, 0);
        TrjittKindsConfig bad = cfg; bad.zeroed_stack_and_heap = 0;
        if (trjitt_host_enable_kinds(g->live, &bad) != -1 || trjitt_host_enable_kinds(g->live, &cfg) != 0 || trjitt_host_enable_kinds(g->live, &cfg) != -1) { printf("enable\n"); return 1; }
        for (int j = 0; j < g->n; j++) {
            (void)call(g, g->ref, g->run[j], g->run[j]->in, &c, &rc);
            g->want_r0[j] = c.regs[0]; g->want_cu[j] = c.cu; g->want_exit[j] = c.exit_code; g->want_rc[j] = rc; g->want_seen[j] = seen; g->want_left[j] = bank_hash(); g->want_in[j] = malloc(g->run[j]->n); memcpy(g->want_in[j], buf, g->run[j]->n);
        }
        /* from learning to a decision; the threads are there from the start */
        pthread_t t[THREADS]; Job job[THREADS]; long w = 0, calls_ = 0;
        for (int q = 0; q < THREADS; q++) { job[q] = (Job){ .g = g, .seed = (unsigned)(q + 1) * 7919U }; pthread_create(&t[q], NULL, hammer, &job[q]); }
        TrjittKindsStats s;
        for (int round = 0; round < 4000; round++) {
            for (int j = 0; j < g->n; j++) { (void)call(g, g->live, g->run[j], g->run[j]->in, &c, &rc); w += !agrees(g, j, &c, rc); calls_++; }
            if (round % 20 == 0) trjitt_host_kinds_wait(g->live);
            (void)trjitt_host_kinds_stats(g->live, &s, NULL, 0U);
            if ((s.undecided == 0U && round > 40) || now() - begun > limit) break;
        }
        for (int q = 0; q < THREADS; q++) { pthread_join(t[q], NULL); w += job[q].wrong; calls_ += 400; }
        /* what it costs now, hit or not; and on input that no kind has seen */
        double a = 0, b = 0;
        for (int q = 0; q < 200; q++) { const int j = q % g->n; a += call(g, g->live, g->run[j], g->run[j]->in, &c, &rc); w += !agrees(g, j, &c, rc); b += call(g, g->ref, g->run[j], g->run[j]->in, &c, &rc); }
        long m0 = (trjitt_host_kinds_stats(g->live, &s, NULL, 0U), (long)s.misses); double ma = 0, mb = 0; long mn = 0;
        for (int q = 0; q < 300; q++) {
            const Run *r = g->run[q % g->n]; uint8_t *in = malloc(r->n), *left = malloc(r->n); memcpy(in, r->in, r->n); in[(uint64_t)rand() * 7919U % r->n] ^= (uint8_t)(1U << (rand() % 8));
            const double x = call(g, g->live, r, in, &c, &rc); memcpy(left, buf, r->n); const uint64_t r0 = c.regs[0], sn = seen, bh = bank_hash(); const int64_t cu = c.cu, rc0 = rc; const uint32_t ex = c.exit_code;
            const double y = call(g, g->ref, r, in, &c, &rc); w += rc0 != rc || r0 != c.regs[0] || cu != c.cu || ex != c.exit_code || sn != seen || bh != bank_hash() || memcmp(left, buf, r->n) != 0;
            (void)trjitt_host_kinds_stats(g->live, &s, NULL, 0U); if ((long)s.misses > m0) { m0 = (long)s.misses; ma += x; mb += y; mn++; }
            free(in); free(left); calls_++;
        }
        TrjittKindStats k[64]; const uint32_t nk = trjitt_host_kinds_stats(g->live, &s, k, 64U);
        printf("%.8s: %d runs, %ld calls, WRONG %ld; %u keys, %u on, %u off, %u undecided; %.0f ns a call, %.0f without kinds; %ld misses on changed input: %.0f ns, %.0f without\n", hex, g->n, calls_, w, s.keys, s.on, s.off, s.undecided, a / 200, b / 200, mn, mn ? ma / (double)mn : 0.0, mn ? mb / (double)mn : 0.0);
        for (uint32_t q = 0; q < nk && q < 64U; q++) printf("   %016llx %s %s: %u ns, kind %u ns; built %u times in %u ms %s\n", (unsigned long long)k[q].key, STATE[k[q].state], REASON[k[q].reason], k[q].program_ns, k[q].kind_ns, k[q].builds, k[q].build_ms, k[q].why);
        /* on the library's stack, and the whole program with a table of its own */
        g->tracked = TRACKED;
        for (int q = 0; q < 3; q++) for (int j = 0; j < g->n; j++) { (void)call(g, g->live, g->run[j], g->run[j]->in, &c, &rc); w += !agrees(g, j, &c, rc); calls_++; }
        if (lean_svm_jit_compile_program(g->elf, g->elf_len, &g->whole) != 0 || trjitt_host_enable_kinds_program(g->whole, &cfg) != 0 || trjitt_host_enable_kinds_program(g->whole, &cfg) != -1) { printf("the whole program\n"); return 1; }
        g->tracked = WHOLE;
        for (int q = 0; q < 160; q++) { for (int j = 0; j < g->n; j++) { (void)call(g, g->live, g->run[j], g->run[j]->in, &c, &rc); w += !agrees(g, j, &c, rc); calls_++; } if (q % 20 == 0) trjitt_host_kinds_wait_program(g->whole); if (now() - begun > limit) break; }
        (void)trjitt_host_kinds_stats_program(g->whole, &s, NULL, 0U); printf("   as a whole program: %u keys, %u on, %u off, %u undecided, %llu runs of kinds\n", s.keys, s.on, s.off, s.undecided, (unsigned long long)s.kind_runs);
        lean_svm_jit_free_program(g->whole); g->tracked = 0;
        /* without a way back, runs with logs are not learned from */
        trjitt_host_disable_kinds(g->live);
        if (trjitt_host_enable_kinds(g->live, &none) != 0) return 1;
        for (int q = 0; q < 6; q++) for (int j = 0; j < g->n; j++) { (void)call(g, g->live, g->run[j], g->run[j]->in, &c, &rc); w += !agrees(g, j, &c, rc); }
        /* gone while its kinds are being made */
        trjitt_host_free(g->live); trjitt_host_free(g->ref);
        wrong += w; total += calls_;
        if (now() - begun > limit) break;
    }
    static const uint8_t code[16] = {0xb7, 0, 0, 0, 0, 0, 0, 0, 0x95}; uint8_t *in = calloc(1U, 4096U); in[8] = 8U; in[16] = 7U;
    TrjittHostProgram *h = NULL; if (trjitt_host_compile(code, 16U, 0U, 0U, &h) != 0) return 1;
    const double x = nothing(h, in, 4096U); Prog z = { .elf = code, .elf_len = 16U, .run = { &R[0] } }; const TrjittKindsConfig cfg = config(&z, 0);
    (void)trjitt_host_enable_kinds(h, &cfg); (void)nothing(h, in, 4096U); trjitt_host_kinds_wait(h); const double y = nothing(h, in, 4096U);
    TrjittKindStats k = {0}; (void)trjitt_host_kinds_stats(h, NULL, &k, 1U); trjitt_host_free(h);
    printf("a program that does nothing: %.1f ns without kinds, %.1f ns with a key that is %s\n%ld calls, WRONG %ld, behind the end of a tracked run %ld; calls into other programs that went well %llu, changed a length %llu, failed %llu\n", x, y, STATE[k.state], total, wrong, past_end,
           (unsigned long long)n_inner, (unsigned long long)n_resized, (unsigned long long)n_failed);
    return wrong != 0 || past_end != 0;
}
