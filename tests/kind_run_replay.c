// SPDX-License-Identifier: Apache-2.0
/* kind_run_replay: kinds made from some runs of mainnet programs, on the other runs, natively.
 *   kind_run_replay ELF_DIR RUN_FILE...
 * A run file is what keep_run_replay reads: the program's address, its accounts and instruction, and what came of it. Runs are of one kind if they have the
 * program and the first eight bytes of the instruction in common. Each kind learns from its first three runs. On every hit the result, the units and
 * the whole input region must be what the program's own image makes of them. Then the run is cut short at each of its system calls, and repeated
 * on input with a bit changed: whenever it does not hit, every byte of the input must be as before.
 * With KIND_CALLS in the environment calls into other programs are answered by a stand-in: it takes 1,000 units and adds one to the lamports of the first account. The
 * programs then go their way with that, in both images, and their kinds are made and compared like the others.
 * Times, cycles and instructions are the least of 40 calls for each run, then the mean over the runs that hit.
 * The system calls here have no clock: a program that reads it sees zeros, in both images. */
#include "lean_svm_jit.h"
#include "trjitt_kind.h"
#include "../sim/trjitt_sim_crypto.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef __APPLE__
#include <libproc.h>
#include <sys/resource.h>
#include <unistd.h>
#endif
#ifdef __linux__
#include <linux/perf_event.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <unistd.h>
#endif

enum { LEARN = 3, STACK = 262144, SLACK = 10240 };
typedef struct { uint8_t pid[32], rent[24], tag[8]; uint8_t *in; uint64_t n, r2, units, heap; int kind; } Run;

#ifdef __APPLE__
#define FINE CLOCK_UPTIME_RAW   /* CLOCK_MONOTONIC counts microseconds there */
#else
#define FINE CLOCK_MONOTONIC
#endif
static double now(void) { struct timespec t; clock_gettime(FINE, &t); return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }
/* Nanoseconds, cycles and instructions of this process. On a loaded machine only the last two can be compared. Zeros where the system does not count them. */
typedef struct { double ns, cycles, insns; } Cost;
static Cost cost_now(void) {
    Cost c = {0};
#ifdef __APPLE__
    struct rusage_info_v4 r;
    if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&r) == 0) { c.cycles = (double)r.ri_cycles; c.insns = (double)r.ri_instructions; }
#elif defined(__linux__)
    static int fd = -2;
    if (fd == -2) {
        struct perf_event_attr a = { .type = PERF_TYPE_HARDWARE, .size = sizeof(a), .config = PERF_COUNT_HW_CPU_CYCLES, .exclude_kernel = 1, .exclude_hv = 1, .read_format = PERF_FORMAT_GROUP };
        fd = (int)syscall(SYS_perf_event_open, &a, 0, -1, -1, 0UL);
        a.config = PERF_COUNT_HW_INSTRUCTIONS;
        if (fd >= 0) (void)syscall(SYS_perf_event_open, &a, 0, -1, fd, 0UL);
    }
    uint64_t v[3] = {0};
    if (fd >= 0 && read(fd, v, sizeof(v)) == (ssize_t)sizeof(v)) { c.cycles = (double)v[1]; c.insns = (double)v[2]; }
#endif
    c.ns = now(); return c;
}
/* The least of what was seen of each. */
static void cost_least(Cost *m, Cost a, Cost b) {
    const double n = b.ns - a.ns, c = b.cycles - a.cycles, i = b.insns - a.insns;
    if (n < m->ns) m->ns = n;
    if (c < m->cycles) m->cycles = c;
    if (i < m->insns) m->insns = i;
}
static uint8_t *slurp(const char *p, uint64_t *n) {
    FILE *f = fopen(p, "rb"); if (!f) return NULL;
    fseek(f, 0, SEEK_END); const long z = ftell(f); rewind(f);
    uint8_t *b = calloc(1U, (size_t)z + 16U);
    if (!b || fread(b, 1, (size_t)z, f) != (size_t)z) { fclose(f); free(b); return NULL; }
    fclose(f); *n = (uint64_t)z; return b;
}
static uint64_t rd(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8U); return v; }
static uint8_t *wr(uint8_t *p, uint64_t v) { memcpy(p, &v, 8U); return p + 8; }

/* The input region as the runtime writes it, from a run file. 0 if the machine stopped the run or it returned an error. */
static int load(Run *r, const char *path) {
    uint64_t z; uint8_t *b = slurp(path, &z); if (!b) return 0;
    memset(r, 0, sizeof(*r)); memcpy(r->pid, b, 32U);
    const uint64_t *w = (const uint64_t *)(void *)(b + 32); uint64_t i = 0U;
    #define NEXT (w[i++])
    #define BYTES(k) ({ const uint8_t *q_ = (const uint8_t *)(w + i); i += ((k) + 7U) / 8U; q_; })
    (void)NEXT; r->units = NEXT; r->heap = NEXT; memcpy(r->rent, BYTES(17U), 17U);
    const uint64_t na = NEXT, ni = NEXT, *acct = w + i; i += 12U * na;
    const uint8_t *ix = NULL, *data = NULL; uint64_t nx = 0, nd = 0, nv = 0; const uint64_t *vary = NULL;
    for (uint64_t k = 0; k < ni; k++) {
        (void)NEXT; const uint64_t a = NEXT, d = NEXT, v = NEXT; const uint8_t *pa = BYTES(a), *pd = BYTES(d);
        if (k == 0U) { ix = pa; nx = a; data = pd; nd = d; vary = w + i; nv = v; } i += 2U * v;
    }
    const uint8_t *slot[256] = {0}; uint64_t len[256] = {0};
    for (uint64_t np = NEXT; np--;) { const uint64_t s = NEXT, n = NEXT; const uint8_t *p = BYTES(n); if (s < 256U) { slot[s] = p; len[s] = n; } }
    if (w[i] != 0U || w[i + 1U] != 0U) { free(b); return 0; }
    uint64_t room = 8U + 8U + nd + 32U;
    for (uint64_t k = 0; k < nx; k++) room += 96U + 8U + SLACK + acct[12U * ix[k] + 2U] + 8U;
    uint8_t *o = r->in = aligned_alloc(4096U, (room + 4095U) & ~4095ULL); memset(o, 0, (room + 4095U) & ~4095ULL);
    o = wr(o, nx);
    for (uint64_t k = 0; k < nx; k++) {
        uint64_t j = 0; while (j < k && ix[j] != ix[k]) j++;
        if (j < k) { *o = (uint8_t)j; o += 8; continue; }
        const uint64_t t = ix[k], *a = acct + 12U * t, dl = a[2];
        o[0] = 0xFFU; o[1] = (a[0] & 4U) != 0U; o[2] = (a[0] & 8U) != 0U; o[3] = (a[0] & 2U) != 0U; o += 8;
        memcpy(o, (a[0] & 1U) ? (const uint8_t *)(a + 4) : slot[126] + 32U * t, 32U); memcpy(o + 32, a + 8, 32U); o += 64;
        o = wr(o, rd(slot[t])); o = wr(o, dl); memcpy(o, slot[t] + 8, dl);
        o += dl + SLACK + (8U - dl % 8U) % 8U; o = wr(o, UINT64_MAX);
    }
    o = wr(o, nd); r->r2 = 0x400000000ULL + (uint64_t)(o - r->in); memcpy(o, data, nd);
    for (uint64_t k = 0; k < nv; k++) for (uint64_t j = vary[2U * k]; j < vary[2U * k] + vary[2U * k + 1U]; j++) if (j < len[128] && j < nd) o[j] = slot[128][j];
    memcpy(r->tag, o, nd < 8U ? nd : 8U); o += nd; memcpy(o, r->pid, 32U); o += 32;
    r->n = (uint64_t)(o - r->in); r->kind = -1; free(b); return 1;
}

/* ---- the machine ---- */
static _Thread_local uint8_t *stack, *heap, rent[24]; static _Thread_local uint64_t heap_len; static _Thread_local long calls, stop_at = -1;
/* Read-only data is the image's own: the context has it while the image runs. */
static uint8_t *at(const TrjittNativeCtx *c, uint64_t a, uint64_t n, int w) {
    uint64_t o = a & 0xffffffffULL;
    switch (a >> 32) {
    case 2: return o + n <= STACK ? stack + o : NULL;
    case 3: return o + n <= heap_len ? heap + o : NULL;
    case 4: return o + n <= c->input_len ? c->input_ptr + o : NULL;
    default: o = a - c->rodata_vaddr; return !w && o <= c->rodata_len && n <= c->rodata_len - o ? c->rodata_ptr + o : NULL;
    }
}
static int with_calls;
static struct { uint64_t n, units[64], lamports[64]; } called;     /* what the stand-in did in the last run */
static int64_t answer(TrjittNativeCtx *c) {
    const uint64_t a = c->regs[1], b = c->regs[2], n = c->regs[3]; uint64_t r = 0; uint8_t *x, *y;
    #define DIE do { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; } while (0)
    #define PAY(k) do { const uint64_t k_ = (k); if (c->cu < 0 || (uint64_t)c->cu < k_) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 0; } c->cu -= (int64_t)k_; } while (0)
    #define MEM(k) ((k) < 2500U ? 10U : (k) / 250U)
    if (c->fault_kind) DIE;
    if (calls++ == stop_at) DIE;
    switch (c->syscall_id) {
    case 0x717cc4a3U: case 0x434371f8U: PAY(MEM(n)); if (!n) break;
        if (c->syscall_id == 0x717cc4a3U && (a - b < n || b - a < n)) DIE;
        x = at(c, a, n, 1); y = at(c, b, n, 0); if (!x || !y) DIE; memmove(x, y, n); break;
    case 0x3770fb22U: PAY(MEM(n)); if (!n) break; x = at(c, a, n, 1); if (!x) DIE; memset(x, (int)(b & 255U), n); break;
    case 0x5fdcde31U: { PAY(MEM(n)); uint8_t *o = at(c, c->regs[4], 4U, 1); x = n ? at(c, a, n, 0) : o; y = n ? at(c, b, n, 0) : o; if (!o || !x || !y) DIE;
        int32_t d = 0; for (uint64_t i = 0; i < n && !d; i++) d = (int32_t)x[i] - (int32_t)y[i];
        memcpy(o, &d, 4U); break; }
    case 0x207559bdU: PAY(b > 100U ? b : 100U); break;                              /* log */
    case 0x5c2a3178U: case 0x52ba5096U: case 0x7ef088caU: PAY(100U); break;        /* log_64, compute units, pubkey */
    case 0x7317b434U: { PAY(100U); x = at(c, a, 16U * b, 0); if (!x) DIE; uint64_t s = 0; for (uint64_t i = 0; i < b; i++) s += rd(x + 16U * i + 8U); PAY(100U * b + s); break; }
    case 0x85532d94U: PAY(100U); r = 1U; break;                                    /* stack height */
    case 0xbf7188f6U: PAY(124U); x = at(c, a, 24U, 1); if (!x) DIE; memset(x, 0, 24U); memcpy(x, rent, 17U); break;
    case 0xd56b5fe9U: PAY(140U); x = at(c, a, 40U, 1); if (!x) DIE; memset(x, 0, 40U); break;
    case 0xa226d3ebU: PAY(b / 250U + 100U); break;                                 /* set return data */
    case 0x11f49d86U: { PAY(85U); SimSha256 h; sim_sha256_init(&h); x = b ? at(c, a, 16U * b, 0) : stack; y = at(c, n, 32U, 1); if (!x || !y) DIE;
        for (uint64_t i = 0; i < b; i++) { const uint64_t p = rd(x + 16U * i), l = rd(x + 16U * i + 8U); PAY(l / 2U > 10U ? l / 2U : 10U); if (!l) continue; const uint8_t *s = at(c, p, l, 0); if (!s) DIE; sim_sha256_update(&h, s, l); }
        sim_sha256_final(&h, y); break; }
    case 0x9377323cU: case 0x48504a38U: { const int find = c->syscall_id == 0x48504a38U; x = b ? at(c, a, 16U * b, 0) : stack; const uint8_t *pid = at(c, n, 32U, 0);
        uint8_t *o = at(c, c->regs[4], 32U, 1), dg[32]; if (!x || !pid || !o) DIE;
        int k = 0, found = 0;
        for (; k < (find ? 255 : 1) && !found; k += !found) {
            PAY(1500U); SimSha256 h; sim_sha256_init(&h);
            for (uint64_t i = 0; i < b; i++) { const uint64_t p = rd(x + 16U * i), l = rd(x + 16U * i + 8U); if (l > 32U) DIE; if (!l) continue; const uint8_t *s = at(c, p, l, 0); if (!s) DIE; sim_sha256_update(&h, s, l); }
            const uint8_t bump = (uint8_t)(255 - k); if (find) sim_sha256_update(&h, &bump, 1U);
            sim_sha256_update(&h, pid, 32U); sim_sha256_update(&h, (const uint8_t *)"ProgramDerivedAddress", 21U); sim_sha256_final(&h, dg);
            found = sim_ed25519_is_off_curve(dg);
        }
        if (!found) { r = 1U; break; }
        memcpy(o, dg, 32U); if (find) { x = at(c, c->regs[5], 1U, 1); if (!x) DIE; *x = (uint8_t)(255 - k); } break; }
    case 0xa22b9c85U: case 0xd7449092U: { if (!with_calls) DIE; PAY(1000U); x = at(c, 0x400000050ULL, 8U, 1); if (!x) DIE; const uint64_t v = rd(x) + 1U; memcpy(x, &v, 8U);
        if (called.n < 64U) { called.units[called.n] = (uint64_t)c->cu; called.lamports[called.n] = v; } called.n++; break; }
    default: DIE;
    }
    c->regs[0] = r; trjitt_host_regions_unchanged(c); return 0;
}
static _Thread_local uint8_t *buf; static _Thread_local uint64_t buf_len;
static void ready(TrjittNativeCtx *c, const Run *r, const uint8_t *in) {
    if (buf_len < r->n) { free(buf); buf_len = (r->n + 8191U) & ~4095ULL; buf = aligned_alloc(4096U, buf_len); }
    memcpy(buf, in, r->n); memset(stack, 0, STACK); memset(heap, 0, r->heap); heap_len = r->heap; memcpy(rent, r->rent, 24U); calls = 0;
    memset(c, 0, sizeof(*c)); c->regs[1] = 0x400000000ULL; c->regs[2] = r->r2; c->regs[10] = 0x200001000ULL; c->cu = (int64_t)r->units;
    c->stack_ptr = c->stack_wptr = stack; c->stack_len = c->stack_wlen = STACK;
    c->heap_ptr = c->heap_wptr = heap; c->heap_len = c->heap_wlen = heap_len; c->input_ptr = c->input_wptr = buf; c->input_len = c->input_wlen = r->n; c->syscall_trampoline = answer;
}
static void ready(TrjittNativeCtx *c, const Run *r, const uint8_t *in);
static TrjittKind *learn(const LeanSvmCompiledProgram *prog, const Run *const *rs, int n, const uint8_t *elf, uint64_t elf_len, char *why) {
    uint64_t words = 64U; for (int i = 0; i < n; i++) words += 5U + 64U * 6U + rs[i]->n / 8U + 1U;
    uint8_t *j = calloc(words, 8U), *p = j;
    static const uint8_t rent_id[32] = {6,167,213,23,25,44,92,81,33,140,201,76,61,74,241,127,88,218,238,8,155,161,253,68,227,219,217,138};
    static const uint8_t clock_id[32] = {6,167,213,23,24,199,116,201,40,86,99,152,105,29,94,182,139,94,184,163,155,75,109,92,115,85,91,33};
    p = wr(wr(wr(wr(wr(p, 2U), STACK), rs[0]->heap), 2U), (uint64_t)n);
    memcpy(p, rent_id, 32U); p = wr(p + 32, 17U); memcpy(p, rs[0]->rent, 17U); p += 24;
    memcpy(p, clock_id, 32U); p = wr(p + 32, 40U); p += 40;
    for (int i = 0; i < n; i++) { p = wr(wr(wr(wr(p, rs[i]->r2), rs[i]->units), 0U), rs[i]->n); memcpy(p, rs[i]->in, rs[i]->n); p += (rs[i]->n + 7U) & ~7ULL;
        TrjittNativeCtx c; ready(&c, rs[i], rs[i]->in); called.n = 0U; if (with_calls) (void)trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)prog, &c);
        const uint64_t nc = called.n < 64U ? called.n : 64U; p = wr(p, nc);
        for (uint64_t q = 0; q < nc; q++) p = wr(wr(wr(wr(wr(wr(p, 0U), called.units[q]), 1U), 0x400000050ULL), 8U), called.lamports[q]); }
    TrjittKind *k = NULL; const int64_t rc = trjitt_kind_build(elf, elf_len, (const uint64_t *)(void *)j, (uint64_t)(p - j) / 8U, &k, why, 200U);
    if (rc != 0 && rc != 1) snprintf(why, 200U, "status %lld", (long long)rc);
    free(j); return k;
}

typedef struct { long hits, runs, wrong, cut, kept_back; Cost prog, kind; long timed; } Sum;
/* One run on the kind. 1: a hit, and the program's own image agrees. 0: no hit, nothing changed. -1: wrong. */
static int once(const TrjittKind *k, const LeanSvmCompiledProgram *prog, const Run *r, const uint8_t *in, long cut, long *n_calls) {
    TrjittNativeCtx c, d; static uint8_t *mine; static uint64_t mine_len;
    if (mine_len < r->n) { free(mine); mine_len = r->n; mine = malloc(mine_len); }
    ready(&c, r, in); stop_at = cut;
    const int got = trjitt_kind_exec(k, &c);
    stop_at = -1; if (n_calls) *n_calls = calls;
    if (got != 1) {
        int same = (got == 0 || got == 2) && !memcmp(buf, in, r->n) && c.cu == (int64_t)r->units && c.regs[1] == 0x400000000ULL && c.regs[2] == r->r2;
        for (uint64_t i = 0; i < STACK && same; i++) same = stack[i] == 0U;
        return same ? 0 : -1;
    }
    memcpy(mine, buf, r->n); const uint64_t r0 = c.regs[0]; const int64_t cu = c.cu;
    ready(&d, r, in);
    (void)trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)prog, &d);
    return d.exit_code == TRJITT_HOST_EXIT_OK && d.regs[0] == r0 && d.cu == cu && !memcmp(mine, buf, r->n) ? 1 : -1;
}
static void add(Cost *s, Cost x, Cost none) { s->ns += x.ns; s->cycles += x.cycles - none.cycles; s->insns += x.insns - none.insns; }
/* The two in turn, 40 times; the least of each counts, less what the counting costs. */
static void measure(const TrjittKind *k, const LeanSvmCompiledProgram *prog, const Run *r, Sum *s) {
    TrjittNativeCtx c; Cost a = {1e18, 1e18, 1e18}, b = a, none = a, t;
    for (int i = 0; i < 40; i++) {
        t = cost_now(); cost_least(&none, t, cost_now());
        ready(&c, r, r->in); t = cost_now(); (void)trjitt_kind_exec(k, &c); cost_least(&a, t, cost_now());
        ready(&c, r, r->in); t = cost_now(); (void)trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)prog, &c); cost_least(&b, t, cost_now());
    }
    add(&s->kind, a, none); add(&s->prog, b, none); s->timed++;
}
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "kind_run_replay ELF_DIR RUN_FILE...\n"); return 2; }
    with_calls = getenv("KIND_CALLS") != NULL; setvbuf(stdout, NULL, _IOLBF, 0U);
    stack = aligned_alloc(4096U, STACK); heap = aligned_alloc(4096U, 1U << 20);
    Run *R = calloc((size_t)argc, sizeof(Run)); int nr = 0, kinds = 0, built = 0; Sum all = {0};
    for (int i = 2; i < argc; i++) if (load(&R[nr], argv[i]) && R[nr].heap <= (1U << 20)) nr++;
    for (int i = 0; i < nr; i++) {
        if (R[i].kind >= 0) continue;
        const Run *m[4096]; int n = 0;
        for (int j = i; j < nr && n < 4096; j++) if (R[j].kind < 0 && !memcmp(R[j].pid, R[i].pid, 32U) && !memcmp(R[j].tag, R[i].tag, 8U)) { R[j].kind = i; m[n++] = &R[j]; }
        if (n <= LEARN) continue;
        kinds++;
        char path[4200], hex[65], why[200] = ""; for (int j = 0; j < 32; j++) snprintf(hex + 2 * j, 3U, "%02x", R[i].pid[j]);
        snprintf(path, sizeof(path), "%s/%s", argv[1], hex);
        uint64_t z; uint8_t *elf = slurp(path, &z); if (!elf) continue;
        LeanSvmCompiledProgram *prog = NULL;
        const int loads = lean_svm_jit_compile_program(elf, z, &prog) == 0; const double t1 = now(); TrjittKind *k = loads ? learn(prog, m, LEARN, elf, z, why) : NULL; const double ms = (now() - t1) / 1e6;
        if (!k) { printf("%.8s %02x%02x runs %d: %s\n", hex, R[i].tag[0], R[i].tag[1], n, loads ? why : "the program does not compile"); lean_svm_jit_free_program(prog); free(elf); continue; }
        built++; Sum s = {0};
        for (int j = LEARN; j < n; j++) {
            const Run *r = m[j]; long nc = 0; const int got = once(k, prog, r, r->in, -1, &nc);
            s.runs++; s.wrong += got < 0; if (got != 1) continue;
            s.hits++; measure(k, prog, r, &s);
            if (s.hits > 8) continue;
            for (long q = 0; q < nc && q < 64; q++) { s.cut++; const int x = once(k, prog, r, r->in, q, NULL); s.wrong += x != 0; }
            uint8_t *in = malloc(r->n);
            for (int q = 0; q < 60; q++) {
                memcpy(in, r->in, r->n); in[(uint64_t)rand() * 7919U % r->n] ^= (uint8_t)(1U << (rand() % 8));
                const int x = once(k, prog, r, in, -1, NULL); s.wrong += x < 0; s.kept_back += x == 0;
            }
            free(in);
        }
        uint64_t st[6]; trjitt_kind_stats(k, st); const double t = (double)(s.timed ? s.timed : 1); const Cost zero = {0};
        printf("%.8s %02x%02x runs %d: %llu steps, %llu nodes, %llu operations, %llu instructions, %llu bytes, %.0f ms; hits %ld of %ld, WRONG %ld; cut %ld, not hit on changed input %ld; %.0f -> %.0f ns, %.0f -> %.0f cycles, %.0f -> %.0f instructions\n", hex, R[i].tag[0], R[i].tag[1], n,
               (unsigned long long)(st[1] / (st[0] ? st[0] : 1U)), (unsigned long long)st[2], (unsigned long long)st[3], (unsigned long long)st[4], (unsigned long long)st[5], ms, s.hits, s.runs, s.wrong, s.cut, s.kept_back,
               s.prog.ns / t, s.kind.ns / t, s.prog.cycles / t, s.kind.cycles / t, s.prog.insns / t, s.kind.insns / t);
        all.hits += s.hits; all.runs += s.runs; all.wrong += s.wrong; all.cut += s.cut; all.kept_back += s.kept_back; add(&all.prog, s.prog, zero); add(&all.kind, s.kind, zero);
        trjitt_kind_free(k); lean_svm_jit_free_program(prog); free(elf);
    }
    printf("kinds %d of %d; hits %ld of %ld, WRONG %ld; cut short %ld, no hit on changed input %ld; on hits %.0f -> %.0f us, %.0f -> %.0f thousand cycles, %.0f -> %.0f thousand instructions\n", built, kinds, all.hits, all.runs, all.wrong, all.cut, all.kept_back, all.prog.ns / 1e3, all.kind.ns / 1e3, all.prog.cycles / 1e3, all.kind.cycles / 1e3, all.prog.insns / 1e3, all.kind.insns / 1e3);
    return all.wrong != 0 || all.hits == 0;
}
