// SPDX-License-Identifier: Apache-2.0
/* kind_run_replay: kinds made from some runs of mainnet programs, on the other runs, natively.
 *   kind_run_replay ELF_DIR RUN_FILE...
 * A run file is what keep_run_replay reads: the program's address, its accounts and instruction, and what came of it. Runs are of one kind if they have the
 * program and the first eight bytes of the instruction in common. Each kind learns from its first three runs that end well. On every hit the result, the units, the
 * return data, the whole input region and the accounts that called programs left must be what the program's own image makes of them. Then the run is cut short at
 * each of its system calls, and repeated on input with a bit changed: whenever it does not hit, every byte of the input must be as before, the stack and the heap must be
 * zero, and the host's region table as the host left it. Runs that are cut short are done twice: the library takes the journal back itself, and with the proved program.
 * A called program that changes the length of an account's data must make the kind miss: the host here also does that behind calls that do not.
 * With KIND_CALLS in the environment calls into other programs are made, with those programs' own images (`kind_host.h`); without it they stop the run.
 * With KIND_REGIONS the accounts' data are regions of their own. With KIND_ROOMS the kind is told that the room behind the data is empty.
 * KIND_WHY says what was wrong.
 * A run that does not hit is tried once more before it counts as a miss: the first run of new code may only widen what the code may write.
 * Times, cycles and instructions are the least of 40 calls for each run, then the mean over the runs that hit; for misses of 20 calls, of up to 24 runs for each hit. */
#include "kind_host.h"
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

enum { LEARN = 3 };
#define UNDO_IMAGE (1U << 31)   /* TRJITT_KIND_UNDO_IMAGE, `ffi/kind_run.h` */
static uint32_t how; static int loud;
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
static TrjittKind *learn(const LeanSvmCompiledProgram *prog, const Run *const *rs, int n, const uint8_t *elf, uint64_t elf_len, char *why) {
    Notes j = {0}; TrjittNativeCtx c;
    wr(wr(wr(wr(wr(note_room(&j, 40U), 2U), STACK), rs[0]->heap), 2U), (uint64_t)n);
    uint8_t *p = note_room(&j, 64U); memcpy(p, RENT_ID, 32U); wr(p + 32, 17U); memcpy(p + 40, rs[0]->rent, 17U);
    p = note_room(&j, 80U); memcpy(p, CLOCK_ID, 32U); wr(p + 32, 40U);
    for (int i = 0; i < n; i++) {
        ready(&c, rs[i], rs[i]->in);
        wr(wr(wr(wr(note_room(&j, 32U), rs[i]->r2), rs[i]->units), c.ext_regions_count), c.input_len);
        memcpy(note_room(&j, (c.input_len + 7U) & ~7ULL), c.input_ptr, c.input_len);
        for (uint64_t q = 0; q < c.ext_regions_count; q++) { const TrjittExtRegion *e = &c.ext_regions_ptr[q];
            wr(wr(wr(note_room(&j, 24U), e->vm_addr), e->len), e->flags != 0U); memcpy(note_room(&j, (e->len + 7U) & ~7ULL), e->host_ptr, e->len); }
        const uint64_t at_ = j.n; (void)note_room(&j, 8U); j.calls = 0U;
        vm.notes = &j; if (with_calls) (void)trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)prog, &c); vm.notes = NULL;
        wr(j.b + at_, j.calls);
    }
    TrjittKind *k = NULL; const int64_t rc = trjitt_kind_build(elf, elf_len, (const uint64_t *)(void *)j.b, j.n / 8U, &k, why, 200U);
    if (rc != 0 && rc != 1) snprintf(why, 200U, "status %lld", (long long)rc);
    free(j.b); return k;
}
/* An error that the program returns itself is an end too. */
static int ends_well(const LeanSvmCompiledProgram *prog, const Run *r) {
    TrjittNativeCtx c; ready(&c, r, r->in); return trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)prog, &c) == 0 && c.exit_code == TRJITT_HOST_EXIT_OK;
}

typedef struct { long hits, runs, wrong, cut, kept_back; Cost prog, kind, miss; long timed, missed; } Sum;
/* One run on the kind. 1: a hit, and the program's own image agrees. 0: no hit, nothing changed. -1: wrong. */
static int once(const TrjittKind *k, const LeanSvmCompiledProgram *prog, const Run *r, const uint8_t *in, long cut, long *n_calls) {
    TrjittNativeCtx c, d; static uint8_t *mine; static uint64_t mine_len;
    if (mine_len < r->n) { free(mine); mine_len = r->n; mine = malloc(mine_len); }
    ready(&c, r, in); stop_at = cut;
    static TrjittExtRegion table[2 * ACCTS + 2]; const uint64_t n_table = c.ext_regions_count; if (n_table) memcpy(table, c.ext_regions_ptr, n_table * sizeof(table[0]));
    const int got = trjitt_kind_exec_with(k, &c, how);
    stop_at = -1; if (n_calls) *n_calls = calls;
    if (got == 2) take_back(&c, in);
    regions_close(&c);
    if (got != 1) {
        int same = (got == 0 || got == 2) && !memcmp(buf, in, r->n) && c.cu == (int64_t)r->units && c.regs[1] == 0x400000000ULL && c.regs[2] == r->r2;
        for (uint64_t i = 0; i < STACK && same; i++) same = stack[i] == 0U;
        for (uint64_t i = 0; i < c.heap_len && same; i++) same = heap[i] == 0U;
        same = same && c.stack_wlen == STACK && c.heap_wlen == c.heap_len && c.input_wlen == c.input_len && c.ext_regions_count == n_table && (n_table ? c.ext_regions_ptr == reg.t : c.ext_regions_ptr == NULL);
        /* a region that was still to be copied may be a copy now */
        for (uint64_t i = 0; i < n_table && same; i++) same = table[i].vm_addr == reg.t[i].vm_addr && table[i].len == reg.t[i].len && (table[i].flags == reg.t[i].flags || (table[i].flags == TRJITT_EXT_REGION_COW && reg.t[i].flags == TRJITT_EXT_REGION_WRITABLE));
        if (!same && loud) {
            uint64_t i = 0; while (i < r->n && buf[i] == in[i]) i++;
            printf("  not as before: %d, input at %llu of %llu, units %lld of %llu, after %ld calls, cut at %ld\n", got, (unsigned long long)i, (unsigned long long)r->n, (long long)c.cu, (unsigned long long)r->units, calls, cut);
        }
        return same ? 0 : -1;
    }
    memcpy(mine, buf, r->n); const uint64_t r0 = c.regs[0], left = bank_hash(); const int64_t cu = c.cu;
    ready(&d, r, in);
    (void)trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)prog, &d); regions_close(&d);
    const int same = d.exit_code == TRJITT_HOST_EXIT_OK && d.regs[0] == r0 && d.cu == cu && bank_hash() == left && !memcmp(mine, buf, r->n);
    if (!same && loud) {
        uint64_t i = 0; while (i < r->n && buf[i] == mine[i]) i++;
        printf("  a wrong hit: exit %u, r0 %llu and %llu, units %lld and %lld, accounts %d, input at %llu of %llu\n", d.exit_code, (unsigned long long)d.regs[0], (unsigned long long)r0, (long long)d.cu, (long long)cu, bank_hash() == left, (unsigned long long)i, (unsigned long long)r->n);
    }
    return same ? 1 : -1;
}
static void add(Cost *s, Cost x, Cost none) { s->ns += x.ns; s->cycles += x.cycles - none.cycles; s->insns += x.insns - none.insns; }
/* The two in turn, 40 times; the least of each counts, less what the counting costs. */
static void measure(const TrjittKind *k, const LeanSvmCompiledProgram *prog, const Run *r, Sum *s) {
    TrjittNativeCtx c; Cost a = {1e18, 1e18, 1e18}, b = a, none = a, t;
    for (int i = 0; i < 40; i++) {
        t = cost_now(); cost_least(&none, t, cost_now());
        ready(&c, r, r->in); t = cost_now(); (void)trjitt_kind_exec_with(k, &c, how); cost_least(&a, t, cost_now());
        ready(&c, r, r->in); t = cost_now(); (void)trjitt_host_exec_program((const struct LeanSvmCompiledProgram *)prog, &c); cost_least(&b, t, cost_now());
    }
    add(&s->kind, a, none); add(&s->prog, b, none); s->timed++;
}
/* A run that does not hit, on the kind alone. */
static void measure_miss(const TrjittKind *k, const Run *r, const uint8_t *in, long cut, Sum *s) {
    TrjittNativeCtx c; Cost a = {1e18, 1e18, 1e18}, none = a, t;
    for (int i = 0; i < 20; i++) {
        t = cost_now(); cost_least(&none, t, cost_now());
        ready(&c, r, in); stop_at = cut; t = cost_now(); (void)trjitt_kind_exec_with(k, &c, how); cost_least(&a, t, cost_now()); stop_at = -1;
    }
    add(&s->miss, a, none); s->missed++;
}
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "kind_run_replay ELF_DIR RUN_FILE...\n"); return 2; }
    elf_dir = argv[1]; loud = getenv("KIND_WHY") != NULL; with_calls = getenv("KIND_CALLS") != NULL; with_regions = getenv("KIND_REGIONS") != NULL; how = getenv("KIND_ROOMS") ? TRJITT_KIND_EMPTY_ROOMS : 0U; setvbuf(stdout, NULL, _IOLBF, 0U);
    Run *R = calloc((size_t)argc, sizeof(Run)); int nr = 0, kinds = 0, built = 0; Sum all = {0};
    for (int i = 2; i < argc; i++) if (load(&R[nr], argv[i])) nr++;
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
        const int loads = lean_svm_jit_compile_program(elf, z, &prog) == 0; const double t1 = now(); if (loads) { int w = 0; for (int j = 0; j < n; j++) if (ends_well(prog, m[j])) m[w++] = m[j]; if (w <= LEARN) { printf("%.8s %02x%02x runs %d: %d end well, a call to %08x was not answered\n", hex, R[i].tag[0], R[i].tag[1], n, w, unanswered); lean_svm_jit_free_program(prog); free(elf); continue; } n = w; }
        TrjittKind *k = loads ? learn(prog, m, LEARN, elf, z, why) : NULL; const double ms = (now() - t1) / 1e6;
        if (!k) { printf("%.8s %02x%02x runs %d: %s\n", hex, R[i].tag[0], R[i].tag[1], n, loads ? why : "the program does not compile"); lean_svm_jit_free_program(prog); free(elf); continue; }
        built++; Sum s = {0};
        for (int j = LEARN; j < n; j++) {
            const Run *r = m[j]; long nc = 0; int got = once(k, prog, r, r->in, -1, &nc);
            /* a miss can be the runtime letting the code write further up the stack or the heap for the next run, which it could not start again once the host had
             * heard of this one: the run a second time says whether the kind holds for it */
            if (got == 0) got = once(k, prog, r, r->in, -1, &nc);
            s.runs++; s.wrong += got < 0; if (got != 1) continue;
            s.hits++; measure(k, prog, r, &s);
            if (s.hits > 8) continue;
            (void)once(k, prog, r, r->in, -1, &nc);     /* the library may have begun the first run twice; this one it does not */
            for (long q = 0; q < nc && q < 64; q++) { s.cut++; for (int how_ = 0; how_ < 2; how_++) { how ^= UNDO_IMAGE; const int x = once(k, prog, r, r->in, q, NULL); s.wrong += x != 0; } if (q < 4) measure_miss(k, r, r->in, q, &s); }
            const uint64_t made = n_inner; (void)once(k, prog, r, r->in, -1, NULL);
            if (n_inner != made) { s.cut++; grows = 1; const int x = once(k, prog, r, r->in, -1, NULL); grows = 0; s.wrong += x != 0; }
            uint8_t *in = malloc(r->n); int timed = 0;
            for (int q = 0; q < 60; q++) {
                memcpy(in, r->in, r->n); in[(uint64_t)rand() * 7919U % r->n] ^= (uint8_t)(1U << (rand() % 8));
                const int x = once(k, prog, r, in, -1, NULL); s.wrong += x < 0; s.kept_back += x == 0; if (x == 0 && timed++ < 20) measure_miss(k, r, in, -1, &s);
            }
            free(in);
        }
        uint64_t st[6]; trjitt_kind_stats(k, st); const double t = (double)(s.timed ? s.timed : 1); const Cost zero = {0}; const double m_ = (double)(s.missed ? s.missed : 1);
        printf("%.8s %02x%02x runs %d: %llu steps, %llu nodes, %llu operations, %llu instructions, %llu bytes, %.0f ms; hits %ld of %ld, WRONG %ld; cut %ld, not hit on changed input %ld; %.0f -> %.0f ns, %.0f -> %.0f cycles, %.0f -> %.0f instructions; %ld misses: %.0f ns, %.0f cycles, %.0f instructions\n", hex, R[i].tag[0], R[i].tag[1], n,
               (unsigned long long)(st[1] / (st[0] ? st[0] : 1U)), (unsigned long long)st[2], (unsigned long long)st[3], (unsigned long long)st[4], (unsigned long long)st[5], ms, s.hits, s.runs, s.wrong, s.cut, s.kept_back,
               s.prog.ns / t, s.kind.ns / t, s.prog.cycles / t, s.kind.cycles / t, s.prog.insns / t, s.kind.insns / t, s.missed, s.miss.ns / m_, s.miss.cycles / m_, s.miss.insns / m_);
        all.hits += s.hits; all.runs += s.runs; all.wrong += s.wrong; all.cut += s.cut; all.kept_back += s.kept_back; add(&all.prog, s.prog, zero); add(&all.kind, s.kind, zero); add(&all.miss, s.miss, zero); all.missed += s.missed;
        trjitt_kind_free(k); lean_svm_jit_free_program(prog); free(elf);
    }
    printf("kinds %d of %d; hits %ld of %ld, WRONG %ld; cut short %ld, no hit on changed input %ld; on hits %.0f -> %.0f us, %.0f -> %.0f thousand cycles, %.0f -> %.0f thousand instructions; %ld misses, for one %.0f ns, %.0f cycles, %.0f instructions\n", built, kinds, all.hits, all.runs, all.wrong, all.cut, all.kept_back, all.prog.ns / 1e3, all.kind.ns / 1e3, all.prog.cycles / 1e3, all.kind.cycles / 1e3, all.prog.insns / 1e3, all.kind.insns / 1e3, all.missed, all.miss.ns / (double)(all.missed ? all.missed : 1), all.miss.cycles / (double)(all.missed ? all.missed : 1), all.miss.insns / (double)(all.missed ? all.missed : 1));
    if (with_calls) printf("calls into other programs that went well %llu, changed a length %llu, failed %llu\n", (unsigned long long)n_inner, (unsigned long long)n_resized, (unsigned long long)n_failed);
    return all.wrong != 0 || all.hits == 0;
}
