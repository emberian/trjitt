// SPDX-License-Identifier: Apache-2.0
/*
 * tests/kind_facts_replay.c
 * Kinds that are made for facts (job version 3 of `trjitt_kind_build`, include/trjitt_kind.h), on calls that a validator executed.
 *
 *     kind_facts_replay <program.so> <file.env>...
 *
 * An envelope file (Trjitt/SlotSpecEnvelope.lean; scripts/slot-spec-envelopes writes them) has calls of one program with the same accounts. The bytes that its mask leaves are the
 * facts, and what its second mask names is what calls into other programs may change. For each file: a kind is made from up to three calls that ended well; the program's own image
 * must reproduce every recorded call; the kind must give the same result, units and input wherever it hits; after a miss the input must be as it was and the stack and the heap
 * zero. Then two controls: a run whose units do not suffice must not hit, and one that starts with another key in the first account must be refused, unless no run read it. System calls are answered from the recording, by their name and the units that are left, for the kind makes fewer of them.
 * It prints the time of both, the least of KIND_ROUNDS runs in turn (default 400), the answers of the recording included.
 * Fails if anything is wrong; a kind that is not made or misses is reported and counts as a failure only with --must-hit in front.
 *
 *   cc -std=gnu11 -O2 -Wall -Wextra -Iinclude -Itests tests/kind_facts_replay.c -L.lake/build/lib -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o kind_facts_replay
 */
#include "lean_svm_jit.h"
#include "trjitt_host.h"
#include "trjitt_kind.h"
#include "elf_image.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define INVOKE_C 0xa22b9c85U
#define INVOKE_RUST 0xd7449092U

typedef struct { uint32_t hash; uint64_t r[5], before, after, r0, failed, n_edits; const uint8_t *edits; } Event;
typedef struct { const uint8_t *input, *final; uint64_t cu, left, r0, status, n_events; Event *events; } Call;
typedef struct { const Call *call; uint64_t next; int lost; } Answers;

static int failures;
static uint64_t take(const uint8_t **p) { uint64_t v; memcpy(&v, *p, 8U); *p += 8; return v; }
static const uint8_t *blob(const uint8_t **p, uint64_t *n) { *n = take(p); const uint8_t *b = *p; *p += *n; return b; }
static uint64_t now_ns(void) {
#ifdef __APPLE__
    return clock_gettime_nsec_np(CLOCK_UPTIME_RAW);     /* CLOCK_MONOTONIC counts microseconds there */
#else
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000ULL + (uint64_t)t.tv_nsec;
#endif
}

static uint8_t *at(const TrjittNativeCtx *c, uint64_t a, uint64_t n) {
    const struct { uint64_t base, len; uint8_t *p; } r[3] = {
        { 0x200000000ULL, c->stack_len, (uint8_t *)c->stack_ptr }, { 0x300000000ULL, c->heap_len, (uint8_t *)c->heap_ptr }, { 0x400000000ULL, c->input_len, (uint8_t *)c->input_ptr } };
    for (int i = 0; i < 3; i++) if (a >= r[i].base && a - r[i].base <= r[i].len && n <= r[i].len - (a - r[i].base)) return r[i].p + (a - r[i].base);
    return NULL;
}
/* The recorded call that was made with these units. The program's own image makes all of them in turn; a kind leaves some out. */
static int64_t answer(TrjittNativeCtx *c) {
    Answers *w = c->user_data;
    uint64_t i = w->next;
    while (i < w->call->n_events && w->call->events[i].before > (uint64_t)c->cu) i++;
    const Event *e = &w->call->events[i];
    if (c->fault_kind != TRJITT_FAULT_NONE || i >= w->call->n_events || e->before != (uint64_t)c->cu || e->hash != c->syscall_id || e->failed) {
        w->lost = 1;
        c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
        return 1;
    }
    w->next = i + 1U;
    const uint8_t *p = e->edits;
    for (uint64_t k = 0; k < e->n_edits; k++) {
        uint64_t n, a = take(&p);
        const uint8_t *b = blob(&p, &n);
        uint8_t *d = at(c, a, n);
        if (!d) { w->lost = 1; c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
        memcpy(d, b, (size_t)n);
    }
    c->cu = (int64_t)e->after;
    c->regs[0] = e->r0;
    trjitt_host_regions_unchanged(c);
    return 0;
}

typedef struct { uint8_t *input, *stack, *heap; size_t input_len, stack_len, heap_len; } Mem;
/* The 10,240 bytes behind every account's data are zero, as the runtime writes them: then a host may promise it (TRJITT_KIND_EMPTY_ROOMS). */
static int empty_rooms(const uint8_t *in, uint64_t len) {
    uint64_t n, p = 8U;
    if (len < 8U) return 0;
    memcpy(&n, in, 8U);
    for (uint64_t i = 0; i < n; i++) {
        uint64_t d;
        if (p >= len) return 0;
        if (in[p] != 0xFFU) { p += 8U; continue; }
        if (len - p < 88U) return 0;
        memcpy(&d, in + p + 80U, 8U);
        const uint64_t room = p + 88U + d, end = ((room + 10240U + 7U) & ~7ULL) + 8U;
        if (d > len || end > len) return 0;
        for (uint64_t k = room; k < room + 10240U; k++) if (in[k]) return 0;
        p = end;
    }
    return 1;
}
static int all_zero(const uint8_t *p, size_t n) { for (size_t i = 0; i < n; i++) if (p[i]) return 0; return 1; }

/* 1: a hit, or the program ended; `ns`: its time. */
static int run(const LoadedProgram *lp, const TrjittHostProgram *prog, const TrjittKind *kind, const Call *k, uint64_t cu, const uint64_t regs[11], Mem *m, uint32_t flags, TrjittNativeCtx *c, uint64_t *ns) {
    Answers w = { .call = k };
    memcpy(m->input, k->input, m->input_len);
    memset(m->stack, 0, m->stack_len);
    memset(m->heap, 0, m->heap_len);
    memset(c, 0, sizeof(*c));
    memcpy(c->regs, regs, sizeof(c->regs));
    c->cu = (int64_t)cu;
    c->rodata_ptr = lp->rodata; c->rodata_len = lp->rodata_len; c->rodata_vaddr = lp->rodata_vaddr;
    c->stack_ptr = c->stack_wptr = m->stack; c->stack_len = c->stack_wlen = m->stack_len;
    c->heap_ptr = c->heap_wptr = m->heap; c->heap_len = c->heap_wlen = m->heap_len;
    c->input_ptr = c->input_wptr = m->input; c->input_len = c->input_wlen = m->input_len;
    c->syscall_trampoline = answer;
    c->user_data = &w;
    const uint64_t t0 = now_ns();
    const int64_t r = kind ? trjitt_kind_exec_with(kind, c, flags) : trjitt_host_exec(prog, c);
    *ns = now_ns() - t0;
    if (kind) return (int)r;
    return r == 0 && c->exit_code == TRJITT_HOST_EXIT_OK && !w.lost;
}

typedef struct { uint64_t *w; size_t n, room; } Job;
static void put(Job *j, uint64_t v) {
    if (j->n == j->room) { j->room = j->room ? 2U * j->room : 4096U; j->w = realloc(j->w, j->room * 8U); if (!j->w) abort(); }
    j->w[j->n++] = v;
}
static void put_bytes(Job *j, const uint8_t *b, uint64_t n) { for (uint64_t i = 0; i < n; i += 8U) { uint64_t v = 0; memcpy(&v, b + i, n - i < 8U ? (size_t)(n - i) : 8U); put(j, v); } }
/* The pieces of the input where the mask is zero (`set` = 0) or not; with their bytes if `bytes` is not NULL. */
static void put_pieces(Job *j, const uint8_t *mask, uint64_t n, int set, const uint8_t *bytes) {
    const size_t count = j->n;
    put(j, 0U);
    for (uint64_t i = 0; i < n; i++) {
        if ((mask[i] != 0) != set) continue;
        uint64_t e = i;
        while (e < n && (mask[e] != 0) == set) e++;
        put(j, 0x400000000ULL + i); put(j, e - i);
        if (bytes) put_bytes(j, bytes + i, e - i);
        j->w[count]++;
        i = e;
    }
}

/* What the call left as return data: what the program read of it before its next call into another program. */
static void put_return_data(Job *j, const Call *k, uint64_t e) {
    uint8_t id[32] = { 0 }, data[1024] = { 0 };
    uint64_t size = 0;
    for (e++; e < k->n_events && k->events[e].hash != INVOKE_C && k->events[e].hash != INVOKE_RUST; e++) {
        const Event *v = &k->events[e];
        if (v->hash != 0x5d2245e4U || v->r0 > sizeof(data)) continue;       /* sol_get_return_data(buffer, its length, id) */
        size = v->r0;
        const uint8_t *q = v->edits;
        for (uint64_t i = 0; i < v->n_edits; i++) {
            uint64_t n;
            const uint64_t a = take(&q);
            const uint8_t *b = blob(&q, &n);
            for (uint64_t x = 0; x < n; x++) {
                if (a + x - v->r[0] < size && a + x - v->r[0] < v->r[1]) data[a + x - v->r[0]] = b[x];
                if (a + x - v->r[2] < 32U) id[a + x - v->r[2]] = b[x];
            }
        }
        if (v->r[1]) break;     /* a first call with an empty buffer only asks for the length */
    }
    put_bytes(j, id, 32U); put(j, size); put_bytes(j, data, size);
}

static void envelope(const LoadedProgram *lp, const TrjittHostProgram *prog, const uint8_t *elf, uint64_t elf_len, const char *path, int must_hit) {
    uint64_t len = 0, n = 0;
    uint8_t *file = read_entire_file(path, &len);
    if (!file || len < 8U || memcmp(file, "SENV0001", 8U) != 0) { printf("%s: not an envelope file\n", path); failures++; free(file); return; }
    const uint8_t *p = file + 8;
    uint64_t regs[11];
    for (int i = 0; i < 11; i++) regs[i] = take(&p);
    Mem m = { 0 };
    m.stack_len = (size_t)take(&p); m.heap_len = (size_t)take(&p);
    const uint8_t *mask = blob(&p, &n), *inner = blob(&p, &n);
    m.input_len = (size_t)n;
    m.input = malloc(m.input_len + 1U); m.stack = malloc(m.stack_len); m.heap = malloc(m.heap_len + 1U);
    if (!m.input || !m.stack || !m.heap) abort();
    Job sysvars = { 0 }, runs = { 0 }, job = { 0 };
    const uint64_t n_sysvars = take(&p);
    for (uint64_t i = 0; i < n_sysvars; i++) { const uint8_t *id = blob(&p, &n); put_bytes(&sysvars, id, 32U); const uint8_t *b = blob(&p, &n); put(&sysvars, n); put_bytes(&sysvars, b, n); }
    const uint64_t n_calls = take(&p);
    Call *calls = calloc((size_t)n_calls + 1U, sizeof(*calls));
    if (!calls) abort();
    uint64_t learned = 0;
    const uint8_t *facts_from = NULL;
    for (uint64_t i = 0; i < n_calls; i++) {
        Call *k = &calls[i];
        k->input = blob(&p, &n); k->final = blob(&p, &n);
        k->cu = take(&p); k->left = take(&p); k->r0 = take(&p); k->status = take(&p); k->n_events = take(&p);
        k->events = calloc((size_t)k->n_events + 1U, sizeof(Event));
        if (!k->events) abort();
        uint64_t calls_out = 0;
        for (uint64_t e = 0; e < k->n_events; e++) {
            Event *v = &k->events[e];
            v->hash = (uint32_t)take(&p);
            for (int r = 0; r < 5; r++) v->r[r] = take(&p);
            v->before = take(&p); v->after = take(&p); v->r0 = take(&p); v->failed = take(&p); v->n_edits = take(&p);
            v->edits = p;
            for (uint64_t q = 0; q < v->n_edits; q++) { (void)take(&p); (void)blob(&p, &n); }
            calls_out += v->hash == INVOKE_C || v->hash == INVOKE_RUST;
        }
        if (k->status != 0U || learned == 3U) continue;
        learned++;
        if (!facts_from) facts_from = k->input;
        put(&runs, regs[2]); put(&runs, k->cu); put(&runs, 0U); put(&runs, m.input_len); put_bytes(&runs, k->input, m.input_len);
        put(&runs, calls_out);
        for (uint64_t e = 0; e < k->n_events; e++) {
            const Event *v = &k->events[e];
            if (v->hash != INVOKE_C && v->hash != INVOKE_RUST) continue;
            put(&runs, v->r0); put(&runs, v->after);
            const size_t count = runs.n;
            put(&runs, 0U);
            const uint8_t *q = v->edits;
            for (uint64_t i2 = 0; i2 < v->n_edits; i2++) { const uint64_t a = take(&q); const uint8_t *b = blob(&q, &n); if (a < 0x400000000ULL) continue; put(&runs, a); put(&runs, n); put_bytes(&runs, b, n); runs.w[count]++; }
            put_return_data(&runs, k, e);
        }
        put(&runs, 0U);         /* the sysvars are those of the file */
    }
    const char *name = strrchr(path, '/') ? strrchr(path, '/') + 1 : path;
    if (!facts_from) { printf("%s: no call ended well\n", name); goto out; }
    put(&job, 3U); put(&job, m.stack_len); put(&job, m.heap_len); put(&job, n_sysvars); put(&job, learned);
    for (size_t i = 0; i < sysvars.n; i++) put(&job, sysvars.w[i]);
    for (size_t i = 0; i < runs.n; i++) put(&job, runs.w[i]);
    put_pieces(&job, mask, m.input_len, 0, facts_from);
    put_pieces(&job, inner, m.input_len, 1, NULL);
    TrjittKind *kind = NULL;
    char why[256] = "";
    const uint64_t t0 = now_ns();
    const int64_t rc = trjitt_kind_build(elf, elf_len, job.w, job.n, &kind, why, sizeof(why));
    const double ms = (double)(now_ns() - t0) / 1e6;
    if (rc != 0) { printf("%s: no kind (%" PRId64 "): %s, %.0f ms\n", name, rc, why, ms); failures += must_hit; goto out; }
    uint64_t st[6];
    trjitt_kind_stats(kind, st);
    const char *rounds_ = getenv("KIND_ROUNDS");
    const int rounds = rounds_ ? atoi(rounds_) : 400;
    uint64_t hits = 0, good = 0, wrong = 0, best[3] = { 0, 0, 0 }, refused = 0;
    for (uint64_t i = 0; i < n_calls; i++) {
        const Call *k = &calls[i];
        TrjittNativeCtx c;
        uint64_t ns;
        if (k->status != 0U) continue;
        const uint32_t flags = empty_rooms(k->input, m.input_len) ? TRJITT_KIND_EMPTY_ROOMS : 0U;
        if (!run(lp, prog, NULL, k, k->cu, regs, &m, flags, &c, &ns) || (uint64_t)c.cu != k->left || c.regs[0] != k->r0 || memcmp(m.input, k->final, m.input_len)) {
            printf("%s: call %" PRIu64 ": the program's own image does not do what was recorded\n", name, i); failures++; continue;
        }
        good++;
        int r = 0;
        for (int t = 0; t < 3 && r != 1; t++) r = run(lp, prog, kind, k, k->cu, regs, &m, flags, &c, &ns);     /* the first may only widen what it may write */
        if (r != 1) {
            if (r < 0 || memcmp(m.input, k->input, m.input_len) || !all_zero(m.stack, m.stack_len) || !all_zero(m.heap, m.heap_len)) { printf("%s: call %" PRIu64 ": a miss (%d) leaves something\n", name, i, r); wrong++; }
            continue;
        }
        hits++;
        if ((uint64_t)c.cu != k->left || c.regs[0] != k->r0 || memcmp(m.input, k->final, m.input_len)) { printf("%s: call %" PRIu64 ": a wrong hit\n", name, i); wrong++; }
        /* one unit too few */
        const uint64_t used = k->cu - k->left;
        if (used && run(lp, prog, kind, k, used - 1U, regs, &m, flags, &c, &ns) == 1) { printf("%s: call %" PRIu64 ": a hit without the units\n", name, i); wrong++; }
        /* a fact that does not hold: some byte of the first account's key */
        if (m.input_len > 48U && !mask[16]) {
            uint8_t *other = malloc(m.input_len);
            if (!other) abort();
            memcpy(other, k->input, m.input_len);
            other[16] ^= 1U;
            Call changed = *k;
            changed.input = other;
            const int h = run(lp, prog, kind, &changed, k->cu, regs, &m, flags, &c, &ns);
            if (h == 1) {               /* no run read this byte: then the program has to give the same */
                const uint64_t cu = (uint64_t)c.cu, r0 = c.regs[0];
                uint8_t *left = malloc(m.input_len);
                if (!left) abort();
                memcpy(left, m.input, m.input_len);
                if (!run(lp, prog, NULL, &changed, k->cu, regs, &m, flags, &c, &ns) || (uint64_t)c.cu != cu || c.regs[0] != r0 || memcmp(m.input, left, m.input_len)) {
                    printf("%s: call %" PRIu64 ": a hit where a fact did not hold\n", name, i); wrong++;
                }
                free(left);
            } else if (h != 0 || memcmp(m.input, other, m.input_len)) { printf("%s: call %" PRIu64 ": a refused run leaves something\n", name, i); wrong++; }
            else refused++;
            free(other);
        }
        uint64_t least[3] = { UINT64_MAX, UINT64_MAX, UINT64_MAX };
        for (int t = 0; t < rounds; t++) for (int s = 0; s < 3; s++) { (void)run(lp, prog, s ? kind : NULL, k, k->cu, regs, &m, flags | (s == 2 ? TRJITT_KIND_FACTS_HOLD : 0U), &c, &ns); if (ns < least[s]) least[s] = ns; }
        best[0] += least[0]; best[1] += least[1]; best[2] += least[2];
    }
    printf("%s: made in %.0f ms from %" PRIu64 " runs, nodes %" PRIu64 " ops %" PRIu64 " insns %" PRIu64 " bytes %" PRIu64 "; hits %" PRIu64 " of %" PRIu64 ", wrong %" PRIu64, name, ms, st[0], st[2], st[3], st[4], st[5], hits, good, wrong);
    if (hits) printf("; another key refused %" PRIu64 "; ns %" PRIu64 " -> %" PRIu64 " (%.2f), facts known to hold %" PRIu64 " (%.2f)", refused, best[0] / hits, best[1] / hits,
        (double)best[1] / (double)best[0], best[2] / hits, (double)best[2] / (double)best[0]);
    printf("\n");
    failures += (int)wrong + (must_hit && hits < good);
    trjitt_kind_free(kind);
out:
    for (uint64_t i = 0; i < n_calls; i++) free(calls[i].events);
    free(calls); free(sysvars.w); free(runs.w); free(job.w); free(m.input); free(m.stack); free(m.heap); free(file);
}

int main(int argc, char **argv) {
    int a = 1, must_hit = 0;
    if (a < argc && !strcmp(argv[a], "--must-hit")) { must_hit = 1; a++; }
    if (argc - a < 2) { fprintf(stderr, "usage: %s [--must-hit] <program.so> <file.env>...\n", argv[0]); return 2; }
    uint64_t elf_len = 0;
    uint8_t *elf = read_entire_file(argv[a], &elf_len);
    LoadedProgram lp;
    const char *err = elf ? load_program(elf, elf_len, &lp) : "cannot be read";
    if (err) { fprintf(stderr, "%s: %s\n", argv[a], err); return 2; }
    const TrjittHostConfig cfg = { .text_vaddr = lp.text_vaddr, .max_call_depth = 64U };
    TrjittHostProgram *prog = NULL;
    const int64_t rc = trjitt_host_compile_with_config(lp.text, lp.text_len, lp.entry_pc, lp.sbpf_ver, &cfg, &prog);
    if (rc != 0) { fprintf(stderr, "%s: not compiled (%" PRId64 ")\n", argv[a], rc); return 2; }
    for (int i = a + 1; i < argc; i++) envelope(&lp, prog, elf, elf_len, argv[i], must_hit);
    trjitt_host_free(prog);
    free_program(&lp);
    free(elf);
    return failures ? 1 : 0;
}
