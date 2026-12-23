/*
 * tests/region_mem.c
 * Memory syscalls answered from the region table (`trjitt_host_enable_region_mem`) against a
 * host callback that implements them byte by byte.
 *
 * Every script runs twice on equal memory: once with the callback alone, once with the library
 * in front of it. Exit code, r0, compute units, fault fields, all memory and the final region
 * table must agree, and the callback must be asked exactly when the reference says it has to be.
 * Scripts issue eight calls each over tables of 0 to 40 entries (writable, read-only, pending
 * copy-on-write, growable, empty) at entry edges, across entries, in gaps and past 2^64, with
 * overlapping operands, budgets on either side of the charge, stores that trigger the
 * copy-on-write callback between calls, and whole-table swaps from inside the callback.
 *
 *   cc -O2 -Iinclude tests/region_mem.c -L<lib> -lleansvm_jit -Wl,-rpath,<lib> -o region_mem
 */
#undef NDEBUG
#include "trjitt_host.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef REGION_MEM_LOCAL /* test the header without rebuilding the library */
#define LEAN_EXPORT
#include "../ffi/region_mem.h"
#endif

enum { MEMCPY = 0x717cc4a3, MEMMOVE = 0x434371f8, MEMSET = 0x3770fb22, MEMCMP = 0x5fdcde31,
       SWAP = 0x5c2a3178 /* sol_log_64_: the test's host swaps its table on it */ };
enum { MAXR = 40, BACK = 1 << 16, FLAT = 4096, CALLS = 8 };

static uint64_t seed = 0x9E3779B97F4A7C15ULL;
static uint64_t rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed; }
static uint64_t below(uint64_t n) { return rnd() % n; }

typedef struct {
    TrjittHostCtx h;
    TrjittExtRegion table[2][MAXR];
    uint32_t count[2], active;
    uint32_t calls, must, cow;      /* callback uses; uses the reference requires; COW faults */
    uint64_t base, unit;
    uint8_t stack[FLAT], heap[FLAT], input[FLAT], ro[FLAT];
    uint8_t back[BACK], priv[BACK]; /* account data; private copies made on a COW fault */
} World;
static World w[2];

/* Entry holding [va, va + n) entirely, or -1. Linear on purpose. */
static int entry_of(World *x, uint64_t va, uint64_t n) {
    for (uint32_t i = 0; i < x->count[x->active]; i++) {
        TrjittExtRegion *r = &x->table[x->active][i];
        if (va >= r->vm_addr && va - r->vm_addr < r->len && n <= r->len - (va - r->vm_addr)) return (int)i;
    }
    return -1;
}
static uint8_t *flat_at(World *x, uint64_t va, uint64_t n, int store) {
    TrjittNativeCtx *c = &x->h.native;
    const struct { uint64_t v; uint8_t *p; uint64_t len; } f[4] = {
        { 2ULL << 32, c->stack_ptr, store ? c->stack_wlen : c->stack_len },
        { 3ULL << 32, c->heap_ptr,  store ? c->heap_wlen  : c->heap_len },
        { 4ULL << 32, c->input_ptr, store ? c->input_wlen : c->input_len },
        { c->rodata_vaddr, c->rodata_ptr, store ? 0 : c->rodata_len } };
    for (int i = 0; i < 4; i++)
        if (va >= f[i].v && va - f[i].v < f[i].len && n <= f[i].len - (va - f[i].v)) return f[i].p + (va - f[i].v);
    return NULL;
}
static void upgrade(World *x, TrjittExtRegion *r) {
    uint8_t *copy = x->priv + (r->host_ptr - x->back);
    memcpy(copy, r->host_ptr, r->len);
    r->host_ptr = copy;
    r->flags = (r->flags & ~TRJITT_EXT_REGION_COW) | TRJITT_EXT_REGION_WRITABLE;
    x->cow++;
}
/* `direct` is cleared when the library may not resolve this slice on its own. */
static uint8_t *slice(World *x, uint64_t va, uint64_t n, int store, int *direct) {
    uint8_t *p = flat_at(x, va, n, store);
    if (p) return p;
    int i = entry_of(x, va, n);
    if (i < 0) { *direct = 0; return NULL; }
    TrjittExtRegion *r = &x->table[x->active][i];
    if (store && (r->flags & 3U) != 1U) {
        *direct = 0;
        if (!(r->flags & TRJITT_EXT_REGION_COW)) return NULL;
        upgrade(x, r);
    }
    return r->host_ptr + (va - r->vm_addr);
}
static int64_t stop(TrjittNativeCtx *c, uint32_t code) { c->exit_code = code; return code; }

static int64_t host(TrjittNativeCtx *c) {
    /* Guesses may hold anything: near misses, indices past the table, noise. */
    static uint32_t noise = 1;
    for (unsigned i = 0; i < TRJITT_REGION_GUESS_COUNT; i++, noise = noise * 2654435761U + 7U)
        c->region_guess[i] = noise & 0x8000U ? (noise >> 16) % (MAXR + 2) : noise;
    World *x = trjitt_host_ctx_data(c);
    x->calls++;
    if (c->fault_kind == TRJITT_FAULT_STORE_AV) {
        x->must++;
        int i = entry_of(x, c->fault_vaddr, c->fault_len);
        if (i < 0 || !(x->table[x->active][i].flags & TRJITT_EXT_REGION_COW)) return stop(c, TRJITT_HOST_EXIT_ACCESS_VIOL);
        upgrade(x, &x->table[x->active][i]);
        c->fault_kind = 0;
        return 0;
    }
    uint64_t a = c->regs[1], b = c->regs[2], n = c->regs[3], o = c->regs[4];
    if (c->syscall_id == SWAP) {
        x->must++;
        x->active ^= 1U;
        c->ext_regions_ptr = x->table[x->active];
        c->ext_regions_count = x->count[x->active];
        c->regs[0] = 0;
        return 0;
    }
    int direct = 1;
    uint64_t cost = n / x->unit > x->base ? n / x->unit : x->base;
    int64_t rc = 0;
    if ((uint64_t)c->cu < cost) { direct = 0; c->cu = 0; rc = stop(c, TRJITT_HOST_EXIT_OOC); goto out; }
    c->cu -= (int64_t)cost;
    if (c->syscall_id == MEMCMP) {
        uint8_t *p = n ? slice(x, a, n, 0, &direct) : NULL, *q = n ? slice(x, b, n, 0, &direct) : NULL;
        if (n && (!p || !q)) { rc = stop(c, TRJITT_HOST_EXIT_ACCESS_VIOL); goto out; }
        int32_t d = 0;
        for (uint64_t i = 0; i < n && !d; i++) d = (int32_t)p[i] - (int32_t)q[i];
        uint8_t *r = slice(x, o, 4, 1, &direct);
        if (!r || (o & 3U)) { direct = 0; rc = stop(c, TRJITT_HOST_EXIT_ACCESS_VIOL); goto out; }
        if ((uintptr_t)r & 3U) direct = 0;
        memcpy(r, &d, 4);
    } else if (n) {
        if (c->syscall_id == MEMCPY && (a > b ? a - b : b - a) < n) { direct = 0; rc = stop(c, TRJITT_HOST_EXIT_SYSCALL_ABORT); goto out; }
        uint8_t *s = c->syscall_id == MEMSET ? NULL : slice(x, b, n, 0, &direct);
        if (c->syscall_id != MEMSET && !s) { rc = stop(c, TRJITT_HOST_EXIT_ACCESS_VIOL); goto out; }
        uint8_t *d = slice(x, a, n, 1, &direct);
        if (!d) { rc = stop(c, TRJITT_HOST_EXIT_ACCESS_VIOL); goto out; }
        if (s && (s = slice(x, b, n, 0, &direct)) == NULL) abort(); /* the upgrade may have moved it */
        uint8_t *tmp = malloc(n);
        for (uint64_t i = 0; i < n; i++) tmp[i] = s ? s[i] : (uint8_t)b;
        for (uint64_t i = 0; i < n; i++) d[i] = tmp[i];
        free(tmp);
    }
    c->regs[0] = 0;
out:
    x->must += !direct;
    return rc;
}

/* One sorted, disjoint table above the first input region. Entries may touch. */
static void make_table(World *x, int t) {
    uint32_t n = below(8) == 0 ? 0 : 1 + (uint32_t)below(below(3) ? 6 : MAXR);
    uint64_t va = (4ULL << 32) + (below(2) ? FLAT : FLAT + below(500)), off = below(16);
    x->count[t] = n;
    for (uint32_t i = 0; i < n; i++) {
        static const uint32_t flags[] = { 1, 1, 1, 5, 0, 0, 2, 6, 3 };
        uint64_t len = below(10) == 0 ? 0 : 1 + below(below(4) ? 300 : 1500);
        x->table[t][i] = (TrjittExtRegion){ va, len, x->back + off, flags[below(9)], i };
        va += len + (below(3) ? 0 : 1 + below(80));
        if (!len) va++;                                     /* start addresses stay distinct */
        off += len + (below(2) ? 0 : below(16));
        assert(off <= BACK);
    }
}
static int tame; /* this script stays inside regions it may use */
static uint64_t address(World *x) {
    if (tame) {
        for (int k = 0; k < 20 && x->count[0]; k++) {
            TrjittExtRegion *r = &x->table[0][below(x->count[0])];
            if (r->len > 210 && ((r->flags & 3U) == 1U || below(6) == 0)) return r->vm_addr + below(r->len - 200);
        }
        return (2 + below(2)) << 32 | below(FLAT - 200);
    }
    uint32_t t = x->active ^ (below(8) == 0);
    if (x->count[t] && below(4)) {
        TrjittExtRegion *r = &x->table[t][below(x->count[t])];
        switch (below(6)) {
        case 0: return r->vm_addr;
        case 1: return r->vm_addr + r->len - below(r->len + 1);
        case 2: return r->vm_addr + r->len + below(4);
        case 3: return r->vm_addr - 1 - below(4);
        default: return r->vm_addr + below(r->len + 1);
        }
    }
    switch (below(9)) {
    case 0: return UINT64_MAX - below(40);
    case 1: return 1ULL << 32 | below(FLAT + 8);
    case 2: return below(1ULL << 34);
    case 3: return 5ULL << 32 | below(100);
    default: return (2 + below(3)) << 32 | below(below(3) ? 600 : FLAT + 8);
    }
}

/* r9 points at a parameter block in the input: five words per call, then a store target. */
static void program(uint8_t *code, size_t *len, const uint32_t *id, int store) {
    size_t k = 0;
#define INSN(op, regs, off, imm) do { uint8_t in[8] = { op, regs, (uint8_t)(off), (uint8_t)((off) >> 8), \
        (uint8_t)(imm), (uint8_t)((imm) >> 8), (uint8_t)((imm) >> 16), (uint8_t)((imm) >> 24) }; \
        memcpy(code + 8 * k++, in, 8); } while (0)
    INSN(0xbf, 0x19, 0, 0);                                  /* r9 = r1 */
    for (int c = 0; c < CALLS; c++) {
        for (int r = 1; r <= 4; r++) INSN(0x79, 0x90 | r, 40 * c + 8 * (r - 1), 0);
        INSN(0x85, 0, 0, id[c]);
        if (store == c) {                                    /* may hit a pending COW entry */
            INSN(0x79, 0x92, 40 * CALLS, 0);
            INSN(0x7b, 0x92, 0, 0);
        }
    }
    INSN(0x95, 0, 0, 0);
    *len = 8 * k;
}

#ifdef __x86_64__
#include <x86intrin.h>
#endif
/* A 32-byte copy between two accounts, 64 calls per entry, through each path. */
static void timing(void) {
    uint8_t code[65 * 8] = {0};
    for (int i = 0; i < 64; i++) { code[8 * i] = 0x85; uint32_t id = MEMCPY; memcpy(code + 8 * i + 4, &id, 4); }
    code[64 * 8] = 0x95;
    TrjittHostProgram *p = NULL;
    assert(!trjitt_host_compile(code, sizeof code, 0, 3, &p));
    World *x = &w[0];
    for (int fast = 0; fast <= 1; fast++) {
        memset(&x->h, 0, sizeof x->h);
        TrjittNativeCtx *c = &x->h.native;
        x->active = 0; x->count[0] = 18; x->base = 10; x->unit = 250;
        for (uint32_t i = 0; i < 18; i++)
            x->table[0][i] = (TrjittExtRegion){ (4ULL << 32) + FLAT + 1000 * i, 1000, x->back + 1000 * i, 1, i };
        x->h.host_data = x;
        c->syscall_trampoline = host;
        c->input_ptr = c->input_wptr = x->input; c->input_len = c->input_wlen = FLAT;
        c->ext_regions_ptr = x->table[0]; c->ext_regions_count = 18;
        if (fast) assert(trjitt_host_enable_region_mem(&x->h, 10, 250));
        struct timespec a, b;
        double best = 1e18;
        for (int rep = 0; rep < 15; rep++) {
            clock_gettime(CLOCK_MONOTONIC, &a);
            for (int i = 0; i < 2000; i++) {
                c->cu = 1000000;
                c->regs[1] = (4ULL << 32) + FLAT + 3010; c->regs[2] = (4ULL << 32) + FLAT + 11020; c->regs[3] = 32;
                assert(!trjitt_host_exec(p, c));
            }
            clock_gettime(CLOCK_MONOTONIC, &b);
            double t = ((b.tv_sec - a.tv_sec) * 1e9 + b.tv_nsec - a.tv_nsec) / (2000.0 * 64);
            if (t < best) best = t;
        }
        printf("32-byte copy between accounts via %s: %.1f ns\n", fast ? "the library" : "this test's callback", best);
    }
    trjitt_host_free(p);
}

int main(int argc, char **argv) {
    /* region_mem [SCRIPTS [SEED]]: separate seeds are independent shards. */
    uint32_t scripts = argc > 1 ? (uint32_t)atoi(argv[1]) : 6000;
    if (argc > 2) seed ^= strtoull(argv[2], NULL, 0) * 0xBF58476D1CE4E5B9ULL;
    static const uint32_t ids[4] = { MEMCPY, MEMMOVE, MEMSET, MEMCMP };
    static const uint32_t modes[4] = { 0, TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_COMPACT, TRJITT_HOST_FLAG_LAZY };
    uint64_t total[2] = {0}, must = 0, cows = 0, ok = 0, ooc = 0, av = 0;

    TrjittHostCtx bad;
    memset(&bad, 0, sizeof bad);
    assert(!trjitt_host_enable_region_mem(NULL, 10, 250) && !trjitt_host_enable_region_mem(&bad, 10, 250));
    bad.native.syscall_trampoline = host;
    assert(!trjitt_host_enable_region_mem(&bad, 10, 0) && !trjitt_host_enable_region_mem(&bad, UINT64_MAX, 2));
    assert(trjitt_host_enable_region_mem(&bad, 10, 250) && trjitt_host_enable_region_mem(&bad, 10, 250));
    assert(bad.host_callback == host && sizeof(TrjittNativeCtx) == 0x918);
    assert(sizeof(TrjittHostCtx) == 0x950 && trjitt_host_embed_ctx_size() == 0x950 && bad.mem_max_len == UINT32_MAX);

    for (uint32_t it = 0; it < scripts; it++) {
        uint8_t code[8 * (2 + CALLS * 8)];
        size_t len;
        uint32_t id[CALLS];
        for (int c = 0; c < CALLS; c++) id[c] = below(12) == 0 ? SWAP : ids[below(4)];
        program(code, &len, id, (int)below(2 * CALLS));
        TrjittHostConfig cfg = { .text_vaddr = 1ULL << 32, .max_call_depth = 64, .flags = modes[it & 3] };
        TrjittHostProgram *p = NULL;
        assert(!trjitt_host_compile_with_config(code, len, 0, 0, &cfg, &p));

        World *x = &w[0];
        memset(&x->h, 0, sizeof x->h);
        x->active = x->calls = x->must = x->cow = 0;
        x->base = below(4) ? 10 : below(30);
        x->unit = below(4) ? 250 : 1 + below(below(2) ? 12 : 300);
        tame = below(2) == 0;
        make_table(x, 0);
        make_table(x, 1);
        uint8_t *mem[] = { x->stack, x->heap, x->input, x->ro, x->back, x->priv };
        size_t size[] = { FLAT, FLAT, FLAT, FLAT, BACK, BACK };
        for (int m = 0; m < 6; m++)                         /* few distinct bytes: equal runs exist */
            for (size_t i = 0; i < size[m]; i++) mem[m][i] = below(40) ? 7 : (uint8_t)rnd();
        for (int c = 0; c < CALLS; c++) {
            uint64_t arg[4] = { address(x), address(x), tame || below(5) ? below(200) : below(2000), address(x) };
            if (!tame && below(3) == 0) arg[1] = arg[0] + below(400) - 200;   /* overlap and near overlap */
            if (below(tame ? 16 : 4)) arg[3] &= ~3ULL;
            if (!tame && below(40) == 0) arg[2] = UINT64_MAX - below(3);
            uint64_t edge = (x->base + 1) * x->unit;                 /* first length above the base charge */
            if (edge < 200 && below(3) == 0) arg[2] = edge - 1 + below(2);
            memcpy(x->input + 40 * c, arg, sizeof arg);
        }
        uint64_t target = address(x);
        memcpy(x->input + 40 * CALLS, &target, 8);
        TrjittNativeCtx *c = &x->h.native;
        c->cu = below(3) ? 100000 : (int64_t)below(400);
        c->regs[1] = 4ULL << 32;
        c->regs[10] = (2ULL << 32) + 4096;
        c->stack_len = c->heap_len = c->input_len = c->rodata_len = FLAT;
        c->stack_wlen = FLAT;
        c->heap_wlen = below(4) ? FLAT : 0;
        c->input_wlen = below(4) ? FLAT : 0;
        c->rodata_vaddr = 1ULL << 32;
        c->syscall_trampoline = host;
        memcpy(&w[1], &w[0], sizeof(World));
        for (int e = 0; e < 2; e++) {
            World *y = &w[e];
            TrjittNativeCtx *d = &y->h.native;
            for (int t = 0; t < 2; t++)
                for (uint32_t i = 0; i < y->count[t]; i++) y->table[t][i].host_ptr = y->back + (y->table[t][i].host_ptr - w[0].back);
            d->stack_ptr = d->stack_wptr = y->stack;
            d->heap_ptr = d->heap_wptr = y->heap;
            d->input_ptr = d->input_wptr = y->input;
            d->rodata_ptr = y->ro;
            d->ext_regions_ptr = y->table[0];
            d->ext_regions_count = y->count[0];
            y->h.host_data = y;
            if (e) {
                assert(trjitt_host_enable_region_mem(&y->h, y->base, y->unit));
                for (int i = 0; i < 3; i++) y->h.mem_hint[i] = (uint32_t)below(MAXR); /* stale from the start */
            }
            assert(trjitt_host_exec(p, d) >= 0);
            total[e] += y->calls;
        }
        TrjittNativeCtx *u = &w[0].h.native, *v = &w[1].h.native;
        if (u->exit_code != v->exit_code || u->regs[0] != v->regs[0] || u->cu != v->cu ||
            u->fault_kind != v->fault_kind || u->fault_vaddr != v->fault_vaddr || u->fault_len != v->fault_len ||
            u->halt_pc != v->halt_pc) {
            printf("script %u: exit %u/%u r0 %" PRIx64 "/%" PRIx64 " cu %" PRId64 "/%" PRId64 "\n", it,
                   u->exit_code, v->exit_code, u->regs[0], v->regs[0], u->cu, v->cu);
            return 1;
        }
        assert(!memcmp(w[0].stack, w[1].stack, offsetof(World, priv) + BACK - offsetof(World, stack)));
        assert(w[0].active == w[1].active && w[0].cow == w[1].cow);
        for (int t = 0; t < 2; t++)
            for (uint32_t i = 0; i < w[0].count[t]; i++) assert(w[0].table[t][i].flags == w[1].table[t][i].flags);
        /* Asked exactly for what the reference could not resolve directly. */
        if (w[1].calls != w[0].must || w[1].must != w[0].must) {
            printf("script %u: callback used %u times, required %u\n", it, w[1].calls, w[0].must);
            return 1;
        }
        must += w[0].must; cows += w[0].cow;
        ok += u->exit_code == 0; ooc += u->exit_code == TRJITT_HOST_EXIT_OOC; av += u->exit_code == TRJITT_HOST_EXIT_ACCESS_VIOL;
        trjitt_host_free(p);
    }
    printf("[%s] %u scripts: %" PRIu64 " callbacks without the library, %" PRIu64 " with it (all required), "
           "%" PRIu64 " copy-on-write, %" PRIu64 " clean, %" PRIu64 " out of compute, %" PRIu64 " access violations\n",
           "equal", scripts, total[0], total[1], cows, ok, ooc, av);
    /* The scripts reached every kind of ending, and the library answered a real share. */
    uint32_t some = scripts / 100;
    assert(cows > some && ok > some && ooc > some && av > some && total[1] * 3 < total[0] * 2);
    if (argc <= 2) timing();
    return 0;
}
