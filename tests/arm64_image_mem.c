/* SPDX-License-Identifier: Apache-2.0
 * tests/arm64_image_mem.c
 * The ARM64 memory routine (`Trjitt/Backend/Arm64MemRoutine.lean`), run natively against a model in C.
 * Random calls over a stack, a heap, an input region and tables of further regions, some read-only,
 * some pending copy-on-write: in range and out, overlapping, too long, with too few units, with and
 * without the host's leave, and with other hashes. The routine must answer exactly the calls it
 * promises to, with the model's memory and registers; a call it refuses must find every register but
 * x14..x17 and every byte as they were. `x20` starts as garbage: the cold stepper relies on the helper
 * for the frame pointer. Runs on ARM64 macOS and Linux.
 *   lake env lean --run tests/Arm64ImageMem.lean plain.bin fixed.bin
 *   cc -O2 -Iinclude tests/arm64_image_mem.c -o arm64_image_mem
 *   ./arm64_image_mem plain.bin && ./arm64_image_mem fixed.bin fixed
 */
#if !defined(__aarch64__)
int main(void) { return 0; }
#else
#include "trjitt_host.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#if defined(__APPLE__)
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#endif

#define MEMCPY  0x717cc4a3U
#define MEMMOVE 0x434371f8U
#define MEMSET  0x3770fb22U
#define MEMCMP  0x5fdcde31U
#define ARENA   131072U
#define LEAVE   (UINT64_MAX - 1U) /* TRJITT_HOST_ANSWER_MEM */
#define FRAME   64U               /* words below the region tables */

typedef struct Region { uint64_t va, len; int access; uint64_t at; int flat; } Region;
/* access: 0 read, 1 write, 2 copy-on-write, 3 lazy-read (opens on callback), 4 lazy-read (stays closed) */

static uint64_t seed = 88172645463325252ULL;
static uint64_t rnd(uint64_t n) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed % n; }

static uint8_t host[ARENA], model[ARENA], start[ARENA];
static Region region[16];
static int regions;
static TrjittExtRegion table[12];
static uint64_t frame[FRAME + 20 + FRAME] __attribute__((aligned(16)));
static TrjittNativeCtx *active_ctx;
static int64_t expect_cu;
static uint64_t expect_len;
static long lazy_fired, lazy_opened, lazy_denied;
static int lazy_bad;

static int64_t lazy_trampoline(TrjittNativeCtx *ctx) {
    if (ctx != active_ctx || ctx->exit_code != 0 || ctx->fault_kind != TRJITT_FAULT_LOAD_AV ||
        ctx->cu != expect_cu || ctx->fault_len != (uint32_t)expect_len) {
        lazy_bad = 1;
        return 0;
    }
    int cand = -1;
    for (uint64_t i = 0; i < ctx->ext_regions_count; i++)
        if (table[i].vm_addr <= ctx->fault_vaddr) cand = (int)i;
    if (cand < 0 || !(table[cand].flags & TRJITT_EXT_REGION_LAZY_READ)) {
        lazy_bad = 1;
        return 0;
    }
    lazy_fired++;
    Region *g = &region[table[cand].region_index];
    table[cand].flags &= ~TRJITT_EXT_REGION_LAZY_READ;
    if (g->access == 3) {
        table[cand].len = g->len;
        lazy_opened++;
    } else {
        lazy_denied++;
    }
    return 0;
}

/* x0..x13, x19, x20 and x29 from r, a call of fn, and back; x27 comes back 1 when the routine refused. */
__attribute__((naked, noinline)) static void enter(uint64_t *r, void *fn) {
    __asm__("stp x29,x30,[sp,#-112]!\n stp x19,x20,[sp,#16]\n stp x21,x22,[sp,#32]\n stp x23,x24,[sp,#48]\n"
            "stp x25,x26,[sp,#64]\n stp x27,x28,[sp,#80]\n str x0,[sp,#96]\n mov x28,x1\n"
            "ldr x29,[x0,#232]\n ldp x19,x20,[x0,#152]\n ldp x1,x2,[x0,#8]\n ldp x3,x4,[x0,#24]\n ldp x5,x6,[x0,#40]\n"
            "ldp x7,x8,[x0,#56]\n ldp x9,x10,[x0,#72]\n ldp x11,x12,[x0,#88]\n ldr x13,[x0,#104]\n ldr x0,[x0]\n mov x27,#0\n"
            "blr x28\n"
            "mov x26,x0\n ldr x0,[sp,#96]\n str x26,[x0]\n str x29,[x0,#232]\n stp x19,x20,[x0,#152]\n stp x1,x2,[x0,#8]\n"
            "stp x3,x4,[x0,#24]\n stp x5,x6,[x0,#40]\n stp x7,x8,[x0,#56]\n stp x9,x10,[x0,#72]\n stp x11,x12,[x0,#88]\n"
            "str x13,[x0,#104]\n str x27,[x0,#216]\n"
            "ldp x27,x28,[sp,#80]\n ldp x25,x26,[sp,#64]\n ldp x23,x24,[sp,#48]\n ldp x21,x22,[sp,#32]\n ldp x19,x20,[sp,#16]\n"
            "ldp x29,x30,[sp],#112\n ret");
}

static void *load(const char *path) {
    uint32_t words[1024];
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    size_t n = fread(words, 4, 1000, f);
    fclose(f);
    words[n] = 0xd280003bU;     /* behind the routine: mov x27, #1 */
    words[n + 1] = 0xd65f03c0U; /* ret */
    size_t size = 4 * (n + 2);
#if defined(__APPLE__)
    void *m = mmap(NULL, 65536, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(2); }
    pthread_jit_write_protect_np(0);
    memcpy(m, words, size);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(m, size);
#else
    void *m = mmap(NULL, 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(2); }
    memcpy(m, words, size);
    mprotect(m, 65536, PROT_READ | PROT_EXEC);
    __builtin___clear_cache((char *)m, (char *)m + size);
#endif
    return m;
}

/* The region that holds [va, va + n) with the access, or NULL. */
static Region *find(uint64_t va, uint64_t n, int store) {
    for (int i = 0; i < regions; i++) {
        Region *g = &region[i];
        if (va >= g->va && va - g->va <= g->len && n <= g->len - (va - g->va)) {
            if (store) return g->access == 1 ? g : NULL;
            return g->access == 4 ? NULL : g;
        }
    }
    return NULL;
}

static uint8_t *in(uint8_t *arena, uint64_t va, uint64_t n) { Region *g = find(va, n, 0); return arena + g->at + (va - g->va); }

static uint64_t address(void) {
    Region *g = &region[rnd((uint64_t)regions)];
    if (!rnd(40)) return rnd(UINT64_MAX);
    if (!rnd(30)) return g->va - 1 - rnd(9);
    return g->va + (rnd(4) ? rnd(g->len) : g->len - rnd(g->len < 64 ? g->len : 64));
}

static void put_slot(uint64_t *t, int slot, const uint8_t *ptr, uint64_t len, uint64_t tag, int check_ro, uint64_t ro_va) {
    uint64_t eff = len <= (1ULL << 32) ? len : 0;
    if (check_ro && ro_va != (tag << 32)) eff = 0;
    t[2 * slot]     = (uint64_t)(uintptr_t)ptr - (tag << 32);
    t[2 * slot + 1] = eff;
}

static void fill_tables(const TrjittNativeCtx *c, uint64_t *t, int v3) {
    memset(t, 0, 160);
    if (v3) put_slot(t, 0, c->rodata_ptr, c->rodata_len, 0, 0, 0);
    else    put_slot(t, 1, c->rodata_ptr, c->rodata_len, 1, 1, c->rodata_vaddr);
    put_slot(t, 2, c->stack_ptr,  c->stack_len,  2, 0, 0);
    put_slot(t, 3, c->heap_ptr,   c->heap_len,   3, 0, 0);
    put_slot(t, 4, c->input_ptr,  c->input_len,  4, 0, 0);
    put_slot(t, 7, c->stack_wptr, c->stack_wlen, 2, 0, 0);
    put_slot(t, 8, c->heap_wptr,  c->heap_wlen,  3, 0, 0);
    put_slot(t, 9, c->input_wptr, c->input_wlen, 4, 0, 0);
}

static void rearm_lazy(TrjittNativeCtx *c) {
    for (uint64_t i = 0; i < c->ext_regions_count; i++) {
        Region *g = &region[table[i].region_index];
        if (g->access >= 3) {
            table[i].len = 0;
            table[i].flags = TRJITT_EXT_REGION_LAZY_READ;
        }
    }
    trjitt_host_guess_regions(c);
}

static void layout(TrjittNativeCtx *c, int v3) {
    uint64_t *t = frame + FRAME;
    uint64_t ro_va = v3 ? 0ULL : (1ULL << 32);
    int further = 0;
    regions = 0;
    memset(c, 0, sizeof *c);
    region[regions++] = (Region){ro_va, 5000, 0, 0, 1};
    region[regions++] = (Region){2ULL << 32, 8192, 1, 8192, 1};
    region[regions++] = (Region){3ULL << 32, 6000, 1, 16384, 1};
    c->rodata_ptr = host + 0;     c->rodata_len = 5000; c->rodata_vaddr = ro_va;
    c->stack_ptr  = host + 8192;  c->stack_len  = 8192;
    c->stack_wptr = host + 8192;  c->stack_wlen = 8192;
    c->heap_ptr   = host + 16384; c->heap_len   = 6000;
    c->heap_wptr  = host + 16384; c->heap_wlen  = 6000;
    c->syscall_trampoline = lazy_trampoline;
    if (!rnd(4)) {
        int wr = rnd(4) > 0;
        region[regions++] = (Region){4ULL << 32, 30000, wr, 32768, 1};
        c->input_ptr  = host + 32768; c->input_len  = 30000;
        c->input_wptr = host + 32768; c->input_wlen = wr ? 30000 : 0;
    } else {
        uint64_t va = 4ULL << 32, at = 32768;
        int count = 1 + (int)rnd(10);
        for (; further < count; further++) {
            /* Mix sub-page entries (sharing an 8 KiB guess slot for 2-way row0/row1 LRU) and multi-page entries. */
            uint64_t len = rnd(2) ? (1 + rnd(1500)) : (1 + rnd(6000));
            uint64_t pick = rnd(10);
            int access = pick == 0 ? 2 : pick <= 2 ? 3 : pick == 3 ? 4 : (pick >= 6 ? 1 : 0);
            uint32_t flags = access == 1 ? TRJITT_EXT_REGION_WRITABLE
                           : access == 2 ? (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)
                           : access >= 3 ? TRJITT_EXT_REGION_LAZY_READ : 0U;
            uint64_t vis_len = access >= 3 ? 0ULL : len;
            int ridx = regions;
            region[regions++] = (Region){va, len, access, at, 0};
            table[further] = (TrjittExtRegion){va, vis_len, host + at, flags, (uint32_t)ridx};
            va += len + (rnd(2) ? 0 : rnd(300));
            at += len;
        }
    }
    c->ext_regions_ptr = table;
    c->ext_regions_count = (uint64_t)further;
    trjitt_host_guess_regions(c);
    fill_tables(c, t, v3);
}

/* Deterministic check of packed 2 x u16 (row0, row1) region_guess LRU shift & row1 hit MRU rotation. */
static int check_two_way_lru(TrjittNativeCtx *c, void *fn, int v3) {
    memset(c, 0, sizeof *c);
    c->stack_ptr = c->stack_wptr = host + 8192;
    c->stack_len = c->stack_wlen = 8192;
    table[0] = (TrjittExtRegion){4ULL << 32,          256, host + 32768,       TRJITT_EXT_REGION_WRITABLE, 0};
    table[1] = (TrjittExtRegion){(4ULL << 32) + 1024, 256, host + 32768 + 256, TRJITT_EXT_REGION_WRITABLE, 1};
    table[2] = (TrjittExtRegion){(4ULL << 32) + 2048, 256, host + 32768 + 512, TRJITT_EXT_REGION_WRITABLE, 2};
    c->ext_regions_ptr   = table;
    c->ext_regions_count = 3;
    fill_tables(c, frame + FRAME, v3);
    c->region_guess[0] = 0xFFFFFFFFU;

    uint64_t r[30];
    /* Load path (MEMCPY from ext -> stack):
     *   step 0: miss -> search installs (0xFFFF << 16) | 1
     *   step 1: miss -> search shifts row0->row1 and installs (1 << 16) | 2
     *   step 2: row1 hit (1) -> MRU rotates (1 << 16) | 2 to (2 << 16) | 1
     *   step 3: row0 hit (1) -> inline hit keeps (2 << 16) | 1
     *   step 4: row1 hit (2) -> MRU rotates (2 << 16) | 1 back to (1 << 16) | 2 */
    uint64_t src_vas[5] = {
        (4ULL << 32) + 1024, (4ULL << 32) + 2048, (4ULL << 32) + 1024,
        (4ULL << 32) + 1024, (4ULL << 32) + 2048
    };
    uint32_t expect_guess[5] = {
        (0xFFFFU << 16) | 1U, (1U << 16) | 2U, (2U << 16) | 1U,
        (2U << 16) | 1U, (1U << 16) | 2U
    };
    for (int step = 0; step < 5; step++) {
        memset(r, 0, sizeof r);
        c->halt_pc = LEAVE;
        r[0]  = (uint64_t)(uintptr_t)c;
        r[2]  = 2ULL << 32;
        r[3]  = src_vas[step];
        r[4]  = 32;
        r[11] = (2ULL << 32) + 4096;
        r[12] = 100;
        r[13] = MEMCPY;
        r[29] = (uint64_t)(uintptr_t)(frame + FRAME);
        enter(r, fn);
        if (r[27] != 0 || c->region_guess[0] != expect_guess[step]) {
            printf("FAIL 2-way region_guess LRU load step %d: refused=%" PRIu64 " guess=0x%08" PRIx32 " want=0x%08" PRIx32 "\n",
                   step, r[27], c->region_guess[0], expect_guess[step]);
            return 1;
        }
    }
    /* Store path (MEMSET into writable ext): verify row1 hit MRU rotation for writable=true too. */
    c->region_guess[0] = (1U << 16) | 2U;
    uint64_t dst_vas[2] = {(4ULL << 32) + 1024, (4ULL << 32) + 2048};
    uint32_t expect_wr[2] = {(2U << 16) | 1U, (1U << 16) | 2U};
    for (int step = 0; step < 2; step++) {
        memset(r, 0, sizeof r);
        c->halt_pc = LEAVE;
        r[0]  = (uint64_t)(uintptr_t)c;
        r[2]  = dst_vas[step];
        r[3]  = 0x5AU;
        r[4]  = 32;
        r[11] = (2ULL << 32) + 4096;
        r[12] = 100;
        r[13] = MEMSET;
        r[29] = (uint64_t)(uintptr_t)(frame + FRAME);
        enter(r, fn);
        if (r[27] != 0 || c->region_guess[0] != expect_wr[step]) {
            printf("FAIL 2-way region_guess LRU store step %d: refused=%" PRIu64 " guess=0x%08" PRIx32 " want=0x%08" PRIx32 "\n",
                   step, r[27], c->region_guess[0], expect_wr[step]);
            return 1;
        }
    }
    return 0;
}

int main(int argc, char **argv) {
    static const uint32_t hashes[] = {MEMCPY, MEMMOVE, MEMSET, MEMCMP, 0x12345678U};
    if (argc < 2) { fprintf(stderr, "usage: %s words.bin [fixed]\n", argv[0]); return 2; }
    int fixed = argc > 2;
    int v3 = !fixed;
    uint64_t bias = fixed ? 4096 : 0;
    void *fn = load(argv[1]);
    long answered[4] = {0}, refused = 0, overlapping = 0, runs = 1000000;
    static TrjittNativeCtx c, before;
    active_ctx = &c;
    if (check_two_way_lru(&c, fn, v3)) return 1;
    for (size_t i = 0; i < ARENA; i++) start[i] = rnd(3) ? 0 : (uint8_t)rnd(256);
    for (long run = 0; run < runs; run++) {
        if (run % 200 == 0) layout(&c, v3);
        else if (run % 10 == 0 && c.ext_regions_count) rearm_lazy(&c);
        if (run % 50 == 0) { memcpy(host, start, ARENA); memcpy(model, start, ARENA); }
        int leave = rnd(20) > 0, op = (int)rnd(41);
        op = op == 40 ? 4 : op % 4;
        c.halt_pc = leave ? LEAVE : rnd(2) ? UINT64_MAX : rnd(99);
        uint64_t sizes[] = {1 + rnd(8), 1 + rnd(40), 32, rnd(200), rnd(3000), rnd(UINT64_MAX)};
        uint64_t n = sizes[rnd(60) ? rnd(5) : 5], a = address(), b = address(), d = address(), r[30], want[30];
        if (!rnd(3)) b = a + rnd(2 * n + 1) - n;
        if (op == 3 && rnd(3)) d = (2ULL << 32) + rnd(8192) / 4 * 4;
        if (op == 3 && n < 3000 && rnd(2) && find(a, n, 0) && find(b, n, 1)) { /* operands that agree for a while */
            memmove(in(host, b, n), in(host, a, n), rnd(n + 1));
            memcpy(model, host, ARENA);
        }
        for (int i = 0; i < 30; i++) r[i] = rnd(UINT64_MAX);
        r[0] = (uint64_t)(uintptr_t)&c;
        r[2] = a; r[3] = b; r[4] = n; r[5] = d;
        r[12] = rnd(10) ? 10 + rnd(100000) : rnd(12);
        r[13] = hashes[op];
        r[29] = (uint64_t)(uintptr_t)(frame + FRAME);
        c.cu = (int64_t)r[12];
        c.exit_code = 0;
        expect_cu = c.cu;
        expect_len = n;
        lazy_fired = 0;
        lazy_bad = 0;
        memcpy(want, r, sizeof r);
        before = c;
        uint64_t tables[20];
        memcpy(tables, frame + FRAME, sizeof tables);

        int promised = leave && op < 4 && r[12] >= 10 && n >= 1 && n < 2750;
        if (promised && op == 0) promised = (a > b ? a - b : b - a) >= n;
        if (promised && op < 2) promised = find(a, n, 1) && find(b, n, 0);
        if (promised && op == 2) promised = find(a, n, 1) != NULL;
        if (promised && op == 3) promised = find(a, n, 0) && find(b, n, 0) && d >> 32 == 2 && d % 4 == 0 && find(d, 4, 1);

        enter(r, fn);
        if (r[27] == 1) {
            refused++;
        } else {
            answered[op]++;
            if (op < 2) {
                overlapping += (a > b ? a - b : b - a) < n;
                memmove(in(model, a, n), in(model, b, n), n);
            } else if (op == 2) {
                memset(in(model, a, n), (int)(b & 255), n);
            } else {
                const uint8_t *x = in(model, a, n), *y = in(model, b, n);
                uint64_t i = 0;
                while (i < n && x[i] == y[i]) i++;
                int32_t diff = i < n ? (int32_t)x[i] - (int32_t)y[i] : 0;
                memcpy(in(model, d, 4), &diff, 4);
            }
            want[1] = 0; want[12] -= 10; want[13] = 0;
            want[20] = (uint64_t)(uintptr_t)c.stack_ptr + (want[11] - (2ULL << 32)) - bias;
        }
        int bad = (r[27] == 1) == promised;
        if (lazy_bad) bad |= 16;
        for (int i = 0; i < 30; i++)
            if ((i <= 13 || i == 19 || i == 20 || i == 29) && r[i] != want[i]) bad |= 2;
        if (memcmp(host, model, ARENA)) bad |= 4;
        int ctx_diff = lazy_fired
            ? (memcmp(&c, &before, 0xF8) || memcmp((const char *)&c + 0x108, (const char *)&before + 0x108, 0x10))
            : (memcmp(&c, &before, 0x118) != 0);
        if (ctx_diff || memcmp(tables, frame + FRAME, sizeof tables)) bad |= 8;
        if (bad) {
            printf("FAIL %d in run %ld: call %d, r1 %" PRIx64 " r2 %" PRIx64 " r3 %" PRIu64 " r4 %" PRIx64 ", promised %d, refused %d, lazy %ld\n",
                   bad, run, op, a, b, n, d, promised, r[27] == 1, lazy_fired);
            return 1;
        }
    }
    if (!overlapping || !refused || !answered[0] || !answered[1] || !answered[2] || !answered[3] ||
        !lazy_opened || !lazy_denied) {
        puts("FAIL: a kind of call or lazy-read outcome never came up");
        return 1;
    }
    printf("arm64_image_mem: %ld runs, memcpy %ld, memmove %ld (%ld overlapping), memset %ld, memcmp %ld, refused %ld, lazy opened %ld denied %ld\n",
           runs, answered[0], answered[1], overlapping, answered[2], answered[3], refused, lazy_opened, lazy_denied);
    return 0;
}
#endif
