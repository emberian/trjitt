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

typedef struct Region { uint64_t va, len; int access; uint64_t at; int flat; } Region; /* access: 0 read, 1 write, 2 copy-on-write */

static uint64_t seed = 88172645463325252ULL;
static uint64_t rnd(uint64_t n) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed % n; }

static uint8_t host[ARENA], model[ARENA], start[ARENA];
static Region region[12];
static int regions;
static TrjittExtRegion table[8];
static uint64_t frame[FRAME + 20 + FRAME] __attribute__((aligned(16)));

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
        if (va >= g->va && va - g->va <= g->len && n <= g->len - (va - g->va)) return store && g->access != 1 ? NULL : g;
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

static void layout(TrjittNativeCtx *c) {
    uint64_t *t = frame + FRAME;
    int further = 0;
    regions = 0;
    region[regions++] = (Region){1ULL << 32, 5000, 0, 0, 1};
    region[regions++] = (Region){2ULL << 32, 8192, 1, 8192, 1};
    region[regions++] = (Region){3ULL << 32, 6000, 1, 16384, 1};
    if (!rnd(3)) {
        region[regions++] = (Region){4ULL << 32, 30000, rnd(4) > 0, 32768, 1};
    } else {
        uint64_t va = 4ULL << 32, at = 32768;
        for (int k = 1 + (int)rnd(7); further < k; further++) {
            uint64_t len = 1 + rnd(6000);
            int access = rnd(5) == 0 ? 2 : rnd(4) > 0;
            region[regions++] = (Region){va, len, access, at, 0};
            table[further] = (TrjittExtRegion){va, len, host + at, (uint32_t)access, 0};
            va += len + (rnd(2) ? rnd(300) : 0);
            at += len;
        }
    }
    memset(c, 0, sizeof *c);
    c->ext_regions_ptr = table;
    c->ext_regions_count = (uint64_t)further;
    c->stack_ptr = (uint8_t *)(uintptr_t)rnd(UINT64_MAX); /* read for the frame pointer only */
    memset(t, 0, 160);
    for (int i = 0; i < regions; i++) {
        if (!region[i].flat) continue;
        uint64_t k = region[i].va >> 32, base = (uint64_t)(uintptr_t)(host + region[i].at) - region[i].va;
        t[2 * k] = base;
        t[2 * k + 1] = region[i].len;
        if (region[i].access == 1) { t[10 + 2 * k] = base; t[11 + 2 * k] = region[i].len; }
    }
}

int main(int argc, char **argv) {
    static const uint32_t hashes[] = {MEMCPY, MEMMOVE, MEMSET, MEMCMP, 0x12345678U};
    if (argc < 2) { fprintf(stderr, "usage: %s words.bin [fixed]\n", argv[0]); return 2; }
    uint64_t bias = argc > 2 ? 4096 : 0;
    void *fn = load(argv[1]);
    long answered[4] = {0}, refused = 0, overlapping = 0, runs = 1000000;
    static TrjittNativeCtx c, before;
    for (size_t i = 0; i < ARENA; i++) start[i] = rnd(3) ? 0 : (uint8_t)rnd(256);
    for (long run = 0; run < runs; run++) {
        if (run % 200 == 0) layout(&c);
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
        for (int i = 0; i < 30; i++)
            if ((i <= 13 || i == 19 || i == 20 || i == 29) && r[i] != want[i]) bad |= 2;
        if (memcmp(host, model, ARENA)) bad |= 4;
        if (memcmp(&c, &before, 0x118) || memcmp(tables, frame + FRAME, sizeof tables)) bad |= 8;
        if (bad) {
            printf("FAIL %d in run %ld: call %d, r1 %" PRIx64 " r2 %" PRIx64 " r3 %" PRIu64 " r4 %" PRIx64 ", promised %d, refused %d\n",
                   bad, run, op, a, b, n, d, promised, r[27] == 1);
            return 1;
        }
    }
    if (!overlapping || !refused || !answered[0] || !answered[1] || !answered[2] || !answered[3]) { puts("FAIL: a kind of call never came up"); return 1; }
    printf("arm64_image_mem: %ld runs, memcpy %ld, memmove %ld (%ld overlapping), memset %ld, memcmp %ld, refused %ld\n",
           runs, answered[0], answered[1], overlapping, answered[2], answered[3], refused);
    return 0;
}
#endif
