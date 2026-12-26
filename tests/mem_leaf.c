/* SPDX-License-Identifier: Apache-2.0
 * The native memory leaves of ffi/fast_mem.h by their register ABI, with no compiled program
 * and no library: on x86-64 both of them, whatever the machine would choose, and the ARM64 one
 * on any ARM64 host.
 *   cc -std=gnu17 -O2 -Iffi tests/mem_leaf.c -o mem_leaf && ./mem_leaf
 *
 * The slices lie in one mapping with nothing mapped on either side, at its two ends and in the
 * middle: an access outside a slice ends the test with a signal, and a store outside the
 * destination shows in the comparison of the whole mapping. Every length from 0 to 128, and for
 * a comparison every position of the first difference, with all later bytes differing the other
 * way. A miss must leave memory and every register as they were.
 */
#define _DEFAULT_SOURCE
#define _DARWIN_C_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "fast_mem.h"

#if !TRJITT_MEM_LEAF
int main(void) { puts("no native memory leaf on this target"); return 0; }
#else

/* What a leaf is entered with and what it leaves, in the order the entry below reads it. */
typedef struct {
    uint64_t ctx, r0, r1, r2, r3, r4;
    int64_t  cu;
    uint64_t hash, tables, hit;
} Call;
/* Per region: what to add to a guest address, and the length. Loads first, then stores; the
 * x86-64 code finds them 56 and 136 bytes behind its root frame, the ARM64 code at x29. */
typedef struct { uint64_t add, len; } Window;
static struct { uint64_t frame[7]; Window load[5], store[5]; } tables;

extern void enter_leaf(Call *call, void (*leaf)(void)) __asm__("enter_leaf");
#if defined(__x86_64__)
__asm__(".text\n.p2align 4\nenter_leaf:\n"
    "push %rbx\npush %r15\npush %r12\npush %r13\nmov %rdi,%r12\nmov %rsi,%r13\nsub $88,%rsp\n"
    "mov 64(%r12),%rax\nmov %rax,64(%rsp)\n"      /* 72(%rsp) at the leaf's entry */
    "mov (%r12),%rdx\nmov 8(%r12),%rbx\nmov 16(%r12),%rdi\nmov 24(%r12),%rsi\n"
    "mov 32(%r12),%r8\nmov 40(%r12),%r9\nmov 48(%r12),%r15\nmov 56(%r12),%eax\n"
    "call *%r13\n"
    "setc %cl\nmovzbl %cl,%ecx\n"
    "mov %rdx,(%r12)\nmov %rbx,8(%r12)\nmov %rdi,16(%r12)\nmov %rsi,24(%r12)\n"
    "mov %r8,32(%r12)\nmov %r9,40(%r12)\nmov %r15,48(%r12)\nmov %rcx,72(%r12)\n"
    "add $88,%rsp\npop %r13\npop %r12\npop %r15\npop %rbx\nret\n");
#define TABLES ((uint64_t)(uintptr_t)&tables)
#else
__asm__(".text\n.p2align 4\nenter_leaf:\n"
    "stp x29,x30,[sp,#-48]!\nstp x19,x20,[sp,#16]\nmov x19,x0\nmov x20,x1\n"
    "ldr x0,[x19]\nldr x1,[x19,#8]\nldr x2,[x19,#16]\nldr x3,[x19,#24]\n"
    "ldr x4,[x19,#32]\nldr x5,[x19,#40]\nldr x12,[x19,#48]\nldr x13,[x19,#56]\nldr x29,[x19,#64]\n"
    "str x0,[sp,#-16]!\n"                        /* compiled code keeps its context there */
    "blr x20\n"
    "cset x9,cs\nadd sp,sp,#16\n"
    "str x0,[x19]\nstr x1,[x19,#8]\nstr x2,[x19,#16]\nstr x3,[x19,#24]\n"
    "str x4,[x19,#32]\nstr x5,[x19,#40]\nstr x12,[x19,#48]\nstr x9,[x19,#72]\n"
    "ldp x19,x20,[sp,#16]\nldp x29,x30,[sp],#48\nret\n");
#define TABLES ((uint64_t)(uintptr_t)tables.load)
#endif

enum { COPY = 0x717cc4a3, FILL = 0x3770fb22, CMP = 0x5fdcde31 };
static const uint64_t base = UINT64_C(4) << 32;
static unsigned char *mem, *ref;
static size_t size;
static unsigned long checks;
static const char *name;

#define CHECK(cond) do { if (!(cond)) { \
    fprintf(stderr, "FAIL %s, line %d: %s\n", name, __LINE__, #cond); exit(1); } } while (0)

/* One call. `miss`: the leaf must refuse it. Otherwise memory must be what the C library makes
 * of the same call, and `out` holds the difference of a comparison. */
static void call(void (*leaf)(void), uint64_t hash, uint64_t to, uint64_t from, uint64_t n,
                 uint64_t out, int64_t cu, int miss) {
    static uint32_t ctx[64];
    memcpy(ref, mem, size);
    memset(ctx, 0, sizeof ctx);
    Call c = { (uint64_t)(uintptr_t)ctx, 0x1234567890abcdef, base + to,
               hash == FILL ? UINT64_C(0xa1b2c3d4e5f6075a) : base + from, n, base + out, cu,
               hash, TABLES, 7 };
    const Call was = c;
    enter_leaf(&c, leaf);
    CHECK(c.ctx == was.ctx && c.r1 == was.r1 && c.r2 == was.r2 && c.r3 == was.r3 && c.r4 == was.r4);
    if (miss) {
        CHECK(c.hit == 0 && c.r0 == was.r0 && c.cu == cu && ctx[25] == 0);
    } else {
        CHECK(c.hit == 1 && c.r0 == 0 && c.cu == cu - 10 && ctx[25] == hash);
        if (hash == COPY) memcpy(ref + to, ref + from, n);
        if (hash == FILL) memset(ref + to, 0x5a, n);
        if (hash == CMP) {
            int32_t diff = 0;
            for (uint64_t i = 0; i < n && !diff; ++i) diff = ref[to + i] - ref[from + i];
            memcpy(ref + out, &diff, 4);
        }
    }
    CHECK(!memcmp(mem, ref, size));
    ++checks;
}

static void fill_mem(unsigned salt) {
    for (size_t i = 0; i < size; ++i) mem[i] = (unsigned char)(i * 131 + salt);
}

static void hits(void (*leaf)(void)) {
    const uint64_t out = size / 2;
    for (unsigned n = 0; n <= 128; ++n) {
        /* destination and source: at the two ends, each way, and at odd places in the middle */
        const uint64_t place[3][2] = { {0, size - n}, {size - n, 0}, {1001, 1301} };
        for (unsigned p = 0; p < 3; ++p) {
            const uint64_t to = place[p][0], from = place[p][1];
            fill_mem(n + p);
            call(leaf, COPY, to, from, n, out, 10, 0);
            call(leaf, FILL, to, from, n, out, 11, 0);
            memcpy(mem + to, mem + from, n);
            call(leaf, CMP, to, from, n, out, 1000, 0);
            for (unsigned first = 0; first < n; ++first) {
                memcpy(mem + to, mem + from, n);
                mem[to + first] = (first & 1) ? 253 : 1;
                mem[from + first] = (first & 1) ? 3 : 255;
                for (unsigned later = first + 1; later < n; ++later) {
                    mem[to + later] = (first & 1) ? 3 : 255;
                    mem[from + later] = (first & 1) ? 253 : 1;
                }
                call(leaf, CMP, to, from, n, out, 10, 0);
            }
        }
    }
}

static void misses(void (*leaf)(void)) {
    const uint64_t out = size / 2;
    fill_mem(77);
    for (unsigned h = 0; h < 3; ++h) {
        const uint64_t hash = h == 0 ? COPY : h == 1 ? FILL : CMP;
        call(leaf, hash, 0, 512, 32, out, 9, 1);                  /* units */
        call(leaf, hash, 0, 512, 129, out, 1000, 1);              /* longer than a leaf takes */
        call(leaf, hash, size - 31, 512, 32, out, 1000, 1);       /* one byte past the end */
        call(leaf, hash, (UINT64_C(1) << 32) + 8, 512, 32, out, 1000, 1);   /* region 5 */
        call(leaf, hash, UINT64_C(0xfffffff0), 512, 32, out, 1000, 1);      /* wraps in the region */
        if (hash != FILL) call(leaf, hash, 0, size - 31, 32, out, 1000, 1);
        if (hash == COPY) {
            call(leaf, hash, 100, 131, 32, out, 1000, 1);         /* slices overlap */
            call(leaf, hash, 131, 100, 32, out, 1000, 1);
            call(leaf, hash, 100, 132, 32, out, 1000, 0);         /* and touch */
            call(leaf, hash, 132, 100, 32, out, 1000, 0);
        }
        if (hash == CMP) {
            for (uint64_t odd = 1; odd < 4; ++odd) call(leaf, hash, 0, 512, 32, out + odd, 1000, 1);
            call(leaf, hash, 0, 512, 32, size - 3, 1000, 1);
            call(leaf, hash, 0, 512, 0, size, 1000, 1);           /* no room for the result */
            call(leaf, hash, size + 9, size + 99, 0, out, 1000, 0);   /* nothing to compare */
        } else {
            call(leaf, hash, size + 9, size + 99, 0, out, 1000, 0);   /* nothing to do, anywhere */
        }
        /* a region that may be read and not stored to */
        const Window open = tables.store[4];
        tables.store[4].len = 0;
        call(leaf, hash, 0, 512, 32, out, 1000, 1);
        tables.store[4].len = 16;
        call(leaf, hash, hash == CMP ? 512 : 0, 1024, 17, out, 1000, 1);
        if (hash != CMP) call(leaf, hash, 0, 1024, 16, out, 1000, 0);
        tables.store[4] = open;
    }
    call(leaf, 0x434371f8, 0, 512, 32, out, 1000, 1);             /* sol_memmove_ is the host's */
}

int main(void) {
    size = 2 * (size_t)sysconf(_SC_PAGESIZE);
    unsigned char *m = mmap(NULL, 2 * size, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED || mprotect(m + size / 2, size, PROT_READ | PROT_WRITE)) return 2;
    mem = m + size / 2;
    ref = malloc(size);
    if (!ref) return 2;
    tables.load[4] = tables.store[4] = (Window){ (uint64_t)(uintptr_t)mem - base, size };
    name = "trjitt_mem_leaf";
    hits(trjitt_mem_leaf);
    misses(trjitt_mem_leaf);
#if defined(__x86_64__)
    if (__builtin_cpu_supports("avx2")) {
        name = "trjitt_mem_avx2";
        hits(trjitt_mem_avx2);
        misses(trjitt_mem_avx2);
    }
#endif
    printf("%lu calls of the native memory leaves: memory, registers, units and refusals as expected\n", checks);
    return 0;
}
#endif
