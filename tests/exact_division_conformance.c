/* SPDX-License-Identifier: Apache-2.0 */
/*
 * exact_division_conformance.c
 * A program's 128-bit division done three ways on the same operands: its own code interpreted (`fx_call_replay`, what a tape means by the
 * call), its own code compiled (`fx_jit_callee`), and the machine's division with the count of instructions that the certifier
 * proved (`fx_jit_exact`; `fx_exact_steps` evaluates the same words). Results and counts have to be equal, with the output cells recorded in any order.
 *
 *   exact_division_conformance ELF PC [PAIRS]      PC: the entry of `u128_div_rem` (`tests/IntrinsicScan.lean` finds it)
 *
 * Links the engine's sources (`sim/pool_fission*.c`, `sim/trjitt_sim_engine.c`) and `libleansvm_jit`. Prints cycles per call as well.
 */
#define _GNU_SOURCE
#include "pool_fission_internal.h"
#include "lean_svm_jit.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(__linux__)
#include <linux/perf_event.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <unistd.h>
static int cycles_open(void) {
    struct perf_event_attr a = { .type = PERF_TYPE_HARDWARE, .size = sizeof(a), .config = PERF_COUNT_HW_CPU_CYCLES, .disabled = 1, .exclude_kernel = 1, .exclude_hv = 1 };
    return (int)syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
}
static void cycles_start(int fd) { if (fd >= 0) { ioctl(fd, PERF_EVENT_IOC_RESET, 0); ioctl(fd, PERF_EVENT_IOC_ENABLE, 0); } }
static uint64_t cycles_stop(int fd) { uint64_t v = 0ULL; if (fd >= 0) { ioctl(fd, PERF_EVENT_IOC_DISABLE, 0); if (read(fd, &v, 8U) != 8) v = 0ULL; } return v; }
#else
static int cycles_open(void) { return -1; }
static void cycles_start(int fd) { (void)fd; }
static uint64_t cycles_stop(int fd) { (void)fd; return 0ULL; }
#endif

typedef __uint128_t U;
static uint64_t seed = 88172645463325252ULL;
static uint64_t rnd(void) { seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17; return seed * 0x2545F4914F6CDD1DULL; }
/* Numbers of every length, near powers of two, and with runs of ones and zeros. */
static U some(void) {
    const unsigned b = 1U + (unsigned)(rnd() >> 57);
    const U x = (((U)rnd() << 64) | rnd()) >> (128U - (b > 128U ? 128U : b));
    switch (rnd() >> 61) {
        case 1U: return ((U)1 << (rnd() >> 57)) + (U)(rnd() % 3U) - 1U;
        case 2U: return x | (((U)1 << (b & 127U)) - 1U);
        case 3U: { const unsigned q = (unsigned)(rnd() >> 57); return x >> q << q; }
        case 4U: return x & 0xFFFFFFFFULL;
        default: return x;
    }
}
static void pair(uint64_t i, U *n, U *d) {
    *n = some(); *d = some();
    if (i % 5U == 1U) *d = (*n >> (rnd() % 66U)) + rnd() % 5U - 2U;
    if (i % 5U == 2U) *n = *d * (some() >> 60) + rnd() % 5U - 2U;
    if (!*d) *d = 1;
}
static void put(FxCallBlk *b, uint64_t at, U n, U d) {
    memset(b, 0, sizeof(*b));
    b->reg[0] = at; b->reg[1] = (uint64_t)n; b->reg[2] = (uint64_t)(n >> 64); b->reg[3] = (uint64_t)d; b->reg[4] = (uint64_t)(d >> 64);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: exact_division_conformance ELF PC [PAIRS]\n"); return 2; }
    const uint64_t pc = strtoull(argv[2], NULL, 10), pairs = argc > 3 ? strtoull(argv[3], NULL, 10) : 200000ULL;
    FILE *f = fopen(argv[1], "rb");
    static uint8_t elf[8U << 20];
    const size_t len = f ? fread(elf, 1U, sizeof(elf), f) : 0U;
    if (f) fclose(f);
    TrjittSimdProgram *p = NULL;
    if (!len || trjitt_simd_compile_elf(elf, len, NULL, &p) != 0) { printf("%s: cannot load it\n", argv[1]); return 2; }
    TrjittCertProgram *cp = trjitt_certify_program(elf, len);
    static uint64_t words[4096];
    TrjittIntrinsic in;
    const int32_t n = cp ? trjitt_certify_intrinsic_cost(cp, pc, &in, words, 4096U) : -1;
    trjitt_certify_program_free(cp);
    FxExact *x = n > 0 && n <= 4096 && in.kind == TRJITT_INTRINSIC_DIVMOD128 ? fx_exact_new(words, (uint32_t)n) : NULL;
    if (!x) { printf("%s: no certificate for the function at %" PRIu64 " (%d)\n", argv[1], pc, n); return 1; }
    /* words that say something else are no cost: every cut, and a term that names a later one */
    for (uint32_t i = 0U; i < (uint32_t)n; i += 7U) { FxExact *y = fx_exact_new(words, i); if (y) { printf("a cost cut to %u words is accepted\n", i); return 1; } }
    { const uint64_t w = words[1]; words[1] = 2ULL | 8ULL << 8 | 4000ULL << 16; FxExact *y = fx_exact_new(words, (uint32_t)n); words[1] = w; if (y) { printf("a term of later ones is accepted\n"); return 1; } }
    static const uint8_t order[3][4] = { { 0U, 1U, 2U, 3U }, { 2U, 0U, 3U, 1U }, { 3U, 2U, 1U, 0U } };
    FxCode *code = fx_code_new();
    uint64_t bad = 0ULL, left = 0ULL;
    FxCalleeFn own = NULL, exact = NULL;
    FxCall k;
    for (uint32_t o = 0U; o < 3U; o++) {
        memset(&k, 0, sizeof(k));
        k.prog = p; k.entry_pc = pc; k.own_lo = 0x200004000ULL; k.r10 = k.own_lo + 4096ULL; k.n_out = 4U;
        const uint64_t at = 0x200002F00ULL;     /* in a frame below, where the program has gaps between them or none */
        for (uint32_t i = 0U; i < 4U; i++) { k.out[order[o][i]].va = at + 8ULL * i; k.out[order[o][i]].width = 8U; }
        const uint8_t known[5] = { 1U, 0U, 0U, 0U, 0U };
        k.reg[0].val = at;
        own = fx_jit_callee(code, &k, known);
        exact = fx_jit_exact(code, x, order[o]);
        if (code && (!own || !exact)) { printf("%s: no code (%d %d)\n", argv[1], own != NULL, exact != NULL); return 1; }
        for (uint64_t i = 0ULL; i < pairs; i++) {
            U a, d;
            pair(i, &a, &d);
            FxCallBlk r, c, e;
            put(&r, at, a, d); c = r; e = r;
            const int64_t sr = i % 8U ? -2 : fx_call_replay(&k, r.reg, r.in, &r.r0, r.out), sc = own ? own(&c) : sr, se = exact ? exact(&e) : (int64_t)fx_exact_steps(x, &r.reg[1]);
            if (se < 0) { left++; continue; }
            const U q = a / d, m = a % d;
            const uint64_t want[4] = { (uint64_t)q, (uint64_t)(q >> 64), (uint64_t)m, (uint64_t)(m >> 64) };
            int ok = sc == se && (sr == -2 || sr == se) && fx_exact_steps(x, &r.reg[1]) == (uint64_t)se;
            for (uint32_t j = 0U; j < 4U; j++) ok &= (!exact || e.out[order[o][j]] == want[j]) && (!own || c.out[order[o][j]] == want[j]) && (sr == -2 || r.out[order[o][j]] == want[j]);
            if (!ok && bad++ < 5U) printf("%016" PRIx64 "%016" PRIx64 " / %016" PRIx64 "%016" PRIx64 ": counts %" PRId64 " %" PRId64 " %" PRId64 "\n", r.reg[2], r.reg[1], r.reg[4], r.reg[3], sr, sc, se);
        }
        /* a divisor of zero is left to the callee's own code */
        FxCallBlk z; put(&z, at, (U)5, (U)0);
        if (exact && exact(&z) != -1) { bad++; printf("a divisor of zero is answered\n"); }
    }
    printf("%s at %" PRIu64 ": %" PRIu64 " divisions, %" PRIu64 " differences, %" PRIu64 " left to the callee's code\n", argv[1], pc, (uint64_t)3U * pairs, bad, left);
    const int fd = cycles_open();
    if (own && exact && fd >= 0) {
        /* what swaps divide: an amount by 10,000 (a fee), a product of two amounts by an amount; and operands of any length */
        enum { M = 4096 };
        static FxCallBlk v[M];
        static const char *const what[3] = { "an amount by 10,000", "a product by an amount", "operands of any length" };
        for (uint32_t kind = 0U; kind < 3U; kind++) {
            for (uint32_t i = 0U; i < M; i++) {
                U a, d;
                if (kind == 0U) { a = rnd() >> (24U + rnd() % 16U); d = 10000U; }
                else if (kind == 1U) { a = (U)(rnd() >> (8U + rnd() % 24U)) * (rnd() >> (8U + rnd() % 24U)); d = (rnd() >> (4U + rnd() % 28U)) + 1U; }
                else pair(i, &a, &d);
                put(&v[i], 0x200002F00ULL, a, d);
            }
            uint64_t c[2]; int64_t steps = 0;
            for (uint32_t w = 0U; w < 2U; w++) {
                const FxCalleeFn fn = w ? exact : own;
                for (uint32_t i = 0U; i < M; i++) steps += fn(&v[i]);
                cycles_start(fd);
                for (uint32_t r = 0U; r < 60U; r++) for (uint32_t i = 0U; i < M; i++) steps += fn(&v[i]);
                c[w] = cycles_stop(fd);
            }
            printf("  %s: %.0f instructions; the callee's code %.0f cycles, the machine's division %.0f\n", what[kind], (double)steps / (122.0 * M),
                   (double)c[0] / (60.0 * M), (double)c[1] / (60.0 * M));
        }
    }
    fx_code_free(code); fx_exact_free(x); trjitt_simd_free(p);
    return bad || left ? 1 : 0;
}
