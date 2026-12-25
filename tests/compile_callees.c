// SPDX-License-Identifier: Apache-2.0
/* compile_callees: the time a compile takes must not grow with the product of a program's length and its number of functions. Two programs of the same
 * length and the same blocks: in one all calls go to one function, in the other each goes to another. A pass that copies a table of the program's
 * length for each callee takes many times as long for the second.
 *   compile_callees [FUNCTIONS] [SLOTS EACH]      (default 5000 functions of 80 slots) */
#include "trjitt_host.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
static uint8_t *text; static uint32_t functions, each;
static void put(uint32_t i, uint8_t op, uint8_t regs, int16_t off, int32_t imm) {
    const uint64_t w = (uint64_t)op | (uint64_t)regs << 8 | (uint64_t)(uint16_t)off << 16 | (uint64_t)(uint32_t)imm << 32;
    for (int k = 0; k < 8; k++) text[8U * i + (uint32_t)k] = (uint8_t)(w >> (8 * k));
}
/* Function f adds, goes on into the next function or calls one, and returns. The branches alone reach every function. */
static void fill(int spread) {
    for (uint32_t f = 0; f < functions; f++) {
        const uint32_t at = f * each, end = at + each, to = spread ? (f + 1U) % functions * each : 0U;
        for (uint32_t i = at; i + 3U < end; i++) put(i, 0x07, (uint8_t)(1U + i % 9U), 0, (int32_t)i);     /* add64 r, imm */
        put(end - 3U, 0x15, 1, f + 1U < functions ? 2 : 1, (int32_t)f);                                     /* if r1 == f goto the next function */
        put(end - 2U, 0x85, 1U << 4, 0, (int32_t)to - (int32_t)(end - 1U));                                 /* call to */
        put(end - 1U, 0x95, 0, 0, 0);                                                                       /* exit */
    }
}
static double compile(uint32_t preset, uint64_t *hash) { /* seconds of this thread, the better of two; negative: it failed */
    double best = -1;
    for (int k = 0; k < 2; k++) {
        TrjittHostConfig cfg = { .stack_frame_size = 4096U, .max_call_depth = 64U, .flags = preset }; TrjittHostProgram *p = NULL; struct timespec a, b;
        clock_gettime(CLOCK_THREAD_CPUTIME_ID, &a);
        const int64_t rc = trjitt_host_compile_with_config(text, 8ULL * functions * each, 0U, 0U, &cfg, &p);
        clock_gettime(CLOCK_THREAD_CPUTIME_ID, &b);
        if (rc || !p) { printf("compile: %lld\n", (long long)rc); return -1; }
        const uint8_t *code = trjitt_host_code_ptr(p); const uint64_t len = trjitt_host_code_len(p);
        *hash = UINT64_C(14695981039346656037); for (uint64_t i = 0; i < len; i++) *hash = (*hash ^ code[i]) * UINT64_C(1099511628211);
        trjitt_host_free(p);
        const double t = (double)(b.tv_sec - a.tv_sec) + (double)(b.tv_nsec - a.tv_nsec) * 1e-9;
        if (best < 0 || t < best) best = t;
    }
    return best;
}
int main(int c, char **v) {
    functions = c > 1 ? (uint32_t)atoi(v[1]) : 5000U; each = c > 2 ? (uint32_t)atoi(v[2]) : 80U; int bad = 0;
    if (functions < 2U || each < 4U) return 2;
    setenv("TRJITT_THREADS", "1", 1);
    text = malloc(8ULL * functions * each);
    for (int q = 0; q < 2; q++) {
        const uint32_t preset = q ? TRJITT_HOST_FLAG_QUICK : 0U; uint64_t h1 = 0, h2 = 0;
        fill(0); const double one = compile(preset, &h1);
        fill(1); const double all = compile(preset, &h2);
        /* The calls go elsewhere, so the code is not the same, or this compares nothing */
        const int ok = one > 0 && all > 0 && h1 != h2 && all < 2.5 * one; bad += !ok;
        printf("%s: %s, %u slots, one callee %.3f s, %u callees %.3f s\n", ok ? "ok" : "RED", q ? "quick" : "full", functions * each, one, functions, all); fflush(stdout);
    }
    free(text);
    return bad != 0;
}
