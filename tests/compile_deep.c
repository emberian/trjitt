// SPDX-License-Identifier: Apache-2.0
/* compile_deep: a verified text may be one straight line of a million instructions. Compiling it must not need a stack that grows with it. On ARM64 a
 * branch from one end of such a block to the other does not reach: the answer then has to be -7, not an image that ignores its meter.
 *   compile_deep [SLOTS] [KIB]      (default 1000000 slots, a thread with 512 KiB) */
#include "trjitt_host.h"
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static uint8_t *text; static uint64_t slots; static uint32_t preset; static int shape;
static void put(uint64_t i, uint8_t op, uint8_t regs, int16_t off, int32_t imm) {
    const uint64_t w = (uint64_t)op | (uint64_t)regs << 8 | (uint64_t)(uint16_t)off << 16 | (uint64_t)(uint32_t)imm << 32;
    for (int k = 0; k < 8; k++) text[8U * i + (uint64_t)k] = (uint8_t)(w >> (8 * k));
}
static void fill(void) {
    for (uint64_t i = 0; i + 1U < slots; i++) switch (shape) {
        case 0: put(i, 0x07, (uint8_t)(1U + i % 9U), 0, (int32_t)i); break;                                  /* add64 r, imm */
        case 1: put(i, 0x79, (uint8_t)((2U + i % 8U) | 1U << 4), (int16_t)(8U * (i % 500U)), 0); break;      /* loads through r1 */
        case 2: put(i, 0x7b, (uint8_t)(10U | (1U + i % 9U) << 4), (int16_t)-(int)(8U + 8U * (i % 500U)), 0); break;  /* spills */
        default: put(i, i % 2U ? 0x79 : 0x7b, (uint8_t)(i % 2U ? (3U | 1U << 4) : (2U | 4U << 4)), (int16_t)(8U * (i % 60U)), 0); break;  /* two pointers in turn */
    }
    put(slots - 1U, 0x95, 0, 0, 0);
}
static uint8_t stack[64 * 4096], heap[32768], in[4096];
static int64_t none(TrjittNativeCtx *c) { (void)c; return 0; }
/* With five units the guest ends out of units with none left. Where, an image does not say: its meter is tested only off a spanning tree of
 * the control flow, and one block is all of this text. */
static int64_t five(TrjittHostProgram *p) {
    static TrjittHostCtx hc; memset(&hc, 0, sizeof hc); TrjittNativeCtx *c = &hc.native;
    c->regs[1] = 0x400000000ULL; c->regs[10] = 0x200001000ULL; c->cu = 5; c->stack_ptr = c->stack_wptr = stack; c->stack_len = c->stack_wlen = sizeof stack;
    c->heap_ptr = c->heap_wptr = heap; c->heap_len = c->heap_wlen = sizeof heap; c->input_ptr = c->input_wptr = in; c->input_len = c->input_wlen = sizeof in; c->syscall_trampoline = none;
    const int64_t r = trjitt_host_exec(p, c); return r == TRJITT_HOST_EXIT_OOC && c->cu == 0 ? 0 : -100;
}
static void *work(void *arg) {
    TrjittHostConfig cfg = { .stack_frame_size = 4096U, .max_call_depth = 64U, .flags = preset }; TrjittHostProgram *p = NULL;
    *(int64_t *)arg = trjitt_host_compile_with_config(text, 8U * slots, 0U, 0U, &cfg, &p);
    if (p) { if (shape < 3) *(int64_t *)arg = five(p); trjitt_host_free(p); }
    return NULL;
}
int main(int c, char **v) {
    slots = c > 1 ? strtoull(v[1], NULL, 0) : 1000000U; const size_t kib = c > 2 ? strtoull(v[2], NULL, 0) : 512U; int bad = 0;
    text = malloc(8U * slots);
    for (shape = c > 3 ? atoi(v[3]) : 0; shape < (c > 3 ? atoi(v[3]) + 1 : 4); shape++) for (int q = 0; q < 2; q++) {
        preset = q ? TRJITT_HOST_FLAG_QUICK : 0U; fill();
        int64_t rc = -99; pthread_t t; pthread_attr_t a; pthread_attr_init(&a); pthread_attr_setstacksize(&a, kib * 1024U);
        pthread_create(&t, &a, work, &rc); pthread_join(t, NULL);
        printf("shape %d %s: %lld\n", shape, q ? "quick" : "full", (long long)rc); fflush(stdout);
#if defined(__aarch64__)
        bad += rc != 0 && rc != -7;
#else
        bad += rc != 0;
#endif
    }
    return bad != 0;
}
