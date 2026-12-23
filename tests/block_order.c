/* SPDX-License-Identifier: AGPL-3.0-or-later */
/* A layout hint moves code and changes nothing else: the same results, units and exit codes for every budget, whatever the hint holds.
 *   cc -Iinclude tests/block_order.c -L.lake/build/lib -lleansvm_jit -Wl,-rpath,.lake/build/lib -o /tmp/block_order && /tmp/block_order */
#include "trjitt_host.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "FAIL %s:%d %s\n", __FILE__, __LINE__, #c); exit(1); } } while (0)

static uint64_t text[64]; static uint32_t n;
static uint32_t put(uint8_t op, unsigned dst, unsigned src, int off, int32_t imm) {
    text[n] = (uint64_t)op | (uint64_t)(dst | src << 4) << 8 | (uint64_t)(uint16_t)off << 16 | (uint64_t)(uint32_t)imm << 32;
    return n++;
}
static void to(uint32_t jump, uint32_t slot) { text[jump] |= (uint64_t)(uint16_t)(slot - jump - 1U) << 16; }

typedef struct { int64_t rc; uint64_t r0, cu; uint8_t stack[64]; } End;

static End run(const TrjittHostProgram *p, uint64_t arg, uint64_t units) {
    static uint8_t stack[64 * 4096]; memset(stack, 0, sizeof stack);
    TrjittNativeCtx c = { .cu = units, .stack_ptr = stack, .stack_len = sizeof stack, .stack_wptr = stack, .stack_wlen = sizeof stack };
    c.regs[1] = arg; c.regs[10] = UINT64_C(0x200001000);
    End e = { .rc = trjitt_host_exec(p, &c), .cu = c.cu };
    e.r0 = e.rc ? 0 : c.regs[0];
    memcpy(e.stack, stack + 4096 - 64, 64);
    return e;
}

int main(void) {
    /* r1 rounds of a loop with a branch in it and a call to a function that writes to its caller's frame */
    put(0xbf, 6, 1, 0, 0);                              /* r6 = r1 */
    put(0xb7, 0, 0, 0, 1);                              /* r0 = 1 */
    uint32_t loop = n, out = put(0x15, 6, 0, 0, 0);     /* if r6 == 0 goto done */
    put(0xbf, 2, 6, 0, 0); put(0x57, 2, 0, 0, 1);       /* r2 = r6 & 1 */
    uint32_t odd = put(0x55, 2, 0, 0, 0);
    put(0x27, 0, 0, 0, 3); uint32_t join = put(0x05, 0, 0, 0, 0);
    to(odd, n); put(0x07, 0, 0, 0, 7);
    to(join, n);
    put(0xbf, 1, 10, 0, 0); put(0x07, 1, 0, 0, -8);     /* r1 = r10 - 8 */
    uint32_t call = put(0x85, 0, 1, 0, 0);
    put(0x07, 6, 0, 0, -1);
    uint32_t back = put(0x05, 0, 0, 0, 0); to(back, loop);
    to(out, n); uint32_t done = put(0x95, 0, 0, 0, 0);
    uint32_t fn = n; text[call] |= (uint64_t)(fn - call - 1U) << 32;
    put(0x7b, 1, 0, 0, 0); put(0x0f, 0, 6, 0, 0); put(0x95, 0, 0, 0, 0);

    uint32_t blocks[] = { 0, loop, odd + 1U, join + 1U, call + 1U, done, fn };
    uint32_t reverse[7]; for (int i = 0; i < 7; i++) reverse[i] = blocks[6 - i];
    uint32_t odd_ones[] = { fn, fn, 1, n, UINT32_MAX, done, UINT32_MAX / 2U, loop, fn };        /* twice, inside a block, past the end */
    uint32_t *many = malloc(4U * 100000U); for (uint32_t i = 0; i < 100000U; i++) many[i] = i * 2654435761U % (2U * n);
    const TrjittBlockOrder hint[] = { { NULL, 0 }, { blocks, 7 }, { reverse, 7 }, { odd_ones, 9 }, { many, 100000 }, { NULL, 5 } };
    enum { H = sizeof hint / sizeof *hint };

    for (int quick = 0; quick < 2; quick++) {
        TrjittHostProgram *p[H + 1];
        for (int h = 0; h <= H; h++) {
            TrjittHostConfig cfg = { .max_call_depth = 64, .stack_frame_size = 4096, .flags = quick ? TRJITT_HOST_FLAG_QUICK : 0, .order = h ? &hint[h - 1] : NULL };
            CHECK(!trjitt_host_compile_with_config((const uint8_t *)text, 8U * n, 0, 3, &cfg, &p[h]));
        }
        /* an empty hint is no hint */
        for (int h = 1; h <= H; h++) if (!hint[h - 1].starts || !hint[h - 1].count)
            CHECK(trjitt_host_code_len(p[h]) == trjitt_host_code_len(p[0]) && !memcmp(trjitt_host_code_ptr(p[h]), trjitt_host_code_ptr(p[0]), trjitt_host_code_len(p[0])));
#if defined(__x86_64__)
        /* and one that turns the program around is taken */
        CHECK(trjitt_host_code_len(p[3]) != trjitt_host_code_len(p[0]) || memcmp(trjitt_host_code_ptr(p[3]), trjitt_host_code_ptr(p[0]), trjitt_host_code_len(p[0])));
#endif
        int ended = 0, stopped = 0;
        for (uint64_t arg = 0; arg < 6; arg++) for (uint64_t units = 0; units < 100; units++) {
            End a = run(p[0], arg, units);
            if (a.rc) stopped++; else ended++;
            for (int h = 1; h <= H; h++) { End b = run(p[h], arg, units); CHECK(a.rc == b.rc && a.r0 == b.r0 && a.cu == b.cu && !memcmp(a.stack, b.stack, sizeof a.stack)); }
        }
        CHECK(ended > 100 && stopped > 100);
        for (int h = 0; h <= H; h++) trjitt_host_free(p[h]);
    }
    free(many);
    puts("block_order: ok");
    return 0;
}
