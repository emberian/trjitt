/*
 * tests/lazy_fragment_failure.c
 * A lazy program whose code cannot get memory in the middle of a run. This file supplies its
 * own `mmap` and `mprotect` (the library's calls bind to them) and makes them fail on demand.
 *   - Pages for one fragment refused: the run goes on from the reserve and is right.
 *   - Everything refused: -10, and the same handle works as soon as memory is back.
 *   cc -O2 -Iinclude -rdynamic tests/lazy_fragment_failure.c -L<lib> -lleansvm_jit
 */
#define _GNU_SOURCE
#include "trjitt_host.h"
#undef NDEBUG
#include <assert.h>
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

static int fail_exec, fail_all, refused;
int mprotect(void *p, size_t n, int prot) {
    if ((fail_exec && (prot & PROT_EXEC)) || fail_all) { refused++; errno = ENOMEM; return -1; }
    return (int)syscall(SYS_mprotect, p, n, prot);
}
void *mmap(void *p, size_t n, int prot, int fl, int fd, off_t off) {
    if (fail_all) { refused++; errno = ENOMEM; return MAP_FAILED; }
    return (void *)syscall(SYS_mmap, p, n, prot, fl, fd, off);
}

/* Blocks chained by branches on r1, each adding its number to a counter in the heap, so that a
 * run enters many fragments and has written memory before each of them. */
#define BLOCKS 200U
static uint8_t code[(5U * BLOCKS + 3U) * 8U];
static size_t n_ins;
static void ins(uint8_t op, uint8_t regs, int16_t off, int32_t imm) {
    uint8_t *p = code + 8U * n_ins++;
    p[0] = op; p[1] = regs;
    memcpy(p + 2, &off, 2U);
    memcpy(p + 4, &imm, 4U);
}

static int64_t run(TrjittHostProgram *prog, uint64_t skip, uint64_t *sum, TrjittNativeCtx *c, uint8_t *heap, uint8_t *stack) {
    memset(heap, 0, 64U);
    memset(c, 0, sizeof *c);
    c->regs[1] = skip;
    c->regs[2] = 0x300000000ULL;
    c->regs[10] = 0x200001000ULL;
    c->cu = 100000;
    c->stack_ptr = c->stack_wptr = stack; c->stack_len = c->stack_wlen = 4096U;
    c->heap_ptr = c->heap_wptr = heap;    c->heap_len = c->heap_wlen = 64U;
    int64_t rc = trjitt_host_exec(prog, c);
    memcpy(sum, heap, 8U);
    return rc;
}

int main(void) {
    for (uint32_t b = 0U; b < BLOCKS; b++) {
        ins(0x15, 0x01, 3, (int32_t)b);         /* jeq r1, b, over this block */
        ins(0x79, 0x23, 0, 0);                  /* ldxdw r3, [r2] */
        ins(0x07, 0x03, 0, (int32_t)b + 1);     /* add64 r3, b + 1 */
        ins(0x7b, 0x32, 0, 0);                  /* stxdw [r2], r3 */
    }
    ins(0xb7, 0x00, 0, 0);
    ins(0x95, 0x00, 0, 0);
    static uint8_t heap[64] __attribute__((aligned(64))), stack[4096] __attribute__((aligned(64)));
    TrjittNativeCtx c;
    uint64_t sum = 0U;
    const uint64_t all = (uint64_t)BLOCKS * (BLOCKS + 1U) / 2U;
    TrjittHostConfig cfg = { .text_vaddr = 0x100000000ULL, .max_call_depth = 64U, .flags = TRJITT_HOST_FLAG_LAZY };

    for (int how = 0; how < 2; how++) {
        TrjittHostProgram *p = NULL;
        assert(trjitt_host_compile_with_config(code, 8U * n_ins, 0, 0, &cfg, &p) == 0);
        if (trjitt_host_active_preset(p) != TRJITT_HOST_FLAG_LAZY) { printf("lazy mode needs x86-64\n"); return 0; }
        assert(run(p, 0U, &sum, &c, heap, stack) == 0 && sum == all - 1U);   /* skips block 0 */
        trjitt_host_free(p);

        assert(trjitt_host_compile_with_config(code, 8U * n_ins, 0, 0, &cfg, &p) == 0);
        /* One full run warms the runtime stub; blocks reached only by skipping stay cold. */
        TrjittHostProgram *cold = NULL;
        assert(trjitt_host_compile_with_config(code, 8U * n_ins, 0, 0, &cfg, &cold) == 0);
        c.cu = 0;
        memset(&c, 0, sizeof c);
        c.stack_ptr = c.stack_wptr = stack; c.stack_len = c.stack_wlen = 4096U;
        c.regs[10] = 0x200001000ULL;
        (void)trjitt_host_exec(cold, &c);       /* no compute units: the runtime exists, no block ran */

        refused = 0;
        if (how == 0) fail_exec = 1; else fail_all = 1;
        int64_t rc = run(cold, BLOCKS + 5U, &sum, &c, heap, stack);
        fail_exec = fail_all = 0;
        printf("  %s refused %d times: rc %" PRId64 ", exit code %u, sum %" PRIu64 " of %" PRIu64 "\n",
               how ? "every mapping" : "executable pages", refused, rc, c.exit_code, sum, all);
        assert(refused > 0);
        if (how == 0) assert(rc == 0 && sum == all);
        else          assert(rc == -10);
        for (int again = 0; again < 3; again++) {
            assert(run(cold, BLOCKS + 5U, &sum, &c, heap, stack) == 0 && sum == all);
        }
        trjitt_host_free(cold);
        trjitt_host_free(p);
    }
    printf("[OK] a refused fragment neither ends the run nor spoils the handle\n");
    return 0;
}
