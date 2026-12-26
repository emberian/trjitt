/*
 * tests/own_stack.c
 * `trjitt_host_exec_tracked` against `trjitt_host_exec`, and its bound against the guest stack
 * that programs really wrote.
 *
 * One recursive function reads a script from the input region: call itself directly or through a
 * register, call the host, store one byte to an address anywhere on the guest stack, or return.
 * It marks both ends of its frame first, so the marks show how deep a run went. r6..r9 are zero
 * around the calls, so that later, shallower calls push zeros over what deeper ones left behind.
 * Every script runs on v0 and v3, quick and full, with budgets that also end in the cold stepper.
 *
 * The stack is open to checked stores only up to a random limit; a store past it must call back.
 * The host sometimes puts `trjitt_host_enable_region_mem` in front of its callback, before the run or
 * from inside a callback, sometimes runs another script from inside one, and checks that it is on the
 * stack its caller was on. Exit code, registers, compute, halting pc and all memory must agree with
 * the plain run, everything past the bound must still be zero, and the bound may not be more than
 * SLACK frames too high.
 *
 *   cc -O2 -Iinclude tests/own_stack.c -L<lib> -lleansvm_jit -lpthread -Wl,-rpath,<lib> -o own_stack
 */
#undef NDEBUG
#include "trjitt_host.h"
#include <assert.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { FRAME = 4096, DEPTH = 64, STACK = FRAME * DEPTH, INPUT = 1024, SCRIPT = 300, SLACK = 14,
       NOTE = 0x5c2a3178 };
#define STACK_VA (2ULL << 32)
#define HEAP_VA  (3ULL << 32)
#define INPUT_VA (4ULL << 32)

typedef struct {
    TrjittHostCtx h;
    TrjittExtRegion table[2];
    uint8_t *stack, *input;
    uint8_t heap[64];
    char *host_sp;
    int tracked, nest;
    uint32_t notes, opened, armed;
    uint64_t seed;
} World;

static TrjittHostProgram *prog[4]; /* v0 full, v0 quick, v3 full, v3 quick */
static uint64_t next(uint64_t *s) { *s ^= *s << 13; *s ^= *s >> 7; *s ^= *s << 17; return *s; }
static uint64_t worst, runs, faults, nested, deep, armed;
static void script(uint64_t *seed, int which, int nest);

static TrjittHostProgram *build(int v3, uint32_t flags) {
    uint8_t t[8 * 64];
    int n = 0;
#define I(op, dst, src, off, imm) do { int16_t o_ = (int16_t)(off); int32_t i_ = (int32_t)(imm); \
        t[8 * n] = (op); t[8 * n + 1] = (uint8_t)((dst) | (src) << 4);                           \
        memcpy(t + 8 * n + 2, &o_, 2); memcpy(t + 8 * n + 4, &i_, 4); n++; } while (0)
    I(0x7a, 10, 0, -FRAME, 1);          /*  0 mark the frame */
    I(0x7a, 10, 0, -8, 1);
    I(0xb7, 1, 0, 0, 4);                /*  2 next: r1 = input */
    I(0x67, 1, 0, 0, 32);
    I(0x79, 2, 1, 0, 0);                /*  4 cursor += 1 */
    I(0x07, 2, 0, 0, 1);
    I(0x7b, 1, 2, 0, 0);
    I(0x0f, 1, 2, 0, 0);
    I(0x71, 3, 1, 7, 0);                /*  8 r3 = script[old cursor] */
    I(0x15, 3, 0, 5, 1);                /*  9 -> 15 */
    I(0x15, 3, 0, 6, 2);                /* 10 -> 17 */
    I(0x15, 3, 0, 10, 3);               /* 11 -> 22 */
    I(0x15, 3, 0, 11, 4);               /* 12 -> 24 */
    I(0xb7, 0, 0, 0, 0);
    I(0x95, 0, 0, 0, 0);
    I(0x85, 0, 1, 0, v3 ? -16 : 0x77);  /* 15 call 0 */
    I(0x05, 0, 0, -15, 0);              /* 16 -> 2 */
    I(0xb7, 7, 0, 0, 1);                /* 17 callx */
    I(0x67, 7, 0, 0, 32);
    I(0x8d, v3 ? 7 : 0, 0, 0, v3 ? 0 : 7);
    I(0xb7, 7, 0, 0, 0);
    I(0x05, 0, 0, -20, 0);              /* 21 -> 2 */
    I(0x85, 0, 0, 0, NOTE);             /* 22 */
    I(0x05, 0, 0, -22, 0);              /* 23 -> 2 */
    I(0x71, 5, 1, 8, 0);                /* 24 r4 = stack + (operand << 10) + 512 */
    I(0x07, 2, 0, 0, 1);
    I(0xb7, 1, 0, 0, 4);
    I(0x67, 1, 0, 0, 32);
    I(0x7b, 1, 2, 0, 0);
    I(0xb7, 4, 0, 0, 2);
    I(0x67, 4, 0, 0, 32);
    I(0x67, 5, 0, 0, 10);
    I(0x0f, 4, 5, 0, 0);
    I(0x73, 4, 3, 512, 0);
    I(0x05, 0, 0, -33, 0);              /* 34 -> 2 */
    I(0x95, 0, 0, 0, 0);
#undef I
    const TrjittHostConfig cfg = { .text_vaddr = 1ULL << 32, .max_call_depth = DEPTH,
        .stack_frame_size = FRAME, .flags = flags };
    const uint32_t syscalls[] = { NOTE }, funcs[] = { 0x77, 0 };
    TrjittHostProgram *p = NULL;
    int64_t rc = trjitt_host_compile_with_registries(t, (uint64_t)n * 8, 0, v3 ? 3 : 0, &cfg,
                                                     syscalls, 1, funcs, 1, &p);
    if (rc) { fprintf(stderr, "compile v%d flags %u: %lld\n", v3 ? 3 : 0, flags, (long long)rc); exit(1); }
    return p;
}

static int64_t host(TrjittNativeCtx *c) {
    World *w = trjitt_host_ctx_data(c);
    char here;
    /* The caller's frame is close above, on the stack `run` was called on. */
    assert(w->host_sp > &here && w->host_sp - &here < 1 << 14);
    if (c->fault_kind == TRJITT_FAULT_STORE_AV) {
        uint64_t end = c->fault_vaddr - STACK_VA + c->fault_len;
        assert(w->tracked && c->fault_vaddr >= STACK_VA && end <= STACK && end > c->stack_wlen);
        c->stack_wlen = (end + 1023) & ~1023ULL;
        w->opened++;
        c->fault_vaddr = 0; c->fault_len = 0; c->fault_kind = 0; c->exit_code = 0;
        return 0;
    }
    assert(c->syscall_id == NOTE);
    w->notes++;
    c->regs[0] = 0;
    if (w->tracked && w->nest < 3 && next(&w->seed) % 4 == 0) {
        __atomic_fetch_add(&nested, 1, __ATOMIC_RELAXED);
        script(&w->seed, (int)(next(&w->seed) % 4), w->nest + 1);
    }
    /* A host may put the memory syscalls in front of its callback again whenever its table changed. */
    if (w->tracked && next(&w->seed) % 3 == 0) {
        assert(trjitt_host_enable_region_mem(&w->h, 10, 250) == 1);
        assert(w->h.host_callback == host);
        w->armed++;
    }
    trjitt_host_regions_unchanged(c);
    return 0;
}

static __attribute__((noinline)) uint64_t run(World *w, TrjittHostProgram *p, int v3, int64_t cu, uint64_t open) {
    char here;
    uint64_t end = STACK;
    w->host_sp = &here;
    w->table[0] = (TrjittExtRegion){ STACK_VA, STACK, w->stack, TRJITT_EXT_REGION_COW, 0 };
    w->table[1] = (TrjittExtRegion){ HEAP_VA, sizeof w->heap, w->heap, TRJITT_EXT_REGION_COW, 1 };
    w->h = (TrjittHostCtx){ .native = {
        .cu = cu, .syscall_trampoline = host, .rodata_vaddr = v3 ? 0 : 1ULL << 32, .halt_pc = ~0ULL,
        .stack_ptr = w->stack, .stack_len = STACK, .stack_wptr = w->stack, .stack_wlen = open,
        .heap_ptr = w->heap, .heap_len = sizeof w->heap, .heap_wptr = w->heap,
        .input_ptr = w->input, .input_len = INPUT, .input_wptr = w->input, .input_wlen = INPUT,
        .ext_regions_ptr = w->table, .ext_regions_count = 2 }, .host_data = w };
    w->h.native.regs[10] = STACK_VA + FRAME;
    if (w->tracked) {
        if (next(&w->seed) % 2 == 0) { assert(trjitt_host_enable_region_mem(&w->h, 10, 250) == 1); w->armed++; }
        trjitt_host_syscall_cb_t before = w->h.native.syscall_trampoline;
        assert(trjitt_host_exec_tracked(p, &w->h.native, &end) == 1);
        assert(w->h.native.syscall_trampoline == before || (w->armed && w->h.host_callback == host));
        assert((w->h.native.syscall_trampoline == host) == !w->armed);
    } else {
        assert(trjitt_host_exec(p, &w->h.native) == (int64_t)w->h.native.exit_code);
    }
    return end;
}

static void script(uint64_t *seed, int which, int nest) {
    World *a = calloc(1, sizeof *a), *b = calloc(1, sizeof *b);
    assert(a && b);
    for (int i = 0; i < 2; i++) {
        World *w = i ? b : a;
        w->stack = calloc(1, STACK); w->input = calloc(1, INPUT);
        w->tracked = i; w->nest = nest;
        assert(w->stack && w->input);
    }
    unsigned n = 1 + (unsigned)(next(seed) % SCRIPT), calls = (unsigned)(next(seed) % 7);
    int stores = next(seed) % 2 == 0;
    for (unsigned i = 0; i < n; i++) {
        unsigned r = (unsigned)(next(seed) % 8);
        uint8_t op = r < calls ? (uint8_t)(1 + next(seed) % 2) : r == 6 ? 3 : r == 7 && stores ? 4 : 0;
        if (i + 1 == n && op == 4) op = 0;
        a->input[8 + i] = op;
        if (op == 4) a->input[8 + ++i] = (uint8_t)(next(seed) % 256);
    }
    memcpy(b->input, a->input, INPUT);
    b->seed = next(seed) | 1;
    int64_t cu = next(seed) % 3 ? 100000 : (int64_t)(next(seed) % 2500);
    (void)run(a, prog[which], which >= 2, cu, STACK);
    uint64_t end = run(b, prog[which], which >= 2, cu, next(seed) % 9 * 1024);
    const TrjittNativeCtx *x = &a->h.native, *y = &b->h.native;
    assert(x->cu == y->cu && x->exit_code == y->exit_code && a->notes == b->notes);
    if (x->exit_code == TRJITT_HOST_EXIT_OOC) { /* registers, halt pc and memory mean nothing */
        assert(x->cu == 0);
    } else {
        assert(!memcmp(x->regs, y->regs, sizeof x->regs));
        assert(x->halt_pc == y->halt_pc && x->fault_vaddr == y->fault_vaddr && x->fault_kind == y->fault_kind);
        assert(!memcmp(a->stack, b->stack, STACK) && !memcmp(a->input, b->input, INPUT));
    }
    assert(a->opened == 0);

    uint64_t frames = 1;
    if (!stores) while (frames < DEPTH && b->stack[frames * FRAME] ) frames++;
    assert(end >= FRAME && end <= STACK && end % FRAME == 0);
    if (!stores) {
        assert(frames * FRAME <= end);
        uint64_t over = end / FRAME - frames, seen = __atomic_load_n(&worst, __ATOMIC_RELAXED);
        assert(over <= SLACK);
        if (over > seen) __atomic_store_n(&worst, over, __ATOMIC_RELAXED);
        if (frames == DEPTH) __atomic_fetch_add(&deep, 1, __ATOMIC_RELAXED);
    }
    uint64_t bound = end > y->stack_wlen ? end : y->stack_wlen;
    for (uint64_t i = bound; i < STACK; i++) assert(!b->stack[i]);
    __atomic_fetch_add(&runs, 1, __ATOMIC_RELAXED);
    __atomic_fetch_add(&faults, b->opened, __ATOMIC_RELAXED);
    __atomic_fetch_add(&armed, b->armed, __ATOMIC_RELAXED);
    free(a->stack); free(a->input); free(a);
    free(b->stack); free(b->input); free(b);
}

static int rounds = 4000;
static void *thread(void *arg) {
    uint64_t seed = 0x9E3779B97F4A7C15ULL * (uint64_t)(uintptr_t)arg;
    for (int i = 0; i < rounds; i++) script(&seed, i % 4, 0);
    return NULL;
}

int main(int argc, char **argv) {
    if (argc > 1) rounds = atoi(argv[1]);
    uint64_t base = argc > 2 ? strtoull(argv[2], NULL, 0) : 1;
    for (int i = 0; i < 4; i++) prog[i] = build(i >= 2, i % 2 ? TRJITT_HOST_FLAG_QUICK : 0);
    pthread_t t[4];
    for (uint64_t i = 0; i < 4; i++) assert(!pthread_create(&t[i], NULL, thread, (void *)(uintptr_t)(base * 4 + i)));
    for (int i = 0; i < 4; i++) assert(!pthread_join(t[i], NULL));

    /* Programs without a native entry are left to the caller, untouched. */
    TrjittHostProgram *lazy = build(0, TRJITT_HOST_FLAG_LAZY);
    TrjittNativeCtx c = { .syscall_trampoline = host }, before = c;
    uint64_t end = 7;
    assert(!trjitt_host_exec_tracked(lazy, &c, &end) && end == 7 && !memcmp(&c, &before, sizeof c));
    /* So is a stack that does not cover the frames. */
    assert(!trjitt_host_exec_tracked(prog[0], &c, &end) && end == 7 && !memcmp(&c, &before, sizeof c));
    trjitt_host_free(lazy);
    for (int i = 0; i < 4; i++) trjitt_host_free(prog[i]);
    assert(faults && nested && deep && armed);
    printf("own_stack: %llu scripts (%llu nested, %llu at full depth), %llu limits raised, bound at most %llu frames high\n",
           (unsigned long long)runs, (unsigned long long)nested, (unsigned long long)deep,
           (unsigned long long)faults, (unsigned long long)worst);
    return 0;
}
