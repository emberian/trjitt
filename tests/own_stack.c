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
#include "multi3_regs.h"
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

/* Inspect the linked image. Earlier branches can shrink, and the scanner
 * rounds up and adds slack, so a clean stack alone cannot detect a missing MOV. */
static void check_image(TrjittHostProgram *p, int multiply) {
    const uint8_t *code = trjitt_host_code_ptr(p);
    size_t n = trjitt_host_code_len(p);
    assert(code);
    static const uint8_t mark[] = {0x48,0x89,0x64,0x24,0xa0}; /* mov [rsp - 96], rsp */
    static const uint8_t epi[] = {0x48,0x8b,0x54,0x24,8,0x48,0x89,0x1a,0x48,0x89,0x7a,8};
    static const uint8_t translate[] = {0x41,0x53,0x41,0x52,0x4c,0x8b,0x5c,0x24,40};
    static const uint8_t meter[] = {0x4d,0x85,0xff,0x78,0xf2}; /* js back 14 bytes */
    static const uint8_t ooc[] = {0x48,0x83,0xc4,8,0xe9};
    unsigned marks = 0, exits = 0, helpers = 0, syscalls = 0;
    for (size_t i = 0; i < n; i++) {
#define AT(bytes) (n - i >= sizeof(bytes) && !memcmp(code + i, bytes, sizeof(bytes)))
        if (AT(mark)) marks++;
        if (AT(epi)) { assert(i % 32 == 0); exits++; }
        if (AT(translate)) { assert(i % 16 == 0); helpers++; }
        if (AT(meter)) {
            assert(i % 32 == 0 && i >= 9 && !memcmp(code + i - 9, ooc, sizeof ooc));
            syscalls++;
        }
#undef AT
    }
    assert(exits == 1 && helpers == 2);
    if (multiply) assert(marks == 1);
    else assert(syscalls == 1);
}

/* Pointer return and carry spill from the compiler-builtins fixtures in
 * Arm64FundedIntrinsics.lean. Both write right up to the child frame end. */
static const uint64_t ptr_body[] = {
    0xfff03a7bULL, 0xfff81a7bULL, 0x21bfULL, 0x2000000167ULL, 0x2000000177ULL, 0x47bfULL,
    0x2000000767ULL, 0x2000000777ULL, 0x26bfULL, 0x2000000677ULL, 0x73bfULL, 0x132fULL,
    0x672fULL, 0x40bfULL, 0x2000000077ULL, 0x9bfULL, 0x192fULL, 0x91bfULL,
    0x710fULL, 0x1000008b7ULL, 0x191adULL, 0x8b7ULL, 0x19bfULL, 0x2000000967ULL,
    0x37bfULL, 0x970fULL, 0x1000009b7ULL, 0x137adULL, 0x9b7ULL, 0xfff8a379ULL,
    0x737bULL, 0x2000000177ULL, 0x2000000867ULL, 0x184fULL, 0xfff0a179ULL, 0x142fULL,
    0x252fULL, 0x602fULL, 0x800fULL, 0x450fULL, 0x900fULL, 0x500fULL,
    0x8037bULL, 0x95ULL,
};
static const uint64_t spill_body[] = {
    0xffe83a7bULL, 0xfff01a7bULL, 0x21bfULL, 0x2000000167ULL, 0x2000000177ULL, 0x47bfULL,
    0x2000000767ULL, 0x2000000777ULL, 0x40bfULL, 0x2000000077ULL, 0x73bfULL, 0x132fULL,
    0x8bfULL, 0x182fULL, 0x26bfULL, 0x2000000677ULL, 0x672fULL, 0x79bfULL,
    0x890fULL, 0x1000001b7ULL, 0xfff81a7bULL, 0x1000008b7ULL, 0x1972dULL, 0x8b7ULL,
    0x91bfULL, 0x2000000167ULL, 0x37bfULL, 0x170fULL, 0x2732dULL, 0x1b7ULL,
    0xfff81a7bULL, 0xfff0a179ULL, 0x717bULL, 0x2000000977ULL, 0x2000000867ULL, 0x984fULL,
    0xffe8a379ULL, 0x342fULL, 0x252fULL, 0x602fULL, 0x800fULL, 0x450fULL,
    0xfff8a279ULL, 0x200fULL, 0x500fULL, 0x8017bULL, 0x95ULL,
};

enum Multiply { REGS, PTR, SPILL };

static TrjittHostProgram *multiply_program(int ver, int depth, enum Multiply shape) {
    uint64_t text[2 * DEPTH + 2 + 47];
    size_t n = 0;
    for (int j = 0; j < depth; j++) {
        text[n++] = 0x100001085ULL; /* call the function after this exit */
        text[n++] = 0x95;
    }
    if (shape != REGS) {
        text[n++] = 0xa1bf;                 /* r1 = r10 */
        text[n++] = 0xffffffe000000107ULL; /* r1 -= 32 */
    }
    text[n++] = 0x100001085ULL;
    text[n++] = 0x95;
    const uint64_t *body = shape == REGS ? HIGH_IN_R1 : shape == PTR ? ptr_body : spill_body;
    size_t len = shape == REGS ? sizeof HIGH_IN_R1 : shape == PTR ? sizeof ptr_body : sizeof spill_body;
    assert(n * 8 + len <= sizeof text);
    memcpy(text + n, body, len);
    if (shape == REGS && ver == 3) text[n + LAST_MOVE] = HIGH_IN_R2;
    const TrjittHostConfig cfg = { .text_vaddr = 1ULL << 32, .max_call_depth = DEPTH,
        .stack_frame_size = FRAME };
    TrjittHostProgram *p = NULL;
    assert(!trjitt_host_compile_with_config((const uint8_t *)text, n * 8 + len, 0, ver, &cfg, &p));
    check_image(p, 1);
    return p;
}

static int64_t unexpected_call(TrjittNativeCtx *ctx) { (void)ctx; abort(); }

static void multiply(void) {
    static const int depths[] = {0, 1, 60, 62, 63};
    static const uint64_t inputs[][4] = {
        {UINT64_MAX, 7, UINT64_MAX, 11},
        {0x123456789abcdef0ULL, 9, 0x9876543210fedcbaULL, 3},
        {0x1ffffffffULL, 5, 0x1ffffffffULL, 17},
        {13, 23, 27, 31}
    };
    static const uint8_t zero[STACK];
    uint8_t *stack = calloc(1, STACK), *expected = calloc(1, STACK);
    assert(stack && expected);
    unsigned count = 0;
    for (int ver = 0; ver <= 3; ver += 3) for (int shape = REGS; shape <= SPILL; shape++)
    for (size_t j = 0; j < sizeof depths / sizeof *depths; j++) {
        int depth = depths[j], ptr = shape != REGS;
        size_t child = (depth + 1) * FRAME;
        TrjittHostProgram *p = multiply_program(ver, depth, shape);
        for (size_t k = 0; k < sizeof inputs / sizeof *inputs; k++) {
            const uint64_t *args = inputs[k];
            uint64_t a = args[0], ah = args[1], b = args[2], bh = args[3];
            uint64_t x = (b >> 32) * (uint32_t)a, y = (a >> 32) * (uint32_t)b;
            uint64_t cross_carry = x + y < x, low_carry = a * b < (uint64_t)(uint32_t)a * (uint32_t)b;
            uint64_t outer = a * bh + b * ah;
            uint64_t product[] = {a * b, (uint64_t)(((__uint128_t)a * b) >> 64) + outer};
            TrjittNativeCtx c = { .cu = 10000, .syscall_trampoline = unexpected_call,
                .rodata_vaddr = ver ? 0 : 1ULL << 32, .stack_ptr = stack, .stack_len = STACK,
                .stack_wptr = stack, .stack_wlen = child };
            c.regs[10] = STACK_VA + FRAME;
            memcpy(c.regs + 1 + ptr, args, sizeof inputs[k]);
            uint64_t end = 0;
            assert(trjitt_host_exec_tracked(p, &c, &end) == 1);
            assert(c.syscall_trampoline == unexpected_call && end <= STACK && end % FRAME == 0);
            if (depth == 63) {
                assert(c.exit_code == TRJITT_HOST_EXIT_CALL_DEPTH);
            } else {
                assert(c.exit_code == TRJITT_HOST_EXIT_OK && end >= child + FRAME);
                /* At shallow depths this also distinguishes a CALL alone from a
                 * mark in the child header, before the bound saturates. */
                if (depth < 2) assert(end == (uint64_t)(depth + 4) * FRAME);
                uint64_t ret = ptr ? STACK_VA + child - 32 : a;
                if (ptr) memcpy(expected + child - 32, product, sizeof product);
                size_t words = shape == REGS ? child : child + FRAME - (shape == PTR ? 16 : 24);
                memcpy(expected + words + (shape == REGS ? 8 : 0), &ah, 8);
                memcpy(expected + words + (shape == REGS ? 0 : 8), &ret, 8);
                if (shape == SPILL) memcpy(expected + child + FRAME - 8, &low_carry, 8);
                uint64_t high = product[1];
                uint64_t result[] = {ptr ? high : product[0], ptr ? ah : ver ? a >> 32 : high,
                    ptr ? a : ver ? high : low_carry, ptr ? ret : b * ah, ptr ? b * ah : outer,
                    ptr ? outer : high, 0, 0, 0, 0, STACK_VA + FRAME};
                if (shape == SPILL) { result[1] = ret; result[2] = low_carry; result[3] = ah; }
                assert(!memcmp(c.regs, result, sizeof result));
                int charge = (ptr ? shape == SPILL ? 47 : 44 : 43) - cross_carry -
                    (shape == SPILL ? 2 : 1) * low_carry;
                assert(c.cu == 10000 - 2 * (depth + 1 + ptr) - charge);
            }
            assert(!memcmp(stack, expected, STACK));
            memset(stack, 0, end); /* Reuse this buffer, clearing only the reported prefix. */
            assert(!memcmp(stack, zero, STACK));
            memset(expected, 0, STACK);
            count++;
        }
        trjitt_host_free(p);
    }
    free(expected);
    free(stack);
    printf("own_stack: %u tracked __multi3 runs, v0/v3 registers, pointer and spill, depths 0/1/60/62/63\n", count);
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
    for (int i = 0; i < 4; i++) check_image(prog[i], 0);
    multiply();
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
