/* SPDX-License-Identifier: Apache-2.0 */
/*
 * tests/slotspec_fission_tree.c
 * One prefix, a tree of recorded paths and native code for the rest (sim/pool_fission_slotspec_tree.h) against `Sbpf.runFuel`
 * (TRJITT_HOST_FLAG_EXEC_SEMANTICS): exit code, units, r0, halt pc and every byte of stack, heap and regions.
 *
 *   1. a concentrated-liquidity kernel, made here: a header check of about 500 instructions, then swaps over three fee tiers and up to four
 *      ticks, slippage aborts, 128-bit probes in r0:r1, and two kinds of calls that are never recorded (more ticks, and a mode that logs);
 *   2. TransferChecked of corpus/mainnet/spl_token.so with accounts, balances and amounts that vary, over eight direct-mapped regions;
 *   3. every budget of one call of each route, and calls of another kind: a byte, a length, a flag, a register, two regions on one buffer;
 *   4. microseconds a call for each route, next to the whole program's native code and `trjitt_fast_prefix_exec`.
 *
 *   cc -std=gnu17 -O2 -Iinclude -Isim -Itests tests/slotspec_fission_tree.c sim/pool_fission_slotspec_tree.c -L.lake/build/lib -lleansvm_jit
 */
/* The loader, the host's system calls and the token accounts are that test's. */
#define main slot_spec_conformance_main
#include "slot_spec_conformance.c"
#undef main
#include "pool_fission_slotspec_tree.h"

static uint64_t g_seed = 0x5DEECE66DULL;
static uint64_t rnd(void) {
    g_seed ^= g_seed << 13; g_seed ^= g_seed >> 7; g_seed ^= g_seed << 17;
    return g_seed * 0x2545F4914F6CDD1DULL;
}

/* ---- a small assembler ------------------------------------------------------------------------ */

static uint8_t  g_text[8192];
static uint32_t g_pc;
static struct { uint32_t pc; int label; } g_fix[128];
static uint32_t g_nfix, g_label[64];

static void ins(uint8_t op, uint8_t dst, uint8_t src, int16_t off, int32_t imm) {
    uint8_t *p = g_text + 8U * g_pc++;
    p[0] = op; p[1] = (uint8_t)(dst | src << 4);
    memcpy(p + 2, &off, 2); memcpy(p + 4, &imm, 4);
}
static void label(int l) { g_label[l] = g_pc; }
static void jump(uint8_t op, uint8_t dst, uint8_t src, int32_t imm, int l) {
    g_fix[g_nfix].pc = g_pc; g_fix[g_nfix++].label = l;
    ins(op, dst, src, 0, imm);
}
static void link_text(void) {
    for (uint32_t i = 0; i < g_nfix; i++) {
        uint8_t *p = g_text + 8U * g_fix[i].pc;
        int32_t d = (int32_t)g_label[g_fix[i].label] - (int32_t)g_fix[i].pc - 1;
        int16_t o = (int16_t)d;
        if (p[0] == 0x85U) memcpy(p + 4, &d, 4); else memcpy(p + 2, &o, 2);
    }
}

#define MOVI(d, k)     ins(0xb7, d, 0, 0, k)
#define MOV(d, s)      ins(0xbf, d, s, 0, 0)
#define LD(d, s, o)    ins(0x79, d, s, o, 0)
#define ST(d, o, s)    ins(0x7b, d, s, o, 0)
#define ALU(op, d, s)  ins(op, d, s, 0, 0)
#define ALUI(op, d, k) ins(op, d, 0, 0, k)
#define EXIT()         ins(0x95, 0, 0, 0, 0)
#define CALL(l)        jump(0x85, 0, 1, 0, l)

enum { L_LOOP, L_BAD, L_SWAP, L_PROBE, L_ORACLE, L_MODE3, L_POOR, L_NONE, L_TIER2, L_TIER3, L_FEE, L_TICK, L_LAST, L_DONE, L_SLIP, L_DRY, L_MUL };

/* Regions, from 0x400000000: header 0 (512, read-only), pool 0x2000 (256), payer 0x4000 (64), receiver 0x6000 (64), call 0x8000 (32). */
enum { P_TAG = 0, P_PRICE = 8, P_LIQ = 16, P_X = 24, P_Y = 32, P_VOLUME = 40, P_HI = 48, P_LO = 56 };

static void assemble_clmm(void) {
    MOV(6, 1);
    MOVI(2, 0); MOVI(3, 0); MOV(4, 6);
    label(L_LOOP);                               /* the header's sum: the same in every call */
    LD(5, 4, 0);
    ALUI(0x27, 3, 31); ALU(0xaf, 3, 5);          /* sum = sum * 31 ^ word */
    ALUI(0x07, 4, 8); ALUI(0x07, 2, 1);
    jump(0xa5, 2, 0, 63, L_LOOP);
    LD(5, 6, 504);
    jump(0x5d, 3, 5, 0, L_BAD);
    MOV(7, 6); ALUI(0x07, 7, 0x2000);            /* r7 pool, r8 call */
    MOV(8, 6); ALUI(0x07, 8, 0x8000 - 0x4000); ALUI(0x07, 8, 0x4000);
    LD(5, 7, P_TAG);
    jump(0x55, 5, 0, 77, L_BAD);
    for (int w = 0; w < 4; w++) { LD(5, 7, (int16_t)(P_PRICE + 8 * w)); ST(10, (int16_t)(-64 + 8 * w), 5); }   /* a copy of the pool on the stack */
    LD(9, 8, 8);                                 /* amount */
    LD(5, 8, 0);
    jump(0x15, 5, 0, 0, L_SWAP);                 /* the first branch on a byte that varies */
    jump(0x15, 5, 0, 1, L_PROBE);
    jump(0x15, 5, 0, 2, L_ORACLE);
    jump(0x05, 0, 0, 0, L_MODE3);

    label(L_SWAP);
    jump(0x15, 9, 0, 0, L_NONE);
    MOV(4, 6); ALUI(0x07, 4, 0x4000);
    LD(5, 4, 0);
    jump(0x2d, 9, 5, 0, L_POOR);                 /* more than the payer has */
    MOV(3, 9);
    jump(0x25, 9, 0, 1000, L_TIER2);
    ALUI(0x27, 3, 30); jump(0x05, 0, 0, 0, L_FEE);
    label(L_TIER2);
    jump(0x25, 9, 0, 100000, L_TIER3);
    ALUI(0x27, 3, 10); jump(0x05, 0, 0, 0, L_FEE);
    label(L_TIER3);
    ALUI(0x27, 3, 5);
    label(L_FEE);
    ALUI(0x37, 3, 10000);
    MOV(4, 9); ALU(0x1f, 4, 3);
    ST(10, -72, 4);                              /* left */
    MOVI(3, 0); ST(10, -80, 3); ST(10, -88, 3);  /* out, tick */
    label(L_TICK);
    LD(1, 10, -72); LD(2, 10, -56);              /* left; what this tick holds: liquidity >> (4 + tick) */
    LD(3, 10, -88); ALUI(0x07, 3, 4); ALU(0x7f, 2, 3);
    jump(0xbd, 1, 2, 0, L_LAST);
    ST(10, -96, 2); ALU(0x1f, 1, 2); ST(10, -72, 1);
    MOV(1, 2); LD(2, 10, -64); CALL(L_MUL);      /* r0:r1 = tick * price */
    ALUI(0x67, 0, 32); ALUI(0x77, 1, 32); ALU(0x4f, 0, 1);
    LD(3, 10, -80); ALU(0x0f, 3, 0); ST(10, -80, 3);
    LD(3, 10, -64); MOV(4, 3); ALUI(0x77, 4, 6); ALU(0x1f, 3, 4); ST(10, -64, 3);   /* the price falls by 1/64 */
    LD(3, 10, -88); ALUI(0x07, 3, 1); ST(10, -88, 3);
    jump(0xa5, 3, 0, 40, L_TICK);
    jump(0x05, 0, 0, 0, L_DRY);
    label(L_LAST);
    LD(2, 10, -64); CALL(L_MUL);
    ALUI(0x67, 0, 32); ALUI(0x77, 1, 32); ALU(0x4f, 0, 1);
    LD(3, 10, -80); ALU(0x0f, 3, 0);             /* r3 out */
    LD(5, 8, 16);
    jump(0xad, 3, 5, 0, L_SLIP);
    LD(5, 10, -40);
    jump(0x2d, 3, 5, 0, L_DRY);
    ALU(0x1f, 5, 3); ST(7, P_Y, 5);
    LD(5, 10, -48); ALU(0x0f, 5, 9); ST(7, P_X, 5);
    LD(5, 10, -64); ST(7, P_PRICE, 5);
    LD(5, 7, P_VOLUME); ALU(0x0f, 5, 9); ST(7, P_VOLUME, 5);
    MOV(4, 6); ALUI(0x07, 4, 0x4000); LD(5, 4, 0); ALU(0x1f, 5, 9); ST(4, 0, 5);
    ALUI(0x07, 4, 0x2000); LD(5, 4, 0); ALU(0x0f, 5, 3); ST(4, 0, 5);
    MOVI(0, 0); EXIT();

    label(L_PROBE);                              /* amount * price, both halves */
    MOV(1, 9); LD(2, 10, -64); CALL(L_MUL);
    ST(7, P_HI, 0); ST(7, P_LO, 1);
    ALU(0xaf, 0, 1); EXIT();
    label(L_ORACLE);                             /* price * liquidity / (amount | 1), the low half only */
    LD(1, 10, -64); LD(2, 10, -56); CALL(L_MUL);
    ALUI(0x47, 9, 1); ALU(0x3f, 1, 9); ST(7, P_LO, 1);
    ins(0x71, 0, 7, P_LO + 3, 0);                /* a byte of what was just stored */
    EXIT();
    label(L_MODE3);                              /* a log: no path has words for it */
    MOV(1, 6); MOVI(2, 0); ins(0x85, 0, 0, 0, (int32_t)HASH_SOL_LOG);
    ST(7, P_LO, 9); MOVI(0, 7); EXIT();

    label(L_POOR); MOVI(0, 1); EXIT();
    label(L_SLIP); MOVI(0, 2); EXIT();
    label(L_DRY);  MOVI(0, 3); EXIT();
    label(L_NONE); MOVI(0, 6); EXIT();
    label(L_BAD);  MOVI(0, 99); EXIT();

    label(L_MUL);                                /* r1 * r2 = r0 (high) : r1 (low), as compiler-rt does it */
    MOV(3, 1); ALUI(0x67, 3, 32); ALUI(0x77, 3, 32); ALUI(0x77, 1, 32);     /* a0 a1 */
    MOV(4, 2); ALUI(0x67, 4, 32); ALUI(0x77, 4, 32); ALUI(0x77, 2, 32);     /* b0 b1 */
    MOV(5, 3); ALU(0x2f, 5, 4);                  /* a0 b0 */
    ALU(0x2f, 3, 2);                             /* a0 b1 */
    ALU(0x2f, 4, 1);                             /* a1 b0 */
    ALU(0x2f, 1, 2);                             /* a1 b1 */
    MOV(0, 1);
    MOV(2, 5); ALUI(0x77, 2, 32); ALU(0x0f, 3, 2);
    MOV(2, 3); ALUI(0x77, 2, 32); ALU(0x0f, 0, 2);
    ALUI(0x67, 3, 32); ALUI(0x77, 3, 32); ALU(0x0f, 4, 3);
    MOV(2, 4); ALUI(0x77, 2, 32); ALU(0x0f, 0, 2);
    ALUI(0x67, 4, 32); ALUI(0x67, 5, 32); ALUI(0x77, 5, 32);
    MOV(1, 4); ALU(0x4f, 1, 5);
    EXIT();
    link_text();
}

/* ---- a world of calls -------------------------------------------------------------------------- */

typedef struct World {
    const char *name;
    uint8_t *buf, *want, *stack, *wstack, *heap, *wheap;
    size_t   len;
    TrjittExtRegion ext[8];
    uint32_t n_ext;
    TrjittNativeCtx ctx;       /* on buf, stack, heap */
    HostEnv  env;
    TrjittHostProgram *whole, *oracle;
    TrjittSlotProg    *sprog;
    TrjittHybridTree  *tree;
    void   (*make)(struct World *, uint8_t *out, int kind);
    unsigned routes[3], codes[128];
} World;

static void clean(World *w) {
    memset(w->stack, 0, STACK_CAP); memset(w->heap, 0, HEAP_CAP);
    memset(&w->env, 0, sizeof(w->env));
}

/* The call in `in` with these units, by the tree and by the reference. */
static int compare(World *w, const uint8_t *in, int64_t cu, TrjittHybridRoute *route, const char *what) {
    memcpy(w->buf, in, w->len); clean(w);
    TrjittNativeCtx a = w->ctx; a.cu = cu;
    int64_t ra = trjitt_host_exec_semantics(w->oracle, &a);
    memcpy(w->want, w->buf, w->len); memcpy(w->wstack, w->stack, STACK_CAP); memcpy(w->wheap, w->heap, HEAP_CAP);
    uint64_t logs = w->env.log_calls;

    memcpy(w->buf, in, w->len); clean(w);
    TrjittNativeCtx b = w->ctx; b.cu = cu;
    int64_t rb = trjitt_hybrid_exec(w->tree, &b, route);
    w->routes[*route]++;
    if (a.exit_code == 0U) w->codes[a.regs[0] < 127U ? a.regs[0] : 127U]++;
    if (ra != rb || a.exit_code != b.exit_code || a.cu != b.cu || a.halt_pc != b.halt_pc || (a.exit_code == 0U && a.regs[0] != b.regs[0]) ||
        logs != w->env.log_calls || memcmp(w->buf, w->want, w->len) != 0 || memcmp(w->stack, w->wstack, STACK_CAP) != 0 ||
        memcmp(w->heap, w->wheap, HEAP_CAP) != 0) {
        fail("%s, %s, cu %" PRId64 ", route %d: rc %" PRId64 "/%" PRId64 " exit %u/%u cu %" PRId64 "/%" PRId64 " r0 %" PRIx64 "/%" PRIx64
             " pc %" PRIu64 "/%" PRIu64 " accounts %d stack %d heap %d", w->name, what, cu, (int)*route, ra, rb, a.exit_code, b.exit_code, a.cu, b.cu,
             a.regs[0], b.regs[0], a.halt_pc, b.halt_pc, memcmp(w->buf, w->want, w->len), memcmp(w->stack, w->wstack, STACK_CAP),
             memcmp(w->heap, w->wheap, HEAP_CAP));
        return 0;
    }
    return 1;
}

static TrjittSlotSpecConfig g_spec;

static int open_world(World *w, const uint8_t *text, uint64_t text_len, uint64_t entry, uint32_t ver, uint64_t text_vaddr, uint8_t *const masks[8],
                      const uint8_t *tmpl) {
    TrjittHostConfig cfg = { .text_vaddr = text_vaddr, .max_call_depth = 64U, .stack_frame_size = 4096U }, sem = cfg;
    sem.flags = TRJITT_HOST_FLAG_EXEC_SEMANTICS;
    int64_t a = trjitt_host_compile_with_config(text, text_len, entry, ver, &cfg, &w->whole);
    int64_t b = trjitt_host_compile_with_config(text, text_len, entry, ver, &sem, &w->oracle);
    int64_t c = trjitt_slot_prog_prepare(text, text_len, entry, ver, &cfg, &w->sprog);
    if (a != 0 || b != 0 || c != 0) { fail("%s: compile %" PRId64 " %" PRId64 " %" PRId64, w->name, a, b, c); return 0; }
    static uint8_t clock[40];
    clock_image(clock);
    static TrjittSlotSysvar sv;
    sv = (TrjittSlotSysvar){ .data = clock, .data_len = sizeof(clock) };
    memcpy(sv.id, CLOCK_ID, 32);
    g_spec = (TrjittSlotSpecConfig){ .struct_size = sizeof(g_spec), .flags = TRJITT_SLOT_SPEC_STD_SYSCALLS, .max_prefix_steps = 50000U, .sysvars = &sv, .n_sysvars = 1U };
    memcpy(w->buf, tmpl, w->len); clean(w);
    const uint8_t *m[8];
    for (int i = 0; i < 8; i++) m[i] = masks[i];
    int64_t rc = trjitt_hybrid_new(w->sprog, w->whole, text, text_len, &cfg, &w->ctx, NULL, m, &g_spec, &w->tree);
    if (rc != 0) { fail("%s: trjitt_hybrid_new %" PRId64, w->name, rc); return 0; }
    return 1;
}

static void close_world(World *w) {
    trjitt_hybrid_free(w->tree); trjitt_slot_prog_free(w->sprog);
    if (w->whole) trjitt_host_free(w->whole);
    if (w->oracle) trjitt_host_free(w->oracle);
    free(w->buf); free(w->want); free(w->stack); free(w->wstack); free(w->heap); free(w->wheap);
}

static void base_world(World *w, const char *name, size_t len) {
    memset(w, 0, sizeof(*w));
    w->name = name; w->len = len;
    w->buf = xcalloc(len); w->want = xcalloc(len);
    w->stack = xcalloc(STACK_CAP); w->wstack = xcalloc(STACK_CAP); w->heap = xcalloc(HEAP_CAP); w->wheap = xcalloc(HEAP_CAP);
    TrjittNativeCtx *c = &w->ctx;
    c->regs[1] = MM_INPUT; c->regs[10] = MM_STACK + 4096U;
    c->stack_ptr = c->stack_wptr = w->stack; c->stack_len = c->stack_wlen = STACK_CAP;
    c->heap_ptr = c->heap_wptr = w->heap; c->heap_len = c->heap_wlen = HEAP_CAP;
    c->ext_regions_ptr = w->ext; c->syscall_trampoline = host_syscall_cb; c->user_data = &w->env;
}

static void show(World *w) {
    TrjittHybridInfo i;
    trjitt_hybrid_info(w->tree, &i);
    printf("  prefix %u instructions, resume pc %u, %" PRIu64 " units, %u bytes patched; guards compare %u bytes; code for the rest %" PRIu64 " bytes of %" PRIu64 "\n",
           i.prefix.skipped_steps, i.prefix.resume_pc, i.prefix.cu_cost, i.prefix.patch_bytes, i.guard_bytes, i.resume_code_len,
           trjitt_host_code_len(w->whole));
    printf("  tree: %u leaves, %u branches, %u places without words; %u values, %u counted path by path\n", i.leaves, i.branches, i.cold, i.values, i.path_values);
}

/* ---- budgets, guards, time ---------------------------------------------------------------------- */

static void budgets(World *w, const uint8_t *in, const char *what) {
    memcpy(w->buf, in, w->len); clean(w);
    TrjittNativeCtx a = w->ctx; a.cu = 1000000;
    trjitt_host_exec(w->whole, &a);
    TrjittHybridInfo i;
    trjitt_hybrid_info(w->tree, &i);
    const int64_t used = 1000000 - a.cu, cut = (int64_t)i.prefix.cu_cost, step = used > cut + 200 ? (used - cut) / 100 : 1;
    TrjittHybridRoute r;
    int n = 0;
    for (int64_t b = 0; b < cut - 2; b += cut / 8 + 1, n++) if (!compare(w, in, b, &r, what)) return;
    for (int64_t b = cut > 2 ? cut - 2 : 0; b < cut + 3; b++, n++) if (!compare(w, in, b, &r, what)) return;
    for (int64_t b = cut + 3; b < used - 3; b += step, n++) if (!compare(w, in, b, &r, what)) return;
    for (int64_t b = used > 3 ? used - 3 : 0; b < used + 3; b++, n++) if (!compare(w, in, b, &r, what)) return;
    printf("  budgets, %s: %d of 0 .. %" PRId64 " units\n", what, n, used + 2);
}

#define STREAM 64
/* Nanoseconds a call over a stream of calls in turn, with what it takes to put a call back. The best of seven rounds. */
enum { T_RESTORE, T_WHOLE, T_FAST, T_TREE, T_GUARD, T_KINDS };
static double time_round(World *w, const uint8_t *in, int n, int what, const TrjittFastPrefix *fp, TrjittHybridRoute expect) {
    const int N = 4096;
    uint64_t t0 = now_ns();
    for (int i = 0; i < N; i++) {
        const uint8_t *q = in + (size_t)(i * 7 % n) * w->len;
        TrjittNativeCtx c = w->ctx;
        TrjittHybridRoute r = expect;
        for (uint32_t g = 0; g < w->n_ext; g++) {
            size_t o = (size_t)(w->ext[g].vm_addr - MM_INPUT);
            memcpy(w->buf + o, q + o, w->ext[g].len);
        }
        memset(w->stack, 0, 12288U);
        c.cu = 1000000;
        if (what == T_WHOLE) trjitt_host_exec(w->whole, &c);
        else if (what == T_FAST) trjitt_fast_prefix_exec(fp, &c);
        else if (what == T_TREE) trjitt_hybrid_exec(w->tree, &c, &r);
        else if (what == T_GUARD) { if (trjitt_hybrid_record(w->tree, &c) != -1) fail("a guard held"); }
        else __asm__ volatile("" : : "r"(&c) : "memory");
        if (r != expect) { fail("%s: timed another route", w->name); return 0; }
    }
    return (double)(now_ns() - t0) / N;
}
static void time_all(World *w, const uint8_t *in, int n, unsigned which, const TrjittFastPrefix *fp, TrjittHybridRoute expect, double best[T_KINDS]) {
    for (int k = 0; k < T_KINDS; k++) best[k] = 1e18;
    for (int round = 0; round < 7; round++) {
        for (int k = 0; k < T_KINDS; k++) {
            if ((which >> k & 1U) == 0U) continue;
            double ns = time_round(w, in, n, k, fp, expect);
            if (ns < best[k]) best[k] = ns;
        }
    }
    for (int k = 1; k < T_KINDS; k++) best[k] -= best[T_RESTORE];
}

static void times(World *w, uint8_t *const streams[2], const int have[2], uint8_t *const masks[8]) {
    const uint8_t *m[8];
    for (int i = 0; i < 8; i++) m[i] = masks[i];
    memcpy(w->buf, streams[0], w->len); clean(w);
    TrjittFastPrefix *fp = NULL;
    TrjittFastPrefixInfo fi;
    uint64_t code = 0;
    if (trjitt_slot_prog_fast_prefix(w->sprog, &w->ctx, NULL, m, &g_spec, &fi, &fp) != 0 || trjitt_fast_prefix_compile_resume(w->sprog, fp, 0U, &code) == NULL) { fail("%s: no fast prefix to time", w->name); return; }
    double t[T_KINDS];
    for (int k = 0; k < 2; k++) {
        time_all(w, streams[k], have[k], 0xFU, fp, k == 0 ? TRJITT_HYBRID_LEAF : TRJITT_HYBRID_HANDOVER, t);
        printf("  time, %2d calls that end in %s: whole program %.3f us, fast_prefix_exec (no guards) %.3f us, tree %.3f us (put back, taken off: %.3f)\n",
               have[k], k == 0 ? "a leaf" : "a handover", t[T_WHOLE] / 1e3, t[T_FAST] / 1e3, t[T_TREE] / 1e3, t[T_RESTORE] / 1e3);
    }
    const uint8_t *leaf = streams[0];
    TrjittExtRegion keep = w->ext[w->n_ext - 1U];
    w->ext[w->n_ext - 1U].len--;
    time_all(w, leaf, 1, 1U | 1U << T_GUARD, fp, TRJITT_HYBRID_LEAF, t);
    double s = t[T_GUARD];
    w->ext[w->n_ext - 1U] = keep;
    uint8_t *late = xmalloc(w->len);             /* the last byte of the longest run: every guard is read */
    memcpy(late, leaf, w->len);
    size_t flip = 0, best = 0;
    for (uint32_t g = 0; g < w->n_ext; g++) {
        size_t o = (size_t)(w->ext[g].vm_addr - MM_INPUT);
        for (size_t i = 0, n = 0; i < w->ext[g].len; i++) { n = masks[g][i] ? 0 : n + 1; if (n > best) { best = n; flip = o + i; } }
    }
    late[flip] ^= 1U;
    time_all(w, late, 1, 1U | 1U << T_GUARD, fp, TRJITT_HYBRID_LEAF, t);
    double q = t[T_GUARD];
    free(late);
    trjitt_fast_prefix_free(fp);
    printf("  time, guards that fail: %.0f ns on a region's length, %.0f ns on the last byte compared\n", s, q);
}

/* ---- the two worlds ------------------------------------------------------------------------------ */

enum { K_ANY, K_COLD, K_LOG };

static uint64_t below(uint64_t n) { return rnd() % n; }

static void make_clmm(World *w, uint8_t *b, int kind) {
    memset(b, 0, w->len);
    uint64_t sum = 0;
    for (uint32_t i = 0; i < 63U; i++) {
        uint64_t x = 0x0101010101010101ULL * (i + 1U);
        wr_u64(b + 8U * i, x);
        sum = (sum * 31U) ^ x;
    }
    wr_u64(b + 504, sum);
    static const uint64_t top[3] = { 1000U, 100000U, 50000000U };
    static const uint32_t part[5] = { 80U, 130U, 165U, 182U, 193U };   /* the amount in hundredths of the first tick: 0, 1, 2, 3 or more ticks */
    uint64_t amount = below(24U) == 0U ? 0U : 1U + below(top[below(3U)]);
    uint64_t liq = amount * 1600U / part[kind == K_COLD ? 4U : below(4U)] + 1U;
    if (kind == K_COLD) amount = amount * 64U + 6400U, liq = amount * 1600U / 193U;
    uint8_t *p = b + 0x2000;
    wr_u64(p + P_TAG, 77U); wr_u64(p + P_PRICE, (1ULL << 31) + (rnd() >> 32)); wr_u64(p + P_LIQ, liq);
    wr_u64(p + P_X, rnd() >> 20); wr_u64(p + P_Y, below(16U) == 0U ? amount / 8U : rnd() >> 12); wr_u64(p + P_VOLUME, rnd());
    wr_u64(p + P_HI, rnd()); wr_u64(p + P_LO, rnd());
    wr_u64(b + 0x4000, kind == K_ANY && below(12U) == 0U ? amount / 2U : amount + (rnd() >> 24));
    wr_u64(b + 0x6000, rnd() >> 16);
    wr_u64(b + 0x8000, kind == K_LOG ? 3U : kind == K_COLD ? 0U : below(4U) == 0U ? 1U + below(2U) : 0U);
    wr_u64(b + 0x8008, amount);
    wr_u64(b + 0x8010, below(5U) == 0U ? ~0ULL >> 8 : amount / 8U);
}

static size_t g_r[8];
static void make_token(World *w, uint8_t *b, int kind) {
    uint64_t have = 1U + (rnd() >> 30), amount = kind == K_COLD ? have + 1U + below(1000U) : below(8U) == 0U ? have : below(have + 1U);
    memset(b, 0, w->len);
    build_transfer_checked_input(b, 0, 0, amount, have, rnd() >> 30, 6U);
    for (int i = 0; i < 32; i++) {
        uint8_t owner = (uint8_t)rnd();
        b[g_r[0] + 16U + i] = (uint8_t)rnd(); b[g_r[4] + 16U + i] = (uint8_t)rnd(); b[g_r[5] + 32U + i] = (uint8_t)rnd();
        b[g_r[1] + 32U + i] = owner; b[g_r[6] + 16U + i] = owner;
    }
    wr_u64(b + g_r[0] + 80U, rnd() >> 30); wr_u64(b + g_r[4] + 80U, rnd() >> 30); wr_u64(b + g_r[6] + 80U, rnd() >> 30);
    wr_u64(b + g_r[3] + 36U, rnd() >> 8);
}

static void exercise(World *w, uint8_t *const masks[8], int recorded, int calls, unsigned leaves) {
    uint8_t *in = xmalloc(w->len), *streams[2] = { xmalloc(STREAM * w->len), xmalloc(STREAM * w->len) };
    int have[2] = { 0, 0 };
    TrjittHybridRoute r;
    uint64_t t0 = now_ns();
    int kept = 0;
    for (int i = 0; i < recorded; i++) {
        w->make(w, in, K_ANY);
        memcpy(w->buf, in, w->len); clean(w);
        int64_t rc = trjitt_hybrid_record(w->tree, &w->ctx);
        if (rc < 0) fail("%s: record %" PRId64, w->name, rc);
        if (memcmp(w->buf, in, w->len) != 0) fail("%s: the recorder wrote to the call", w->name);
        kept += rc == 1;
    }
    printf("  %d calls followed, %d new paths, %.0f us each\n", recorded, kept, (double)(now_ns() - t0) / 1e3 / recorded);
    show(w);
    TrjittHybridInfo info;
    trjitt_hybrid_info(w->tree, &info);
    if (info.leaves < leaves) fail("%s: %u leaves, %u expected", w->name, info.leaves, leaves);
    int good = 0;
    for (int i = 0; i < calls; i++) {
        int kind = i % 8 == 6 ? K_COLD : i % 8 == 7 ? K_LOG : K_ANY;
        w->make(w, in, kind);
        good += compare(w, in, 1000000, &r, "a random call");
        if (r == TRJITT_HYBRID_WHOLE) fail("%s: a call of this kind failed its guards", w->name);
        if (kind == K_COLD && r != TRJITT_HYBRID_HANDOVER) fail("%s: a kind of call that was never recorded ended in a leaf", w->name);
        const int k = r == TRJITT_HYBRID_LEAF ? 0 : 1;
        if (have[k] < STREAM) memcpy(streams[k] + (size_t)have[k]++ * w->len, in, w->len);
    }
    printf("  %d of %d calls as the reference has them: %u leaves, %u handovers; answers", good, calls, w->routes[0], w->routes[1]);
    for (unsigned k = 0; k < 128U; k++) if (w->codes[k] != 0U) { if (k == 127U) printf(" other:%u", w->codes[k]); else printf(" %u:%u", k, w->codes[k]); }
    printf("\n");
    const uint8_t *leaf = streams[0];
    if (have[0] == 0 || have[1] == 0) { fail("%s: a route was never taken", w->name); goto out; }
    budgets(w, leaf, "a leaf");
    budgets(w, streams[1], "a handover");

    /* Calls of another kind go to the whole program, untouched. */
    unsigned other = 0;
    for (uint32_t g = 0; g < w->n_ext; g++) {
        for (uint64_t i = 0; i < w->ext[g].len; i += 1U + below(29U)) {
            if (masks[g][i] != 0U) continue;
            memcpy(in, leaf, w->len);
            in[w->ext[g].vm_addr - MM_INPUT + i] ^= (uint8_t)(1U + below(255U));
            compare(w, in, 1000000, &r, "a fixed byte changed");
            if (r != TRJITT_HYBRID_WHOLE) fail("%s: byte %" PRIu64 " of region %u is not guarded", w->name, i, g);
            other++;
        }
    }
    TrjittExtRegion keep[8];
    memcpy(keep, w->ext, sizeof(keep));
#define OTHER(what, change) do { change; compare(w, leaf, 1000000, &r, what); if (r != TRJITT_HYBRID_WHOLE) fail("%s: %s is not guarded", w->name, what); memcpy(w->ext, keep, sizeof(keep)); other++; } while (0)
    OTHER("a length", w->ext[w->n_ext - 1U].len--);
    OTHER("a flag", w->ext[1].flags ^= TRJITT_EXT_REGION_WRITABLE);
    OTHER("an address", w->ext[1].vm_addr += 8U);
    OTHER("one region less", w->ctx.ext_regions_count--);
    w->ctx.ext_regions_count++;
    OTHER("a register", w->ctx.regs[3] = 5U);
    w->ctx.regs[3] = 0U;
    /* Two regions on one buffer: the reference has no such memory, so only the route is asked. */
    memcpy(w->buf, leaf, w->len); clean(w);
    w->ext[2].host_ptr = w->ext[1].host_ptr;
    TrjittNativeCtx c = w->ctx;
    c.cu = 1000000;
    trjitt_hybrid_exec(w->tree, &c, &r);
    if (r != TRJITT_HYBRID_WHOLE) fail("%s: shared memory is not guarded", w->name);
    memcpy(w->ext, keep, sizeof(keep));
    printf("  %u calls of another kind went to the whole program\n", other + 1U);
    times(w, streams, have, masks);
out:
    free(in); free(streams[0]); free(streams[1]);
}

int main(void) {
    if (getenv("SEED") != NULL) g_seed ^= strtoull(getenv("SEED"), NULL, 0) * 0x9E3779B97F4A7C15ULL;
    World w;
    uint8_t *masks[8] = { 0 };

    assemble_clmm();
    base_world(&w, "clmm", 0x8020);
    w.make = make_clmm;
    static const uint32_t at[5] = { 0U, 0x2000U, 0x4000U, 0x6000U, 0x8000U }, len[5] = { 512U, 256U, 64U, 64U, 32U };
    w.n_ext = 5U; w.ctx.ext_regions_count = 5U;
    for (uint32_t i = 0; i < 5U; i++) {
        w.ext[i] = (TrjittExtRegion){ .vm_addr = MM_INPUT + at[i], .len = len[i], .host_ptr = w.buf + at[i],
                                      .flags = i >= 1U && i <= 3U ? TRJITT_EXT_REGION_WRITABLE : 0U, .region_index = i };
        masks[i] = xcalloc(len[i]);
    }
    memset(masks[1] + 8, 1, 56); memset(masks[2], 1, 8); memset(masks[3], 1, 8); memset(masks[4], 1, 24);
    uint8_t *tmpl = xcalloc(w.len);
    make_clmm(&w, tmpl, K_ANY);
    static uint8_t none[8];
    w.ctx.rodata_ptr = none; w.ctx.rodata_len = 0U; w.ctx.rodata_vaddr = 0x100000000ULL;
    printf("=== a concentrated-liquidity kernel, %u instructions, five regions ===\n", g_pc);
    if (open_world(&w, g_text, 8ULL * g_pc, 0U, 0U, 0x100000000ULL, masks, tmpl)) exercise(&w, masks, 400, 640, 16U);
    close_world(&w);
    free(tmpl);
    for (int i = 0; i < 5; i++) { free(masks[i]); masks[i] = NULL; }

    uint64_t elf_len = 0;
    uint8_t *elf = read_entire_file("corpus/mainnet/spl_token.so", &elf_len);
    LoadedProgram lp;
    const char *err = elf ? load_program(elf, elf_len, &lp) : "cannot read corpus ELF";
    if (err != NULL) fail("spl_token.so: %s", err);
    else {
        const size_t tok = 168U + 10240U, mint = 88U + 10240U;
        g_r[0] = 0U; g_r[1] = 96U; g_r[2] = g_r[1] + tok; g_r[3] = g_r[2] + 96U; g_r[4] = g_r[3] + mint; g_r[5] = g_r[4] + 96U; g_r[6] = g_r[5] + tok;
        g_r[7] = g_r[6] + 96U + 10240U;
        uint8_t *probe = xcalloc(INPUT_CAP);
        InputLayout lay = build_transfer_checked_input(probe, 0, 0, 5U, 10U, 0U, 6U);
        free(probe);
        base_world(&w, "spl_token TransferChecked", lay.len);
        w.make = make_token;
        const size_t n[8] = { 96U, 165U, 96U, 82U, 96U, 165U, 96U, lay.len - g_r[7] };
        w.n_ext = 8U; w.ctx.ext_regions_count = 8U;
        for (uint32_t i = 0; i < 8U; i++) {
            w.ext[i] = (TrjittExtRegion){ .vm_addr = MM_INPUT + g_r[i], .len = n[i], .host_ptr = w.buf + g_r[i],
                                          .flags = i == 3U ? 0U : TRJITT_EXT_REGION_WRITABLE, .region_index = i };
            masks[i] = xcalloc(n[i]);
        }
        memset(masks[0] + 16, 1, 32); memset(masks[0] + 80, 1, 8); memset(masks[1] + 32, 1, 40); memset(masks[3] + 36, 1, 8);
        memset(masks[4] + 16, 1, 32); memset(masks[4] + 80, 1, 8); memset(masks[5] + 32, 1, 40); memset(masks[6] + 16, 1, 32); memset(masks[6] + 80, 1, 8);
        memset(masks[7] + (lay.ix_data_off + 1U - g_r[7]), 1, 8);
        tmpl = xcalloc(w.len);
        make_token(&w, tmpl, K_ANY);
        w.ctx.rodata_ptr = lp.rodata; w.ctx.rodata_len = lp.rodata_len; w.ctx.rodata_vaddr = lp.rodata_vaddr;
        printf("=== spl_token.so TransferChecked, eight regions ===\n");
        if (open_world(&w, lp.text, lp.text_len, lp.entry_pc, lp.sbpf_ver, lp.text_vaddr, masks, tmpl)) exercise(&w, masks, 64, 160, 1U);
        close_world(&w);
        free(tmpl);
        for (int i = 0; i < 8; i++) free(masks[i]);
        free_program(&lp);
    }
    free(elf);
    printf("slotspec_fission_tree: %s\n", g_failures == 0 ? "PASS" : "FAIL");
    return g_failures == 0 ? 0 : 1;
}
