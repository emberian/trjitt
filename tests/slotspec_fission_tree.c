/* SPDX-License-Identifier: Apache-2.0 */
/*
 * tests/slotspec_fission_tree.c
 * One prefix, a tree of recorded paths and native code for the rest (`trjitt_hybrid_*`) against `Sbpf.runFuel`
 * (TRJITT_HOST_FLAG_EXEC_SEMANTICS): exit code, units, r0, halt pc and every byte of stack, heap and regions.
 *
 *   1. a concentrated-liquidity kernel, made here: a header check of about 500 instructions, then swaps over three fee tiers and up to four
 *      ticks, slippage aborts, 128-bit probes in r0:r1, and two kinds of calls that are never recorded (more ticks, and a mode that logs);
 *   2. TransferChecked of corpus/mainnet/spl_token.so with accounts, balances and amounts that vary, over eight direct-mapped regions;
 *   3. TransferChecked of corpus/mainnet/spl_token_2022.so on a mint with a transfer fee: in proportion, at its ceiling, and calls for more
 *      than the account has, which are recorded last;
 *   4. two sBPF v3 programs of corpus/mainnet, asked for instructions they do not have or whose accounts are missing;
 *   5. every operation of v0 to v3 alone, over pairs of odd words; and random programs in sBPF v0 to v3, with and without gaps between the stack frames, on mapped regions and on a flat input;
 *   6. every budget of one call of each route, and calls of another kind: a byte, a length, a flag, a register, two regions on one buffer;
 *   7. microseconds a call for each route, next to the whole program's native code and `trjitt_fast_prefix_exec`.
 *
 *   slotspec_fission_tree                         all of these
 *   slotspec_fission_tree --fuzz SEED PROGRAMS    only 5, for each version
 *   slotspec_fission_tree --recorded ELF ENV...   recorded mainnet calls (scripts/slot-spec-envelopes/mkenv.py) over direct-mapped accounts:
 *                                                 as they were, then with amounts and balances changed
 *   slotspec_fission_tree --times ELF ENV...      only the first call of each, and its time on each route
 *
 *   cc -std=gnu17 -O2 -Iinclude -Itests tests/slotspec_fission_tree.c -L.lake/build/lib -lleansvm_jit
 */
/* The loader, the host's system calls and the token accounts are that test's. */
#define main slot_spec_conformance_main
#include "slot_spec_conformance.c"
#undef main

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

#define MAX_REGIONS 200
#define MAX_LOGS    64

typedef struct WorldEnv {
    uint64_t heap_bump, log_calls;   /* as in HostEnv, which the other test's calls take */
    uint32_t invokes, lost;          /* invocations made; calls that the recording does not answer */
    int      gaps;                   /* between stack frames: 1 the reference, whose buffer leaves them out; 2 native code */
    uint64_t said[MAX_LOGS];         /* each `sol_log_`: its text and the units that were left */
    uint32_t n_said;
} WorldEnv;

typedef struct World {
    const char *name;
    uint8_t *buf, *want, *stack, *wstack, *heap, *wheap;
    size_t   len;
    size_t   stack_len, heap_len, stack_used, heap_used;   /* `used`: what a run may leave that is not zero */
    TrjittExtRegion ext[MAX_REGIONS];
    uint32_t n_ext;
    const uint8_t *in_mask;    /* of a flat input */
    TrjittNativeCtx ctx;       /* on buf, stack, heap */
    WorldEnv env;
    TrjittHostProgram *whole, *quick, *oracle;
    TrjittSlotProg    *sprog;
    TrjittHybridTree  *tree;
    void   (*make)(struct World *, uint8_t *out, int kind);
    unsigned routes[3], codes[128];
    int      time_quick, may_fail, rounds;
    int      fill;             /* what stack and heap hold when a call begins */
    unsigned skipped_logs;     /* messages of the prefix, which the host logs */
} World;

static size_t used_of(const uint8_t *p, size_t n) { while (n >= 8U && rd_u64(p + n - 8U) == 0U) n -= 8U; return n; }

static int64_t world_cb(TrjittNativeCtx *c);

static void clean(World *w) {
    memset(w->stack, w->fill, w->stack_len); memset(w->heap, w->fill, w->heap_len);
    const int gaps = w->env.gaps;
    memset(&w->env, 0, sizeof(w->env));
    w->env.gaps = gaps;
}

/* The reference's stack against native code's: frame `k` is at `2 * k` frames there, and nothing is between. */
static int same_stack(const World *w) {
    if (w->env.gaps == 0) return memcmp(w->stack, w->wstack, w->stack_len) == 0;
    for (size_t i = 0; i < w->stack_len; i += 8U) {
        const size_t k = i / 4096U;
        const uint64_t want = k % 2U == 0U ? rd_u64(w->wstack + k / 2U * 4096U + i % 4096U) : 0U;
        if (rd_u64(w->stack + i) != want) return 0;
    }
    return 1;
}

/* The call in `in` with these units, by the tree and by the reference. */
static int compare(World *w, const uint8_t *in, int64_t cu, TrjittHybridRoute *route, const char *what) {
    memcpy(w->buf, in, w->len); clean(w);
    TrjittNativeCtx a = w->ctx; a.cu = cu;
    if (w->env.gaps != 0) w->env.gaps = 1;
    int64_t ra = trjitt_host_exec_semantics(w->oracle, &a);
    memcpy(w->want, w->buf, w->len); memcpy(w->wstack, w->stack, w->stack_len); memcpy(w->wheap, w->heap, w->heap_len);
    uint64_t logs = w->env.log_calls, said[MAX_LOGS];
    const uint32_t n_said = w->env.n_said, lost = w->env.lost;
    memcpy(said, w->env.said, sizeof(said));
    if (w->env.gaps != 0) w->env.gaps = 2;
    const size_t su = used_of(w->stack, w->stack_len), hu = used_of(w->heap, w->heap_len);
    if (su > w->stack_used) w->stack_used = su;
    if (hu > w->heap_used) w->heap_used = hu;

    memcpy(w->buf, in, w->len); clean(w);
    TrjittNativeCtx b = w->ctx; b.cu = cu;
    int64_t rb = trjitt_hybrid_exec(w->tree, &b, route);
    w->routes[*route]++;
    const uint32_t before = *route != TRJITT_HYBRID_WHOLE ? w->skipped_logs : 0U;     /* the prefix's own */
    w->env.log_calls += before;
    const int spoken = n_said == before + w->env.n_said || (n_said < before && w->env.n_said == 0U);
    const int stack_ok = same_stack(w), logs_ok = spoken && (n_said <= before || memcmp(said + before, w->env.said, (n_said - before) * sizeof(*said)) == 0);
    if (a.exit_code == 0U) w->codes[a.regs[0] < 127U ? a.regs[0] : 127U]++;
    /* Out of units, an image answers for the code, the meter and its system calls alone. */
    const int state = a.exit_code != TRJITT_HOST_EXIT_OOC && (a.halt_pc != b.halt_pc || memcmp(w->buf, w->want, w->len) != 0 || !stack_ok ||
                                                             memcmp(w->heap, w->wheap, w->heap_len) != 0);
    if (ra != rb || a.exit_code != b.exit_code || a.cu != b.cu || (a.exit_code == 0U && a.regs[0] != b.regs[0]) ||
        logs != w->env.log_calls || lost != w->env.lost || !logs_ok || state) {
        fail("%s, %s, cu %" PRId64 ", route %d: rc %" PRId64 "/%" PRId64 " exit %u/%u cu %" PRId64 "/%" PRId64 " r0 %" PRIx64 "/%" PRIx64
             " pc %" PRIu64 "/%" PRIu64 " accounts %d stack %d heap %d logs %d", w->name, what, cu, (int)*route, ra, rb, a.exit_code, b.exit_code, a.cu, b.cu,
             a.regs[0], b.regs[0], a.halt_pc, b.halt_pc, memcmp(w->buf, w->want, w->len), !stack_ok, memcmp(w->heap, w->wheap, w->heap_len), !logs_ok);
        return 0;
    }
    return 1;
}

static TrjittSlotSpecConfig g_spec;
static TrjittSlotSysvar g_sysvar[4];
static uint32_t g_n_sysvar;

typedef struct Code { const uint8_t *text; uint64_t len, entry, vaddr; uint32_t ver, gaps, depth; } Code;

static int open_world(World *w, const Code *k, uint8_t *const *masks, const uint8_t *tmpl, uint32_t flags) {
    TrjittHostConfig cfg = { .text_vaddr = k->vaddr, .max_call_depth = k->depth != 0U ? k->depth : 64U, .stack_frame_size = 4096U,
                             .enable_stack_frame_gaps = k->gaps }, sem = cfg, quick = cfg;
    sem.flags = TRJITT_HOST_FLAG_EXEC_SEMANTICS;
    quick.flags = TRJITT_HOST_FLAG_QUICK;
    int64_t a = trjitt_host_compile_with_config(k->text, k->len, k->entry, k->ver, &cfg, &w->whole);
    int64_t b = trjitt_host_compile_with_config(k->text, k->len, k->entry, k->ver, &sem, &w->oracle);
    int64_t c = trjitt_slot_prog_prepare(k->text, k->len, k->entry, k->ver, &cfg, &w->sprog);
    int64_t d = w->time_quick ? trjitt_host_compile_with_config(k->text, k->len, k->entry, k->ver, &quick, &w->quick) : 0;
    if (a != 0 || b != 0 || c != 0 || d != 0) { fail("%s: compile %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64, w->name, a, b, c, d); return 0; }
    static uint8_t clock[40];
    if (g_n_sysvar == 0U) {
        clock_image(clock);
        g_sysvar[0] = (TrjittSlotSysvar){ .data = clock, .data_len = sizeof(clock) };
        memcpy(g_sysvar[0].id, CLOCK_ID, 32);
        g_n_sysvar = 1U;
    }
    g_spec = (TrjittSlotSpecConfig){ .struct_size = sizeof(g_spec), .flags = TRJITT_SLOT_SPEC_STD_SYSCALLS | flags, .max_prefix_steps = 50000U, .sysvars = g_sysvar, .n_sysvars = g_n_sysvar };
    memcpy(w->buf, tmpl, w->len); clean(w);
    int64_t rc = trjitt_hybrid_new(w->sprog, w->whole, k->text, k->len, k->ver, &cfg, &w->ctx, w->in_mask, (const uint8_t *const *)masks, &g_spec, &w->tree);
    if (rc != 0) { if (rc != -7 || !w->may_fail) fail("%s: trjitt_hybrid_new %" PRId64, w->name, rc); return 0; }
    TrjittHybridInfo i;
    trjitt_hybrid_info(w->tree, &i);
    for (uint32_t at = 0; at + 4U <= i.prefix.skipped_log_len; at += 4U + rd_u32(i.prefix.skipped_log + at)) w->skipped_logs++;
    return 1;
}

static void close_world(World *w) {
    trjitt_hybrid_free(w->tree); trjitt_slot_prog_free(w->sprog);
    if (w->whole) trjitt_host_free(w->whole);
    if (w->quick) trjitt_host_free(w->quick);
    if (w->oracle) trjitt_host_free(w->oracle);
    free(w->buf); free(w->want); free(w->stack); free(w->wstack); free(w->heap); free(w->wheap);
}

static void base_world(World *w, const char *name, size_t len) {
    memset(w, 0, sizeof(*w));
    w->name = name; w->len = len;
    w->buf = xcalloc(len); w->want = xcalloc(len);
    w->stack_len = STACK_CAP; w->heap_len = HEAP_CAP;
    w->stack = xcalloc(STACK_CAP); w->wstack = xcalloc(STACK_CAP); w->heap = xcalloc(HEAP_CAP); w->wheap = xcalloc(HEAP_CAP);
    TrjittNativeCtx *c = &w->ctx;
    c->regs[1] = MM_INPUT; c->regs[10] = MM_STACK + 4096U;
    c->stack_ptr = c->stack_wptr = w->stack; c->stack_len = c->stack_wlen = STACK_CAP;
    c->heap_ptr = c->heap_wptr = w->heap; c->heap_len = c->heap_wlen = HEAP_CAP;
    c->ext_regions_ptr = w->ext; c->syscall_trampoline = world_cb; c->user_data = &w->env;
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
    const int64_t used = 1000000 - a.cu, cut = (int64_t)i.prefix.cu_cost, step = used > cut + 200 ? (used - cut) / (used > 20000 ? 40 : 100) + 1 : 1;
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
enum { T_RESTORE, T_WHOLE, T_FAST, T_TREE, T_GUARD, T_QUICK, T_KINDS };
static double time_round(World *w, const uint8_t *in, int n, int what, const TrjittFastPrefix *fp, TrjittHybridRoute expect) {
    const int N = w->rounds != 0 ? w->rounds : 4096;
    uint64_t t0 = now_ns();
    for (int i = 0; i < N; i++) {
        const uint8_t *q = in + (size_t)(i * 7 % n) * w->len;
        TrjittNativeCtx c = w->ctx;
        TrjittHybridRoute r = expect;
        for (uint32_t g = 0; g < w->n_ext; g++) {
            size_t o = (size_t)(w->ext[g].vm_addr - MM_INPUT);
            memcpy(w->buf + o, q + o, w->ext[g].len);
        }
        memset(w->stack, 0, w->stack_used); memset(w->heap, 0, w->heap_used);
        w->env.invokes = 0;
        c.cu = 1000000;
        if (what == T_WHOLE) trjitt_host_exec(w->whole, &c);
        else if (what == T_QUICK) trjitt_host_exec(w->quick, &c);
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

static void times(World *w, uint8_t *const streams[2], const int have[2], uint8_t *const *masks) {
    memcpy(w->buf, streams[have[0] != 0 ? 0 : 1], w->len); clean(w);
    TrjittFastPrefix *fp = NULL;
    TrjittFastPrefixInfo fi;
    uint64_t code = 0;
    if (trjitt_slot_prog_fast_prefix(w->sprog, &w->ctx, NULL, (const uint8_t *const *)masks, &g_spec, &fi, &fp) != 0 ||
        trjitt_fast_prefix_compile_resume(w->sprog, fp, 0U, &code) == NULL) { fail("%s: no fast prefix to time", w->name); return; }
    double t[T_KINDS];
    for (int k = 0; k < 2; k++) {
        if (have[k] == 0) continue;
        time_all(w, streams[k], have[k], w->time_quick ? 0x2FU : 0xFU, fp, k == 0 ? TRJITT_HYBRID_LEAF : TRJITT_HYBRID_HANDOVER, t);
        printf("  time, %2d calls that end in %s: whole program %.3f us", have[k], k == 0 ? "a leaf" : "a handover", t[T_WHOLE] / 1e3);
        if (w->time_quick) printf(" (quick %.3f)", t[T_QUICK] / 1e3);
        printf(", fast_prefix_exec (no guards) %.3f us, tree %.3f us (put back, taken off: %.3f)\n", t[T_FAST] / 1e3, t[T_TREE] / 1e3, t[T_RESTORE] / 1e3);
    }
    const uint8_t *any = streams[have[0] != 0 ? 0 : 1];
    TrjittExtRegion keep = w->ext[w->n_ext - 1U];
    w->ext[w->n_ext - 1U].len--;
    time_all(w, any, 1, 1U | 1U << T_GUARD, fp, TRJITT_HYBRID_LEAF, t);
    double s = t[T_GUARD];
    w->ext[w->n_ext - 1U] = keep;
    uint8_t *late = xmalloc(w->len);             /* the last byte of the longest run: every guard is read */
    memcpy(late, any, w->len);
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

/* ---- the made and the token worlds ------------------------------------------------------------------------------ */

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

/* TransferChecked: header, data, .. of source, mint, destination and authority, then the instruction. */
static struct { size_t r[8], n[8], amount; int t22; } g_tok;

static void token_layout(int t22) {
    const size_t tok = t22 ? 182U : 165U, mint = t22 ? 278U : 82U, n[4] = { tok, mint, tok, 0U };
    uint8_t *probe = xcalloc(INPUT_CAP);
    InputLayout lay = build_transfer_checked_input(probe, t22, t22, 5U, 10U, 0U, 6U);
    free(probe);
    size_t at = 0;
    for (int a = 0; a < 4; a++) {
        g_tok.r[2 * a] = at; g_tok.n[2 * a] = 96U; at += 96U;
        g_tok.r[2 * a + 1] = at; g_tok.n[2 * a + 1] = n[a]; at += ((n[a] + 7U) & ~(size_t)7U) + 10240U;
    }
    g_tok.n[7] = lay.len - g_tok.r[7];
    g_tok.amount = lay.ix_data_off + 1U;
    g_tok.t22 = t22;
}
static void make_token(World *w, uint8_t *b, int kind) {
    const size_t *g = g_tok.r;
    const int t22 = g_tok.t22;
    /* the fee is a hundredth, at most 5,000: amounts on both sides of 500,000 */
    uint64_t have = 1U + (t22 && below(2U) == 0U ? below(500000U) : rnd() >> 30);
    uint64_t amount = kind == K_COLD ? have + 1U + below(1000U) : below(8U) == 0U ? have : below(have + 1U);
    memset(b, 0, w->len);
    build_transfer_checked_input(b, t22, t22, amount, have, rnd() >> 30, 6U);
    for (int i = 0; i < 32; i++) {
        uint8_t owner = (uint8_t)rnd();
        b[g[0] + 16U + i] = (uint8_t)rnd(); b[g[4] + 16U + i] = (uint8_t)rnd(); b[g[5] + 32U + i] = (uint8_t)rnd();
        b[g[1] + 32U + i] = owner; b[g[6] + 16U + i] = owner;
    }
    wr_u64(b + g[0] + 80U, rnd() >> 30); wr_u64(b + g[4] + 80U, rnd() >> 30); wr_u64(b + g[6] + 80U, rnd() >> 30);
    wr_u64(b + g[3] + 36U, rnd() >> 8);
    if (t22) { wr_u64(b + g[1] + 174U, rnd() >> 30); wr_u64(b + g[5] + 174U, rnd() >> 30); }     /* fees withheld */
}

static void exercise(World *w, uint8_t *const *masks, int recorded, int calls, unsigned leaves) {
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
        if (leaves != 0U && kind == K_COLD && r != TRJITT_HYBRID_HANDOVER) fail("%s: a kind of call that was never recorded ended in a leaf", w->name);
        const int k = r == TRJITT_HYBRID_LEAF ? 0 : 1;
        if (have[k] < STREAM) memcpy(streams[k] + (size_t)have[k]++ * w->len, in, w->len);
    }
    printf("  %d of %d calls as the reference has them: %u leaves, %u handovers; answers", good, calls, w->routes[0], w->routes[1]);
    for (unsigned k = 0; k < 128U; k++) if (w->codes[k] != 0U) { if (k == 127U) printf(" other:%u", w->codes[k]); else printf(" %u:%u", k, w->codes[k]); }
    printf("\n");
    const uint8_t *leaf = streams[have[0] != 0 ? 0 : 1];
    if (leaves != 0U && (have[0] == 0 || have[1] == 0)) { fail("%s: a route was never taken", w->name); goto out; }
    if (have[0] != 0) budgets(w, leaf, "a leaf");
    if (have[1] != 0) budgets(w, streams[1], "a handover");

    /* Calls of another kind go to the whole program, untouched. */
    unsigned other = 0;
    uint64_t spread = 0;
    for (uint32_t g = 0; g < w->n_ext; g++) spread += w->ext[g].len;
    const uint64_t probes = w->rounds != 0 ? 40U : 100U;       /* a recorded swap takes the reference long */
    spread = spread / probes > 29U ? spread / probes : 29U;
    for (uint32_t g = 0; g < w->n_ext; g++) {
        for (uint64_t i = 0; i < w->ext[g].len; i += 1U + below(spread)) {
            if (masks[g][i] != 0U) continue;
            memcpy(in, leaf, w->len);
            in[w->ext[g].vm_addr - MM_INPUT + i] ^= (uint8_t)(1U + below(255U));
            compare(w, in, 1000000, &r, "a fixed byte changed");
            if (r != TRJITT_HYBRID_WHOLE) fail("%s: byte %" PRIu64 " of region %u is not guarded", w->name, i, g);
            other++;
        }
    }
    TrjittExtRegion keep[MAX_REGIONS];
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
    w->ext[w->n_ext - 1U].host_ptr = w->ext[w->n_ext - 2U].host_ptr;
    TrjittNativeCtx c = w->ctx;
    c.cu = 1000000;
    trjitt_hybrid_exec(w->tree, &c, &r);
    if (r != TRJITT_HYBRID_WHOLE) fail("%s: shared memory is not guarded", w->name);
    memcpy(w->ext, keep, sizeof(keep));
    printf("  %u calls of another kind went to the whole program\n", other + 1U);
    times(w, streams, have, masks);
    /* The kind that nobody recorded, recorded now: a path of the tree, or a place that is known to have no words. */
    if (leaves != 0U) {
        w->make(w, in, K_COLD);
        memcpy(w->buf, in, w->len); clean(w);
        const int64_t rc = trjitt_hybrid_record(w->tree, &w->ctx);
        compare(w, in, 1000000, &r, "a call of the kind recorded last");
        if (rc < 0 || r != (rc == 1 ? TRJITT_HYBRID_LEAF : TRJITT_HYBRID_HANDOVER)) fail("%s: recorded last: %" PRId64 ", route %d", w->name, rc, (int)r);
        printf("  the kind recorded last %s\n", rc == 1 ? "is a leaf now" : "has no words and is handed over");
    }
out:
    free(in); free(streams[0]); free(streams[1]);
}

static void token_world(int t22, int recorded, int calls, unsigned leaves) {
    const char *path = t22 ? "corpus/mainnet/spl_token_2022.so" : "corpus/mainnet/spl_token.so";
    uint64_t elf_len = 0;
    uint8_t *elf = read_entire_file(path, &elf_len);
    LoadedProgram lp;
    const char *err = elf ? load_program(elf, elf_len, &lp) : "cannot read corpus ELF";
    if (err != NULL) { fail("%s: %s", path, err); free(elf); return; }
    World w;
    uint8_t *masks[8];
    token_layout(t22);
    const size_t *n = g_tok.n;
    base_world(&w, t22 ? "spl_token_2022 TransferChecked with a fee" : "spl_token TransferChecked", g_tok.r[7] + n[7]);
    w.make = make_token;
    w.time_quick = 1;
    w.n_ext = 8U; w.ctx.ext_regions_count = 8U;
    for (uint32_t i = 0; i < 8U; i++) {
        w.ext[i] = (TrjittExtRegion){ .vm_addr = MM_INPUT + g_tok.r[i], .len = n[i], .host_ptr = w.buf + g_tok.r[i],
                                      .flags = i == 3U ? 0U : TRJITT_EXT_REGION_WRITABLE, .region_index = i };
        masks[i] = xcalloc(n[i]);
    }
    memset(masks[0] + 16, 1, 32); memset(masks[0] + 80, 1, 8); memset(masks[1] + 32, 1, 40); memset(masks[3] + 36, 1, 8);
    memset(masks[4] + 16, 1, 32); memset(masks[4] + 80, 1, 8); memset(masks[5] + 32, 1, 40); memset(masks[6] + 16, 1, 32); memset(masks[6] + 80, 1, 8);
    memset(masks[7] + (g_tok.amount - g_tok.r[7]), 1, 8);
    if (t22) { memset(masks[1] + 174, 1, 8); memset(masks[5] + 174, 1, 8); }
    uint8_t *tmpl = xcalloc(w.len);
    make_token(&w, tmpl, K_ANY);
    w.ctx.rodata_ptr = lp.rodata; w.ctx.rodata_len = lp.rodata_len; w.ctx.rodata_vaddr = lp.rodata_vaddr;
    printf("=== %s, eight regions ===\n", w.name);
    const Code k = { lp.text, lp.text_len, lp.entry_pc, lp.text_vaddr, lp.sbpf_ver, 0U, 0U };
    if (open_world(&w, &k, masks, tmpl, t22 ? TRJITT_SLOT_SPEC_SKIP_SYSCALLS : 0U)) exercise(&w, masks, recorded, calls, leaves);
    close_world(&w);
    free(tmpl);
    for (int i = 0; i < 8; i++) free(masks[i]);
    free_program(&lp);
    free(elf);
}

/* Two accounts and sixteen bytes of instruction, which vary with the balances: whatever the program answers. */
static void make_stranger(World *w, uint8_t *b, int kind) {
    static const uint8_t first[6] = { 0U, 1U, 2U, 3U, 12U, 255U };
    memset(b, 0, w->len);
    wr_u64(b, 2U);
    for (size_t a = 0, o = 8U; a < 2U; a++, o += 88U + 64U + 10240U + 8U) {
        b[o] = 0xFFU; b[o + 1] = (uint8_t)(a == 0U); b[o + 2] = 1U;
        for (int i = 0; i < 64; i++) { b[o + 8U + i] = (uint8_t)(7U * i + 31U * a + 1U); b[o + 88U + i] = (uint8_t)(i * 5); }
        wr_u64(b + o + 72U, rnd() >> 30); wr_u64(b + o + 80U, 64U);
        wr_u64(b + o + 88U + 64U + 10240U, UINT64_MAX);
    }
    const size_t ix = w->len - 48U;
    wr_u64(b + ix - 8U, 16U);
    wr_u64(b + ix, rnd()); wr_u64(b + ix + 8U, rnd());
    b[ix] = kind == K_COLD ? (uint8_t)(13U + below(200U)) : first[below(6U)];
    memset(b + ix + 16U, 0x21, 32U);
}
static void stranger_world(const char *path) {
    uint64_t n = 0;
    uint8_t *elf = read_entire_file(path, &n);
    LoadedProgram lp;
    const char *err = elf ? load_program(elf, n, &lp) : "cannot read the file";
    if (err != NULL) { fail("%s: %s", path, err); free(elf); return; }
    World w;
    const size_t acct = 88U + 64U + 10240U + 8U, len = 8U + 2U * acct + 8U + 48U;
    base_world(&w, strrchr(path, '/') + 1, len);
    w.make = make_stranger; w.time_quick = 1;
    const size_t at[5] = { 0U, 96U, 96U + 64U + 10240U, 96U + 64U + 10240U + 96U, 8U + 2U * acct - 8U }, size[5] = { 96U, 64U, 96U, 64U, 64U };
    uint8_t *masks[5];
    w.n_ext = 5U; w.ctx.ext_regions_count = 5U;
    for (uint32_t i = 0; i < 5U; i++) {
        w.ext[i] = (TrjittExtRegion){ .vm_addr = MM_INPUT + at[i], .len = size[i], .host_ptr = w.buf + at[i], .flags = TRJITT_EXT_REGION_WRITABLE, .region_index = i };
        masks[i] = xcalloc(size[i]);
    }
    memset(masks[0] + 80, 1, 8); memset(masks[2] + 80, 1, 8); memset(masks[4] + 16, 1, 16);
    uint8_t *tmpl = xcalloc(len);
    make_stranger(&w, tmpl, K_ANY);
    w.ctx.rodata_ptr = lp.rodata; w.ctx.rodata_len = lp.rodata_len; w.ctx.rodata_vaddr = lp.rodata_vaddr;
    printf("=== %s, sBPF v%u ===\n", w.name, lp.sbpf_ver);
    if (lp.sbpf_ver != 3U) fail("%s is not v3", w.name);
    const Code k = { lp.text, lp.text_len, lp.entry_pc, lp.text_vaddr, lp.sbpf_ver, 0U, 0U };
    if (open_world(&w, &k, masks, tmpl, TRJITT_SLOT_SPEC_SKIP_SYSCALLS)) exercise(&w, masks, 48, 160, 0U);
    close_world(&w);
    free(tmpl);
    for (int i = 0; i < 5; i++) free(masks[i]);
    free_program(&lp);
    free(elf);
}

/* ---- random programs ------------------------------------------------------------------------------ */

#define HASH_RENT 0xbf7188f6U

/* The operations: the upper four bits of their opcodes, and the five that only v2 has. */
enum { O_ADD, O_SUB, O_MUL, O_DIV, O_OR, O_AND, O_LSH, O_RSH, O_NEG, O_MOD, O_XOR, O_MOV, O_ARSH, O_UHMUL, O_SHMUL, O_SDIV, O_SMOD, O_HOR };

static uint32_t g_ver;
static uint64_t g_text_va;

static void op_alu(int o, int small, int reg, uint8_t d, uint8_t s, int32_t imm) {
    static const uint8_t pqr[O_HOR] = { [O_MUL] = 8, [O_DIV] = 4, [O_MOD] = 6, [O_UHMUL] = 2, [O_SHMUL] = 10, [O_SDIV] = 12, [O_SMOD] = 14 };
    if (o == O_HOR) ins(0xf7, d, 0, 0, imm);
    else if (g_ver == 2U && pqr[o] != 0U) ins((uint8_t)((pqr[o] + !small) << 4 | (reg ? 8 : 0) | 6), d, reg ? s : 0U, 0, reg ? 0 : imm);
    else ins((uint8_t)(o << 4 | (reg ? 8 : 0) | (small ? 4 : 7)), d, reg ? s : 0U, 0, reg ? 0 : imm);
}
/* kind: 0 load d = [s + off], 1 store [d + off] = s, 2 store [d + off] = imm; w: 0 .. 3 for 1, 2, 4, 8 bytes */
static void op_mem(int kind, int w, uint8_t d, uint8_t s, int16_t off, int32_t imm) {
    static const uint8_t classic[4] = { 0x70, 0x68, 0x60, 0x78 }, moved[4] = { 0x20, 0x30, 0x80, 0x90 };
    if (g_ver == 2U) ins((uint8_t)(moved[w] | (kind == 0 ? 0x0c : kind == 1 ? 0x0f : 0x07)), d, kind == 2 ? 0U : s, off, kind == 2 ? imm : 0);
    else ins((uint8_t)(classic[w] | (kind == 0 ? 1 : kind == 1 ? 3 : 2)), d, kind == 2 ? 0U : s, off, kind == 2 ? imm : 0);
}
static void op_const(uint8_t d, uint64_t x) {
    if (g_ver == 2U) { ins(0xb4, d, 0, 0, (int32_t)(uint32_t)x); ins(0xf7, d, 0, 0, (int32_t)(uint32_t)(x >> 32)); }
    else { ins(0x18, d, 0, 0, (int32_t)(uint32_t)x); ins(0, 0, 0, 0, (int32_t)(uint32_t)(x >> 32)); }
}
static void op_callx(uint8_t r) { if (g_ver == 3U) ins(0x8d, r, 0, 0, 0); else if (g_ver == 2U) ins(0x8d, 0, r, 0, 0); else ins(0x8d, 0, 0, 0, r); }

static const uint64_t ODD[] = { 0U, 1U, 2U, 7U, 56U, 63U, 64U, 0x7FFFFFFFU, 0x80000000U, 0xFFFFFFFFU, 0x100000000U, 1ULL << 63, ~0ULL, ~0ULL - 1U, 0xFFFFFFFF80000000ULL };
static uint64_t odd(void) { return below(3U) == 0U ? rnd() >> below(64U) : ODD[below(sizeof(ODD) / sizeof(*ODD))]; }

static void random_alu(uint32_t regs) {      /* on r0 .. r5 and r7 .. r9, those in `regs` */
    uint8_t d, s;
    do d = (uint8_t)below(10U); while ((regs >> d & 1U) == 0U);
    do s = (uint8_t)below(10U); while ((regs >> s & 1U) == 0U);
    const int v2 = g_ver == 2U, small = below(2U) == 0U, reg = below(3U) != 0U;
    int o;
    do o = (int)below(v2 ? 18U : 13U); while ((v2 && o == O_NEG) || (small && (o == O_UHMUL || o == O_SHMUL || o == O_HOR)));
    int32_t imm = (int32_t)odd();
    if (!reg && (o == O_LSH || o == O_RSH || o == O_ARSH)) imm = (int32_t)below(small ? 32U : 64U);
    const int divides = o == O_DIV || o == O_MOD || o == O_SDIV || o == O_SMOD;
    if (!reg && divides && imm == 0) imm = -1;
    if (reg && divides && below(4U) != 0U) op_alu(O_OR, 0, 0, s, 0, (int32_t)below(3U) + 1);      /* most divisors are not zero */
    if (o == O_NEG) ins(small ? 0x84 : 0x87, d, 0, 0, 0);
    else if (below(9U) == 0U) ins(v2 || below(2U) == 0U ? 0xdc : 0xd4, d, 0, 0, 16 << below(3U));
    else op_alu(o, small, reg, d, s, imm);
}

enum { F_ONE = 40, F_TWO, F_SKIP };     /* labels; F_SKIP and up are those of forward branches */

static void random_branch(int l) {
    static const uint8_t cond[11] = { 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13 };
    const uint8_t cls = g_ver == 3U && below(2U) == 0U ? 6U : 5U;
    const int reg = below(2U) == 0U;
    static const uint8_t from[7] = { 0, 2, 3, 4, 5, 7, 8 };
    jump((uint8_t)(cond[below(11U)] << 4 | (reg ? 8 : 0) | cls), from[below(7U)], reg ? from[below(7U)] : 0U, reg ? 0 : (int32_t)odd(), l);
}

/* The input: 64 bytes that are fixed, 64 that vary, 64 that vary and can be written, 64 fixed. */
static void random_program(void) {
    const int v12 = g_ver == 1U || g_ver == 2U;
    const uint32_t all = 0x3BFU;             /* r6 is the input */
    g_pc = 0; g_nfix = 0;
    if (v12) ins(0x07, 10, 0, 0, -256);
    ins(0xbf, 6, 1, 0, 0);
    ins(0xb7, 2, 0, 0, 0); ins(0xb7, 3, 0, 0, 0);
    label(L_LOOP);
    op_mem(0, 3, 4, 6, 8, 0);
    op_alu(O_MUL, 0, 0, 3, 0, 31); op_alu(O_XOR, 0, 1, 3, 4, 0);
    ins(0x07, 2, 0, 0, 1);
    jump(0xa5, 2, 0, 9, L_LOOP);
    op_mem(1, 3, 10, 3, -8, 0);
    ins(0xbf, 1, 10, 0, 0); ins(0x07, 1, 0, 0, -64);                 /* up to 40 bytes to the stack, half of them the call's own */
    ins(0xbf, 2, 6, 0, 0); ins(0x07, 2, 0, 0, below(2U) == 0U ? 64 : 24);
    ins(0xb7, 3, 0, 0, 33 + (int32_t)below(8U));
    ins(0x85, 0, 0, 0, (int32_t)HASH_SOL_MEMCPY);
    static const uint8_t to[7] = { 2, 3, 4, 5, 7, 8, 9 };
    for (int i = 0; i < 7; i++) op_mem(0, 3, to[i], 6, (int16_t)(64 + 8 * i), 0);
    ins(0xb7, 0, 0, 0, 3);
    int open = 0, next = F_SKIP;
    const int n = 25 + (int)below(30U);
    random_branch(next); open = next++;
    for (int i = 0; i < n; i++) {
        if (open != 0 && below(5U) == 0U) { label(open); open = 0; }
        const int w = (int)below(4U);
        const int16_t slot = (int16_t)(-128 + (int)below(16U) * 8 + ((int)below(8U) & ~((1 << w) - 1)));
        const uint8_t reg = to[below(7U)];
        switch (below(16U)) {
            case 0: op_mem(1, w, 10, reg, slot, 0); break;
            case 1: op_mem(2, w, 10, 0, slot, (int32_t)odd()); break;
            case 2: case 3:
                if (below(16U) == 0U) {                                /* above the frame: the next one, or a gap */
                    ins(0xbf, 1, 10, 0, 0); ins(0x07, 1, 0, 0, v12 ? 264 : 8); op_mem(0, w, reg, 1, 0, 0);
                } else op_mem(0, w, reg, 10, slot, 0);
                break;
            case 4: op_mem(1, w, 6, reg, (int16_t)(128 + below(8U) * 8), 0); break;
            case 5: op_mem(0, w, reg, 6, (int16_t)(below(31U) * 8), 0); break;
            case 6:                                                    /* a place that depends on the call */
                ins(0xbf, 1, reg, 0, 0); op_alu(O_AND, 0, 0, 1, 0, 24); ins(0x0f, 1, 6, 0, 0); op_mem(0, w, reg, 1, 64, 0); break;
            case 7: ins(0xbf, 1, reg, 0, 0); jump(0x85, 0, 1, 0, below(2U) == 0U ? F_ONE : F_TWO); op_alu(O_XOR, 0, 1, reg, 1, 0); break;
            case 8:                                                    /* an indirect call, to the address `link_calls` fills in */
                op_const(1, 0x5A5A5A5AULL); op_callx(1); break;
            case 9:                                                    /* memcmp, memset or a getter */
                ins(0xbf, 1, 10, 0, 0); ins(0x07, 1, 0, 0, -64);
                if (below(3U) == 0U) { ins(0xb7, 3, 0, 0, (int32_t)below(20U)); ins(0x85, 0, 0, 0, (int32_t)HASH_SOL_MEMSET); }
                else if (below(3U) == 0U) ins(0x85, 0, 0, 0, (int32_t)(below(2U) == 0U ? HASH_RENT : HASH_SOL_GET_CLOCK));
                else {
                    ins(0xbf, 2, 6, 0, 0); ins(0x07, 2, 0, 0, below(2U) == 0U ? 64 : 24); ins(0xb7, 3, 0, 0, (int32_t)below(41U));
                    ins(0xbf, 4, 10, 0, 0); ins(0x07, 4, 0, 0, -72); ins(0x85, 0, 0, 0, (int32_t)HASH_SOL_MEMCMP);
                }
                break;
            case 10:
                if (below(2U) == 0U) {                                 /* a log: a text in the read-only data, not always ASCII, or on the stack */
                    if (below(4U) == 0U) { ins(0xbf, 1, 10, 0, 0); ins(0x07, 1, 0, 0, -64); }
                    else op_const(1, (g_ver == 3U ? 0U : 0x100000000ULL) + below(8U));
                    ins(0xb7, 2, 0, 0, (int32_t)below(28U)); ins(0x85, 0, 0, 0, (int32_t)HASH_SOL_LOG);
                    break;
                }
                op_const(1, g_ver == 3U ? 0U : 0x100000000ULL); op_mem(0, w, reg, 1, (int16_t)(below(7U) * 8), 0); break;
            case 11: case 12: if (open == 0) { random_branch(next); open = next++; } break;
            default: random_alu(all & ~2U); break;
        }
    }
    if (open != 0) label(open);
    op_mem(1, 3, 6, 0, 184, 0);
    ins(0x95, 0, 0, 0, 0);
    for (int f = 0; f < 2; f++) {             /* both leave their result in r0 and r1 */
        label(F_ONE + f);
        if (v12) ins(0x07, 10, 0, 0, -64);
        op_mem(1, 3, 10, 1, -16, 0);
        for (int i = 0; i < 5; i++) random_alu(all);
        if (f == 1) jump(0x85, 0, 1, 0, F_ONE);
        op_mem(0, 3, 3, 10, -16, 0);
        op_alu(O_ADD, 0, 1, 0, 3, 0);
        if (g_ver == 2U) op_alu(O_UHMUL, 0, 1, 1, 0, 0);
        ins(0x95, 0, 0, 0, 0);
    }
    link_text();
    for (uint32_t i = 0; i + 1U < g_pc; i++) {     /* the indirect calls: a constant of two slots */
        uint8_t *p = g_text + 8U * i;
        if (rd_u32(p + 4) != 0x5A5A5A5AU || (p[0] != 0x18U && p[0] != 0xb4U)) continue;
        const uint64_t va = g_text_va + 8U * g_label[below(2U) == 0U ? F_ONE : F_TWO];
        wr_u32(p + 4, (uint32_t)va); wr_u32(p + 12, (uint32_t)(va >> 32));
    }
}

static uint64_t g_pool[8][3];
static void make_random(World *w, uint8_t *b, int kind) {
    (void)kind;
    for (uint32_t i = 0; i < w->len; i++) b[i] = (uint8_t)(i * 37U + 5U);
    for (uint32_t i = 0; i < 8U; i++) wr_u64(b + 64 + 8U * i, below(6U) == 0U ? odd() : g_pool[i][below(3U)]);
    for (uint32_t i = 0; i < 8U; i++) wr_u64(b + 128 + 8U * i, rnd());
}

/* Every operation alone, `a op b` or `a op constant`, recorded on one pair and asked for all pairs of the odd words. */
static void operations(void) {
    printf("=== the operations ===\n");
    for (g_ver = 0; g_ver < 4U; g_ver++) {
        unsigned programs = 0, calls = 0, routes[3] = { 0 };
        g_text_va = g_ver == 3U ? 0U : 0x100000000ULL;
        for (int o = 0; o < (g_ver == 2U ? 18 : 13); o++) for (int form = 0; form < 6; form++) {
            const int small = form & 1, reg = form < 2;
            if ((o == O_NEG && (g_ver == 2U || !reg)) || (small && (o == O_UHMUL || o == O_SHMUL || o == O_HOR)) || (o == O_HOR && reg)) continue;
            const int shift = o == O_LSH || o == O_RSH || o == O_ARSH;
            g_pc = 0; g_nfix = 0;
            op_mem(0, 3, 0, 1, 0, 0); op_mem(0, 3, 0, 1, 0, 0);
            op_mem(0, 3, 3, 1, 16, 0); op_mem(0, 3, 4, 1, 24, 0);
            jump(0x15, 3, 0, 0x1234567, F_SKIP);                    /* depends on the call: the prefix ends here */
            label(F_SKIP);
            if (o == O_NEG) ins(small ? 0x84 : 0x87, 3, 0, 0, 0);
            else op_alu(o, small, reg, 3, 4, shift ? 7 + form : form < 4 ? -1 : 0x7000001);
            op_mem(1, 3, 1, 3, 32, 0);
            ins(0xbf, 0, 3, 0, 0);
            ins(0x95, 0, 0, 0, 0);
            link_text();
            World w;
            char name[64];
            snprintf(name, sizeof(name), "v%u, operation %d, form %d", g_ver, o, form);
            base_world(&w, name, 64U);
            uint8_t mask[64] = { 0 }, in[64] = { 0 }, *masks[1] = { mask };
            memset(mask + 16, 1, 24);
            w.n_ext = 1U; w.ctx.ext_regions_count = 1U;
            w.ext[0] = (TrjittExtRegion){ .vm_addr = MM_INPUT, .len = 64U, .host_ptr = w.buf, .flags = TRJITT_EXT_REGION_WRITABLE };
            static uint8_t none[8];
            w.ctx.rodata_ptr = none; w.ctx.rodata_vaddr = g_text_va;
            const Code code = { g_text, 8U * g_pc, 0U, g_text_va, g_ver, 0U, 8U };
            wr_u64(in + 16, 1000U); wr_u64(in + 24, 3U);
            if (open_world(&w, &code, masks, in, 0U)) {
                programs++;
                if (trjitt_hybrid_record(w.tree, &w.ctx) != 1) fail("%s: no path", name);
                TrjittHybridRoute r;
                for (size_t i = 0; i < sizeof(ODD) / sizeof(*ODD); i++) for (size_t j = 0; j < sizeof(ODD) / sizeof(*ODD); j++, calls++) {
                    wr_u64(in + 16, ODD[i]); wr_u64(in + 24, ODD[j]);
                    compare(&w, in, 1000, &r, "a pair");
                }
                for (int i = 0; i < 3; i++) routes[i] += w.routes[i];
            }
            close_world(&w);
        }
        printf("  v%u: %u programs, %u calls: %u leaves, %u handovers\n", g_ver, programs, calls, routes[0], routes[1]);
    }
}

static void fuzz(int programs) {
    static uint8_t rodata[64], rent[17];
    static uint8_t clock[40];
    clock_image(clock);
    for (int i = 0; i < 64; i++) rodata[i] = (uint8_t)(i < 32 ? 'A' + i : 250 - 3 * i);
    for (int i = 0; i < 17; i++) rent[i] = (uint8_t)(17 * i + 1);
    static const uint8_t RENT_ID[8] = { 0x06, 0xa7, 0xd5, 0x17, 0x19, 0x2c, 0x5c, 0x51 }, RENT_END[24] = { 0x21, 0x8c, 0xc9, 0x4c, 0x3d, 0x4a, 0xf1, 0x7f, 0x58, 0xda,
        0xee, 0x08, 0x9b, 0xa1, 0xfd, 0x44, 0xe3, 0xdb, 0xd9, 0x8a };
    g_sysvar[0] = (TrjittSlotSysvar){ .data = clock, .data_len = 40U }; memcpy(g_sysvar[0].id, CLOCK_ID, 32);
    g_sysvar[1] = (TrjittSlotSysvar){ .data = rent, .data_len = 17U }; memcpy(g_sysvar[1].id, RENT_ID, 8); memcpy(g_sysvar[1].id + 8, RENT_END, 24);
    g_n_sysvar = 2U;
    printf("=== random programs ===\n");
    for (int k = 0; k < 8; k++) {
        const uint32_t gaps = (uint32_t)k & 1U;
        g_ver = (uint32_t)k >> 1;
        g_text_va = g_ver == 3U ? 0U : 0x100000000ULL;
        unsigned routes[3] = { 0 }, leaves = 0, made = 0, stops = 0, kept = 0, again = 0;
        for (int p = 0; p < programs && g_failures < 20; p++) {
            World w;
            char name[64];
            snprintf(name, sizeof(name), "v%u%s, program %d", g_ver, gaps ? " with gaps" : "", p);
            base_world(&w, name, 256U);
            w.make = make_random; w.may_fail = 1; w.env.gaps = (int)gaps;
            w.fill = gaps == 0U && p % 4 >= 2 ? 0xA7 : 0;
            w.ctx.rodata_ptr = rodata; w.ctx.rodata_len = sizeof(rodata); w.ctx.rodata_vaddr = g_text_va;
            uint8_t mask[256] = { 0 }, *masks[2] = { mask, mask + 128 };
            memset(mask + 64, 1, 128);
            if (p % 2 == 0) {
                w.n_ext = 2U; w.ctx.ext_regions_count = 2U;
                for (uint32_t i = 0; i < 2U; i++) w.ext[i] = (TrjittExtRegion){ .vm_addr = MM_INPUT + 128U * i, .len = 128U, .host_ptr = w.buf + 128U * i,
                                                                               .flags = i != 0U ? TRJITT_EXT_REGION_WRITABLE : 0U, .region_index = i };
            } else {
                w.ctx.input_ptr = w.ctx.input_wptr = w.buf; w.ctx.input_len = w.ctx.input_wlen = 256U;
                w.in_mask = mask;
            }
            for (int i = 0; i < 8; i++) for (int j = 0; j < 3; j++) g_pool[i][j] = odd();
            random_program();
            uint8_t in[256], seen[16][256];
            make_random(&w, in, K_ANY);
            const Code code = { g_text, 8U * g_pc, 0U, g_text_va, g_ver, gaps, 8U };
            if (open_world(&w, &code, masks, in, TRJITT_SLOT_SPEC_SKIP_SYSCALLS)) {
                made++;
                int64_t rc[16];
                for (int i = 0; i < 16; i++) {
                    make_random(&w, seen[i], K_ANY);
                    memcpy(w.buf, seen[i], 256U); clean(&w);
                    rc[i] = trjitt_hybrid_record(w.tree, &w.ctx);
                    if (rc[i] < 0) fail("%s: record %" PRId64, name, rc[i]);
                    kept += rc[i] == 1;
                }
                TrjittHybridRoute r;
                for (int i = 0; i < 40; i++) {
                    if (i >= 16) make_random(&w, in, K_ANY);
                    compare(&w, i < 16 ? seen[i] : in, 100000, &r, i < 16 ? "a recorded call" : "a random call");
                    if (i < 16 && rc[i] == 1 && r != TRJITT_HYBRID_LEAF) fail("%s: a recorded path was not taken", name);
                    if (r == TRJITT_HYBRID_WHOLE) fail("%s: a call of this kind failed its guards", name);
                    again += i >= 16 && r == TRJITT_HYBRID_LEAF;
                    if (r == TRJITT_HYBRID_LEAF && i % 8 == 0) for (int64_t b = 150; b < 700; b += 41) compare(&w, i < 16 ? seen[i] : in, b, &r, "a budget");
                }
                for (int i = 0; i < 3; i++) routes[i] += w.routes[i];
                TrjittHybridInfo info;
                trjitt_hybrid_info(w.tree, &info);
                leaves += info.leaves;
            } else stops++;
            if (g_failures != 0 && getenv("DUMP") != NULL) {
                for (uint32_t i = 0; i < g_pc; i++) printf("    %3u: %02x d%u s%u off %d imm %x\n", i, g_text[8 * i], g_text[8 * i + 1] & 15, g_text[8 * i + 1] >> 4,
                                                           (int16_t)rd_u16(g_text + 8 * i + 2), rd_u32(g_text + 8 * i + 4));
                return;
            }
            close_world(&w);
        }
        printf("  v%u%s: %u programs (%u without a prefix), %u paths kept; %u leaves, %u of them by calls nobody recorded, %u handovers, %u whole\n",
               g_ver, gaps ? " with gaps" : "", made, stops, leaves, routes[0], again, routes[1], routes[2]);
        if (programs >= 10 && (leaves == 0U || again == 0U || routes[1] == 0U)) fail("v%u: a route was never taken", g_ver);
        (void)kept;
    }
    g_n_sysvar = 0U;
}

/* ---- recorded mainnet calls ------------------------------------------------------------------------ */

typedef struct Event { uint32_t hash; uint64_t arg[5], cost, r0, n_edits; const uint8_t *edits; uint64_t inputs; } Event;
typedef struct Call { const uint8_t *in, *fin; int64_t cu, left; uint64_t r0, status, n; Event *ev; } Call;

static struct {
    Call    *call; uint32_t n_calls;
    Event   *ev;   uint64_t n_ev;    /* whose answers are given */
    uint64_t next;                   /* learning: the answers in their order */
    int      learn, replay;
    const uint8_t *mask; uint32_t *off; uint32_t n_off;   /* the call's own words, by eight bytes */
    size_t   ix; uint64_t ix_len;
} g_rec;

/* Guest memory as `GuestMem.loadWithCfg` finds it, for the host's calls. */
static uint8_t *guest(TrjittNativeCtx *c, uint64_t va, uint64_t n, int wr) {
    const WorldEnv *env = c->user_data;
    if (va >= MM_STACK) {
        uint64_t o = va - MM_STACK;
        if (env->gaps != 0 && o < 2U * c->stack_len) {
            if (o / 4096U % 2U != 0U || o % 4096U + n > 4096U) return NULL;
            if (env->gaps == 1) o = o / 8192U * 4096U + o % 4096U;
        }
        if (o <= c->stack_len && n <= c->stack_len - o) return c->stack_ptr + o;
    }
    if (va >= MM_INPUT && va - MM_INPUT <= c->input_len && n <= c->input_len - (va - MM_INPUT)) return c->input_ptr + (va - MM_INPUT);
    if (va >= MM_HEAP && va - MM_HEAP <= c->heap_len && n <= c->heap_len - (va - MM_HEAP)) return c->heap_ptr + (va - MM_HEAP);
    if (va >= c->rodata_vaddr && va - c->rodata_vaddr <= c->rodata_len && n <= c->rodata_len - (va - c->rodata_vaddr))
        return wr ? NULL : (uint8_t *)(uintptr_t)c->rodata_ptr + (va - c->rodata_vaddr);
    for (uint64_t i = 0; i < c->ext_regions_count; i++) {
        const TrjittExtRegion *r = &c->ext_regions_ptr[i];
        if (va >= r->vm_addr && va - r->vm_addr <= r->len && n <= r->len - (va - r->vm_addr))
            return wr && (r->flags & TRJITT_EXT_REGION_WRITABLE) == 0U ? NULL : r->host_ptr + (va - r->vm_addr);
    }
    return NULL;
}

/* What a derivation is asked: seeds and program id. */
static uint64_t derivation(TrjittNativeCtx *c) {
    uint64_t h = c->regs[2];
    const uint8_t *id = guest(c, c->regs[3], 32U, 0);
    for (uint64_t i = 0; i < c->regs[2] && i < 16U; i++) {
        const uint8_t *q = guest(c, c->regs[1] + 16U * i, 16U, 0), *seed = q ? guest(c, rd_u64(q), rd_u64(q + 8), 0) : NULL;
        if (seed == NULL) return 0U;
        h = mix(h ^ rd_u64(q + 8), seed, (size_t)rd_u64(q + 8));
    }
    return id == NULL ? 0U : mix(h, id, 32U) | 1U;
}

static int64_t answer(TrjittNativeCtx *c, WorldEnv *env, const Event *e) {
    static const Event quiet = { .cost = 1000U };      /* an invocation that the recorded call did not make */
    if (e == NULL && !g_rec.learn && (c->syscall_id == HASH_SOL_INVOKE_C || c->syscall_id == HASH_SOL_INVOKE_RUST)) e = &quiet;
    if (e == NULL) { env->lost++; c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 1; }
    if (!charge(c, e->cost)) return 1;
    const uint8_t *p = e->edits;
    for (uint64_t i = 0; i < e->n_edits; i++) {
        uint64_t va = take_u64(&p), n;
        const uint8_t *b = take_blob(&p, &n);
        uint8_t *d = guest(c, va, n, 1);
        if (d == NULL) { env->lost++; c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
        memcpy(d, b, (size_t)n);
    }
    c->regs[0] = e->r0;
    trjitt_host_regions_unchanged(c);
    return 0;
}

/* Memory, logs and sysvars are made; the rest is answered from the recording: a derivation by what it is asked, an invocation by its number, others by
 * their arguments. A changed call gets the invocations of the recorded one: some function of the call, the same for every engine. */
static int64_t world_cb(TrjittNativeCtx *c) {
    WorldEnv *env = c->user_data;
    const uint32_t h = c->syscall_id;
    const int derives = h == 0x48504a38U || h == 0x9377323cU, invokes = h == HASH_SOL_INVOKE_C || h == HASH_SOL_INVOKE_RUST;
    if (g_rec.learn) {               /* the recording's own order; every answer is the recorded one */
        if (g_rec.next >= g_rec.n_ev || g_rec.ev[g_rec.next].hash != h) return answer(c, env, NULL);
        Event *e = &g_rec.ev[g_rec.next++];
        if (derives) e->inputs = derivation(c);
        return answer(c, env, e);
    }
    if (h == HASH_SOL_GET_CLOCK || h == HASH_RENT) {
        const uint32_t n = h == HASH_RENT ? 24U : 40U;
        if (!charge(c, 100U + n)) return 1;
        const TrjittSlotSysvar *v = NULL;
        for (uint32_t i = 0; i < g_n_sysvar; i++) if (g_sysvar[i].data_len == (h == HASH_RENT ? 17U : 40U)) v = &g_sysvar[i];
        uint8_t image[40] = { 0 };
        if (v != NULL) memcpy(image, v->data, v->data_len);
        uint8_t *d = guest(c, c->regs[1], n, 1);
        if (v == NULL || d == NULL) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
        memcpy(d, image, n);
        c->regs[0] = 0U;
        trjitt_host_regions_unchanged(c);
        return 0;
    }
    if (h == HASH_SOL_MEMCPY || h == HASH_SOL_MEMMOVE || h == HASH_SOL_MEMSET || h == HASH_SOL_MEMCMP) {
        const uint64_t *r = c->regs, n = r[3];
        if (!charge(c, n / 250U > 10U ? n / 250U : 10U)) return 1;
        const int set = h == HASH_SOL_MEMSET, cmp = h == HASH_SOL_MEMCMP;
        uint8_t *x = n != 0U ? guest(c, r[1], n, !cmp) : NULL, *y = n != 0U && !set ? guest(c, r[2], n, 0) : NULL, *out = cmp ? guest(c, r[4], 4U, 1) : NULL;
        if ((n != 0U && (x == NULL || (!set && y == NULL))) || (cmp && out == NULL)) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
        if (cmp) {
            int32_t diff = 0;
            for (uint64_t i = 0; i < n && diff == 0; i++) diff = (int32_t)x[i] - (int32_t)y[i];
            memcpy(out, &diff, 4U);
        } else if (n != 0U && set) memset(x, (int)(r[2] & 255U), (size_t)n);
        else if (n != 0U) memmove(x, y, (size_t)n);
        c->regs[0] = 0U;
        trjitt_host_regions_unchanged(c);
        return 0;
    }
    if (h == HASH_SOL_LOG) {
        const uint64_t n = c->regs[2];
        const uint8_t *text = guest(c, c->regs[1], n, 0);
        const uint64_t said = text != NULL ? mix((uint64_t)c->cu, text, (size_t)n) : 0U;
        if (!charge(c, n > 100U ? n : 100U)) return 1;
        if (text == NULL) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
        for (uint64_t i = 0; i < n && g_n_sysvar == 2U && !g_rec.replay; i++)       /* the random programs' host takes ASCII only */
            if (text[i] >= 0x80U) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 1; }
        if (env->n_said < MAX_LOGS) env->said[env->n_said++] = said;
        env->log_calls++;
        c->regs[0] = 0U;
        trjitt_host_regions_unchanged(c);
        return 0;
    }
    if (g_rec.replay) {
        const Event *hit = NULL;
        uint32_t k = 0;
        const uint64_t asked = derives ? derivation(c) : 0U;
        if (h == 0x7317b434U) env->log_calls++;
        if (derives || invokes || h == 0x7317b434U || h == 0x5d2245e4U || h == 0xa226d3ebU || h == 0x85532d94U) {
            for (uint64_t i = 0; i < g_rec.n_ev && hit == NULL; i++) {
                const Event *e = &g_rec.ev[i];
                if (invokes) { if ((e->hash == HASH_SOL_INVOKE_C || e->hash == HASH_SOL_INVOKE_RUST) && k++ == env->invokes) hit = e; }
                else if (e->hash == h && (derives ? e->inputs == asked && e->arg[3] == c->regs[4] && (h != 0x48504a38U || e->arg[4] == c->regs[5])
                                                  : h == 0x7317b434U || memcmp(e->arg, c->regs + 1, 2U * sizeof(uint64_t)) == 0)) hit = e;
            }
            env->invokes += (uint32_t)invokes;
            return answer(c, env, hit);
        }
    }
    return host_syscall_cb(c);
}

/* A recorded call with some of its words changed: the instruction's amounts by their size, the rest a little. */
static void make_recorded(World *w, uint8_t *b, int kind) {
    memcpy(b, g_rec.call[below(g_rec.n_calls)].in, w->len);
    if (kind == K_LOG && below(2U) == 0U) return;
    for (uint32_t i = 0; i < g_rec.n_off; i++) {
        const uint32_t o = g_rec.off[i];
        const int amount = o >= g_rec.ix && o < g_rec.ix + g_rec.ix_len;
        uint64_t x = rd_u64(b + o), y = x;
        if (amount) y = below(6U) == 0U ? 0U : below(6U) == 0U ? x << below(24U) : below(3U) != 0U ? x / 100U * (1U + below(200U)) : x;
        else if (below(6U) == 0U) y = x ^ below(1ULL << (1U + below(24U)));
        for (int j = 0; j < 8; j++) if (g_rec.mask[o + (uint32_t)j] != 0U) b[o + (uint32_t)j] = (uint8_t)(y >> (8 * j));
    }
}

static int g_only_times;

static void recorded_world(const LoadedProgram *lp, const char *path) {
    uint64_t len = 0, n;
    uint8_t *file = read_entire_file(path, &len);
    const char *name = strrchr(path, '/') ? strrchr(path, '/') + 1 : path;
    if (file == NULL || len < 8U || memcmp(file, "SENV0001", 8) != 0) { fail("%s: not an envelope file", path); free(file); return; }
    const uint8_t *p = file + 8;
    uint64_t regs[11];
    for (int i = 0; i < 11; i++) regs[i] = take_u64(&p);
    const uint64_t stack_len = take_u64(&p), heap_len = take_u64(&p);
    const uint8_t *flat = take_blob(&p, &n);
    const size_t input_len = (size_t)n;
    (void)take_blob(&p, &n);
    g_n_sysvar = 0U;
    for (uint64_t i = 0, k = take_u64(&p); i < k; i++) {
        const uint8_t *id = take_blob(&p, &n);
        TrjittSlotSysvar v = { .data = NULL };
        memcpy(v.id, id, 32);
        v.data = take_blob(&p, &v.data_len);
        if (g_n_sysvar < 4U) g_sysvar[g_n_sysvar++] = v;
    }
    memset(&g_rec, 0, sizeof(g_rec));
    g_rec.n_calls = (uint32_t)take_u64(&p);
    g_rec.call = xcalloc(g_rec.n_calls * sizeof(Call));
    for (uint32_t i = 0; i < g_rec.n_calls; i++) {
        Call *k = &g_rec.call[i];
        k->in = take_blob(&p, &n); k->fin = take_blob(&p, &n);
        k->cu = (int64_t)take_u64(&p); k->left = (int64_t)take_u64(&p); k->r0 = take_u64(&p); k->status = take_u64(&p); k->n = take_u64(&p);
        k->ev = xcalloc((k->n + 1U) * sizeof(Event));
        for (uint64_t e = 0; e < k->n; e++) {
            Event *v = &k->ev[e];
            v->hash = (uint32_t)take_u64(&p);
            for (int a = 0; a < 5; a++) v->arg[a] = take_u64(&p);
            const uint64_t before = take_u64(&p);
            v->cost = before - take_u64(&p); v->r0 = take_u64(&p);
            if (take_u64(&p) != 0U) fail("%s: a system call that failed", name);
            v->n_edits = take_u64(&p); v->edits = p;
            for (uint64_t d = 0; d < v->n_edits; d++) { p += 8; (void)take_blob(&p, &n); }
        }
    }
    World w;
    base_world(&w, name, input_len);
    if (stack_len > STACK_CAP || heap_len > HEAP_CAP) { fail("%s: stack or heap too large", name); goto out; }
    w.stack_len = (size_t)stack_len; w.heap_len = (size_t)heap_len;
    w.ctx.stack_len = w.ctx.stack_wlen = stack_len; w.ctx.heap_len = w.ctx.heap_wlen = heap_len;
    memcpy(w.ctx.regs, regs, sizeof(regs));
    w.ctx.rodata_ptr = lp->rodata; w.ctx.rodata_len = lp->rodata_len; w.ctx.rodata_vaddr = lp->rodata_vaddr;
    w.make = make_recorded; w.time_quick = 1; w.rounds = 512;

    /* The accounts as a host maps them: what lies between two accounts' data, then the data; the 10 KiB behind it are not there. */
    const uint8_t *in = g_rec.call[0].in;
    uint8_t *masks[MAX_REGIONS];
    size_t at = 8, from = 0;
    for (uint64_t a = 0, k = rd_u64(in); a <= k; a++) {
        const int last = a == k;
        if (!last && in[at] != 0xFFU) { at += 8U; continue; }
        const size_t data = last ? input_len : at + 88U, size = last ? 0U : (size_t)rd_u64(in + at + 80U);
        if (last) { g_rec.ix = at + 8U; g_rec.ix_len = rd_u64(in + at); }
        if (w.n_ext + 2U > MAX_REGIONS) { fail("%s: too many accounts", name); goto out; }
        for (int part = 0; part < 2; part++) {
            const size_t o = part == 0 ? from : data, l = part == 0 ? data - from : size;
            if (l == 0U) continue;
            w.ext[w.n_ext] = (TrjittExtRegion){ .vm_addr = MM_INPUT + o, .len = l, .host_ptr = w.buf + o, .region_index = w.n_ext,
                                                .flags = part == 0 || in[at + 2U] != 0U ? TRJITT_EXT_REGION_WRITABLE : 0U };
            masks[w.n_ext++] = (uint8_t *)(uintptr_t)flat + o;
        }
        at = data + ((size + 7U) & ~(size_t)7U) + 10240U;
        from = at;
        at += 8U;
    }
    w.ctx.ext_regions_count = w.n_ext;
    g_rec.mask = flat;
    g_rec.off = xcalloc((input_len / 8U + 1U) * sizeof(uint32_t));
    for (uint32_t g = 0; g < w.n_ext; g++) {
        const size_t o = (size_t)(w.ext[g].vm_addr - MM_INPUT);
        for (size_t i = 0; i < w.ext[g].len;) {
            if (masks[g][i] == 0U || i + 8U > w.ext[g].len) { i++; continue; }
            g_rec.off[g_rec.n_off++] = (uint32_t)(o + i);
            i += 8U;
        }
    }
    uint64_t known = 0, mapped = 0;
    for (uint32_t g = 0; g < w.n_ext; g++) for (size_t i = 0; i < w.ext[g].len; i++) { mapped++; known += masks[g][i] == 0U; }
    printf("=== %s: %u recorded calls, %u regions of %" PRIu64 " bytes, %" PRIu64 " of them the call's own, %" PRId64 " units ===\n", name, g_rec.n_calls, w.n_ext, mapped,
           mapped - known, g_rec.call[0].cu - g_rec.call[0].left);
    const Code code = { lp->text, lp->text_len, lp->entry_pc, lp->text_vaddr, lp->sbpf_ver, 0U, 0U };
    const uint64_t t0 = now_ns();
    if (!open_world(&w, &code, masks, in, TRJITT_SLOT_SPEC_SKIP_SYSCALLS)) goto out;
    printf("  compiled and planned in %.1f s\n", (double)(now_ns() - t0) / 1e9);

    /* The recording itself: the reference gives what happened on chain, and so does the tree, on calls it has not seen. */
    unsigned right = 0, same = 0;
    TrjittHybridRoute r;
    for (uint32_t i = 0; i < g_rec.n_calls; i++) {
        const Call *k = &g_rec.call[i];
        g_rec.ev = k->ev; g_rec.n_ev = k->n; g_rec.next = 0; g_rec.learn = 1; g_rec.replay = 0;
        memcpy(w.buf, k->in, w.len); clean(&w);
        TrjittNativeCtx c = w.ctx;
        c.cu = k->cu;
        trjitt_host_exec_semantics(w.oracle, &c);
        int ok = c.cu == k->left && (c.exit_code == 0U) == (k->status == 0U) && (c.exit_code != 0U || c.regs[0] == k->r0) && w.env.lost == 0U;
        for (uint32_t g = 0; g < w.n_ext && k->status == 0U; g++) ok = ok && memcmp(w.ext[g].host_ptr, k->fin + (w.ext[g].vm_addr - MM_INPUT), w.ext[g].len) == 0;
        right += (unsigned)ok;
        g_rec.learn = 0; g_rec.replay = 1;
        same += (unsigned)(compare(&w, k->in, k->cu, &r, "a recorded call") && w.env.lost == 0U);
    }
    if (right != g_rec.n_calls) fail("%s: the reference gives the chain's result for %u of %u calls", name, right, g_rec.n_calls);
    printf("  the reference gives the chain's result for %u of %u recorded calls, the tree the reference's for %u\n", right, g_rec.n_calls, same);
    g_rec.ev = g_rec.call[0].ev; g_rec.n_ev = g_rec.call[0].n;
    if (!g_only_times) exercise(&w, masks, 32, 64, 0U);
    else for (int i = 0; i < 32; i++) {
        uint8_t *b = xmalloc(w.len);
        make_recorded(&w, b, K_ANY);
        memcpy(w.buf, b, w.len); clean(&w);
        if (trjitt_hybrid_record(w.tree, &w.ctx) < 0) fail("%s: record", name);
        free(b);
    }
    /* What the chain ran, alone. */
    compare(&w, in, 1000000, &r, "the recorded call");
    uint8_t *one[2] = { (uint8_t *)(uintptr_t)in, (uint8_t *)(uintptr_t)in };
    const int have[2] = { r == TRJITT_HYBRID_LEAF, r == TRJITT_HYBRID_HANDOVER };
    printf("  the first recorded call alone:\n");
    w.rounds = 1024;
    times(&w, one, have, masks);
out:
    close_world(&w);
    for (uint32_t i = 0; i < g_rec.n_calls; i++) free(g_rec.call[i].ev);
    free(g_rec.call); free(g_rec.off); free(file);
    memset(&g_rec, 0, sizeof(g_rec));
    g_n_sysvar = 0U;
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IOLBF, 0);
    if (getenv("SEED") != NULL) g_seed ^= strtoull(getenv("SEED"), NULL, 0) * 0x9E3779B97F4A7C15ULL;
    if (argc > 3 && strcmp(argv[1], "--fuzz") == 0) {
        g_seed ^= strtoull(argv[2], NULL, 0) * 0x9E3779B97F4A7C15ULL;
        if (atoi(argv[2]) % 4 == 3) operations();
        fuzz(atoi(argv[3]));
        goto done;
    }
    if (argc > 3 && (strcmp(argv[1], "--recorded") == 0 || strcmp(argv[1], "--times") == 0)) {
        g_only_times = argv[1][2] == 't';
        uint64_t n = 0;
        uint8_t *elf = read_entire_file(argv[2], &n);
        LoadedProgram lp;
        const char *err = elf ? load_program(elf, n, &lp) : "cannot read the file";
        if (err != NULL) fail("%s: %s", argv[2], err);
        else {
            for (int i = 3; i < argc; i++) recorded_world(&lp, argv[i]);
            free_program(&lp);
        }
        free(elf);
        goto done;
    }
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
    const Code k = { g_text, 8ULL * g_pc, 0U, 0x100000000ULL, 0U, 0U, 0U };
    if (open_world(&w, &k, masks, tmpl, 0U)) exercise(&w, masks, 400, 640, 16U);
    close_world(&w);
    free(tmpl);
    for (int i = 0; i < 5; i++) free(masks[i]);

    token_world(0, 64, 160, 1U);
    token_world(1, 64, 160, 2U);
    stranger_world("corpus/mainnet/lean_proof_market.so");
    stranger_world("corpus/mainnet/jupiter_v6.so");
    operations();
    fuzz(getenv("PROGRAMS") != NULL ? atoi(getenv("PROGRAMS")) : 12);
done:
    printf("slotspec_fission_tree: %s\n", g_failures == 0 ? "PASS" : "FAIL");
    return g_failures == 0 ? 0 : 1;
}
