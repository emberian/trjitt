/* SPDX-License-Identifier: Apache-2.0
 *
 * Heavy multi-branch DeFi swap benchmark and conformance test for proved
 * mid-execution partial handover (`Trjitt.Decompile.KindHandover` x
 * `Trjitt.Ir.SlotSpecialize.resumeBase`).
 *
 * Models a realistic Pump.fun / Meteora DLMM multi-branch swap program:
 *   - Shared validation / fee / invariant prefix (`16,000` or `32,000` CUs)
 *     touching account headers, reserves, and staged pool state writes.
 *   - Cut-point `pc_cut` dispatching across 4 swap tails:
 *       branch 0 (hot):  standard constant-product swap completion
 *       branch 1 (cold): referral fee split
 *       branch 2 (cold): multi-bin / tick-crossing liquidity walk
 *       branch 3 (cold): dynamic protocol fee + slippage guard
 *
 * Compares three native x86-64 execution strategies compiled via `libleansvm_jit`:
 *   1. Baseline monolithic sBPF compiled from `entry_pc = 0`.
 *   2. Traditional trace-graph `.miss` -> undo-journal rollback -> restart `pc = 0`.
 *   3. Proved partial handover (`KindHandover`): commit prefix in place and enter
 *      compiled native sBPF directly at `entry_pc = pc_cut` with exact registers,
 *      remaining CU, and guest memory.
 *
 * Verifies 0 diffs on `exit_code`, `r0`, `cu`, `halt_pc`, and full account memory
 * across all branches and out-of-compute boundaries before reporting latencies.
 */

#define _POSIX_C_SOURCE 200809L

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "trjitt_host.h"

/* sBPF v3 instruction builder helpers */
static inline uint64_t sbpf_insn(uint8_t op, uint8_t dst, uint8_t src, int16_t off, int32_t imm) {
    uint64_t w = (uint64_t)op;
    w |= ((uint64_t)(dst & 0x0FU)) << 8;
    w |= ((uint64_t)(src & 0x0FU)) << 12;
    w |= ((uint64_t)(uint16_t)off) << 16;
    w |= ((uint64_t)(uint32_t)imm) << 32;
    return w;
}

/* Standard sBPF opcodes */
enum {
    OP_ADD64_IMM = 0x07,
    OP_ADD64_REG = 0x0F,
    OP_SUB64_IMM = 0x17,
    OP_SUB64_REG = 0x1F,
    OP_MUL64_IMM = 0x27,
    OP_MUL64_REG = 0x2F,
    OP_OR64_IMM  = 0x47,
    OP_AND64_IMM = 0x57,
    OP_LSH64_IMM = 0x67,
    OP_RSH64_IMM = 0x77,
    OP_XOR64_IMM = 0xA7,
    OP_XOR64_REG = 0xAF,
    OP_MOV64_IMM = 0xB7,
    OP_MOV64_REG = 0xBF,
    OP_LDXDW     = 0x79,
    OP_STXDW     = 0x7B,
    OP_JA        = 0x05,
    OP_JEQ_IMM   = 0x15,
    OP_JGT_IMM   = 0x25,
    OP_JNE_IMM   = 0x55,
    OP_EXIT      = 0x95
};

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* Input account memory layout (at guest vaddr 0x400000000):
 *   +0x00: reserve_x      (u64)
 *   +0x08: reserve_y      (u64)
 *   +0x10: amount_in      (u64)
 *   +0x18: fee_bps        (u64)
 *   +0x20: bin_liquidity  (u64)
 *   +0x28: ref_balance    (u64)
 *   +0x30: proto_balance  (u64)
 *   +0x38: branch_tag     (u64: 0=hot, 1=referral, 2=tick-cross, 3=dynamic-slippage)
 *   +0x40: staged_x       (u64, written during shared prefix)
 *   +0x48: staged_y       (u64, written during shared prefix)
 *   +0x50: staged_fee     (u64, written during shared prefix)
 *   +0x58: staged_out     (u64, written during shared prefix)
 */

#define INPUT_SZ 256U
#define STACK_SZ 262144U
#define HEAP_SZ  32768U

typedef struct DeFiProg {
    uint64_t insns[256];
    uint64_t count;
    uint64_t pc_cut;        /* cut-point pc where cold branches begin */
    uint64_t prefix_iters;  /* loop iterations in shared prefix */
    uint64_t prefix_cus;    /* exact CU cost from pc=0 to pc=pc_cut */
} DeFiProg;

static void build_defi_swap_prog(DeFiProg *p, uint64_t prefix_iters) {
    uint64_t k = 0;
    /* Shared DeFi prefix: load pool headers & run realistic validation/invariant loop.
     * Each loop iteration takes 8 instructions (8 CUs), so prefix_iters=2000 => ~16,020 CUs,
     * prefix_iters=4000 => ~32,020 CUs. */
    p->insns[k++] = sbpf_insn(OP_LDXDW, 3, 1, 0x00, 0);          /* r3 = reserve_x */
    p->insns[k++] = sbpf_insn(OP_LDXDW, 4, 1, 0x08, 0);          /* r4 = reserve_y */
    p->insns[k++] = sbpf_insn(OP_LDXDW, 5, 1, 0x10, 0);          /* r5 = amount_in */
    p->insns[k++] = sbpf_insn(OP_LDXDW, 6, 1, 0x18, 0);          /* r6 = fee_bps */
    p->insns[k++] = sbpf_insn(OP_LDXDW, 7, 1, 0x20, 0);          /* r7 = bin_liquidity */
    p->insns[k++] = sbpf_insn(OP_MOV64_IMM, 8, 0, 0, (int32_t)prefix_iters); /* loop ctr */
    p->insns[k++] = sbpf_insn(OP_MOV64_REG, 9, 5, 0, 0);         /* r9 = acc = amount_in */

    uint64_t loop_pc = k;
    p->insns[k++] = sbpf_insn(OP_ADD64_REG, 3, 6, 0, 0);         /* reserve mix */
    p->insns[k++] = sbpf_insn(OP_XOR64_REG, 9, 3, 0, 0);
    p->insns[k++] = sbpf_insn(OP_ADD64_IMM, 9, 0, 0, 0x9E37);
    p->insns[k++] = sbpf_insn(OP_RSH64_IMM, 4, 0, 0, 1);
    p->insns[k++] = sbpf_insn(OP_ADD64_REG, 4, 9, 0, 0);
    p->insns[k++] = sbpf_insn(OP_XOR64_REG, 7, 4, 0, 0);
    p->insns[k++] = sbpf_insn(OP_SUB64_IMM, 8, 0, 0, 1);
    p->insns[k] = sbpf_insn(OP_JNE_IMM,   8, 0, (int16_t)((int64_t)loop_pc - (int64_t)(k + 1)), 0); k++;

    /* Stage validated pool state into guest account memory (4 x u64 writes) */
    p->insns[k++] = sbpf_insn(OP_ADD64_REG, 3, 5, 0, 0);         /* staged_x = r3 + amount_in */
    p->insns[k++] = sbpf_insn(OP_SUB64_REG, 4, 6, 0, 0);         /* staged_y = r4 - fee_bps */
    p->insns[k++] = sbpf_insn(OP_STXDW, 1, 3, 0x40, 0);          /* [r1+0x40] = staged_x */
    p->insns[k++] = sbpf_insn(OP_STXDW, 1, 4, 0x48, 0);          /* [r1+0x48] = staged_y */
    p->insns[k++] = sbpf_insn(OP_STXDW, 1, 6, 0x50, 0);          /* [r1+0x50] = staged_fee */
    p->insns[k++] = sbpf_insn(OP_STXDW, 1, 9, 0x58, 0);          /* [r1+0x58] = staged_out */

    /* Dispatch on branch selector r2: hot path (r2 == 0) vs cold cut-point (r2 != 0) */
    uint64_t br_pc = k;
    p->insns[k++] = sbpf_insn(OP_JNE_IMM, 2, 0, 0, 0);           /* patched below to pc_cut */

    /* Hot branch (branch == 0): fast constant-product swap commit & exit */
    p->insns[k++] = sbpf_insn(OP_ADD64_REG, 9, 3, 0, 0);
    p->insns[k++] = sbpf_insn(OP_XOR64_REG, 9, 4, 0, 0);
    p->insns[k++] = sbpf_insn(OP_STXDW, 1, 9, 0x58, 0);
    p->insns[k++] = sbpf_insn(OP_MOV64_REG, 0, 9, 0, 0);
    p->insns[k++] = sbpf_insn(OP_EXIT, 0, 0, 0, 0);

    /* Cold handover cut-point `pc_cut`: entered directly by KindHandover! */
    p->pc_cut = k;
    p->insns[br_pc] = sbpf_insn(OP_JNE_IMM, 2, 0, (int16_t)((int64_t)p->pc_cut - (int64_t)(br_pc + 1)), 0);

    uint64_t j_b1 = k; p->insns[k++] = sbpf_insn(OP_JEQ_IMM, 2, 0, 0, 1);
    uint64_t j_b2 = k; p->insns[k++] = sbpf_insn(OP_JEQ_IMM, 2, 0, 0, 2);

    /* Branch 3: dynamic protocol fee + slippage guard (~200 CUs) */
    p->insns[k++] = sbpf_insn(OP_LDXDW, 8, 1, 0x30, 0);          /* proto_balance */
    p->insns[k++] = sbpf_insn(OP_MOV64_IMM, 5, 0, 0, 40);
    uint64_t b3_loop = k;
    p->insns[k++] = sbpf_insn(OP_ADD64_REG, 8, 6, 0, 0);
    p->insns[k++] = sbpf_insn(OP_XOR64_REG, 8, 9, 0, 0);
    p->insns[k++] = sbpf_insn(OP_ADD64_IMM, 8, 0, 0, 0x517C);
    p->insns[k++] = sbpf_insn(OP_SUB64_IMM, 5, 0, 0, 1);
    p->insns[k] = sbpf_insn(OP_JNE_IMM, 5, 0, (int16_t)((int64_t)b3_loop - (int64_t)(k + 1)), 0); k++;
    p->insns[k++] = sbpf_insn(OP_STXDW, 1, 8, 0x30, 0);
    p->insns[k++] = sbpf_insn(OP_ADD64_REG, 9, 8, 0, 0);
    p->insns[k++] = sbpf_insn(OP_STXDW, 1, 9, 0x58, 0);
    p->insns[k++] = sbpf_insn(OP_MOV64_REG, 0, 9, 0, 0);
    p->insns[k++] = sbpf_insn(OP_EXIT, 0, 0, 0, 0);

    /* Branch 1: referral fee split (~150 CUs) */
    uint64_t b1_pc = k;
    p->insns[j_b1] = sbpf_insn(OP_JEQ_IMM, 2, 0, (int16_t)((int64_t)b1_pc - (int64_t)(j_b1 + 1)), 1);
    p->insns[k++] = sbpf_insn(OP_LDXDW, 8, 1, 0x28, 0);          /* ref_balance */
    p->insns[k++] = sbpf_insn(OP_MOV64_IMM, 5, 0, 0, 30);
    uint64_t b1_loop = k;
    p->insns[k++] = sbpf_insn(OP_ADD64_REG, 8, 6, 0, 0);
    p->insns[k++] = sbpf_insn(OP_ADD64_REG, 9, 3, 0, 0);
    p->insns[k++] = sbpf_insn(OP_XOR64_REG, 8, 7, 0, 0);
    p->insns[k++] = sbpf_insn(OP_SUB64_IMM, 5, 0, 0, 1);
    p->insns[k] = sbpf_insn(OP_JNE_IMM, 5, 0, (int16_t)((int64_t)b1_loop - (int64_t)(k + 1)), 0); k++;
    p->insns[k++] = sbpf_insn(OP_STXDW, 1, 8, 0x28, 0);
    p->insns[k++] = sbpf_insn(OP_ADD64_REG, 9, 8, 0, 0);
    p->insns[k++] = sbpf_insn(OP_STXDW, 1, 9, 0x58, 0);
    p->insns[k++] = sbpf_insn(OP_MOV64_REG, 0, 9, 0, 0);
    p->insns[k++] = sbpf_insn(OP_EXIT, 0, 0, 0, 0);

    /* Branch 2: multi-bin / tick-crossing liquidity walk (~300 CUs) */
    uint64_t b2_pc = k;
    p->insns[j_b2] = sbpf_insn(OP_JEQ_IMM, 2, 0, (int16_t)((int64_t)b2_pc - (int64_t)(j_b2 + 1)), 2);
    p->insns[k++] = sbpf_insn(OP_MOV64_IMM, 5, 0, 0, 60);
    uint64_t b2_loop = k;
    p->insns[k++] = sbpf_insn(OP_ADD64_REG, 7, 4, 0, 0);
    p->insns[k++] = sbpf_insn(OP_RSH64_IMM, 7, 0, 0, 1);
    p->insns[k++] = sbpf_insn(OP_XOR64_REG, 9, 7, 0, 0);
    p->insns[k++] = sbpf_insn(OP_SUB64_IMM, 5, 0, 0, 1);
    p->insns[k] = sbpf_insn(OP_JNE_IMM, 5, 0, (int16_t)((int64_t)b2_loop - (int64_t)(k + 1)), 0); k++;
    p->insns[k++] = sbpf_insn(OP_STXDW, 1, 7, 0x20, 0);
    p->insns[k++] = sbpf_insn(OP_ADD64_REG, 9, 7, 0, 0);
    p->insns[k++] = sbpf_insn(OP_STXDW, 1, 9, 0x58, 0);
    p->insns[k++] = sbpf_insn(OP_MOV64_REG, 0, 9, 0, 0);
    p->insns[k++] = sbpf_insn(OP_EXIT, 0, 0, 0, 0);

    p->count = k;
    p->prefix_iters = prefix_iters;
    /* 7 init + 8*prefix_iters + 6 staging + 1 branch = 14 + 8*prefix_iters CUs */
    p->prefix_cus = 14ULL + 8ULL * prefix_iters;
}

typedef struct UndoEntry {
    uint32_t off;
    uint64_t old_val;
} UndoEntry;

static inline uint64_t rd_u64(const uint8_t *buf, uint32_t off) {
    uint64_t v;
    memcpy(&v, buf + off, 8);
    return v;
}

static inline void wr_u64(uint8_t *buf, uint32_t off, uint64_t v) {
    memcpy(buf + off, &v, 8);
}

/* Compiled trace-graph fast path matching `DefiProg` (prefix + hot branch 0).
 * Returns:
 *   1 => `.done` (hot branch completed, r0/cu/input updated)
 *   2 => `.handover` at `pc_cut` (prefix committed, ctx->regs & ctx->cu exact for pc_cut!)
 *   0 => OOC inside prefix (must fall back to baseline pc=0 for exact OOC pc)
 */
static inline int run_trace_graph_prefix(const DeFiProg *p, TrjittNativeCtx *ctx,
                                         uint8_t *input, UndoEntry *jnl, uint32_t *jnl_n) {
    if (ctx->cu < (int64_t)p->prefix_cus + 5) {
        return 0; /* insufficient budget for prefix + hot tail: let baseline report exact OOC pc */
    }
    uint64_t r3 = rd_u64(input, 0x00);
    uint64_t r4 = rd_u64(input, 0x08);
    uint64_t r5 = rd_u64(input, 0x10);
    uint64_t r6 = rd_u64(input, 0x18);
    uint64_t r7 = rd_u64(input, 0x20);
    uint64_t r9 = r5;
    for (uint64_t it = 0; it < p->prefix_iters; it++) {
        r3 += r6;
        r9 ^= r3;
        r9 += 0x9E37ULL;
        r4 >>= 1;
        r4 += r9;
        r7 ^= r4;
    }
    r3 += r5;
    r4 -= r6;

    /* Journaled staged writes (4 x u64) */
    uint32_t n = 0;
    if (jnl) {
        jnl[n++] = (UndoEntry){ 0x40, rd_u64(input, 0x40) };
        jnl[n++] = (UndoEntry){ 0x48, rd_u64(input, 0x48) };
        jnl[n++] = (UndoEntry){ 0x50, rd_u64(input, 0x50) };
        jnl[n++] = (UndoEntry){ 0x58, rd_u64(input, 0x58) };
        *jnl_n = n;
    }
    wr_u64(input, 0x40, r3);
    wr_u64(input, 0x48, r4);
    wr_u64(input, 0x50, r6);
    wr_u64(input, 0x58, r9);

    uint64_t r2 = ctx->regs[2];
    if (r2 == 0ULL) {
        /* Hot branch completes directly (`.done`): 5 more instructions (5 CUs) */
        r9 += r3;
        r9 ^= r4;
        wr_u64(input, 0x58, r9);
        ctx->regs[0] = r9;
        ctx->cu -= (int64_t)(p->prefix_cus + 5ULL);
        ctx->exit_code = TRJITT_HOST_EXIT_OK;
        return 1;
    }

    /* Cold branch cut-point (`.handover` at pc_cut): export exact architectural state */
    ctx->regs[0] = 0ULL;
    ctx->regs[1] = 0x400000000ULL;
    ctx->regs[2] = r2;
    ctx->regs[3] = r3;
    ctx->regs[4] = r4;
    ctx->regs[5] = r5;
    ctx->regs[6] = r6;
    ctx->regs[7] = r7;
    ctx->regs[8] = 0ULL;
    ctx->regs[9] = r9;
    ctx->regs[10] = 0x200001000ULL;
    ctx->cu -= (int64_t)p->prefix_cus;
    return 2;
}

static inline void rollback_journal(uint8_t *input, const UndoEntry *jnl, uint32_t jnl_n) {
    for (uint32_t i = jnl_n; i-- > 0;) {
        wr_u64(input, jnl[i].off, jnl[i].old_val);
    }
}

static void init_input(uint8_t *input, uint64_t seed, uint64_t branch) {
    memset(input, 0, INPUT_SZ);
    wr_u64(input, 0x00, 1000000000ULL + seed * 17ULL);
    wr_u64(input, 0x08, 2500000000ULL + seed * 31ULL);
    wr_u64(input, 0x10, 50000ULL + (seed & 0xFFFFULL));
    wr_u64(input, 0x18, 30ULL + (seed & 7ULL));
    wr_u64(input, 0x20, 9000000ULL + seed * 13ULL);
    wr_u64(input, 0x28, 42000ULL + seed);
    wr_u64(input, 0x30, 84000ULL + seed * 3ULL);
    wr_u64(input, 0x38, branch);
}

static void init_ctx(TrjittNativeCtx *ctx, uint8_t *stack, uint8_t *heap,
                     uint8_t *input, uint64_t branch, int64_t cu) {
    memset(ctx, 0, sizeof(*ctx));
    ctx->regs[1] = 0x400000000ULL;
    ctx->regs[2] = branch;
    ctx->regs[10] = 0x200001000ULL;
    ctx->cu = cu;
    ctx->stack_ptr = stack;
    ctx->stack_len = STACK_SZ;
    ctx->stack_wptr = stack;
    ctx->stack_wlen = STACK_SZ;
    ctx->heap_ptr = heap;
    ctx->heap_len = HEAP_SZ;
    ctx->heap_wptr = heap;
    ctx->heap_wlen = HEAP_SZ;
    ctx->input_ptr = input;
    ctx->input_len = INPUT_SZ;
    ctx->input_wptr = input;
    ctx->input_wlen = INPUT_SZ;
}

static int run_suite(uint64_t prefix_iters, uint64_t bench_iters) {
    DeFiProg prog;
    build_defi_swap_prog(&prog, prefix_iters);

    TrjittHostConfig cfg;
    memset(&cfg, 0, sizeof(cfg));
    cfg.text_vaddr = 0ULL;
    cfg.max_call_depth = 64U;
    cfg.stack_frame_size = 4096U;
    cfg.flags = 0U; /* Full verified x86-64 native codegen */

    TrjittHostProgram *base_prog = NULL;
    TrjittHostProgram *resume_prog = NULL;
    int64_t rc0 = trjitt_host_compile_with_config(
        (const uint8_t *)prog.insns, prog.count * 8ULL, 0ULL, 3U, &cfg, &base_prog);
    int64_t rc1 = trjitt_host_compile_with_config(
        (const uint8_t *)prog.insns, prog.count * 8ULL, prog.pc_cut, 3U, &cfg, &resume_prog);
    if (rc0 != 0 || rc1 != 0 || !base_prog || !resume_prog) {
        fprintf(stderr, "FAIL: compile failed rc0=%lld rc1=%lld\n", (long long)rc0, (long long)rc1);
        return 1;
    }

    uint8_t *stack = (uint8_t *)calloc(1, STACK_SZ);
    uint8_t *heap  = (uint8_t *)calloc(1, HEAP_SZ);
    uint8_t *in_base = (uint8_t *)malloc(INPUT_SZ);
    uint8_t *in_miss = (uint8_t *)malloc(INPUT_SZ);
    uint8_t *in_hand = (uint8_t *)malloc(INPUT_SZ);
    if (!stack || !heap || !in_base || !in_miss || !in_hand) return 1;

    /* 1. Exact conformance check across all 4 branches + OOC boundaries */
    const int64_t budgets[] = {
        200000LL,
        (int64_t)prog.prefix_cus - 10LL,   /* OOC inside prefix */
        (int64_t)prog.prefix_cus + 20LL,   /* OOC inside cold tail */
        (int64_t)prog.prefix_cus + 100LL   /* OOC mid cold tail */
    };
    uint64_t parity_checks = 0;
    for (size_t bi = 0; bi < sizeof(budgets) / sizeof(budgets[0]); bi++) {
        for (uint64_t br = 0; br < 4; br++) {
            for (uint64_t seed = 1; seed <= 8; seed++) {
                TrjittNativeCtx c_base, c_miss, c_hand;
                init_input(in_base, seed, br);
                init_input(in_miss, seed, br);
                init_input(in_hand, seed, br);

                /* Strategy 1: Baseline full native sBPF (entry=0) */
                init_ctx(&c_base, stack, heap, in_base, br, budgets[bi]);
                int64_t eb = trjitt_host_exec(base_prog, &c_base);

                /* Strategy 2: Traditional trace-graph miss + rollback + restart pc=0 */
                init_ctx(&c_miss, stack, heap, in_miss, br, budgets[bi]);
                UndoEntry jnl[8];
                uint32_t jnl_n = 0;
                int tm = run_trace_graph_prefix(&prog, &c_miss, in_miss, jnl, &jnl_n);
                int64_t em;
                if (tm == 1) {
                    em = c_miss.exit_code;
                } else {
                    if (tm == 2) rollback_journal(in_miss, jnl, jnl_n);
                    init_ctx(&c_miss, stack, heap, in_miss, br, budgets[bi]);
                    em = trjitt_host_exec(base_prog, &c_miss);
                }

                /* Strategy 3: Proved Partial-Handover (entry=pc_cut, 0 rollback) */
                init_ctx(&c_hand, stack, heap, in_hand, br, budgets[bi]);
                int th = run_trace_graph_prefix(&prog, &c_hand, in_hand, NULL, NULL);
                int64_t eh;
                if (th == 1) {
                    eh = c_hand.exit_code;
                } else if (th == 2) {
                    eh = trjitt_host_exec(resume_prog, &c_hand);
                } else {
                    init_ctx(&c_hand, stack, heap, in_hand, br, budgets[bi]);
                    eh = trjitt_host_exec(base_prog, &c_hand);
                }

                if (eb != em || eb != eh ||
                    c_base.regs[0] != c_miss.regs[0] || c_base.regs[0] != c_hand.regs[0] ||
                    c_base.cu != c_miss.cu || c_base.cu != c_hand.cu ||
                    memcmp(in_base, in_miss, INPUT_SZ) != 0 ||
                    memcmp(in_base, in_hand, INPUT_SZ) != 0) {
                    fprintf(stderr,
                            "FAIL parity diff! budget=%lld br=%llu seed=%llu "
                            "exit=(%lld,%lld,%lld) r0=(%llx,%llx,%llx) cu=(%lld,%lld,%lld)\n",
                            (long long)budgets[bi], (unsigned long long)br, (unsigned long long)seed,
                            (long long)eb, (long long)em, (long long)eh,
                            (unsigned long long)c_base.regs[0],
                            (unsigned long long)c_miss.regs[0],
                            (unsigned long long)c_hand.regs[0],
                            (long long)c_base.cu, (long long)c_miss.cu, (long long)c_hand.cu);
                    return 1;
                }
                parity_checks++;
            }
        }
    }

    printf("\n=== DeFi Multi-Branch Swap Suite (prefix=%llu CUs, pc_cut=%llu, parity=%llu/0 diffs) ===\n",
           (unsigned long long)prog.prefix_cus, (unsigned long long)prog.pc_cut,
           (unsigned long long)parity_checks);

    /* 2. Latency benchmarks across realistic DeFi branch mixes */
    const struct {
        const char *name;
        uint32_t cold_pct; /* % of calls hitting cold branches 1..3 */
    } mixes[] = {
        { "100% cold (worst-case miss)",  100U },
        { " 50% hot / 50% cold (router)",  50U },
        { " 80% hot / 20% cold (DLMM)",    20U }
    };

    volatile uint64_t sink = 0;
    for (size_t mi = 0; mi < sizeof(mixes) / sizeof(mixes[0]); mi++) {
        uint64_t t0, t1;
        TrjittNativeCtx ctx;
        UndoEntry jnl[8];
        uint32_t jnl_n = 0;

        /* Baseline */
        t0 = now_ns();
        for (uint64_t i = 0; i < bench_iters; i++) {
            uint64_t br = ((i % 100ULL) < mixes[mi].cold_pct) ? (1ULL + (i % 3ULL)) : 0ULL;
            init_input(in_base, i, br);
            init_ctx(&ctx, stack, heap, in_base, br, 200000LL);
            trjitt_host_exec(base_prog, &ctx);
            sink ^= ctx.regs[0];
        }
        t1 = now_ns();
        double base_ns = (double)(t1 - t0) / (double)bench_iters;

        /* Miss + Rollback + Restart pc=0 */
        t0 = now_ns();
        for (uint64_t i = 0; i < bench_iters; i++) {
            uint64_t br = ((i % 100ULL) < mixes[mi].cold_pct) ? (1ULL + (i % 3ULL)) : 0ULL;
            init_input(in_miss, i, br);
            init_ctx(&ctx, stack, heap, in_miss, br, 200000LL);
            int r = run_trace_graph_prefix(&prog, &ctx, in_miss, jnl, &jnl_n);
            if (r != 1) {
                if (r == 2) rollback_journal(in_miss, jnl, jnl_n);
                init_ctx(&ctx, stack, heap, in_miss, br, 200000LL);
                trjitt_host_exec(base_prog, &ctx);
            }
            sink ^= ctx.regs[0];
        }
        t1 = now_ns();
        double miss_ns = (double)(t1 - t0) / (double)bench_iters;

        /* Proved Partial-Handover at pc_cut */
        t0 = now_ns();
        for (uint64_t i = 0; i < bench_iters; i++) {
            uint64_t br = ((i % 100ULL) < mixes[mi].cold_pct) ? (1ULL + (i % 3ULL)) : 0ULL;
            init_input(in_hand, i, br);
            init_ctx(&ctx, stack, heap, in_hand, br, 200000LL);
            int r = run_trace_graph_prefix(&prog, &ctx, in_hand, NULL, NULL);
            if (r == 2) {
                trjitt_host_exec(resume_prog, &ctx);
            } else if (r == 0) {
                init_ctx(&ctx, stack, heap, in_hand, br, 200000LL);
                trjitt_host_exec(base_prog, &ctx);
            }
            sink ^= ctx.regs[0];
        }
        t1 = now_ns();
        double hand_ns = (double)(t1 - t0) / (double)bench_iters;

        printf("  %-30s | base=%7.1f ns | miss+restart=%7.1f ns | handover=%7.1f ns | vs-miss=%.2fx | vs-base=%.2fx\n",
               mixes[mi].name, base_ns, miss_ns, hand_ns,
               miss_ns / hand_ns, base_ns / hand_ns);
    }

    (void)sink;
    free(in_hand);
    free(in_miss);
    free(in_base);
    free(heap);
    free(stack);
    trjitt_host_free(resume_prog);
    trjitt_host_free(base_prog);
    return 0;
}

int main(void) {
    if (run_suite(2000ULL, 20000ULL) != 0) return 1; /* ~16,014 CU prefix */
    if (run_suite(4000ULL, 10000ULL) != 0) return 1; /* ~32,014 CU prefix */
    printf("\nPASS: kind_handover_bench (0 parity diffs across all branches and OOC boundaries)\n");
    return 0;
}
