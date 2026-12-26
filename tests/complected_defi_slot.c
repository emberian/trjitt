/* SPDX-License-Identifier: Apache-2.0 */
/*
 * tests/complected_defi_slot.c
 *
 * Deterministic "Complected DeFi Slot" conformance gate and cold/warm latency
 * benchmark suite (512-1,024 calls per slot, default 768 calls):
 *
 *   (a) Multi-hop & single-hop CPMM / CLMM / DLMM swaps with Zipf pool
 *       contention across 16 shared pools (>= 8 swaps on hot pools), exercising
 *       batch FissionCut reduction (`TrjittFissionBatch`) and proved whole-tx
 *       + sub-call traces (`TrjittPathStore`, `trjitt_path_run_write`,
 *       `trjitt_path_run_call`);
 *   (b) SPL Token & Token-2022 transfer-with-fee inner CPI calls
 *       (`sol_invoke_signed_c`);
 *   (c) Multi-branch DLMM router calls where ~35% (within 20-50%) hit
 *       unrecorded cold tick-crossing, dynamic-fee, and slippage-clamp branches,
 *       exercising proved `KindHandover` mid-execution continuation at
 *       `entry_pc = pc_cut` against monolithic `Quick` and `Full` native JIT;
 *   (d) Reader-bot `u128` (`r0:r1`) price-oracle probe calls (with internal
 *       `.callImm` helper) and zero-copy fast-miss pre-guard rejection
 *       (`< 1 us` per miss).
 *
 * Every call in the slot is checked for 100% byte-for-byte account memory,
 * `r0` (plus `r1` on `u128` probes), `exit_code` / `TrjittSimErr`, and
 * remaining-CU parity against the reference sBPF interpreter (itself verified
 * against formal Lean `TRJITT_HOST_FLAG_EXEC_SEMANTICS`).
 */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#define now_ns sim_util_now_ns
#include "sim_test_util.h"
#undef now_ns

#include "../sim/pool_fission_internal.h"
#include "lean_svm_jit.h"
#include "trjitt_host.h"

#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static inline uint64_t mono_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* Deterministic SplitMix64 PRNG */
static uint64_t splitmix64(uint64_t *state) {
    uint64_t z = (*state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

/* ============================================================================
 * sBPF v3 Assembler Helpers
 * ============================================================================ */

enum {
    OP_ADD64_IMM  = 0x07,
    OP_ADD64_REG  = 0x0F,
    OP_SUB64_IMM  = 0x17,
    OP_SUB64_REG  = 0x1F,
    OP_MUL64_IMM  = 0x27,
    OP_MUL64_REG  = 0x2F,
    OP_DIV64_IMM  = 0x37,
    OP_DIV64_REG  = 0x3F,
    OP_OR64_IMM   = 0x47,
    OP_OR64_REG   = 0x4F,
    OP_AND64_IMM  = 0x57,
    OP_AND64_REG  = 0x5F,
    OP_LSH64_IMM  = 0x67,
    OP_LSH64_REG  = 0x6F,
    OP_RSH64_IMM  = 0x77,
    OP_RSH64_REG  = 0x7F,
    OP_MOD64_IMM  = 0x97,
    OP_MOD64_REG  = 0x9F,
    OP_XOR64_IMM  = 0xA7,
    OP_XOR64_REG  = 0xAF,
    OP_MOV64_IMM  = 0xB7,
    OP_MOV64_REG  = 0xBF,
    OP_ARSH64_IMM = 0xC7,

    OP_LDXW       = 0x61,
    OP_LDXH       = 0x69,
    OP_LDXB       = 0x71,
    OP_LDXDW      = 0x79,
    OP_STXB       = 0x73,
    OP_STXH       = 0x6B,
    OP_STXW       = 0x63,
    OP_STXDW      = 0x7B,
    OP_LDDW       = 0x18,

    OP_JA         = 0x05,
    OP_JEQ_IMM    = 0x15,
    OP_JEQ_REG    = 0x1D,
    OP_JGT_IMM    = 0x25,
    OP_JGT_REG    = 0x2D,
    OP_JGE_IMM    = 0x35,
    OP_JGE_REG    = 0x3D,
    OP_JNE_IMM    = 0x55,
    OP_JNE_REG    = 0x5D,
    OP_JLT_IMM    = 0xA5,
    OP_JLT_REG    = 0xAD,
    OP_JLE_IMM    = 0xB5,
    OP_JLE_REG    = 0xBD,

    OP_CALL       = 0x85,
    OP_EXIT       = 0x95
};

#define SYS_INVOKE_SIGNED_C 0xa22b9c85U

#define MAX_ASM_INSNS 2048U

typedef struct SbpfAsm {
    uint64_t insns[MAX_ASM_INSNS];
    uint32_t n;
} SbpfAsm;

static inline uint64_t pack_insn(uint8_t op, uint8_t dst, uint8_t src, int16_t off, int32_t imm) {
    uint64_t w = (uint64_t)op;
    w |= ((uint64_t)(dst & 0x0FU)) << 8;
    w |= ((uint64_t)(src & 0x0FU)) << 12;
    w |= ((uint64_t)(uint16_t)off) << 16;
    w |= ((uint64_t)(uint32_t)imm) << 32;
    return w;
}

static uint32_t emit_i(SbpfAsm *a, uint8_t op, uint8_t dst, uint8_t src, int16_t off, int32_t imm) {
    assert(a->n < MAX_ASM_INSNS);
    uint32_t at = a->n;
    a->insns[a->n++] = pack_insn(op, dst, src, off, imm);
    return at;
}

static void emit_li64(SbpfAsm *a, uint8_t dst, uint64_t val) {
    uint32_t hi = (uint32_t)(val >> 32);
    uint32_t lo = (uint32_t)val;
    if (hi == 0U && (lo & 0x80000000U) == 0U) {
        emit_i(a, OP_MOV64_IMM, dst, 0, 0, (int32_t)lo);
        return;
    }
    /* Zero-extended 64-bit immediate load without LDDW wide-slot ambiguity in v3:
     * dst = (hi << 32) | ((lo >> 16) << 16) | (lo & 0xFFFF) */
    emit_i(a, OP_MOV64_IMM, dst, 0, 0, (int32_t)(hi >> 16));
    emit_i(a, OP_LSH64_IMM, dst, 0, 0, 16);
    emit_i(a, OP_OR64_IMM,  dst, 0, 0, (int32_t)(hi & 0xFFFFU));
    emit_i(a, OP_LSH64_IMM, dst, 0, 0, 16);
    emit_i(a, OP_OR64_IMM,  dst, 0, 0, (int32_t)((lo >> 16) & 0xFFFFU));
    emit_i(a, OP_LSH64_IMM, dst, 0, 0, 16);
    emit_i(a, OP_OR64_IMM,  dst, 0, 0, (int32_t)(lo & 0xFFFFU));
}

static void patch_rel(SbpfAsm *a, uint32_t branch_pc, uint32_t target_pc) {
    int64_t d = (int64_t)target_pc - (int64_t)(branch_pc + 1U);
    assert(d >= -32768 && d <= 32767);
    uint64_t w = a->insns[branch_pc] & ~(((uint64_t)0xFFFFULL) << 16);
    w |= ((uint64_t)(uint16_t)(int16_t)d) << 16;
    a->insns[branch_pc] = w;
}

/* ============================================================================
 * Bit-Exact sBPF v3 Reference Interpreter (`TrjittNativeCtx` + `TrjittSimExecHooks`)
 * ============================================================================ */

static uint8_t *ref_translate_va(TrjittNativeCtx *c, uint64_t va, uint32_t len, int is_write,
                                 uint32_t *stack_hi, uint32_t *heap_hi) {
    if (va >= 0x200000000ULL && va < 0x300000000ULL) {
        uint64_t off = va - 0x200000000ULL;
        uint64_t lim = is_write ? c->stack_wlen : c->stack_len;
        uint8_t *ptr = is_write ? c->stack_wptr : c->stack_ptr;
        if (!ptr || off > lim || (uint64_t)len > lim - off) return NULL;
        if (is_write && stack_hi && off + len > *stack_hi) *stack_hi = (uint32_t)(off + len);
        return ptr + off;
    }
    if (va >= 0x300000000ULL && va < 0x400000000ULL) {
        uint64_t off = va - 0x300000000ULL;
        uint64_t lim = is_write ? c->heap_wlen : c->heap_len;
        uint8_t *ptr = is_write ? c->heap_wptr : c->heap_ptr;
        if (!ptr || off > lim || (uint64_t)len > lim - off) return NULL;
        if (is_write && heap_hi && off + len > *heap_hi) *heap_hi = (uint32_t)(off + len);
        return ptr + off;
    }
    if (!is_write && c->rodata_ptr && va >= c->rodata_vaddr &&
        va - c->rodata_vaddr <= c->rodata_len && (uint64_t)len <= c->rodata_len - (va - c->rodata_vaddr)) {
        return c->rodata_ptr + (va - c->rodata_vaddr);
    }
    if (va >= 0x400000000ULL) {
        uint64_t off = va - 0x400000000ULL;
        uint64_t lim = is_write ? c->input_wlen : c->input_len;
        uint8_t *ptr = is_write ? c->input_wptr : c->input_ptr;
        if (ptr && off <= lim && (uint64_t)len <= lim - off) return ptr + off;
        if (c->ext_regions_ptr && c->ext_regions_count > 0U) {
            for (uint64_t i = 0ULL; i < c->ext_regions_count; i++) {
                const TrjittExtRegion *er = &c->ext_regions_ptr[i];
                if (va >= er->vm_addr && va - er->vm_addr <= er->len &&
                    (uint64_t)len <= er->len - (va - er->vm_addr)) {
                    if (is_write && (er->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) != TRJITT_EXT_REGION_WRITABLE)
                        return NULL;
                    return er->host_ptr + (va - er->vm_addr);
                }
            }
        }
    }
    return NULL;
}

static void ref_sbpf_exec(const uint64_t *insns, uint32_t n_slots, TrjittNativeCtx *c,
                          uint32_t *stack_dirty, uint32_t *heap_dirty) {
    typedef struct RefFrame {
        uint64_t saved[4];
        uint64_t r10;
        uint32_t ret_pc;
    } RefFrame;

    RefFrame frames[64];
    uint32_t depth = 1U;
    uint32_t pc = 0U;
    uint64_t *r = c->regs;

    c->exit_code = TRJITT_HOST_EXIT_OK;
    c->fault_kind = TRJITT_FAULT_NONE;

    for (;;) {
        if (pc >= n_slots) {
            c->halt_pc = pc;
            c->exit_code = TRJITT_HOST_EXIT_OVERRUN;
            return;
        }
        if (c->cu <= 0) {
            c->cu = 0;
            c->halt_pc = pc;
            c->exit_code = TRJITT_HOST_EXIT_OOC;
            return;
        }
        c->cu -= 1;

        uint64_t w = insns[pc];
        uint8_t  op  = (uint8_t)(w & 0xFFU);
        uint8_t  dst = (uint8_t)((w >> 8) & 0x0FU);
        uint8_t  src = (uint8_t)((w >> 12) & 0x0FU);
        int16_t  off = (int16_t)((w >> 16) & 0xFFFFU);
        int32_t  imm = (int32_t)(w >> 32);
        uint64_t s64 = (op & 0x08U) ? r[src] : (uint64_t)(int64_t)imm;

        switch (op) {
            case OP_ADD64_IMM: case OP_ADD64_REG: r[dst] += s64; pc++; break;
            case OP_SUB64_IMM: case OP_SUB64_REG: r[dst] -= s64; pc++; break;
            case OP_MUL64_IMM: case OP_MUL64_REG: r[dst] *= s64; pc++; break;
            case OP_DIV64_IMM: case OP_DIV64_REG:
                if (s64 == 0ULL) {
                    c->halt_pc = pc;
                    c->fault_kind = TRJITT_FAULT_DIV_BY_ZERO;
                    c->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                    return;
                }
                r[dst] /= s64;
                pc++;
                break;
            case OP_MOD64_IMM: case OP_MOD64_REG:
                if (s64 == 0ULL) {
                    c->halt_pc = pc;
                    c->fault_kind = TRJITT_FAULT_DIV_BY_ZERO;
                    c->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                    return;
                }
                r[dst] %= s64;
                pc++;
                break;
            case OP_OR64_IMM:   case OP_OR64_REG:  r[dst] |= s64; pc++; break;
            case OP_AND64_IMM:  case OP_AND64_REG: r[dst] &= s64; pc++; break;
            case OP_XOR64_IMM:  case OP_XOR64_REG: r[dst] ^= s64; pc++; break;
            case OP_MOV64_IMM:  case OP_MOV64_REG: r[dst] = s64;  pc++; break;
            case OP_LSH64_IMM:  case OP_LSH64_REG: r[dst] <<= (s64 & 63ULL); pc++; break;
            case OP_RSH64_IMM:  case OP_RSH64_REG: r[dst] >>= (s64 & 63ULL); pc++; break;
            case OP_ARSH64_IMM: r[dst] = (uint64_t)((int64_t)r[dst] >> (s64 & 63ULL)); pc++; break;

            case OP_LDDW: {
                if (pc + 1U >= n_slots) {
                    c->halt_pc = pc;
                    c->exit_code = TRJITT_HOST_EXIT_OVERRUN;
                    return;
                }
                uint64_t lo = (uint32_t)imm;
                uint64_t hi = insns[pc + 1U] >> 32;
                r[dst] = lo | (hi << 32);
                pc += 2U;
                break;
            }

            case OP_LDXB: case OP_LDXH: case OP_LDXW: case OP_LDXDW: {
                uint32_t sz = (op == OP_LDXB) ? 1U : (op == OP_LDXH) ? 2U : (op == OP_LDXW) ? 4U : 8U;
                uint64_t va = r[src] + (uint64_t)(int64_t)off;
                uint8_t *p = ref_translate_va(c, va, sz, 0, stack_dirty, heap_dirty);
                if (!p) {
                    c->halt_pc = pc;
                    c->fault_vaddr = va;
                    c->fault_len = sz;
                    c->fault_kind = TRJITT_FAULT_LOAD_AV;
                    c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                    return;
                }
                uint64_t val = 0ULL;
                memcpy(&val, p, sz);
                r[dst] = val;
                pc++;
                break;
            }

            case OP_STXB: case OP_STXH: case OP_STXW: case OP_STXDW: {
                uint32_t sz = (op == OP_STXB) ? 1U : (op == OP_STXH) ? 2U : (op == OP_STXW) ? 4U : 8U;
                uint64_t va = r[dst] + (uint64_t)(int64_t)off;
                uint8_t *p = ref_translate_va(c, va, sz, 1, stack_dirty, heap_dirty);
                if (!p) {
                    c->halt_pc = pc;
                    c->fault_vaddr = va;
                    c->fault_len = sz;
                    c->fault_kind = TRJITT_FAULT_STORE_AV;
                    c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
                    return;
                }
                uint64_t val = r[src];
                memcpy(p, &val, sz);
                pc++;
                break;
            }

            case OP_JA:      pc = (uint32_t)((int32_t)(pc + 1U) + (int32_t)off); break;
            case OP_JEQ_IMM: case OP_JEQ_REG: pc = (r[dst] == s64) ? (uint32_t)((int32_t)(pc + 1U) + off) : (pc + 1U); break;
            case OP_JNE_IMM: case OP_JNE_REG: pc = (r[dst] != s64) ? (uint32_t)((int32_t)(pc + 1U) + off) : (pc + 1U); break;
            case OP_JGT_IMM: case OP_JGT_REG: pc = (r[dst] >  s64) ? (uint32_t)((int32_t)(pc + 1U) + off) : (pc + 1U); break;
            case OP_JGE_IMM: case OP_JGE_REG: pc = (r[dst] >= s64) ? (uint32_t)((int32_t)(pc + 1U) + off) : (pc + 1U); break;
            case OP_JLT_IMM: case OP_JLT_REG: pc = (r[dst] <  s64) ? (uint32_t)((int32_t)(pc + 1U) + off) : (pc + 1U); break;
            case OP_JLE_IMM: case OP_JLE_REG: pc = (r[dst] <= s64) ? (uint32_t)((int32_t)(pc + 1U) + off) : (pc + 1U); break;

            case OP_CALL: {
                if (src == 1U) {
                    if (depth >= 64U) {
                        c->halt_pc = pc;
                        c->exit_code = TRJITT_HOST_EXIT_CALL_DEPTH;
                        return;
                    }
                    RefFrame *fr = &frames[depth - 1U];
                    fr->saved[0] = r[6];
                    fr->saved[1] = r[7];
                    fr->saved[2] = r[8];
                    fr->saved[3] = r[9];
                    fr->r10      = r[10];
                    fr->ret_pc   = pc + 1U;
                    depth++;
                    r[10] += 4096ULL;
                    if (stack_dirty) {
                        uint64_t need = (r[10] - 0x200000000ULL);
                        if (need > *stack_dirty) *stack_dirty = (uint32_t)need;
                    }
                    pc = (uint32_t)((int64_t)(pc + 1U) + (int64_t)imm);
                } else {
                    if (!c->syscall_trampoline) {
                        c->halt_pc = pc;
                        c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
                        return;
                    }
                    c->syscall_id = (uint32_t)imm;
                    c->halt_pc = pc;
                    (void)c->syscall_trampoline(c);
                    if (c->exit_code != TRJITT_HOST_EXIT_OK) {
                        c->halt_pc = pc;
                        return;
                    }
                    pc++;
                }
                break;
            }

            case OP_EXIT: {
                if (depth > 1U) {
                    depth--;
                    RefFrame *fr = &frames[depth - 1U];
                    r[6]  = fr->saved[0];
                    r[7]  = fr->saved[1];
                    r[8]  = fr->saved[2];
                    r[9]  = fr->saved[3];
                    r[10] = fr->r10;
                    pc    = fr->ret_pc;
                } else {
                    c->halt_pc = pc;
                    c->exit_code = TRJITT_HOST_EXIT_OK;
                    return;
                }
                break;
            }

            default:
                c->halt_pc = pc;
                c->fault_kind = TRJITT_FAULT_UNSUPPORTED_INSN;
                c->exit_code = TRJITT_HOST_EXIT_INVALID_CALL;
                return;
        }
    }
}

typedef struct RefHookStats {
    uint64_t frames_executed;
} RefHookStats;

static int ref_sim_frame_hook(void *user, TrjittSimFrameInfo *frame) {
    RefHookStats *st = (RefHookStats *)user;
    if (!frame || !frame->image || !frame->ctx) return -1;
    uint64_t elf_len = 0ULL;
    const uint8_t *sha = NULL;
    const uint8_t *elf = trjitt_sim_program_elf(frame->image, &elf_len, &sha);
    if (!elf || elf_len < 120ULL) return -1;
    LeanSvmElfInfo info;
    if (lean_svm_jit_parse_elf(elf, elf_len, &info) != 0 || (info.text_len & 7ULL) != 0ULL) return -1;
    uint64_t insns[MAX_ASM_INSNS];
    uint32_t n_slots = (uint32_t)(info.text_len >> 3);
    assert(n_slots <= MAX_ASM_INSNS);
    memcpy(insns, elf + info.text_off, (size_t)info.text_len);

    uint32_t s_dirty = 4096U, h_dirty = 0U;
    ref_sbpf_exec(insns, n_slots, frame->ctx, &s_dirty, &h_dirty);
    frame->stack_dirty = s_dirty;
    frame->heap_dirty  = h_dirty;
    if (st) st->frames_executed++;
    return 0;
}

/* ============================================================================
 * Domain Layouts & Real sBPF v3 DeFi Programs
 * ============================================================================ */

/* Account sizes */
#define MINT_BYTES  88U
#define TOKEN_BYTES 168U
#define POOL_BYTES  256U
#define DLMM_BYTES  256U
#define PROBE_BYTES 128U

/* Instruction discriminators */
#define DISC_SPL_TRANSFER     0x544F4B3230323201ULL
#define DISC_T22_TRANSFER_FEE 0x544F4B3230323202ULL
#define DISC_SWAP_1HOP        0x414D4D5357415031ULL
#define DISC_SWAP_2HOP        0x414D4D5357415032ULL
#define DISC_READER_PROBE     0x51554F5445553132ULL
#define POOL_MAGIC            0x504F4F4C56330001ULL

/* Custom DeFi error codes */
#define ERR_BAD_DISC       0x1001U
#define ERR_UNINIT         0x1002U
#define ERR_OWNER_MINT     0x1003U
#define ERR_INSUFF_FUNDS   0x1004U
#define ERR_SLIPPAGE       0x1771U
#define ERR_DLMM_SLIPPAGE  0x1772U

/*
 * Program 1: SPL Token & Token-2022 Transfer / TransferChecked-With-Fee
 * Accounts:
 *   0: authority (0 B, signer)
 *   1: src_token (168 B, writable)
 *   2: dst_token (168 B, writable)
 *   3: mint      (88 B, read-only)
 * Ix data (24 B):
 *   +0:  u64 disc (DISC_SPL_TRANSFER | DISC_T22_TRANSFER_FEE)
 *   +8:  u64 amount
 *   +16: u64 expected_decimals
 */
static void build_token2022_prog(SbpfAsm *a) {
    static const uint64_t lens[4] = { 0ULL, TOKEN_BYTES, TOKEN_BYTES, MINT_BYTES };
    const uint64_t auth_key = acct_va(lens, 0U) + 8ULL;
    const uint64_t src_data = acct_va(lens, 1U) + A_DATA;
    const uint64_t dst_data = acct_va(lens, 2U) + A_DATA;
    const uint64_t mint_hdr = acct_va(lens, 3U);
    const uint64_t mint_key = mint_hdr + 8ULL;
    const uint64_t mint_dat = mint_hdr + A_DATA;

    memset(a, 0, sizeof(*a));
    /* r6 = ix_data (r2), r7 = src_data, r8 = dst_data, r9 = mint_dat */
    emit_i(a, OP_MOV64_REG, 6, 2, 0, 0);
    emit_li64(a, 7, src_data);
    emit_li64(a, 8, dst_data);
    emit_li64(a, 9, mint_dat);

    /* Validate discriminator */
    emit_i(a, OP_LDXDW, 3, 6, 0, 0);
    emit_li64(a, 4, DISC_SPL_TRANSFER);
    uint32_t j_is_spl = emit_i(a, OP_JEQ_REG, 3, 4, 0, 0);
    emit_li64(a, 4, DISC_T22_TRANSFER_FEE);
    uint32_t j_is_t22 = emit_i(a, OP_JEQ_REG, 3, 4, 0, 0);
    emit_i(a, OP_MOV64_IMM, 0, 0, 0, (int32_t)ERR_BAD_DISC);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    uint32_t pc_checks = a->n;
    patch_rel(a, j_is_spl, pc_checks);
    patch_rel(a, j_is_t22, pc_checks);

    /* Check initialized flags & decimals */
    uint32_t bad_init[4];
    emit_i(a, OP_LDXB, 4, 7, 108, 0);
    bad_init[0] = emit_i(a, OP_JNE_IMM, 4, 0, 0, 1);
    emit_i(a, OP_LDXB, 4, 8, 108, 0);
    bad_init[1] = emit_i(a, OP_JNE_IMM, 4, 0, 0, 1);
    emit_i(a, OP_LDXB, 4, 9, 45, 0);
    bad_init[2] = emit_i(a, OP_JNE_IMM, 4, 0, 0, 1);
    emit_i(a, OP_LDXB, 4, 9, 44, 0);
    emit_i(a, OP_LDXDW, 5, 6, 16, 0);
    bad_init[3] = emit_i(a, OP_JNE_REG, 4, 5, 0, 0);

    /* Check src.owner == authority_key and src.mint == mint_key and dst.mint == mint_key */
    uint32_t bad_key[12];
    emit_li64(a, 1, auth_key);
    for (int w = 0; w < 4; w++) {
        emit_i(a, OP_LDXDW, 4, 7, (int16_t)(32 + 8 * w), 0);
        emit_i(a, OP_LDXDW, 5, 1, (int16_t)(8 * w), 0);
        bad_key[w] = emit_i(a, OP_JNE_REG, 4, 5, 0, 0);
    }
    emit_li64(a, 1, mint_key);
    for (int w = 0; w < 4; w++) {
        emit_i(a, OP_LDXDW, 4, 7, (int16_t)(8 * w), 0);
        emit_i(a, OP_LDXDW, 5, 1, (int16_t)(8 * w), 0);
        bad_key[4 + w] = emit_i(a, OP_JNE_REG, 4, 5, 0, 0);
        emit_i(a, OP_LDXDW, 4, 8, (int16_t)(8 * w), 0);
        bad_key[8 + w] = emit_i(a, OP_JNE_REG, 4, 5, 0, 0);
    }

    /* Balance check: src.amount >= ix.amount */
    emit_i(a, OP_LDXDW, 1, 6, 8, 0);   /* r1 = amount */
    emit_i(a, OP_LDXDW, 2, 7, 64, 0);  /* r2 = src.amount */
    uint32_t j_insuff = emit_i(a, OP_JLT_REG, 2, 1, 0, 0);

    /* Fee computation: if DISC_T22_TRANSFER_FEE, fee = min((amount * fee_bps) / 10000, max_fee) */
    emit_i(a, OP_MOV64_IMM, 4, 0, 0, 0); /* r4 = fee = 0 */
    emit_li64(a, 5, DISC_T22_TRANSFER_FEE);
    uint32_t j_no_fee = emit_i(a, OP_JNE_REG, 3, 5, 0, 0);
    emit_i(a, OP_LDXDW, 4, 9, 64, 0);    /* fee_bps */
    emit_i(a, OP_MUL64_REG, 4, 1, 0, 0);
    emit_i(a, OP_DIV64_IMM, 4, 0, 0, 10000);
    emit_i(a, OP_LDXDW, 5, 9, 72, 0);    /* max_fee */
    uint32_t j_cap_ok = emit_i(a, OP_JLE_REG, 4, 5, 0, 0);
    emit_i(a, OP_MOV64_REG, 4, 5, 0, 0);
    patch_rel(a, j_cap_ok, a->n);
    /* Accumulate dst.withheld_fee (+160) */
    emit_i(a, OP_LDXDW, 5, 8, 160, 0);
    emit_i(a, OP_ADD64_REG, 5, 4, 0, 0);
    emit_i(a, OP_STXDW, 8, 5, 160, 0);
    patch_rel(a, j_no_fee, a->n);

    /* Commit balances: src.amount -= amount; dst.amount += (amount - fee) */
    emit_i(a, OP_SUB64_REG, 2, 1, 0, 0);
    emit_i(a, OP_STXDW, 7, 2, 64, 0);
    emit_i(a, OP_SUB64_REG, 1, 4, 0, 0);
    emit_i(a, OP_LDXDW, 5, 8, 64, 0);
    emit_i(a, OP_ADD64_REG, 5, 1, 0, 0);
    emit_i(a, OP_STXDW, 8, 5, 64, 0);
    emit_i(a, OP_MOV64_IMM, 0, 0, 0, 0);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    uint32_t pc_err_init = a->n;
    for (int i = 0; i < 4; i++) patch_rel(a, bad_init[i], pc_err_init);
    emit_i(a, OP_MOV64_IMM, 0, 0, 0, (int32_t)ERR_UNINIT);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    uint32_t pc_err_key = a->n;
    for (int i = 0; i < 12; i++) patch_rel(a, bad_key[i], pc_err_key);
    emit_i(a, OP_MOV64_IMM, 0, 0, 0, (int32_t)ERR_OWNER_MINT);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    patch_rel(a, j_insuff, a->n);
    emit_i(a, OP_MOV64_IMM, 0, 0, 0, (int32_t)ERR_INSUFF_FUNDS);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);
}

/* Helper: emit `sol_invoke_signed_c` CPI to `TOKEN_2022_PROG` at `heap_va` in `SbpfAsm`.
 * Assumes `amount_reg` (one of r6..r9) holds the u64 transfer amount! */
static void emit_token2022_cpi(SbpfAsm *a, uint64_t heap_va, const uint64_t *lens,
                               uint32_t prog_slot, uint32_t auth_slot, uint32_t src_slot,
                               uint32_t dst_slot, uint32_t mint_slot,
                               uint64_t disc, uint64_t decimals, uint8_t amount_reg) {
    /* SolInstruction (40 bytes at heap_va + 0):
     *   +0:  program_id_addr
     *   +8:  accounts_addr (heap_va + 48)
     *   +16: account_len (4)
     *   +24: data_addr (heap_va + 48 + 64 + 224 = heap_va + 336)
     *   +32: data_len (24)
     * SolAccountMeta[4] (4 * 16 = 64 bytes at heap_va + 48)
     * SolAccountInfo[4] (4 * 56 = 224 bytes at heap_va + 112)
     * ix_data (24 bytes at heap_va + 336) */
    const uint64_t metas_va = heap_va + 48ULL;
    const uint64_t infos_va = heap_va + 112ULL;
    const uint64_t data_va  = heap_va + 336ULL;
    const uint32_t slots[4] = { auth_slot, src_slot, dst_slot, mint_slot };
    const uint8_t  wr[4]    = { 1U, 1U, 1U, 0U };
    const uint8_t  sg[4]    = { 1U, 0U, 0U, 0U };

    emit_li64(a, 1, heap_va);
    emit_li64(a, 2, acct_va(lens, prog_slot) + 8ULL);
    emit_i(a, OP_STXDW, 1, 2, 0, 0);
    emit_li64(a, 2, metas_va);
    emit_i(a, OP_STXDW, 1, 2, 8, 0);
    emit_i(a, OP_MOV64_IMM, 2, 0, 0, 4);
    emit_i(a, OP_STXDW, 1, 2, 16, 0);
    emit_li64(a, 2, data_va);
    emit_i(a, OP_STXDW, 1, 2, 24, 0);
    emit_i(a, OP_MOV64_IMM, 2, 0, 0, 24);
    emit_i(a, OP_STXDW, 1, 2, 32, 0);

    for (uint32_t k = 0U; k < 4U; k++) {
        uint64_t h = acct_va(lens, slots[k]);
        int16_t m_off = (int16_t)(48U + 16U * k);
        int16_t i_off = (int16_t)(112U + 56U * k);

        /* SolAccountMeta */
        emit_li64(a, 2, h + 8ULL);
        emit_i(a, OP_STXDW, 1, 2, m_off, 0);
        emit_i(a, OP_MOV64_IMM, 2, 0, 0, (int32_t)((uint32_t)wr[k] | ((uint32_t)sg[k] << 8)));
        emit_i(a, OP_STXDW, 1, 2, (int16_t)(m_off + 8), 0);

        /* SolAccountInfo */
        emit_li64(a, 2, h + 8ULL);
        emit_i(a, OP_STXDW, 1, 2, i_off, 0);
        emit_li64(a, 2, h + A_LAMPORTS);
        emit_i(a, OP_STXDW, 1, 2, (int16_t)(i_off + 8), 0);
        emit_i(a, OP_MOV64_IMM, 2, 0, 0, (int32_t)lens[slots[k]]);
        emit_i(a, OP_STXDW, 1, 2, (int16_t)(i_off + 16), 0);
        emit_li64(a, 2, h + A_DATA);
        emit_i(a, OP_STXDW, 1, 2, (int16_t)(i_off + 24), 0);
        emit_li64(a, 2, h + A_OWNER);
        emit_i(a, OP_STXDW, 1, 2, (int16_t)(i_off + 32), 0);
        emit_i(a, OP_MOV64_IMM, 2, 0, 0, -1);
        emit_i(a, OP_STXDW, 1, 2, (int16_t)(i_off + 40), 0);
        emit_i(a, OP_MOV64_IMM, 2, 0, 0, (int32_t)((uint32_t)sg[k] | ((uint32_t)wr[k] << 8)));
        emit_i(a, OP_STXDW, 1, 2, (int16_t)(i_off + 48), 0);
    }

    /* CPI instruction data (24 B at heap_va + 336) */
    emit_li64(a, 2, disc);
    emit_i(a, OP_STXDW, 1, 2, 336, 0);
    emit_i(a, OP_STXDW, 1, amount_reg, 344, 0);
    emit_i(a, OP_MOV64_IMM, 2, 0, 0, (int32_t)decimals);
    emit_i(a, OP_STXDW, 1, 2, 352, 0);

    /* sol_invoke_signed_c(r1 = heap_va, r2 = infos_va, r3 = 4, r4 = 0, r5 = 0) */
    emit_li64(a, 2, infos_va);
    emit_i(a, OP_MOV64_IMM, 3, 0, 0, 4);
    emit_i(a, OP_MOV64_IMM, 4, 0, 0, 0);
    emit_i(a, OP_MOV64_IMM, 5, 0, 0, 0);
    emit_i(a, OP_CALL, 0, 0, 0, (int32_t)SYS_INVOKE_SIGNED_C);
}

/*
 * Program 2A: Single-Hop Contended CPMM/CLMM Swap + Inner Token-2022 Transfer-Fee CPI
 * Accounts (8):
 *   0: user          (0 B, writable signer)
 *   1: pool          (256 B, writable - Zipf shared pool)
 *   2: user_tok_in   (168 B, writable)
 *   3: vault_in      (168 B, writable - shared pool vault)
 *   4: user_tok_out  (168 B, writable)
 *   5: mint_in       (88 B, read-only)
 *   6: mint_out      (88 B, read-only)
 *   7: token2022_prg (0 B executable, read-only)
 * Ix data (24 B):
 *   +0:  u64 disc (DISC_SWAP_1HOP)
 *   +8:  u64 amount_in
 *   +16: u64 min_amount_out
 */
static void build_amm_1hop_prog(SbpfAsm *a) {
    static const uint64_t lens[8] = {
        0ULL, POOL_BYTES, TOKEN_BYTES, TOKEN_BYTES, TOKEN_BYTES, MINT_BYTES, MINT_BYTES, 0ULL
    };
    const uint64_t pool_va    = acct_va(lens, 1U) + A_DATA;
    const uint64_t vault_va   = acct_va(lens, 3U) + A_DATA;
    const uint64_t user_out   = acct_va(lens, 4U) + A_DATA;
    const uint64_t heap_va    = 0x300000000ULL;

    memset(a, 0, sizeof(*a));
    /* r6 = ix_data, r7 = pool_va */
    emit_i(a, OP_MOV64_REG, 6, 2, 0, 0);
    emit_li64(a, 7, pool_va);

    /* Guard 1: ix.disc == DISC_SWAP_1HOP */
    emit_i(a, OP_LDXDW, 3, 6, 0, 0);
    emit_li64(a, 4, DISC_SWAP_1HOP);
    uint32_t j_bad_disc = emit_i(a, OP_JNE_REG, 3, 4, 0, 0);

    /* Guard 2: pool.magic == POOL_MAGIC && pool.status == 1 && amount_in > 0 */
    emit_i(a, OP_LDXDW, 3, 7, 0, 0);
    emit_li64(a, 4, POOL_MAGIC);
    uint32_t j_bad_pool = emit_i(a, OP_JNE_REG, 3, 4, 0, 0);
    emit_i(a, OP_LDXDW, 3, 7, 8, 0);
    uint32_t j_inactive = emit_i(a, OP_JNE_IMM, 3, 0, 0, 1);
    emit_i(a, OP_LDXDW, 8, 6, 8, 0); /* r8 = amount_in */
    uint32_t j_zero_in  = emit_i(a, OP_JEQ_IMM, 8, 0, 0, 0);
    emit_i(a, OP_LDXDW, 9, 6, 16, 0); /* r9 = min_out */

    /* Record vault_in pre-balance on stack [r10 - 8] before Token-2022 CPI */
    emit_li64(a, 3, vault_va);
    emit_i(a, OP_LDXDW, 4, 3, 64, 0);
    emit_i(a, OP_STXDW, 10, 4, -8, 0);

    /* Inner CPI to Token-2022 Transfer-With-Fee (r8 = amount_in preserved across CPI!) */
    emit_token2022_cpi(a, heap_va, lens, 7U, 0U, 2U, 3U, 5U, DISC_T22_TRANSFER_FEE, 6ULL, 8U);

    /* Compute actual net tokens received by vault_in after Token-2022 transfer fee */
    emit_li64(a, 3, vault_va);
    emit_i(a, OP_LDXDW, 4, 3, 64, 0);
    emit_i(a, OP_LDXDW, 5, 10, -8, 0);
    emit_i(a, OP_SUB64_REG, 4, 5, 0, 0); /* r4 = received_in */

    /* Pool LP fee & constant-product quote:
     *   lp_fee   = (received_in * pool.fee_bps) / 10000
     *   eff_in   = received_in - lp_fee
     *   amt_out  = (reserve_y * eff_in) / (reserve_x + eff_in) */
    emit_i(a, OP_LDXDW, 1, 7, 32, 0); /* pool.fee_bps */
    emit_i(a, OP_MUL64_REG, 1, 4, 0, 0);
    emit_i(a, OP_DIV64_IMM, 1, 0, 0, 10000); /* r1 = lp_fee */
    emit_i(a, OP_MOV64_REG, 2, 4, 0, 0);
    emit_i(a, OP_SUB64_REG, 2, 1, 0, 0);     /* r2 = eff_in */

    emit_i(a, OP_LDXDW, 3, 7, 16, 0);        /* r3 = reserve_x */
    emit_i(a, OP_LDXDW, 5, 7, 24, 0);        /* r5 = reserve_y */
    emit_i(a, OP_ADD64_REG, 3, 2, 0, 0);     /* new_reserve_x = reserve_x + eff_in */
    emit_i(a, OP_MOV64_REG, 0, 5, 0, 0);
    emit_i(a, OP_MUL64_REG, 0, 2, 0, 0);
    emit_i(a, OP_DIV64_REG, 0, 3, 0, 0);     /* r0 = amt_out */

    /* Slippage guard: amt_out >= min_out */
    uint32_t j_slip = emit_i(a, OP_JLT_REG, 0, 9, 0, 0);

    /* Commit pool state: reserve_x (+16), reserve_y (+24), fee_accum (+40), volume (+48), swaps (+56) */
    emit_i(a, OP_SUB64_REG, 5, 0, 0, 0);
    emit_i(a, OP_STXDW, 7, 3, 16, 0);
    emit_i(a, OP_STXDW, 7, 5, 24, 0);
    emit_i(a, OP_LDXDW, 2, 7, 40, 0);
    emit_i(a, OP_ADD64_REG, 2, 1, 0, 0);
    emit_i(a, OP_STXDW, 7, 2, 40, 0);
    emit_i(a, OP_LDXDW, 2, 7, 48, 0);
    emit_i(a, OP_ADD64_REG, 2, 4, 0, 0);
    emit_i(a, OP_STXDW, 7, 2, 48, 0);
    emit_i(a, OP_LDXDW, 2, 7, 56, 0);
    emit_i(a, OP_ADD64_IMM, 2, 0, 0, 1);
    emit_i(a, OP_STXDW, 7, 2, 56, 0);
    emit_i(a, OP_STXDW, 7, 0, 64, 0);        /* pool.last_out (+64) */

    /* Credit user_tok_out (+64) and record user last_out (+152) */
    emit_li64(a, 3, user_out);
    emit_i(a, OP_LDXDW, 2, 3, 64, 0);
    emit_i(a, OP_ADD64_REG, 2, 0, 0, 0);
    emit_i(a, OP_STXDW, 3, 2, 64, 0);
    emit_i(a, OP_STXDW, 3, 0, 152, 0);

    emit_i(a, OP_MOV64_IMM, 0, 0, 0, 0);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    uint32_t pc_bad = a->n;
    patch_rel(a, j_bad_disc, pc_bad);
    patch_rel(a, j_bad_pool, pc_bad);
    patch_rel(a, j_inactive, pc_bad);
    patch_rel(a, j_zero_in,  pc_bad);
    emit_i(a, OP_MOV64_IMM, 0, 0, 0, (int32_t)ERR_BAD_DISC);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    patch_rel(a, j_slip, a->n);
    emit_i(a, OP_MOV64_IMM, 0, 0, 0, (int32_t)ERR_SLIPPAGE);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);
}

/*
 * Program 2B: Multi-Hop 2-Pool Router (`Pool A -> Pool B`) + TWO Inner Token-2022 CPIs
 * Accounts (11):
 *   0:  user          (0 B, writable signer)
 *   1:  pool_a        (256 B, writable - Hop 1 Zipf pool)
 *   2:  pool_b        (256 B, writable - Hop 2 Zipf pool)
 *   3:  user_tok_in   (168 B, writable)
 *   4:  vault_a_in    (168 B, writable - shared vault)
 *   5:  user_tok_mid  (168 B, writable - user intermediate routing account)
 *   6:  vault_b_in    (168 B, writable - shared vault)
 *   7:  user_tok_out  (168 B, writable)
 *   8:  mint_in       (88 B, read-only)
 *   9:  mint_mid      (88 B, read-only)
 *   10: token2022_prg (0 B executable, read-only)
 * Ix data (24 B):
 *   +0:  u64 disc (DISC_SWAP_2HOP)
 *   +8:  u64 amount_in
 *   +16: u64 min_final_out
 */
static void build_amm_2hop_prog(SbpfAsm *a) {
    static const uint64_t lens[11] = {
        0ULL, POOL_BYTES, POOL_BYTES,
        TOKEN_BYTES, TOKEN_BYTES, TOKEN_BYTES, TOKEN_BYTES, TOKEN_BYTES,
        MINT_BYTES, MINT_BYTES, 0ULL
    };
    const uint64_t pool_a_va  = acct_va(lens, 1U) + A_DATA;
    const uint64_t pool_b_va  = acct_va(lens, 2U) + A_DATA;
    const uint64_t vault_a_va = acct_va(lens, 4U) + A_DATA;
    const uint64_t user_out   = acct_va(lens, 7U) + A_DATA;
    const uint64_t heap_va    = 0x300000000ULL;

    memset(a, 0, sizeof(*a));
    emit_i(a, OP_MOV64_REG, 6, 2, 0, 0); /* r6 = ix_data */

    /* Validate discriminator & both pools */
    emit_i(a, OP_LDXDW, 3, 6, 0, 0);
    emit_li64(a, 4, DISC_SWAP_2HOP);
    uint32_t j_bad0 = emit_i(a, OP_JNE_REG, 3, 4, 0, 0);

    emit_li64(a, 7, pool_a_va);
    emit_i(a, OP_LDXDW, 3, 7, 0, 0);
    emit_li64(a, 4, POOL_MAGIC);
    uint32_t j_bad1 = emit_i(a, OP_JNE_REG, 3, 4, 0, 0);
    emit_i(a, OP_LDXDW, 3, 7, 8, 0);
    uint32_t j_bad2 = emit_i(a, OP_JNE_IMM, 3, 0, 0, 1);

    emit_li64(a, 8, pool_b_va);
    emit_i(a, OP_LDXDW, 3, 8, 0, 0);
    uint32_t j_bad3 = emit_i(a, OP_JNE_REG, 3, 4, 0, 0);
    emit_i(a, OP_LDXDW, 3, 8, 8, 0);
    uint32_t j_bad4 = emit_i(a, OP_JNE_IMM, 3, 0, 0, 1);

    emit_i(a, OP_LDXDW, 9, 6, 8, 0); /* r9 = amount_in */
    uint32_t j_bad5 = emit_i(a, OP_JEQ_IMM, 9, 0, 0, 0);
    emit_i(a, OP_LDXDW, 1, 6, 16, 0);
    emit_i(a, OP_STXDW, 10, 1, -16, 0); /* [r10 - 16] = min_final_out */

    /* Save vault_a pre-balance at [r10 - 8] */
    emit_li64(a, 3, vault_a_va);
    emit_i(a, OP_LDXDW, 4, 3, 64, 0);
    emit_i(a, OP_STXDW, 10, 4, -8, 0);

    /* Inner CPI #1: Token-2022 transfer-with-fee (user_tok_in -> vault_a_in) */
    emit_token2022_cpi(a, heap_va, lens, 10U, 0U, 3U, 4U, 8U, DISC_T22_TRANSFER_FEE, 6ULL, 9U);

    /* Hop 1 on Pool A */
    emit_li64(a, 3, vault_a_va);
    emit_i(a, OP_LDXDW, 4, 3, 64, 0);
    emit_i(a, OP_LDXDW, 5, 10, -8, 0);
    emit_i(a, OP_SUB64_REG, 4, 5, 0, 0); /* r4 = net_vault_a_in */

    emit_i(a, OP_LDXDW, 1, 7, 32, 0);    /* pool_a.fee_bps */
    emit_i(a, OP_MUL64_REG, 1, 4, 0, 0);
    emit_i(a, OP_DIV64_IMM, 1, 0, 0, 10000);
    emit_i(a, OP_MOV64_REG, 2, 4, 0, 0);
    emit_i(a, OP_SUB64_REG, 2, 1, 0, 0); /* r2 = eff_in_a */

    emit_i(a, OP_LDXDW, 3, 7, 16, 0);
    emit_i(a, OP_LDXDW, 5, 7, 24, 0);
    emit_i(a, OP_ADD64_REG, 3, 2, 0, 0);
    emit_i(a, OP_MOV64_REG, 9, 5, 0, 0);
    emit_i(a, OP_MUL64_REG, 9, 2, 0, 0);
    emit_i(a, OP_DIV64_REG, 9, 3, 0, 0); /* r9 = mid_out */
    uint32_t j_zero_mid = emit_i(a, OP_JEQ_IMM, 9, 0, 0, 0);

    emit_i(a, OP_SUB64_REG, 5, 9, 0, 0);
    emit_i(a, OP_STXDW, 7, 3, 16, 0);
    emit_i(a, OP_STXDW, 7, 5, 24, 0);
    emit_i(a, OP_LDXDW, 2, 7, 40, 0);
    emit_i(a, OP_ADD64_REG, 2, 1, 0, 0);
    emit_i(a, OP_STXDW, 7, 2, 40, 0);
    emit_i(a, OP_LDXDW, 2, 7, 48, 0);
    emit_i(a, OP_ADD64_REG, 2, 4, 0, 0);
    emit_i(a, OP_STXDW, 7, 2, 48, 0);
    emit_i(a, OP_LDXDW, 2, 7, 56, 0);
    emit_i(a, OP_ADD64_IMM, 2, 0, 0, 1);
    emit_i(a, OP_STXDW, 7, 2, 56, 0);
    emit_i(a, OP_STXDW, 7, 9, 64, 0);

    /* Inner CPI #2: SPL transfer (user_tok_mid -> vault_b_in) */
    emit_token2022_cpi(a, heap_va + 512ULL, lens, 10U, 0U, 5U, 6U, 9U, DISC_SPL_TRANSFER, 6ULL, 9U);

    /* Hop 2 on Pool B (r8 = pool_b_va, r9 = mid_out preserved across CPI!) */
    emit_i(a, OP_LDXDW, 1, 8, 32, 0);    /* pool_b.fee_bps */
    emit_i(a, OP_MUL64_REG, 1, 9, 0, 0);
    emit_i(a, OP_DIV64_IMM, 1, 0, 0, 10000);
    emit_i(a, OP_MOV64_REG, 2, 9, 0, 0);
    emit_i(a, OP_SUB64_REG, 2, 1, 0, 0); /* r2 = eff_in_b */

    emit_i(a, OP_LDXDW, 3, 8, 16, 0);
    emit_i(a, OP_LDXDW, 5, 8, 24, 0);
    emit_i(a, OP_ADD64_REG, 3, 2, 0, 0);
    emit_i(a, OP_MOV64_REG, 0, 5, 0, 0);
    emit_i(a, OP_MUL64_REG, 0, 2, 0, 0);
    emit_i(a, OP_DIV64_REG, 0, 3, 0, 0); /* r0 = final_out */

    emit_i(a, OP_LDXDW, 4, 10, -16, 0);  /* min_final_out */
    uint32_t j_slip = emit_i(a, OP_JLT_REG, 0, 4, 0, 0);

    emit_i(a, OP_SUB64_REG, 5, 0, 0, 0);
    emit_i(a, OP_STXDW, 8, 3, 16, 0);
    emit_i(a, OP_STXDW, 8, 5, 24, 0);
    emit_i(a, OP_LDXDW, 2, 8, 40, 0);
    emit_i(a, OP_ADD64_REG, 2, 1, 0, 0);
    emit_i(a, OP_STXDW, 8, 2, 40, 0);
    emit_i(a, OP_LDXDW, 2, 8, 48, 0);
    emit_i(a, OP_ADD64_REG, 2, 9, 0, 0);
    emit_i(a, OP_STXDW, 8, 2, 48, 0);
    emit_i(a, OP_LDXDW, 2, 8, 56, 0);
    emit_i(a, OP_ADD64_IMM, 2, 0, 0, 1);
    emit_i(a, OP_STXDW, 8, 2, 56, 0);
    emit_i(a, OP_STXDW, 8, 0, 64, 0);

    emit_li64(a, 3, user_out);
    emit_i(a, OP_LDXDW, 2, 3, 64, 0);
    emit_i(a, OP_ADD64_REG, 2, 0, 0, 0);
    emit_i(a, OP_STXDW, 3, 2, 64, 0);
    emit_i(a, OP_STXDW, 3, 0, 152, 0);

    emit_i(a, OP_MOV64_IMM, 0, 0, 0, 0);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    uint32_t pc_bad = a->n;
    patch_rel(a, j_bad0, pc_bad);
    patch_rel(a, j_bad1, pc_bad);
    patch_rel(a, j_bad2, pc_bad);
    patch_rel(a, j_bad3, pc_bad);
    patch_rel(a, j_bad4, pc_bad);
    patch_rel(a, j_bad5, pc_bad);
    emit_i(a, OP_MOV64_IMM, 0, 0, 0, (int32_t)ERR_BAD_DISC);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    uint32_t pc_slip = a->n;
    patch_rel(a, j_zero_mid, pc_slip);
    patch_rel(a, j_slip,     pc_slip);
    emit_i(a, OP_MOV64_IMM, 0, 0, 0, (int32_t)ERR_SLIPPAGE);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);
}

/*
 * Program 3: Multi-Branch DLMM Router with Cut-Point `pc_cut` for `KindHandover`
 *   - Shared bin-header / TWAP / fee staging prefix (`prefix_iters` iterations)
 *   - Branch 0 (65% hot): active-bin swap completion
 *   - Branch 1 (15% cold): multi-bin tick-crossing liquidity walk
 *   - Branch 2 (10% cold): volatility-surge dynamic fee recalculation
 *   - Branch 3 (10% cold): slippage-clamp guard (returns ERR_DLMM_SLIPPAGE when clamped)
 */
typedef struct DlmmHandoverProg {
    SbpfAsm  a;
    uint32_t pc_cut;
    uint64_t prefix_iters;
    uint64_t prefix_cus;
} DlmmHandoverProg;

static void build_dlmm_handover_prog(DlmmHandoverProg *p, uint64_t prefix_iters) {
    SbpfAsm *a = &p->a;
    memset(p, 0, sizeof(*p));
    p->prefix_iters = prefix_iters;

    /* Shared validation & bin-header staging prefix */
    emit_i(a, OP_LDXDW, 3, 1, 0x00, 0);  /* r3 = reserve_x */
    emit_i(a, OP_LDXDW, 4, 1, 0x08, 0);  /* r4 = reserve_y */
    emit_i(a, OP_LDXDW, 5, 1, 0x10, 0);  /* r5 = amount_in */
    emit_i(a, OP_LDXDW, 6, 1, 0x18, 0);  /* r6 = base_fee_bps */
    emit_i(a, OP_LDXDW, 7, 1, 0x20, 0);  /* r7 = active_bin_liq */
    emit_i(a, OP_MOV64_IMM, 8, 0, 0, (int32_t)prefix_iters);
    emit_i(a, OP_MOV64_REG, 9, 5, 0, 0); /* r9 = quote_acc */

    uint32_t loop_pc = a->n;
    emit_i(a, OP_ADD64_REG, 3, 6, 0, 0);
    emit_i(a, OP_XOR64_REG, 9, 3, 0, 0);
    emit_i(a, OP_ADD64_IMM, 9, 0, 0, 0x9E37);
    emit_i(a, OP_RSH64_IMM, 4, 0, 0, 1);
    emit_i(a, OP_ADD64_REG, 4, 9, 0, 0);
    emit_i(a, OP_XOR64_REG, 7, 4, 0, 0);
    emit_i(a, OP_SUB64_IMM, 8, 0, 0, 1);
    uint32_t j_loop = emit_i(a, OP_JNE_IMM, 8, 0, 0, 0);
    patch_rel(a, j_loop, loop_pc);

    /* Stage intermediate DLMM state in guest memory [r1 + 0x40..0x58] */
    emit_i(a, OP_ADD64_REG, 3, 5, 0, 0);
    emit_i(a, OP_SUB64_REG, 4, 6, 0, 0);
    emit_i(a, OP_STXDW, 1, 3, 0x40, 0);
    emit_i(a, OP_STXDW, 1, 4, 0x48, 0);
    emit_i(a, OP_STXDW, 1, 6, 0x50, 0);
    emit_i(a, OP_STXDW, 1, 9, 0x58, 0);

    /* Hot/cold guard on r2 (`branch_tag` loaded from [r1 + 0x38] into r2) */
    emit_i(a, OP_LDXDW, 2, 1, 0x38, 0);
    uint32_t j_cold = emit_i(a, OP_JNE_IMM, 2, 0, 0, 0);

    /* Hot active-bin path (branch == 0) */
    emit_i(a, OP_ADD64_REG, 9, 3, 0, 0);
    emit_i(a, OP_XOR64_REG, 9, 4, 0, 0);
    emit_i(a, OP_STXDW, 1, 9, 0x58, 0);
    emit_i(a, OP_MOV64_REG, 0, 9, 0, 0);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    /* Cut-point `pc_cut`: KindHandover resumes directly here! */
    p->pc_cut = a->n;
    patch_rel(a, j_cold, p->pc_cut);

    uint32_t j_b1 = emit_i(a, OP_JEQ_IMM, 2, 0, 0, 1);
    uint32_t j_b2 = emit_i(a, OP_JEQ_IMM, 2, 0, 0, 2);

    /* Branch 3: Cold slippage-clamp / dynamic guard */
    emit_i(a, OP_LDXDW, 8, 1, 0x30, 0); /* min_quote_guard */
    emit_i(a, OP_MOV64_IMM, 5, 0, 0, 28);
    uint32_t b3_loop = a->n;
    emit_i(a, OP_ADD64_REG, 8, 6, 0, 0);
    emit_i(a, OP_XOR64_REG, 8, 9, 0, 0);
    emit_i(a, OP_ADD64_IMM, 8, 0, 0, 0x517C);
    emit_i(a, OP_SUB64_IMM, 5, 0, 0, 1);
    uint32_t jb3 = emit_i(a, OP_JNE_IMM, 5, 0, 0, 0);
    patch_rel(a, jb3, b3_loop);
    emit_i(a, OP_STXDW, 1, 8, 0x30, 0);
    emit_i(a, OP_AND64_IMM, 8, 0, 0, 1);
    uint32_t j_clamp_ok = emit_i(a, OP_JEQ_IMM, 8, 0, 0, 0);
    emit_i(a, OP_MOV64_IMM, 0, 0, 0, (int32_t)ERR_DLMM_SLIPPAGE);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);
    patch_rel(a, j_clamp_ok, a->n);
    emit_i(a, OP_ADD64_REG, 9, 3, 0, 0);
    emit_i(a, OP_STXDW, 1, 9, 0x58, 0);
    emit_i(a, OP_MOV64_REG, 0, 9, 0, 0);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    /* Branch 1: Cold multi-bin tick-crossing liquidity walk */
    patch_rel(a, j_b1, a->n);
    emit_i(a, OP_MOV64_IMM, 5, 0, 0, 48);
    uint32_t b1_loop = a->n;
    emit_i(a, OP_ADD64_REG, 7, 4, 0, 0);
    emit_i(a, OP_RSH64_IMM, 7, 0, 0, 1);
    emit_i(a, OP_XOR64_REG, 9, 7, 0, 0);
    emit_i(a, OP_SUB64_IMM, 5, 0, 0, 1);
    uint32_t jb1 = emit_i(a, OP_JNE_IMM, 5, 0, 0, 0);
    patch_rel(a, jb1, b1_loop);
    emit_i(a, OP_STXDW, 1, 7, 0x20, 0);
    emit_i(a, OP_ADD64_REG, 9, 7, 0, 0);
    emit_i(a, OP_STXDW, 1, 9, 0x58, 0);
    emit_i(a, OP_MOV64_REG, 0, 9, 0, 0);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    /* Branch 2: Cold volatility-surge dynamic fee tier */
    patch_rel(a, j_b2, a->n);
    emit_i(a, OP_LDXDW, 8, 1, 0x28, 0);
    emit_i(a, OP_MOV64_IMM, 5, 0, 0, 36);
    uint32_t b2_loop = a->n;
    emit_i(a, OP_ADD64_REG, 8, 6, 0, 0);
    emit_i(a, OP_ADD64_REG, 9, 3, 0, 0);
    emit_i(a, OP_XOR64_REG, 8, 7, 0, 0);
    emit_i(a, OP_SUB64_IMM, 5, 0, 0, 1);
    uint32_t jb2 = emit_i(a, OP_JNE_IMM, 5, 0, 0, 0);
    patch_rel(a, jb2, b2_loop);
    emit_i(a, OP_STXDW, 1, 8, 0x28, 0);
    emit_i(a, OP_ADD64_REG, 9, 8, 0, 0);
    emit_i(a, OP_STXDW, 1, 9, 0x58, 0);
    emit_i(a, OP_MOV64_REG, 0, 9, 0, 0);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    /* 7 init + 8 * prefix_iters + 6 staging + 1 load + 1 branch = 15 + 8 * prefix_iters CUs */
    p->prefix_cus = 15ULL + 8ULL * prefix_iters;
}

/* Proved trace prefix evaluator for `DlmmHandoverProg`:
 *   returns 1 when hot branch 0 completed in trace;
 *   returns 2 when cut-point `pc_cut` reached with exact architectural state in `ctx`. */
static int eval_dlmm_trace_prefix(const DlmmHandoverProg *p, TrjittNativeCtx *ctx, uint8_t *input) {
    if (ctx->cu < (int64_t)(p->prefix_cus + 5ULL)) return 0;
    uint64_t r3 = rd64(input + 0x00);
    uint64_t r4 = rd64(input + 0x08);
    uint64_t r5 = rd64(input + 0x10);
    uint64_t r6 = rd64(input + 0x18);
    uint64_t r7 = rd64(input + 0x20);
    uint64_t r9 = r5;
    for (uint64_t it = 0ULL; it < p->prefix_iters; it++) {
        r3 += r6;
        r9 ^= r3;
        r9 += 0x9E37ULL;
        r4 >>= 1;
        r4 += r9;
        r7 ^= r4;
    }
    r3 += r5;
    r4 -= r6;
    wr64(input + 0x40, r3);
    wr64(input + 0x48, r4);
    wr64(input + 0x50, r6);
    wr64(input + 0x58, r9);

    uint64_t r2 = rd64(input + 0x38);
    if (r2 == 0ULL) {
        r9 += r3;
        r9 ^= r4;
        wr64(input + 0x58, r9);
        ctx->regs[0] = r9;
        ctx->cu -= (int64_t)(p->prefix_cus + 5ULL);
        ctx->exit_code = TRJITT_HOST_EXIT_OK;
        return 1;
    }
    ctx->regs[0]  = 0ULL;
    ctx->regs[1]  = 0x400000000ULL;
    ctx->regs[2]  = r2;
    ctx->regs[3]  = r3;
    ctx->regs[4]  = r4;
    ctx->regs[5]  = r5;
    ctx->regs[6]  = r6;
    ctx->regs[7]  = r7;
    ctx->regs[8]  = 0ULL;
    ctx->regs[9]  = r9;
    ctx->regs[10] = 0x200001000ULL;
    ctx->cu -= (int64_t)p->prefix_cus;
    return 2;
}

/*
 * Program 4: Reader-Bot `u128` (`r0:r1`) Mul-Quote Oracle Probe (with internal `.callImm`)
 * Input buffer (128 B at `r1 = 0x400000000`):
 *   +0x00: u64 disc (DISC_READER_PROBE)
 *   +0x08: u64 reserve_x
 *   +0x10: u64 reserve_y
 *   +0x18: u64 amount_in
 *   +0x20: u64 fee_bps
 *   +0x40: u64 out_quote_lo (written)
 *   +0x48: u64 out_quote_hi (written)
 * Returns full 128-bit quote in `r0` (low 64 bits) and `r1` (high 64 bits)!
 */
static void build_u128_probe_prog(SbpfAsm *a) {
    memset(a, 0, sizeof(*a));
    emit_i(a, OP_MOV64_REG, 6, 1, 0, 0); /* r6 = input base */
    emit_i(a, OP_LDXDW, 2, 6, 0x00, 0);
    emit_li64(a, 3, DISC_READER_PROBE);
    uint32_t j_bad = emit_i(a, OP_JNE_REG, 2, 3, 0, 0);

    emit_i(a, OP_LDXDW, 7, 6, 0x08, 0);  /* r7 = reserve_x */
    uint32_t j_div0 = emit_i(a, OP_JEQ_IMM, 7, 0, 0, 0);
    emit_i(a, OP_LDXDW, 1, 6, 0x10, 0);  /* r1 = reserve_y */
    emit_i(a, OP_LDXDW, 2, 6, 0x18, 0);  /* r2 = amount_in */
    emit_i(a, OP_LDXDW, 3, 6, 0x20, 0);  /* fee_bps */

    /* net_amount = amount_in - (amount_in * fee_bps) / 10000 */
    emit_i(a, OP_MOV64_REG, 4, 2, 0, 0);
    emit_i(a, OP_MUL64_REG, 4, 3, 0, 0);
    emit_i(a, OP_DIV64_IMM, 4, 0, 0, 10000);
    emit_i(a, OP_SUB64_REG, 2, 4, 0, 0);

    /* Internal `.callImm` (`src = 1`) to `mul64_to_u128(r1, r2) -> (r0=lo, r1=hi)` */
    uint32_t call_mul = emit_i(a, OP_CALL, 0, 1, 0, 0);

    /* Scale 128-bit product `(r0:r1)` by TWAP liquidity mix and store to [r6 + 0x40..0x48] */
    emit_i(a, OP_MOV64_REG, 8, 1, 0, 0); /* r8 = hi */
    emit_i(a, OP_MOV64_REG, 9, 0, 0, 0); /* r9 = lo */
    emit_i(a, OP_DIV64_REG, 9, 7, 0, 0); /* lo_div = lo / reserve_x */
    emit_i(a, OP_ADD64_REG, 9, 8, 0, 0);
    emit_i(a, OP_STXDW, 6, 9, 0x40, 0);
    emit_i(a, OP_STXDW, 6, 8, 0x48, 0);
    emit_i(a, OP_MOV64_REG, 0, 9, 0, 0); /* r0 = quote_lo */
    emit_i(a, OP_MOV64_REG, 1, 8, 0, 0); /* r1 = quote_hi */
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    uint32_t pc_err = a->n;
    patch_rel(a, j_bad,  pc_err);
    patch_rel(a, j_div0, pc_err);
    emit_i(a, OP_MOV64_IMM, 0, 0, 0, (int32_t)ERR_BAD_DISC);
    emit_i(a, OP_MOV64_IMM, 1, 0, 0, 0);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);

    /* Helper `mul64_to_u128(r1=a, r2=b) -> r0=lo, r1=hi` via 32-bit limbs */
    uint32_t fn_mul = a->n;
    a->insns[call_mul] = pack_insn(OP_CALL, 0, 1, 0, (int32_t)((int64_t)fn_mul - (int64_t)(call_mul + 1U)));
    /* Store exact low 64 bits `a * b` in callee stack frame `[r10 - 8]` */
    emit_i(a, OP_MOV64_REG, 0, 1, 0, 0);
    emit_i(a, OP_MUL64_REG, 0, 2, 0, 0);
    emit_i(a, OP_STXDW, 10, 0, -8, 0);

    emit_i(a, OP_MOV64_REG, 3, 1, 0, 0);
    emit_i(a, OP_LSH64_IMM, 3, 0, 0, 32);
    emit_i(a, OP_RSH64_IMM, 3, 0, 0, 32); /* r3 = a_lo */
    emit_i(a, OP_MOV64_REG, 4, 1, 0, 0);
    emit_i(a, OP_RSH64_IMM, 4, 0, 0, 32); /* r4 = a_hi */
    emit_i(a, OP_MOV64_REG, 5, 2, 0, 0);
    emit_i(a, OP_LSH64_IMM, 5, 0, 0, 32);
    emit_i(a, OP_RSH64_IMM, 5, 0, 0, 32); /* r5 = b_lo */
    emit_i(a, OP_MOV64_REG, 6, 2, 0, 0);
    emit_i(a, OP_RSH64_IMM, 6, 0, 0, 32); /* r6 = b_hi (callee-saved in v3 frame) */

    emit_i(a, OP_MOV64_REG, 0, 3, 0, 0);
    emit_i(a, OP_MUL64_REG, 0, 5, 0, 0);  /* p0 = a_lo * b_lo */
    emit_i(a, OP_MOV64_REG, 7, 3, 0, 0);
    emit_i(a, OP_MUL64_REG, 7, 6, 0, 0);  /* p1 = a_lo * b_hi */
    emit_i(a, OP_MOV64_REG, 8, 4, 0, 0);
    emit_i(a, OP_MUL64_REG, 8, 5, 0, 0);  /* p2 = a_hi * b_lo */
    emit_i(a, OP_MOV64_REG, 1, 4, 0, 0);
    emit_i(a, OP_MUL64_REG, 1, 6, 0, 0);  /* p3 = a_hi * b_hi */

    /* mid = (p0 >> 32) + (p1 & 0xFFFFFFFF) + (p2 & 0xFFFFFFFF) */
    emit_i(a, OP_MOV64_REG, 9, 0, 0, 0);
    emit_i(a, OP_RSH64_IMM, 9, 0, 0, 32);
    emit_i(a, OP_MOV64_REG, 2, 7, 0, 0);
    emit_i(a, OP_LSH64_IMM, 2, 0, 0, 32);
    emit_i(a, OP_RSH64_IMM, 2, 0, 0, 32);
    emit_i(a, OP_ADD64_REG, 9, 2, 0, 0);
    emit_i(a, OP_MOV64_REG, 2, 8, 0, 0);
    emit_i(a, OP_LSH64_IMM, 2, 0, 0, 32);
    emit_i(a, OP_RSH64_IMM, 2, 0, 0, 32);
    emit_i(a, OP_ADD64_REG, 9, 2, 0, 0);

    /* hi = p3 + (p1 >> 32) + (p2 >> 32) + (mid >> 32) */
    emit_i(a, OP_RSH64_IMM, 7, 0, 0, 32);
    emit_i(a, OP_RSH64_IMM, 8, 0, 0, 32);
    emit_i(a, OP_ADD64_REG, 1, 7, 0, 0);
    emit_i(a, OP_ADD64_REG, 1, 8, 0, 0);
    emit_i(a, OP_RSH64_IMM, 9, 0, 0, 32);
    emit_i(a, OP_ADD64_REG, 1, 9, 0, 0);

    emit_i(a, OP_LDXDW, 0, 10, -8, 0);
    emit_i(a, OP_EXIT, 0, 0, 0, 0);
}

/* The first difference between two results of one transaction, or NULL: error, units, and all of every requested account. */
static const char *sim_result_differs(const TrjittSimResult *want, const TrjittSimResult *got) {
    if (got->err.kind != want->err.kind) return "error";
    if (want->err.kind >= 10U && got->err.ix_index != want->err.ix_index) return "instruction of the error";
    if (want->err.kind == TRJITT_SIM_IX_ERR_CUSTOM && got->err.custom_code != want->err.custom_code) return "custom error";
    if (got->units_consumed != want->units_consumed) return "units";
    if (got->fee_lamports != want->fee_lamports) return "fee";
    if (got->post_account_count != want->post_account_count) return "number of accounts";
    for (uint32_t a = 0U; a < want->post_account_count; a++) {
        const TrjittSimAccountPost *w = &want->post_accounts[a], *g = &got->post_accounts[a];
        if (memcmp(g->pubkey, w->pubkey, 32U) != 0) return "account address";
        if (g->exists != w->exists || g->executable != w->executable) return "account flags";
        if (memcmp(g->owner, w->owner, 32U) != 0) return "account owner";
        if (g->lamports != w->lamports) return "lamports";
        if (g->rent_epoch != w->rent_epoch) return "rent epoch";
        if (g->data_len != w->data_len) return "data length";
        if (w->data_len != 0ULL && memcmp(g->data, w->data, (size_t)w->data_len) != 0) return "data";
    }
    return NULL;
}

/* `sim_result_differs` sees a change of any one field in any one account of `want`, which must have accounts with data. */
static int check_sim_result_differs(const TrjittSimResult *want) {
    static TrjittSimResult got;
    TrjittSimAccountPost post[8];
    uint32_t missed = 0U, with_data = 0U;
    assert(want->post_account_count > 0U && want->post_account_count <= 8U);
    for (uint32_t a = 0U; a < want->post_account_count; a++) {
        for (int field = 0; field < 11; field++) {
            memcpy(&got, want, sizeof(got));
            memcpy(post, want->post_accounts, want->post_account_count * sizeof(*post));
            got.post_accounts = post;
            uint8_t *data = NULL;
            int same = 0;
            switch (field) {
            case 0: same = 1; break;
            case 1: got.err.kind++; break;
            case 2: got.units_consumed++; break;
            case 3: got.post_account_count--; break;
            case 4: post[a].pubkey[31] ^= 1U; break;
            case 5: post[a].exists ^= 1U; break;
            case 6: post[a].executable ^= 1U; break;
            case 7: post[a].owner[0] ^= 1U; break;
            case 8: post[a].lamports++; break;
            case 9: post[a].data_len++; break;
            default:
                same = post[a].data_len == 0ULL;
                if (same) break;
                with_data++;
                data = (uint8_t *)malloc((size_t)post[a].data_len);
                assert(data != NULL);
                memcpy(data, post[a].data, (size_t)post[a].data_len);
                data[post[a].data_len - 1ULL] ^= 1U;
                post[a].data = data;
                break;
            }
            missed += (uint32_t)((sim_result_differs(want, &got) == NULL) != same);
            free(data);
        }
    }
    return missed == 0U && with_data != 0U;
}

/* Stack and heap of one engine: nobody else's bytes, and the same ones at the start of every call. The programs here use few frames
 * and no heap; `scratch_differs` looks at everything a call can have reached, `scratch_clean` behind the last call at the rest. */
enum { SCRATCH_STACK = 262144, SCRATCH_HEAP = 32768, SCRATCH_USED = 4 * 4096 };
typedef struct { uint8_t *stack, *heap; } Scratch;
static Scratch scratch_new(void) {
    Scratch s = { (uint8_t *)calloc(1U, SCRATCH_STACK), (uint8_t *)calloc(1U, SCRATCH_HEAP) };
    assert(s.stack != NULL && s.heap != NULL);
    return s;
}
static void scratch_free(Scratch *s) { free(s->stack); free(s->heap); s->stack = s->heap = NULL; }
static void scratch_reset(Scratch *s, TrjittNativeCtx *c) {
    memset(s->stack, 0, SCRATCH_USED);
    c->stack_ptr = c->stack_wptr = s->stack; c->stack_len = c->stack_wlen = SCRATCH_STACK;
    c->heap_ptr  = c->heap_wptr  = s->heap;  c->heap_len  = c->heap_wlen  = SCRATCH_HEAP;
}
static int scratch_differs(const Scratch *a, const Scratch *b) { return memcmp(a->stack, b->stack, SCRATCH_USED) != 0; }
static int scratch_clean(const Scratch *s) {
    for (size_t i = SCRATCH_USED; i < SCRATCH_STACK; i++) if (s->stack[i] != 0U) return 0;
    for (size_t i = 0U; i < SCRATCH_HEAP; i++) if (s->heap[i] != 0U) return 0;
    return 1;
}
static int stack_was_used(const Scratch *s) {
    for (size_t i = 0U; i < SCRATCH_USED; i++) if (s->stack[i] != 0U) return 1;
    return 0;
}

/* ============================================================================
 * Slot State Ledger & Byte-for-Byte Parity Checker
 * ============================================================================ */

#define LEDGER_CAP 4096U

typedef struct LedgerAcct {
    uint8_t  used;
    uint8_t  executable;
    uint8_t  key[32];
    uint8_t  owner[32];
    uint64_t lamports;
    uint64_t len;
    uint8_t *data;
    TrjittSimProgram *prog;
    TrjittPathStamp stamp;      /* of the pass with stamps */
} LedgerAcct;

typedef struct Ledger {
    LedgerAcct entries[LEDGER_CAP];
    uint32_t   count;
} Ledger;

static uint32_t ledger_slot(const Ledger *L, const uint8_t key[32]) {
    uint64_t h = 0x9E3779B97F4A7C15ULL;
    for (uint32_t i = 0U; i < 32U; i += 8U) {
        uint64_t w;
        memcpy(&w, key + i, 8U);
        h ^= w;
        h *= 0xBF58476D1CE4E5B9ULL;
    }
    uint32_t s = (uint32_t)(h >> 32) & (LEDGER_CAP - 1U);
    while (L->entries[s].used && memcmp(L->entries[s].key, key, 32U) != 0) {
        s = (s + 1U) & (LEDGER_CAP - 1U);
    }
    return s;
}

static void ledger_init(Ledger *L) {
    memset(L, 0, sizeof(*L));
}

static void ledger_free(Ledger *L) {
    for (uint32_t i = 0U; i < LEDGER_CAP; i++) {
        if (L->entries[i].used) free(L->entries[i].data);
    }
    memset(L, 0, sizeof(*L));
}

static LedgerAcct *ledger_put(Ledger *L, const uint8_t key[32], const uint8_t owner[32],
                              uint64_t lamports, const uint8_t *data, uint64_t len,
                              uint8_t executable, TrjittSimProgram *prog) {
    uint32_t s = ledger_slot(L, key);
    LedgerAcct *e = &L->entries[s];
    if (!e->used) {
        assert(L->count + 64U < LEDGER_CAP);
        e->used = 1U;
        memcpy(e->key, key, 32U);
        L->count++;
    }
    if (!lamports) len = 0ULL;
    if (owner && lamports) memcpy(e->owner, owner, 32U);
    else memset(e->owner, 0, 32U);
    e->lamports   = lamports;
    e->len        = len;
    e->executable = executable;
    if (prog) e->prog = prog;
    free(e->data);
    e->data = (uint8_t *)calloc(1U, (size_t)(len ? len : 1ULL));
    assert(e->data != NULL);
    if (len && data) memcpy(e->data, data, (size_t)len);
    return e;
}

static LedgerAcct *ledger_find(Ledger *L, const uint8_t key[32]) {
    uint32_t s = ledger_slot(L, key);
    return L->entries[s].used ? &L->entries[s] : NULL;
}

static const LedgerAcct *ledger_find_const(const Ledger *L, const uint8_t key[32]) {
    uint32_t s = ledger_slot(L, key);
    return L->entries[s].used ? &L->entries[s] : NULL;
}

static void ledger_clone(Ledger *dst, const Ledger *src) {
    ledger_init(dst);
    for (uint32_t i = 0U; i < LEDGER_CAP; i++) {
        const LedgerAcct *e = &src->entries[i];
        if (!e->used) continue;
        ledger_put(dst, e->key, e->owner, e->lamports, e->data, e->len, e->executable, e->prog);
    }
}

static uint32_t ledger_verify_parity(const char *label, const Ledger *ref, const Ledger *got) {
    uint32_t diffs = 0U;
    if (ref->count != got->count) {
        fprintf(stderr, "FAIL [%s]: account count %u != ref %u\n", label, got->count, ref->count);
        diffs++;
    }
    for (uint32_t i = 0U; i < LEDGER_CAP; i++) {
        const LedgerAcct *a = &ref->entries[i];
        if (!a->used) continue;
        const LedgerAcct *b = ledger_find_const(got, a->key);
        if (!b) {
            if (diffs < 8U) fprintf(stderr, "FAIL [%s]: missing account %02x%02x..\n", label, a->key[0], a->key[1]);
            diffs++;
            continue;
        }
        if (a->lamports != b->lamports || a->len != b->len || a->executable != b->executable ||
            memcmp(a->owner, b->owner, 32U) != 0 ||
            (a->len > 0ULL && memcmp(a->data, b->data, (size_t)a->len) != 0)) {
            if (diffs < 8U) {
                size_t off = 0U;
                while (off < a->len && off < b->len && a->data[off] == b->data[off]) off++;
                fprintf(stderr,
                        "FAIL [%s]: account %02x%02x.. mismatch (lam=%" PRIu64 "/%" PRIu64
                        " len=%" PRIu64 "/%" PRIu64 " first_byte_diff=%zu)\n",
                        label, a->key[0], a->key[1], b->lamports, a->lamports, b->len, a->len, off);
            }
            diffs++;
        }
    }
    return diffs;
}

/* ============================================================================
 * Formal Lean `ExecSem` Cross-Check for `ref_sbpf_exec`
 * ============================================================================ */

static int verify_ref_against_lean_exec_sem(const DlmmHandoverProg *dlmm, const SbpfAsm *probe_asm) {
    TrjittHostConfig cfg;
    memset(&cfg, 0, sizeof(cfg));
    cfg.text_vaddr = 0ULL;
    cfg.max_call_depth = 64U;
    cfg.stack_frame_size = 4096U;
    cfg.flags = TRJITT_HOST_FLAG_EXEC_SEMANTICS;

    TrjittHostProgram *dlmm_sem = NULL, *probe_sem = NULL;
    if (trjitt_host_compile_with_config((const uint8_t *)dlmm->a.insns, dlmm->a.n * 8ULL, 0ULL, 3U, &cfg, &dlmm_sem) != 0 ||
        trjitt_host_compile_with_config((const uint8_t *)probe_asm->insns, probe_asm->n * 8ULL, 0ULL, 3U, &cfg, &probe_sem) != 0) {
        fprintf(stderr, "FAIL: ExecSem compilation failed\n");
        return 1;
    }

    uint8_t *stack_a = (uint8_t *)calloc(1U, 262144U);
    uint8_t *stack_b = (uint8_t *)calloc(1U, 262144U);
    uint8_t *heap_a  = (uint8_t *)calloc(1U, 32768U);
    uint8_t *heap_b  = (uint8_t *)calloc(1U, 32768U);
    uint8_t in_a[DLMM_BYTES], in_b[DLMM_BYTES];
    assert(stack_a && stack_b && heap_a && heap_b);

    /* Cross-check all 4 DLMM branches (0..3) against formal Lean `runFuel` */
    for (uint64_t br = 0ULL; br < 4ULL; br++) {
        memset(in_a, 0, sizeof(in_a));
        wr64(in_a + 0x00, 1200000000ULL + br * 77ULL);
        wr64(in_a + 0x08, 3400000000ULL + br * 91ULL);
        wr64(in_a + 0x10, 75000ULL + br * 111ULL);
        wr64(in_a + 0x18, 25ULL + br);
        wr64(in_a + 0x20, 9500000ULL + br * 33ULL);
        wr64(in_a + 0x28, 44000ULL + br);
        wr64(in_a + 0x30, 88000ULL + br);
        wr64(in_a + 0x38, br);
        memcpy(in_b, in_a, sizeof(in_a));

        TrjittNativeCtx ca, cb;
        memset(&ca, 0, sizeof(ca));
        ca.regs[1] = 0x400000000ULL;
        ca.regs[10] = 0x200001000ULL;
        ca.cu = 200000LL;
        ca.stack_ptr = ca.stack_wptr = stack_a;
        ca.stack_len = ca.stack_wlen = 262144U;
        ca.heap_ptr  = ca.heap_wptr  = heap_a;
        ca.heap_len  = ca.heap_wlen  = 32768U;
        ca.input_ptr = ca.input_wptr = in_a;
        ca.input_len = ca.input_wlen = DLMM_BYTES;

        cb = ca;
        cb.stack_ptr = cb.stack_wptr = stack_b;
        cb.heap_ptr  = cb.heap_wptr  = heap_b;
        cb.input_ptr = cb.input_wptr = in_b;

        (void)trjitt_host_exec(dlmm_sem, &ca);
        ref_sbpf_exec(dlmm->a.insns, dlmm->a.n, &cb, NULL, NULL);

        if (ca.exit_code != cb.exit_code || ca.regs[0] != cb.regs[0] || ca.cu != cb.cu ||
            memcmp(in_a, in_b, DLMM_BYTES) != 0) {
            fprintf(stderr, "FAIL: DLMM ExecSem vs ref_sbpf_exec mismatch on branch %" PRIu64 "\n", br);
            return 1;
        }
    }

    /* Cross-check Reader-Bot `u128` (`r0:r1`) probe against formal Lean `runFuel` and C `__uint128_t` */
    for (uint64_t s = 1ULL; s <= 4ULL; s++) {
        uint64_t rx  = 1500000000ULL + s * 1234567ULL;
        uint64_t ry  = 420000000000ULL + s * 987654321ULL;
        uint64_t amt = 95000000000ULL + s * 7654321ULL;
        uint64_t bps = 30ULL;

        memset(in_a, 0, PROBE_BYTES);
        wr64(in_a + 0x00, DISC_READER_PROBE);
        wr64(in_a + 0x08, rx);
        wr64(in_a + 0x10, ry);
        wr64(in_a + 0x18, amt);
        wr64(in_a + 0x20, bps);
        memcpy(in_b, in_a, PROBE_BYTES);

        TrjittNativeCtx ca, cb;
        memset(&ca, 0, sizeof(ca));
        ca.regs[1] = 0x400000000ULL;
        ca.regs[10] = 0x200001000ULL;
        ca.cu = 50000LL;
        ca.stack_ptr = ca.stack_wptr = stack_a;
        ca.stack_len = ca.stack_wlen = 262144U;
        ca.heap_ptr  = ca.heap_wptr  = heap_a;
        ca.heap_len  = ca.heap_wlen  = 32768U;
        ca.input_ptr = ca.input_wptr = in_a;
        ca.input_len = ca.input_wlen = PROBE_BYTES;

        cb = ca;
        cb.stack_ptr = cb.stack_wptr = stack_b;
        cb.heap_ptr  = cb.heap_wptr  = heap_b;
        cb.input_ptr = cb.input_wptr = in_b;

        (void)trjitt_host_exec(probe_sem, &ca);
        ref_sbpf_exec(probe_asm->insns, probe_asm->n, &cb, NULL, NULL);

        uint64_t net = amt - (amt * bps) / 10000ULL;
        __uint128_t prod = (__uint128_t)ry * (__uint128_t)net;
        uint64_t exp_hi = (uint64_t)(prod >> 64);
        uint64_t exp_lo = ((uint64_t)prod / rx) + exp_hi;

        if (ca.exit_code != cb.exit_code || ca.regs[0] != cb.regs[0] || ca.regs[1] != cb.regs[1] ||
            ca.cu != cb.cu || ca.regs[0] != exp_lo || ca.regs[1] != exp_hi ||
            memcmp(in_a, in_b, PROBE_BYTES) != 0) {
            fprintf(stderr, "FAIL: u128 probe ExecSem/ref/C128 mismatch\n");
            return 1;
        }
    }

    free(heap_b); free(heap_a); free(stack_b); free(stack_a);
    trjitt_host_free(probe_sem);
    trjitt_host_free(dlmm_sem);
    return 0;
}

/* ============================================================================
 * Deterministic Contended DeFi Slot Workload Construction
 * ============================================================================ */

#define N_POOLS      16U
#define N_DLMM_POOLS 8U

typedef struct DeFiWorld {
    Key prog_t22;
    Key prog_1hop;
    Key prog_2hop;

    Key mint_in;
    Key mint_mid;
    Key mint_out;

    Key pools[N_POOLS];
    Key vault_a[N_POOLS];
    Key vault_b[N_POOLS];
    uint32_t pool_hits[N_POOLS];

    uint8_t *elf_t22;  size_t elf_t22_len;
    uint8_t *elf_1hop; size_t elf_1hop_len;
    uint8_t *elf_2hop; size_t elf_2hop_len;

    uint32_t n_1hop;
    uint32_t n_2hop;
    uint32_t n_amm_txs;
    uint32_t n_subcalls;
    uint32_t n_dlmm;
    uint32_t n_probes;
    uint32_t n_misses;

    TTx         *ttx;
    TIx         *tix;
    TrjittSimTx *txs;
    Ledger       init_ledger;
} DeFiWorld;

static void make_mint_bytes(uint8_t out[MINT_BYTES], uint8_t decimals, uint64_t fee_bps, uint64_t max_fee) {
    memset(out, 0, MINT_BYTES);
    wr64(out + 36, 1000000000000000ULL);
    out[44] = decimals;
    out[45] = 1U;
    wr64(out + 64, fee_bps);
    wr64(out + 72, max_fee);
}

static void make_token_bytes(uint8_t out[TOKEN_BYTES], Key mint, Key owner, uint64_t amount) {
    memset(out, 0, TOKEN_BYTES);
    memcpy(out + 0,  mint.b,  32U);
    memcpy(out + 32, owner.b, 32U);
    wr64(out + 64, amount);
    out[108] = 1U; /* AccountState::Initialized */
}

static void make_pool_bytes(uint8_t out[POOL_BYTES], uint64_t reserve_x, uint64_t reserve_y, uint64_t fee_bps) {
    memset(out, 0, POOL_BYTES);
    wr64(out + 0,  POOL_MAGIC);
    wr64(out + 8,  1ULL);
    wr64(out + 16, reserve_x);
    wr64(out + 24, reserve_y);
    wr64(out + 32, fee_bps);
}

static uint32_t zipf_pick_pool(uint64_t *rng, const uint32_t cum[N_POOLS]) {
    uint32_t r = (uint32_t)(splitmix64(rng) % cum[N_POOLS - 1U]);
    uint32_t p = 0U;
    while (p + 1U < N_POOLS && r >= cum[p]) p++;
    return p;
}

static void build_defi_world(DeFiWorld *W, uint32_t n_1hop, uint32_t n_2hop,
                             uint32_t n_subcalls, uint32_t n_dlmm,
                             uint32_t n_probes, uint32_t n_misses) {
    memset(W, 0, sizeof(*W));
    W->n_1hop     = n_1hop;
    W->n_2hop     = n_2hop;
    W->n_amm_txs  = n_1hop + n_2hop;
    W->n_subcalls = n_subcalls;
    W->n_dlmm     = n_dlmm;
    W->n_probes   = n_probes;
    W->n_misses   = n_misses;

    W->prog_t22  = key_num(0xE1U, 1ULL);
    W->prog_1hop = key_num(0xE2U, 2ULL);
    W->prog_2hop = key_num(0xE3U, 3ULL);

    W->mint_in  = key_num(0xA1U, 10ULL);
    W->mint_mid = key_num(0xA1U, 11ULL);
    W->mint_out = key_num(0xA1U, 12ULL);

    SbpfAsm a_t22, a_1hop, a_2hop;
    build_token2022_prog(&a_t22);
    build_amm_1hop_prog(&a_1hop);
    build_amm_2hop_prog(&a_2hop);

    W->elf_t22  = build_v3_elf((const uint8_t *)a_t22.insns,  (size_t)a_t22.n * 8U,  &W->elf_t22_len);
    W->elf_1hop = build_v3_elf((const uint8_t *)a_1hop.insns, (size_t)a_1hop.n * 8U, &W->elf_1hop_len);
    W->elf_2hop = build_v3_elf((const uint8_t *)a_2hop.insns, (size_t)a_2hop.n * 8U, &W->elf_2hop_len);

    ledger_init(&W->init_ledger);

    /* Register executable program accounts in the ledger */
    Key loader = key_fill(0x02U);
    ledger_put(&W->init_ledger, W->prog_t22.b,  loader.b, 1000000000ULL, NULL, 0ULL, 1U, NULL);
    ledger_put(&W->init_ledger, W->prog_1hop.b, loader.b, 1000000000ULL, NULL, 0ULL, 1U, NULL);
    ledger_put(&W->init_ledger, W->prog_2hop.b, loader.b, 1000000000ULL, NULL, 0ULL, 1U, NULL);

    /* Register mints: mint_in has Token-2022 25 bps fee (cap 5,000), mint_mid 0 bps SPL, mint_out 15 bps */
    uint8_t mbuf[MINT_BYTES];
    make_mint_bytes(mbuf, 6U, 25ULL, 5000ULL);
    ledger_put(&W->init_ledger, W->mint_in.b, W->prog_t22.b, 50000000ULL, mbuf, MINT_BYTES, 0U, NULL);
    make_mint_bytes(mbuf, 6U, 0ULL, 0ULL);
    ledger_put(&W->init_ledger, W->mint_mid.b, W->prog_t22.b, 50000000ULL, mbuf, MINT_BYTES, 0U, NULL);
    make_mint_bytes(mbuf, 6U, 15ULL, 2500ULL);
    ledger_put(&W->init_ledger, W->mint_out.b, W->prog_t22.b, 50000000ULL, mbuf, MINT_BYTES, 0U, NULL);

    /* Register 16 shared AMM pools + shared Token-2022 vaults */
    uint8_t pbuf[POOL_BYTES], tbuf[TOKEN_BYTES];
    for (uint32_t p = 0U; p < N_POOLS; p++) {
        W->pools[p]   = key_num(0xB0U, p);
        W->vault_a[p] = key_num(0xB1U, p);
        W->vault_b[p] = key_num(0xB2U, p);
        Key pool_auth = key_num(0xB3U, p);

        make_pool_bytes(pbuf, 5000000000ULL + (uint64_t)p * 250000000ULL,
                        8000000000ULL + (uint64_t)p * 400000000ULL,
                        20ULL + (p & 7U) * 5ULL);
        /* Pools 0..7 can be hit by both 1-hop and 2-hop: owner = prog_2hop or prog_1hop?
         * In Solana, only the owner program may mutate an account's data directly!
         * So pools[0..7] are owned by prog_2hop (2-hop Zipf pools) and pools[8..15] by prog_1hop
         * (1-hop Zipf pools) — giving >= 8 contended swaps on hot pools in BOTH families! */
        Key p_owner = (p < 8U) ? W->prog_2hop : W->prog_1hop;
        ledger_put(&W->init_ledger, W->pools[p].b, p_owner.b, 100000000ULL, pbuf, POOL_BYTES, 0U, NULL);

        make_token_bytes(tbuf, W->mint_in, pool_auth, 10000000000ULL);
        ledger_put(&W->init_ledger, W->vault_a[p].b, W->prog_t22.b, 2039280ULL, tbuf, TOKEN_BYTES, 0U, NULL);
        make_token_bytes(tbuf, W->mint_mid, pool_auth, 10000000000ULL);
        ledger_put(&W->init_ledger, W->vault_b[p].b, W->prog_t22.b, 2039280ULL, tbuf, TOKEN_BYTES, 0U, NULL);
    }

    /* Precompute Zipf weights over 8 pools per program family (`s = 1.25`) */
    uint32_t zipf8[8];
    uint32_t acc = 0U;
    for (uint32_t p = 0U; p < 8U; p++) {
        uint32_t w = (uint32_t)(100000.0 / pow((double)(p + 1U), 1.25));
        acc += w;
        zipf8[p] = acc;
    }

    W->ttx = (TTx *)calloc(W->n_amm_txs, sizeof(TTx));
    W->tix = (TIx *)calloc(W->n_amm_txs, sizeof(TIx));
    W->txs = (TrjittSimTx *)calloc(W->n_amm_txs, sizeof(TrjittSimTx));
    assert(W->ttx && W->tix && W->txs);

    uint64_t rng = 0xDEC0DE20261225ULL;
    for (uint32_t i = 0U; i < W->n_amm_txs; i++) {
        Key user  = key_num(0xC0U, i);
        Key u_in  = key_num(0xC1U, i);
        Key u_mid = key_num(0xC2U, i);
        Key u_out = key_num(0xC3U, i);

        ledger_put(&W->init_ledger, user.b, SYSTEM_ID.b, 500000000ULL, NULL, 0ULL, 0U, NULL);
        make_token_bytes(tbuf, W->mint_in, user, 50000000ULL + (splitmix64(&rng) % 5000000ULL));
        ledger_put(&W->init_ledger, u_in.b, W->prog_t22.b, 2039280ULL, tbuf, TOKEN_BYTES, 0U, NULL);
        make_token_bytes(tbuf, W->mint_mid, user, 500000000ULL);

        TIx *ix = &W->tix[i];
        memset(ix, 0, sizeof(*ix));
        uint64_t amt_in = 100000ULL + (splitmix64(&rng) % 400000ULL);
        /* ~10% of swaps set an aggressive min_out that triggers slippage guard rejection */
        int tight_slip = ((i % 10U) == 9U);
        uint64_t min_out = tight_slip ? 999999999999ULL : 100ULL;

        if (i < W->n_2hop) {
            /* 2-hop router swap across two distinct Zipf-contended pools in [0..7] */
            uint32_t r0 = (uint32_t)(splitmix64(&rng) % zipf8[7]);
            uint32_t pa = 0U;
            while (pa + 1U < 8U && r0 >= zipf8[pa]) pa++;
            uint32_t r1 = (uint32_t)(splitmix64(&rng) % zipf8[7]);
            uint32_t pb = 0U;
            while (pb + 1U < 8U && r1 >= zipf8[pb]) pb++;
            if (pb == pa) pb = (pa + 1U) & 7U;

            W->pool_hits[pa]++;
            W->pool_hits[pb]++;

            ledger_put(&W->init_ledger, u_mid.b, W->prog_t22.b, 2039280ULL, tbuf, TOKEN_BYTES, 0U, NULL);
            make_token_bytes(tbuf, W->mint_out, user, 0ULL);
            ledger_put(&W->init_ledger, u_out.b, W->prog_2hop.b, 2039280ULL, tbuf, TOKEN_BYTES, 0U, NULL);

            ix->prog = W->prog_2hop;
            ix_acct(ix, user,            KF_S | KF_W);
            ix_acct(ix, W->pools[pa],    KF_W);
            ix_acct(ix, W->pools[pb],    KF_W);
            ix_acct(ix, u_in,            KF_W);
            ix_acct(ix, W->vault_a[pa],  KF_W);
            ix_acct(ix, u_mid,           KF_W);
            ix_acct(ix, W->vault_b[pb],  KF_W);
            ix_acct(ix, u_out,           KF_W);
            ix_acct(ix, W->mint_in,      0U);
            ix_acct(ix, W->mint_mid,     0U);
            ix_acct(ix, W->prog_t22,     0U);

            wr64(ix->data + 0,  DISC_SWAP_2HOP);
            wr64(ix->data + 8,  amt_in);
            wr64(ix->data + 16, min_out);
            ix->data_len = 24U;
        } else {
            /* 1-hop swap on Zipf-contended pool in [8..15] */
            uint32_t r0 = (uint32_t)(splitmix64(&rng) % zipf8[7]);
            uint32_t p = 8U;
            while (p + 1U < 16U && r0 >= zipf8[p - 8U]) p++;
            W->pool_hits[p]++;

            make_token_bytes(tbuf, W->mint_out, user, 0ULL);
            ledger_put(&W->init_ledger, u_out.b, W->prog_1hop.b, 2039280ULL, tbuf, TOKEN_BYTES, 0U, NULL);

            ix->prog = W->prog_1hop;
            ix_acct(ix, user,           KF_S | KF_W);
            ix_acct(ix, W->pools[p],    KF_W);
            ix_acct(ix, u_in,           KF_W);
            ix_acct(ix, W->vault_a[p],  KF_W);
            ix_acct(ix, u_out,          KF_W);
            ix_acct(ix, W->mint_in,     0U);
            ix_acct(ix, W->mint_out,    0U);
            ix_acct(ix, W->prog_t22,    0U);

            wr64(ix->data + 0,  DISC_SWAP_1HOP);
            wr64(ix->data + 8,  amt_in);
            wr64(ix->data + 16, min_out);
            ix->data_len = 24U;
        }

        compile_tx(&W->ttx[i], user, ix, 1U);
        W->txs[i] = W->ttx[i].tx;
    }
    (void)zipf_pick_pool;
}

static void free_defi_world(DeFiWorld *W) {
    ledger_free(&W->init_ledger);
    free(W->txs);
    free(W->tix);
    free(W->ttx);
    free(W->elf_2hop);
    free(W->elf_1hop);
    free(W->elf_t22);
}

static TrjittSimSnapshot *build_snapshot_from_ledger(const DeFiWorld *W, const Ledger *L,
                                                     TrjittSimProgramStore *store, uint32_t jit_mode,
                                                     TrjittSimProgram **out_progs) {
    TrjittSimSnapshot *snap = store ? trjitt_sim_snapshot_new_in_store(store, 285000000ULL, 285000150ULL)
                                    : trjitt_sim_snapshot_new(285000000ULL, 285000150ULL);
    assert(snap != NULL);
    TrjittSimClock clk = { 285000000ULL, 1735000000LL, 660ULL, 660ULL, 1735086400LL };
    assert(trjitt_sim_snapshot_set_clock(snap, &clk) == 0);

    for (uint32_t i = 0U; i < LEDGER_CAP; i++) {
        const LedgerAcct *e = &L->entries[i];
        if (!e->used || e->executable) continue;
        assert(trjitt_sim_snapshot_add_account(snap, e->key, e->owner, e->lamports,
                                               e->data, e->len, 0U, UINT64_MAX) == 0);
    }

    if (store && out_progs) {
        assert(trjitt_sim_program_store_get(store, W->elf_t22,  W->elf_t22_len,  jit_mode, &out_progs[0]) == 0);
        assert(trjitt_sim_program_store_get(store, W->elf_1hop, W->elf_1hop_len, jit_mode, &out_progs[1]) == 0);
        assert(trjitt_sim_program_store_get(store, W->elf_2hop, W->elf_2hop_len, jit_mode, &out_progs[2]) == 0);
        assert(trjitt_sim_snapshot_add_program_ref(snap, W->prog_t22.b,  out_progs[0]) == 0);
        assert(trjitt_sim_snapshot_add_program_ref(snap, W->prog_1hop.b, out_progs[1]) == 0);
        assert(trjitt_sim_snapshot_add_program_ref(snap, W->prog_2hop.b, out_progs[2]) == 0);
    } else {
        assert(trjitt_sim_snapshot_add_program(snap, W->prog_t22.b,  W->elf_t22,  W->elf_t22_len,  jit_mode) == 0);
        assert(trjitt_sim_snapshot_add_program(snap, W->prog_1hop.b, W->elf_1hop, W->elf_1hop_len, jit_mode) == 0);
        assert(trjitt_sim_snapshot_add_program(snap, W->prog_2hop.b, W->elf_2hop, W->elf_2hop_len, jit_mode) == 0);
    }

    assert(trjitt_sim_snapshot_seal(snap) == 0);
    return snap;
}

/* Sequential execution of `W->txs[0 .. n_amm_txs)` on `snap` (with optional interpreter hooks),
 * updating `state_out` in order and recording per-tx outcomes. */
typedef struct TxOutcomeRec {
    TrjittSimErr err;
    uint64_t     units;
} TxOutcomeRec;

static uint64_t run_amm_sequential(const DeFiWorld *W, const TrjittSimSnapshot *snap,
                                   const TrjittSimExecHooks *hooks,
                                   Ledger *state_out, TxOutcomeRec *outcomes) {
    ledger_clone(state_out, &W->init_ledger);
    TrjittSimWorker *worker = trjitt_sim_worker_new(snap);
    assert(worker != NULL);
    if (hooks) trjitt_sim_worker_set_exec_hooks(worker, hooks);

    TrjittSimOptions base_opts;
    memset(&base_opts, 0, sizeof(base_opts));
    base_opts.replace_recent_blockhash = 1U;
    base_opts.default_cu_limit = 400000U;
    base_opts.lamports_per_signature = 5000ULL;

    static TrjittSimResult res;
    uint64_t t0 = mono_ns();
    for (uint32_t i = 0U; i < W->n_amm_txs; i++) {
        const TrjittSimTx *tx = &W->txs[i];
        TrjittSimAccountUpdate upd[32];
        uint8_t req[32][32];
        uint32_t n_upd = 0U, n_req = 0U;

        for (uint32_t a = 0U; a < tx->static_accounts_len; a++) {
            const uint8_t *k = tx->static_accounts[a];
            memcpy(req[n_req++], k, 32U);
            const LedgerAcct *cur = ledger_find_const(state_out, k);
            const LedgerAcct *ini = ledger_find_const(&W->init_ledger, k);
            assert(cur && ini);
            if (!cur->executable &&
                (cur->lamports != ini->lamports || cur->len != ini->len ||
                 (cur->len > 0ULL && memcmp(cur->data, ini->data, (size_t)cur->len) != 0))) {
                upd[n_upd++] = (TrjittSimAccountUpdate){
                    .pubkey     = cur->key,
                    .owner      = cur->owner,
                    .lamports   = cur->lamports,
                    .data       = cur->data,
                    .data_len   = cur->len,
                    .rent_epoch = UINT64_MAX,
                    .executable = 0U
                };
            }
        }

        TrjittSimOptions opts = base_opts;
        opts.requested_accounts = (const uint8_t (*)[32])req;
        opts.requested_accounts_len = n_req;
        assert(trjitt_sim_transaction_with_state(worker, tx, &opts, upd, n_upd, &res) == 0);
        outcomes[i].err   = res.err;
        outcomes[i].units = res.units_consumed;

        uint32_t sg = tx->num_required_signatures;
        for (uint32_t a = 0U; a < res.post_account_count; a++) {
            int wr = a < sg - tx->num_readonly_signed ||
                     (a >= sg && a < (uint32_t)tx->static_accounts_len - tx->num_readonly_unsigned);
            const TrjittSimAccountPost *p = &res.post_accounts[a];
            if (wr) {
                ledger_put(state_out, p->pubkey, p->owner, p->exists ? p->lamports : 0ULL,
                           p->data, p->data_len, p->executable, NULL);
            }
        }
        trjitt_sim_result_clear(&res);
    }
    uint64_t elapsed = mono_ns() - t0;
    trjitt_sim_worker_free(worker);
    return elapsed;
}

/* Lazy Copy-on-Write callback for `trjitt_path_run_write` & `trjitt_path_run_call` */
typedef struct LazyWriteCtx {
    LedgerAcct **recs;
    TrjittPathAccount *accts;
    uint64_t writes;
} LazyWriteCtx;

static void lazy_ledger_write_cb(void *user, uint32_t account, uint64_t offset,
                                 const void *bytes, uint64_t len) {
    LazyWriteCtx *c = (LazyWriteCtx *)user;
    LedgerAcct *r = c->recs[account];
    c->writes++;
    if (offset == TRJITT_PATH_LAMPORTS) {
        assert(len == 8ULL);
        memcpy(&r->lamports, bytes, 8U);
        return;
    }
    assert(offset + len <= r->len);
    memcpy(r->data + offset, bytes, (size_t)len);
}

/* The same, and what the stamp of the account has to know of it. */
static void stamped_ledger_write_cb(void *user, uint32_t account, uint64_t offset,
                                    const void *bytes, uint64_t len) {
    LedgerAcct *r = ((LazyWriteCtx *)user)->recs[account];
    const uint64_t at = offset == TRJITT_PATH_LAMPORTS ? 0ULL : 8ULL + offset;
    for (uint64_t w = at / 8ULL; len && w <= (at + len - 1ULL) / 8ULL; w++) r->stamp.dirty |= 1ULL << (w % 64ULL);
    lazy_ledger_write_cb(user, account, offset, bytes, len);
}

static void poison_write_cb(void *user, uint32_t account, uint64_t offset,
                            const void *bytes, uint64_t len) {
    (void)account; (void)offset; (void)bytes; (void)len;
    uint64_t *bad = (uint64_t *)user;
    (*bad)++;
}

static int64_t record_and_publish_path(TrjittPathStore *pstore, TrjittSimProgramStore *store,
                                       const TrjittSimClock *clock, const TrjittSimTx *htx,
                                       const TrjittPathAccount *pac, uint32_t tag) {
    TrjittSimSnapshot *rsnap = trjitt_sim_snapshot_new_in_store(store, clock->slot, clock->slot + 150ULL);
    assert(rsnap != NULL);
    assert(trjitt_sim_snapshot_set_clock(rsnap, clock) == 0);
    for (uint32_t a = 0U; a < htx->static_accounts_len; a++) {
        uint64_t lam = *pac[a].lamports;
        if (!pac[a].program && lam > 0ULL) {
            assert(trjitt_sim_snapshot_add_account(rsnap, htx->static_accounts[a], pac[a].owner,
                                                   lam, pac[a].data, pac[a].data_len,
                                                   pac[a].executable, UINT64_MAX) == 0);
        }
        if (pac[a].program) {
            assert(trjitt_sim_snapshot_add_program_ref(rsnap, htx->static_accounts[a], pac[a].program) == 0);
        }
    }
    assert(trjitt_sim_snapshot_seal(rsnap) == 0);
    int64_t pid = trjitt_path_record(pstore, rsnap, htx, pac);
    trjitt_sim_snapshot_free(rsnap);
    if (pid >= 0) trjitt_path_publish(pstore, (uint32_t)pid, tag);
    return pid;
}

/* ============================================================================
 * Main Suite: Parity Gate + Cold/Warm Scoreboard
 * ============================================================================ */

int main(int argc, char **argv) {
    /* Default slot size: 864 calls (within 512..1,024):
     *   - 128 2-hop router swaps (128 outer + 256 inner Token-2022/SPL CPIs = 384 calls)
     *   -  64 1-hop swaps        ( 64 outer +  64 inner Token-2022 CPIs     = 128 calls)
     *   -  32 standalone Token-2022 inner sub-call traces (`HOST_CALL(2)`)  =  32 calls
     *   - 192 multi-branch DLMM calls (~35% cold `KindHandover` branches)   = 192 calls
     *   -  64 reader-bot `u128` (`r0:r1`) quote probes                      =  64 calls
     *   -  64 zero-copy fast-miss pre-guard rejections (`< 1 us`)           =  64 calls
     *   Total: 864 calls. */
    uint32_t n_2hop     = 128U;
    uint32_t n_1hop     = 64U;
    uint32_t n_subcalls = 32U;
    uint32_t n_dlmm     = 192U;
    uint32_t n_probes   = 64U;
    uint32_t n_misses   = 64U;

    if (argc > 1) {
        uint32_t scale = (uint32_t)strtoul(argv[1], NULL, 10);
        if (scale >= 512U) {
            n_2hop = scale / 6U;
            n_1hop = scale / 12U;
        }
    }

    DlmmHandoverProg dlmm_prog;
    build_dlmm_handover_prog(&dlmm_prog, 600ULL); /* ~4,815 CU shared prefix */
    SbpfAsm probe_prog;
    build_u128_probe_prog(&probe_prog);

    /* 0. Verify C reference interpreter against formal Lean `TRJITT_HOST_FLAG_EXEC_SEMANTICS` */
    if (verify_ref_against_lean_exec_sem(&dlmm_prog, &probe_prog) != 0) return 1;

    DeFiWorld W;
    build_defi_world(&W, n_1hop, n_2hop, n_subcalls, n_dlmm, n_probes, n_misses);

    /* Verify Zipf hot-pool contention requirement (`>= 8` swaps hitting hot pools) */
    if (W.pool_hits[0] < 8U || W.pool_hits[1] < 8U || W.pool_hits[8] < 8U) {
        fprintf(stderr, "FAIL: insufficient Zipf contention (%u, %u, %u)\n",
                W.pool_hits[0], W.pool_hits[1], W.pool_hits[8]);
        free_defi_world(&W);
        return 1;
    }

    const uint32_t total_amm_calls = W.n_2hop * 3U + W.n_1hop * 2U;
    const uint32_t total_slot_calls = total_amm_calls + W.n_subcalls + W.n_dlmm + W.n_probes + W.n_misses;
    uint32_t total_diffs = 0U;

    TxOutcomeRec *ref_out   = (TxOutcomeRec *)calloc(W.n_amm_txs, sizeof(*ref_out));
    TxOutcomeRec *quick_out = (TxOutcomeRec *)calloc(W.n_amm_txs, sizeof(*quick_out));
    TxOutcomeRec *full_out  = (TxOutcomeRec *)calloc(W.n_amm_txs, sizeof(*full_out));
    assert(ref_out && quick_out && full_out);

    Ledger ref_ledger, quick_ledger, full_ledger, fis_ledger, trace_ledger;

    /* ========================================================================
     * 1. Reference Interpreter Ground Truth (All Calls in Slot)
     * ======================================================================== */
    RefHookStats hook_stats = { 0ULL };
    TrjittSimExecHooks ref_hooks = { &hook_stats, ref_sim_frame_hook, NULL };
    uint64_t t_interp_cold0 = mono_ns();
    TrjittSimSnapshot *snap_interp = build_snapshot_from_ledger(&W, &W.init_ledger, NULL, TRJITT_SIM_MODE_INTERPRET, NULL);
    uint64_t interp_amm_cold_ns = (mono_ns() - t_interp_cold0) +
                                  run_amm_sequential(&W, snap_interp, &ref_hooks, &ref_ledger, ref_out);
    ledger_free(&ref_ledger);
    uint64_t interp_amm_warm_ns = run_amm_sequential(&W, snap_interp, &ref_hooks, &ref_ledger, ref_out);
    trjitt_sim_snapshot_free(snap_interp);

    /* ========================================================================
     * 2. 1-to-1 Native JIT (`Quick` and `Full`) — Cold & Warm + Parity Check
     * ======================================================================== */
    uint64_t t_quick_c0 = mono_ns();
    TrjittSimSnapshot *snap_quick = build_snapshot_from_ledger(&W, &W.init_ledger, NULL, LEAN_SVM_MODE_QUICK, NULL);
    uint64_t quick_compile_ns = mono_ns() - t_quick_c0;
    uint64_t quick_amm_warm_ns = run_amm_sequential(&W, snap_quick, NULL, &quick_ledger, quick_out);
    uint64_t quick_amm_cold_ns = quick_compile_ns + quick_amm_warm_ns;
    trjitt_sim_snapshot_free(snap_quick);

    uint64_t t_full_c0 = mono_ns();
    TrjittSimProgramStore *full_store = trjitt_sim_program_store_new();
    TrjittSimProgram *full_progs[3] = { NULL, NULL, NULL };
    TrjittSimSnapshot *snap_full = build_snapshot_from_ledger(&W, &W.init_ledger, full_store, LEAN_SVM_MODE_FULL, full_progs);
    uint64_t full_compile_ns = mono_ns() - t_full_c0;
    uint64_t full_amm_warm_ns = run_amm_sequential(&W, snap_full, NULL, &full_ledger, full_out);
    uint64_t full_amm_cold_ns = full_compile_ns + full_amm_warm_ns;

    for (uint32_t i = 0U; i < W.n_amm_txs; i++) {
        if (memcmp(&quick_out[i].err, &ref_out[i].err, sizeof(TrjittSimErr)) != 0 ||
            quick_out[i].units != ref_out[i].units) {
            fprintf(stderr, "FAIL [Quick]: tx %u err/cu mismatch\n", i);
            total_diffs++;
        }
        if (memcmp(&full_out[i].err, &ref_out[i].err, sizeof(TrjittSimErr)) != 0 ||
            full_out[i].units != ref_out[i].units) {
            fprintf(stderr, "FAIL [Full]: tx %u err/cu mismatch\n", i);
            total_diffs++;
        }
    }
    total_diffs += ledger_verify_parity("1-to-1 Quick AMM+CPI", &ref_ledger, &quick_ledger);
    total_diffs += ledger_verify_parity("1-to-1 Full AMM+CPI",  &ref_ledger, &full_ledger);

    /* ========================================================================
     * 3. Batch `FissionCut` (`TrjittFissionBatch`) + Proved Traces (`TrjittPathStore`)
     * ======================================================================== */
    TrjittSimOptions sim_opts;
    memset(&sim_opts, 0, sizeof(sim_opts));
    sim_opts.replace_recent_blockhash = 1U;
    sim_opts.default_cu_limit = 400000U;
    sim_opts.lamports_per_signature = 5000ULL;

    TrjittFissionOptions fopts;
    memset(&fopts, 0, sizeof(fopts));
    fopts.threads = 4U;
    fopts.max_paths = 16U;
    fopts.min_members = 4U;
    fopts.sim = sim_opts;

    uint64_t t_fis_c0 = mono_ns();
    TrjittFissionBatch *fbatch = trjitt_fission_new(snap_full, W.txs, W.n_amm_txs, &fopts);
    assert(fbatch != NULL);
    assert(trjitt_fission_extract(fbatch) == 0);
    uint64_t t_fis_w0 = mono_ns();
    int frc = 1;
    for (int r = 0; r < 8 && frc == 1; r++) {
        assert(trjitt_fission_reduce(fbatch) == 0);
        frc = trjitt_fission_post(fbatch);
    }
    assert(frc == 0);
    uint64_t fis_warm_ns = mono_ns() - t_fis_w0;
    uint64_t fis_cold_ns = mono_ns() - t_fis_c0;

    const TrjittFissionTxResult *fres = trjitt_fission_results(fbatch);
    TrjittFissionStats fstats;
    trjitt_fission_stats(fbatch, &fstats);
    for (uint32_t i = 0U; i < W.n_amm_txs; i++) {
        if (memcmp(&fres[i].err, &ref_out[i].err, sizeof(TrjittSimErr)) != 0 ||
            fres[i].units_consumed != ref_out[i].units) {
            fprintf(stderr, "FAIL [FissionCut]: tx %u err/cu mismatch\n", i);
            total_diffs++;
        }
    }
    ledger_clone(&fis_ledger, &W.init_ledger);
    const TrjittSimAccountUpdate *fchanged = NULL;
    size_t n_fchanged = trjitt_fission_changed_accounts(fbatch, &fchanged);
    for (size_t k = 0U; k < n_fchanged; k++) {
        ledger_put(&fis_ledger, fchanged[k].pubkey, fchanged[k].owner, fchanged[k].lamports,
                   fchanged[k].data, fchanged[k].data_len, fchanged[k].executable, NULL);
    }
    total_diffs += ledger_verify_parity("Batch FissionCut AMM+CPI", &ref_ledger, &fis_ledger);
    trjitt_fission_free(fbatch);

    /* Proved `TrjittPathStore`: Whole-Tx Traces (`trjitt_path_run_write`) +
     * Inner Token-2022 Sub-Call Traces (`TRJITT_SIM_HOST_CALL(2)` -> `trjitt_path_run_call`) */
    TrjittSimOptions path_sim_opts;
    memset(&path_sim_opts, 0, sizeof(path_sim_opts));
    path_sim_opts.lamports_per_signature = 5000ULL;
    TrjittPathStore *pstore = trjitt_path_store_new(&path_sim_opts, 1U, 256U);
    assert(pstore != NULL);
    TrjittSimClock slot_clock = { 285000000ULL, 1735000000LL, 660ULL, 660ULL, 1735086400LL };

    /* Record & publish proved traces for the distinct AMM+CPI structures (2-hop ok/slip, 1-hop ok/slip) */
    Ledger rec_state;
    ledger_clone(&rec_state, &W.init_ledger);
    for (uint32_t i = 0U; i < W.n_amm_txs; i++) {
        LedgerAcct *pa = ledger_find(&rec_state, W.prog_t22.b);  pa->prog = full_progs[0];
        LedgerAcct *pb = ledger_find(&rec_state, W.prog_1hop.b); pb->prog = full_progs[1];
        LedgerAcct *pc = ledger_find(&rec_state, W.prog_2hop.b); pc->prog = full_progs[2];
        break;
    }

    uint64_t t_trace_rec0 = mono_ns();
    for (uint32_t idx = 0U; idx < W.n_amm_txs; idx++) {
        TrjittSimTx htx = W.txs[idx];
        htx.host_rules = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE;
        htx.cu_limit   = 400000U;
        htx.heap_bytes = 32768U;

        TrjittPathAccount pac[16];
        LedgerAcct *precs[16];
        for (uint32_t a = 0U; a < htx.static_accounts_len; a++) {
            LedgerAcct *r = ledger_find(&rec_state, htx.static_accounts[a]);
            assert(r != NULL);
            precs[a] = r;
            pac[a] = (TrjittPathAccount){
                .lamports   = &r->lamports,
                .data       = r->data,
                .owner      = r->owner,
                .data_len   = r->len,
                .program    = r->prog,
                .executable = r->executable
            };
        }
        precs[0]->lamports -= 5000ULL;
        LazyWriteCtx rwctx = { precs, pac, 0ULL };
        TrjittPathOutcome rpout;
        int held = trjitt_path_run_write(pstore, &htx, pac, NULL, &slot_clock, NULL,
                                         lazy_ledger_write_cb, &rwctx, &rpout);
        if (!held) {
            int64_t pid = record_and_publish_path(pstore, full_store, &slot_clock, &htx, pac, idx);
            if (pid < 0) {
                fprintf(stderr, "FAIL: trjitt_path_record(tx %u) returned %" PRId64 "\n", idx, pid);
                return 1;
            }
            held = trjitt_path_run_write(pstore, &htx, pac, NULL, &slot_clock, NULL,
                                         lazy_ledger_write_cb, &rwctx, &rpout);
        }
        assert(held == 1);
    }

    /* Record & publish proved inner Token-2022 `TRJITT_SIM_HOST_CALL(2)` sub-call traces,
     * and verify 100% parity against the Reference Interpreter across `n_subcalls` runs! */
    uint64_t subcall_interp_ns = 0ULL, subcall_quick_ns = 0ULL, subcall_full_ns = 0ULL, subcall_trace_ns = 0ULL;
    {
        Key sc_auth = key_num(0xD0U, 0ULL);
        Key sc_src  = key_num(0xD1U, 0ULL);
        Key sc_dst  = key_num(0xD2U, 0ULL);
        uint8_t src_init[TOKEN_BYTES], dst_init[TOKEN_BYTES], mint_ro[MINT_BYTES];
        make_token_bytes(src_init, W.mint_in, sc_auth, 900000000ULL);
        make_token_bytes(dst_init, W.mint_in, sc_auth, 100000ULL);
        make_mint_bytes(mint_ro, 6U, 25ULL, 5000ULL);

        TrjittSimSnapshot *sc_snap_ref = trjitt_sim_snapshot_new(285000000ULL, 285000150ULL);
        TrjittSimSnapshot *sc_snap_q   = trjitt_sim_snapshot_new(285000000ULL, 285000150ULL);
        TrjittSimSnapshot *sc_snap_f   = trjitt_sim_snapshot_new_in_store(full_store, 285000000ULL, 285000150ULL);
        TrjittSimSnapshot *snaps[3]    = { sc_snap_ref, sc_snap_q, sc_snap_f };
        for (int k = 0; k < 3; k++) {
            assert(trjitt_sim_snapshot_set_clock(snaps[k], &slot_clock) == 0);
            add_acct(snaps[k], sc_auth,   SYSTEM_ID,  50000000ULL, NULL,     0ULL);
            add_acct(snaps[k], sc_src,    W.prog_t22, 2039280ULL,  src_init, TOKEN_BYTES);
            add_acct(snaps[k], sc_dst,    W.prog_t22, 2039280ULL,  dst_init, TOKEN_BYTES);
            add_acct(snaps[k], W.mint_in, W.prog_t22, 50000000ULL, mint_ro,  MINT_BYTES);
        }
        assert(trjitt_sim_snapshot_add_program(sc_snap_ref, W.prog_t22.b, W.elf_t22, W.elf_t22_len, TRJITT_SIM_MODE_INTERPRET) == 0);
        assert(trjitt_sim_snapshot_add_program(sc_snap_q,   W.prog_t22.b, W.elf_t22, W.elf_t22_len, LEAN_SVM_MODE_QUICK) == 0);
        assert(trjitt_sim_snapshot_add_program_ref(sc_snap_f, W.prog_t22.b, full_progs[0]) == 0);
        for (int k = 0; k < 3; k++) assert(trjitt_sim_snapshot_seal(snaps[k]) == 0);

        uint8_t sc_keys[5][32];
        memcpy(sc_keys[0], sc_auth.b,   32U);
        memcpy(sc_keys[1], sc_src.b,    32U);
        memcpy(sc_keys[2], sc_dst.b,    32U);
        memcpy(sc_keys[3], W.mint_in.b, 32U);
        memcpy(sc_keys[4], W.prog_t22.b, 32U);
        uint8_t sc_refs[4] = { 0U, 1U, 2U, 3U };
        uint8_t sc_ix_data[24];
        wr64(sc_ix_data + 0,  DISC_T22_TRANSFER_FEE);
        wr64(sc_ix_data + 8,  250000ULL);
        wr64(sc_ix_data + 16, 6ULL);
        TrjittSimCompiledIx sc_ix = {
            .program_id_index = 4U,
            .accounts         = sc_refs,
            .accounts_len     = 4U,
            .data             = sc_ix_data,
            .data_len         = 24U
        };
        TrjittSimTx sc_tx;
        memset(&sc_tx, 0, sizeof(sc_tx));
        sc_tx.num_required_signatures = 1U;
        sc_tx.num_readonly_signed     = 0U;
        sc_tx.num_readonly_unsigned   = 2U;
        sc_tx.static_accounts_len     = 5U;
        sc_tx.static_accounts         = (const uint8_t (*)[32])sc_keys;
        sc_tx.instructions            = &sc_ix;
        sc_tx.instructions_len        = 1U;
        sc_tx.host_rules              = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE | TRJITT_SIM_HOST_CALL(2U);
        sc_tx.cu_limit                = 100000U;
        sc_tx.heap_bytes              = 32768U;

        uint64_t lams[5] = { 50000000ULL, 2039280ULL, 2039280ULL, 50000000ULL, 1000000000ULL };
        uint8_t s_buf[TOKEN_BYTES], d_buf[TOKEN_BYTES];
        memcpy(s_buf, src_init, TOKEN_BYTES);
        memcpy(d_buf, dst_init, TOKEN_BYTES);
        uint8_t loader_owner[32];
        memset(loader_owner, 2, 32U);
        TrjittPathAccount sc_ac[5] = {
            { &lams[0], NULL,    SYSTEM_ID.b,  0ULL,        NULL,          0U, {0} },
            { &lams[1], s_buf,   W.prog_t22.b, TOKEN_BYTES, NULL,          0U, {0} },
            { &lams[2], d_buf,   W.prog_t22.b, TOKEN_BYTES, NULL,          0U, {0} },
            { &lams[3], mint_ro, W.prog_t22.b, MINT_BYTES,  NULL,          0U, {0} },
            { &lams[4], NULL,    loader_owner, 0ULL,        full_progs[0], 1U, {0} }
        };

        int64_t sc_pid = trjitt_path_record(pstore, sc_snap_f, &sc_tx, sc_ac);
        assert(sc_pid >= 0);
        trjitt_path_publish(pstore, (uint32_t)sc_pid, 1000U);

        TrjittSimWorker *w_ref = trjitt_sim_worker_new(sc_snap_ref);
        trjitt_sim_worker_set_exec_hooks(w_ref, &ref_hooks);
        TrjittSimWorker *w_q   = trjitt_sim_worker_new(sc_snap_q);
        TrjittSimWorker *w_f   = trjitt_sim_worker_new(sc_snap_f);
        static TrjittSimResult sr_ref, sr_q, sr_f;

        TrjittSimOptions sc_opts;
        memset(&sc_opts, 0, sizeof(sc_opts));
        sc_opts.replace_recent_blockhash = 1U;
        sc_opts.lamports_per_signature   = UINT64_MAX;
        sc_opts.requested_accounts       = (const uint8_t (*)[32])sc_keys;
        sc_opts.requested_accounts_len   = 3U;

        for (uint32_t c = 0U; c < W.n_subcalls; c++) {
            uint64_t amt = 50000ULL + (uint64_t)c * 12500ULL;
            wr64(sc_ix_data + 8, amt);

            TrjittSimTx top_tx = sc_tx;
            top_tx.host_rules = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE;

            uint64_t t0 = mono_ns();
            assert(trjitt_sim_transaction(w_ref, &top_tx, &sc_opts, &sr_ref) == 0);
            subcall_interp_ns += mono_ns() - t0;

            t0 = mono_ns();
            assert(trjitt_sim_transaction(w_q, &top_tx, &sc_opts, &sr_q) == 0);
            subcall_quick_ns += mono_ns() - t0;

            t0 = mono_ns();
            assert(trjitt_sim_transaction(w_f, &top_tx, &sc_opts, &sr_f) == 0);
            subcall_full_ns += mono_ns() - t0;

            memcpy(s_buf, src_init, TOKEN_BYTES);
            memcpy(d_buf, dst_init, TOKEN_BYTES);
            TrjittPathCall pcall;
            memset(&pcall, 0, sizeof(pcall));
            pcall.room = 63U;
            TrjittPathOutcome pout;
            t0 = mono_ns();
            int held = trjitt_path_run_call(pstore, &sc_tx, sc_ac, NULL, &slot_clock, NULL, &pcall, &pout);
            subcall_trace_ns += mono_ns() - t0;
            assert(held == 1);

            assert(sr_ref.err.kind == TRJITT_SIM_OK && sr_ref.post_account_count == 3U &&
                   sr_ref.post_accounts[1].data_len == TOKEN_BYTES && sr_ref.post_accounts[2].data_len == TOKEN_BYTES);
            if (c == 0U && !check_sim_result_differs(&sr_ref)) {
                fprintf(stderr, "FAIL [SubCall]: the comparison of results misses a difference\n");
                total_diffs++;
            }
            const char *const dq = sim_result_differs(&sr_ref, &sr_q), *const df = sim_result_differs(&sr_ref, &sr_f);
            const char *dt = NULL;
            if (pout.err.kind != sr_ref.err.kind) dt = "error";
            else if (pout.units_consumed != sr_ref.units_consumed) dt = "units";
            else if (lams[0] != sr_ref.post_accounts[0].lamports || lams[1] != sr_ref.post_accounts[1].lamports ||
                     lams[2] != sr_ref.post_accounts[2].lamports) dt = "lamports";
            else if (memcmp(s_buf, sr_ref.post_accounts[1].data, TOKEN_BYTES) != 0) dt = "source data";
            else if (memcmp(d_buf, sr_ref.post_accounts[2].data, TOKEN_BYTES) != 0) dt = "destination data";
            if (dq != NULL || df != NULL || dt != NULL) {
                fprintf(stderr, "FAIL [SubCall]: call %u differs: Quick %s, Full %s, path %s\n", c, dq ? dq : "-", df ? df : "-", dt ? dt : "-");
                total_diffs++;
            }
            trjitt_sim_result_clear(&sr_ref);
            trjitt_sim_result_clear(&sr_q);
            trjitt_sim_result_clear(&sr_f);
        }
        trjitt_sim_worker_free(w_f);
        trjitt_sim_worker_free(w_q);
        trjitt_sim_worker_free(w_ref);
        trjitt_sim_snapshot_free(sc_snap_f);
        trjitt_sim_snapshot_free(sc_snap_q);
        trjitt_sim_snapshot_free(sc_snap_ref);
    }
    uint64_t trace_record_ns = mono_ns() - t_trace_rec0;

    /* Run all `n_amm_txs` sequentially on the warm `TrjittPathStore` via `trjitt_path_run_write`
     * (zero-copy read-only pointers + lazy write callback!) and verify 100% parity vs `ref_ledger`! */
    ledger_clone(&trace_ledger, &W.init_ledger);
    {
        LedgerAcct *pa = ledger_find(&trace_ledger, W.prog_t22.b);  pa->prog = full_progs[0];
        LedgerAcct *pb = ledger_find(&trace_ledger, W.prog_1hop.b); pb->prog = full_progs[1];
        LedgerAcct *pc = ledger_find(&trace_ledger, W.prog_2hop.b); pc->prog = full_progs[2];
    }
    uint32_t trace_hits = 0U;
    uint64_t t_trace_w0 = mono_ns();
    for (uint32_t i = 0U; i < W.n_amm_txs; i++) {
        TrjittSimTx htx = W.txs[i];
        htx.host_rules = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE;
        htx.cu_limit   = 400000U;
        htx.heap_bytes = 32768U;

        TrjittPathAccount pac[16];
        LedgerAcct *precs[16];
        for (uint32_t a = 0U; a < htx.static_accounts_len; a++) {
            LedgerAcct *r = ledger_find(&trace_ledger, htx.static_accounts[a]);
            assert(r != NULL);
            precs[a] = r;
            pac[a] = (TrjittPathAccount){
                .lamports   = &r->lamports,
                .data       = r->data,
                .owner      = r->owner,
                .data_len   = r->len,
                .program    = r->prog,
                .executable = r->executable
            };
        }
        /* Fee is taken prior to `HOST_FEE` path run */
        precs[0]->lamports -= 5000ULL;
        LazyWriteCtx wctx = { precs, pac, 0ULL };
        TrjittPathOutcome pout;
        int held = trjitt_path_run_write(pstore, &htx, pac, NULL, &slot_clock, NULL,
                                         lazy_ledger_write_cb, &wctx, &pout);
        assert(held == 1);
        trace_hits++;
        if (memcmp(&pout.err, &ref_out[i].err, sizeof(TrjittSimErr)) != 0 ||
            pout.units_consumed != ref_out[i].units) {
            fprintf(stderr, "FAIL [ProvedTrace]: tx %u err/cu mismatch (got %u/%u/%" PRIu64 ", ref %u/%u/%" PRIu64 ")\n",
                    i, pout.err.kind, pout.err.custom_code, pout.units_consumed,
                    ref_out[i].err.kind, ref_out[i].err.custom_code, ref_out[i].units);
            total_diffs++;
        }
    }
    uint64_t trace_amm_warm_ns = mono_ns() - t_trace_w0;
    total_diffs += ledger_verify_parity("Proved Whole-Tx Trace (`trjitt_path_run_write`)", &ref_ledger, &trace_ledger);

    /* Once more, by a host that keeps a version and the words written since for each account: a swap writes the reserves and leaves the
     * version, so the guards on the rest of the pool, the mints and the vaults need not be asked again. */
    Ledger stamp_ledger;
    ledger_clone(&stamp_ledger, &W.init_ledger);
    {
        LedgerAcct *pa = ledger_find(&stamp_ledger, W.prog_t22.b);  pa->prog = full_progs[0];
        LedgerAcct *pb = ledger_find(&stamp_ledger, W.prog_1hop.b); pb->prog = full_progs[1];
        LedgerAcct *pc = ledger_find(&stamp_ledger, W.prog_2hop.b); pc->prog = full_progs[2];
    }
    for (uint32_t a = 0U; a < LEDGER_CAP; a++) stamp_ledger.entries[a].stamp = (TrjittPathStamp){ 1ULL + a, 0ULL };
    uint64_t t_stamp_w0 = mono_ns();
    for (uint32_t i = 0U; i < W.n_amm_txs; i++) {
        TrjittSimTx htx = W.txs[i];
        htx.host_rules = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE;
        htx.cu_limit   = 400000U;
        htx.heap_bytes = 32768U;

        TrjittPathAccount pac[16];
        LedgerAcct *precs[16];
        TrjittPathStamp stamps[16];
        for (uint32_t a = 0U; a < htx.static_accounts_len; a++) {
            LedgerAcct *r = ledger_find(&stamp_ledger, htx.static_accounts[a]);
            assert(r != NULL);
            precs[a] = r;
            stamps[a] = r->stamp;
            pac[a] = (TrjittPathAccount){
                .lamports   = &r->lamports,
                .data       = r->data,
                .owner      = r->owner,
                .data_len   = r->len,
                .program    = r->prog,
                .executable = r->executable
            };
        }
        /* Fee is taken prior to `HOST_FEE` path run */
        precs[0]->lamports -= 5000ULL;
        precs[0]->stamp.dirty |= 1ULL;
        stamps[0] = precs[0]->stamp;
        LazyWriteCtx wctx = { precs, pac, 0ULL };
        TrjittPathOutcome pout;
        int held = trjitt_path_run_write(pstore, &htx, pac, stamps, &slot_clock, NULL,
                                         stamped_ledger_write_cb, &wctx, &pout);
        assert(held == 1);
        if (memcmp(&pout.err, &ref_out[i].err, sizeof(TrjittSimErr)) != 0 ||
            pout.units_consumed != ref_out[i].units) {
            fprintf(stderr, "FAIL [ProvedTrace, stamps]: tx %u err/cu mismatch (got %u/%u/%" PRIu64 ", ref %u/%u/%" PRIu64 ")\n",
                    i, pout.err.kind, pout.err.custom_code, pout.units_consumed,
                    ref_out[i].err.kind, ref_out[i].err.custom_code, ref_out[i].units);
            total_diffs++;
        }
    }
    uint64_t stamp_amm_warm_ns = mono_ns() - t_stamp_w0;
    total_diffs += ledger_verify_parity("Proved Whole-Tx Trace with version stamps", &ref_ledger, &stamp_ledger);
    {
        uint64_t asked = 0ULL, known = 0ULL;
        fx_pre_counts(&asked, &known);
        printf("  version stamps: %" PRIu64 " runs asked the stamps, %" PRIu64 " knew the answer; %.0f ns a transaction, %.0f without\n",
               asked, known, (double)stamp_amm_warm_ns / W.n_amm_txs, (double)trace_amm_warm_ns / W.n_amm_txs);
        if (!known) { fprintf(stderr, "FAIL [ProvedTrace, stamps]: no guard was known from a stamp\n"); total_diffs++; }
    }

    /* ========================================================================
     * 4. Section C: Multi-Branch DLMM Router (~35% Cold) — `KindHandover`
     * ======================================================================== */
    TrjittHostConfig cfg_q, cfg_f;
    memset(&cfg_q, 0, sizeof(cfg_q));
    cfg_q.max_call_depth = 64U;
    cfg_q.stack_frame_size = 4096U;
    cfg_q.flags = TRJITT_HOST_FLAG_QUICK;
    cfg_f = cfg_q;
    cfg_f.flags = 0U;

    TrjittHostProgram *dlmm_q = NULL, *dlmm_f = NULL, *dlmm_cut = NULL;
    uint64_t t_dlmm_qc0 = mono_ns();
    assert(trjitt_host_compile_with_config((const uint8_t *)dlmm_prog.a.insns, dlmm_prog.a.n * 8ULL,
                                           0ULL, 3U, &cfg_q, &dlmm_q) == 0);
    uint64_t dlmm_q_comp_ns = mono_ns() - t_dlmm_qc0;

    uint64_t t_dlmm_fc0 = mono_ns();
    assert(trjitt_host_compile_with_config((const uint8_t *)dlmm_prog.a.insns, dlmm_prog.a.n * 8ULL,
                                           0ULL, 3U, &cfg_f, &dlmm_f) == 0);
    uint64_t dlmm_f_comp_ns = mono_ns() - t_dlmm_fc0;

    uint64_t t_dlmm_hc0 = mono_ns();
    assert(trjitt_host_compile_with_config((const uint8_t *)dlmm_prog.a.insns, dlmm_prog.a.n * 8ULL,
                                           dlmm_prog.pc_cut, 3U, &cfg_f, &dlmm_cut) == 0);
    uint64_t dlmm_cut_comp_ns = mono_ns() - t_dlmm_hc0;

    Scratch xr = scratch_new(), xq = scratch_new(), xf = scratch_new(), xh = scratch_new();

    uint8_t dlmm_init[N_DLMM_POOLS][DLMM_BYTES];
    uint8_t dlmm_ref [N_DLMM_POOLS][DLMM_BYTES];
    uint8_t dlmm_qmem[N_DLMM_POOLS][DLMM_BYTES];
    uint8_t dlmm_fmem[N_DLMM_POOLS][DLMM_BYTES];
    uint8_t dlmm_hmem[N_DLMM_POOLS][DLMM_BYTES];
    for (uint32_t p = 0U; p < N_DLMM_POOLS; p++) {
        memset(dlmm_init[p], 0, DLMM_BYTES);
        wr64(dlmm_init[p] + 0x00, 2000000000ULL + (uint64_t)p * 130000000ULL);
        wr64(dlmm_init[p] + 0x08, 4500000000ULL + (uint64_t)p * 210000000ULL);
        wr64(dlmm_init[p] + 0x18, 20ULL + (p & 3U) * 5ULL);
        wr64(dlmm_init[p] + 0x20, 12000000ULL + (uint64_t)p * 500000ULL);
        wr64(dlmm_init[p] + 0x28, 55000ULL + p * 100ULL);
        wr64(dlmm_init[p] + 0x30, 77000ULL + p * 200ULL);
    }
    memcpy(dlmm_ref,  dlmm_init, sizeof(dlmm_init));
    memcpy(dlmm_qmem, dlmm_init, sizeof(dlmm_init));
    memcpy(dlmm_fmem, dlmm_init, sizeof(dlmm_init));
    memcpy(dlmm_hmem, dlmm_init, sizeof(dlmm_init));

    /* Deterministic 34.9% cold branch schedule (67 / 192 cold, inside 20-50%) */
    uint32_t dlmm_cold_calls = 0U;
    uint64_t dlmm_interp_ns = 0ULL, dlmm_quick_ns = 0ULL, dlmm_full_ns = 0ULL, dlmm_hand_ns = 0ULL;

    for (uint32_t i = 0U; i < W.n_dlmm; i++) {
        uint32_t pool_id = (i * 3U + (i >> 3)) & (N_DLMM_POOLS - 1U);
        /* 7 of every 20 calls (35%) take unrecorded cold branches 1..3 */
        uint64_t branch = ((i % 20U) < 7U) ? (1ULL + (i % 3ULL)) : 0ULL;
        if (branch != 0ULL) dlmm_cold_calls++;
        uint64_t amt = 40000ULL + (uint64_t)i * 331ULL;

        wr64(dlmm_ref [pool_id] + 0x10, amt); wr64(dlmm_ref [pool_id] + 0x38, branch);
        wr64(dlmm_qmem[pool_id] + 0x10, amt); wr64(dlmm_qmem[pool_id] + 0x38, branch);
        wr64(dlmm_fmem[pool_id] + 0x10, amt); wr64(dlmm_fmem[pool_id] + 0x38, branch);
        wr64(dlmm_hmem[pool_id] + 0x10, amt); wr64(dlmm_hmem[pool_id] + 0x38, branch);

        TrjittNativeCtx cr, cq, cf, ch;
        memset(&cr, 0, sizeof(cr));
        cr.regs[1]  = 0x400000000ULL;
        cr.regs[10] = 0x200001000ULL;
        cr.cu       = 200000LL;
        cq = cf = ch = cr;
        scratch_reset(&xr, &cr); scratch_reset(&xq, &cq); scratch_reset(&xf, &cf); scratch_reset(&xh, &ch);

        cr.input_ptr = cr.input_wptr = dlmm_ref [pool_id]; cr.input_len = cr.input_wlen = DLMM_BYTES;
        cq.input_ptr = cq.input_wptr = dlmm_qmem[pool_id]; cq.input_len = cq.input_wlen = DLMM_BYTES;
        cf.input_ptr = cf.input_wptr = dlmm_fmem[pool_id]; cf.input_len = cf.input_wlen = DLMM_BYTES;
        ch.input_ptr = ch.input_wptr = dlmm_hmem[pool_id]; ch.input_len = ch.input_wlen = DLMM_BYTES;

        uint64_t t0 = mono_ns();
        ref_sbpf_exec(dlmm_prog.a.insns, dlmm_prog.a.n, &cr, NULL, NULL);
        dlmm_interp_ns += mono_ns() - t0;

        t0 = mono_ns();
        (void)trjitt_host_exec(dlmm_q, &cq);
        dlmm_quick_ns += mono_ns() - t0;

        t0 = mono_ns();
        (void)trjitt_host_exec(dlmm_f, &cf);
        dlmm_full_ns += mono_ns() - t0;

        t0 = mono_ns();
        int step = eval_dlmm_trace_prefix(&dlmm_prog, &ch, dlmm_hmem[pool_id]);
        if (step == 2) {
            (void)trjitt_host_exec(dlmm_cut, &ch);
        } else if (step == 0) {
            (void)trjitt_host_exec(dlmm_f, &ch);
        }
        dlmm_hand_ns += mono_ns() - t0;

        if (cq.exit_code != cr.exit_code || cf.exit_code != cr.exit_code || ch.exit_code != cr.exit_code ||
            cq.regs[0] != cr.regs[0] || cf.regs[0] != cr.regs[0] || ch.regs[0] != cr.regs[0] ||
            cq.cu != cr.cu || cf.cu != cr.cu || ch.cu != cr.cu ||
            scratch_differs(&xr, &xq) || scratch_differs(&xr, &xf) || scratch_differs(&xr, &xh) ||
            memcmp(dlmm_qmem[pool_id], dlmm_ref[pool_id], DLMM_BYTES) != 0 ||
            memcmp(dlmm_fmem[pool_id], dlmm_ref[pool_id], DLMM_BYTES) != 0 ||
            memcmp(dlmm_hmem[pool_id], dlmm_ref[pool_id], DLMM_BYTES) != 0) {
            fprintf(stderr, "FAIL [DLMM KindHandover]: call %u (branch %" PRIu64 ") parity mismatch\n", i, branch);
            total_diffs++;
        }
    }

    /* ========================================================================
     * 5. Section D: Reader-Bot `u128` (`r0:r1`) Probes + `< 1 us` Fast-Miss Gate
     * ======================================================================== */
    TrjittHostProgram *probe_q = NULL, *probe_f = NULL;
    uint64_t t_pqc0 = mono_ns();
    assert(trjitt_host_compile_with_config((const uint8_t *)probe_prog.insns, probe_prog.n * 8ULL,
                                           0ULL, 3U, &cfg_q, &probe_q) == 0);
    uint64_t probe_q_comp_ns = mono_ns() - t_pqc0;

    uint64_t t_pfc0 = mono_ns();
    assert(trjitt_host_compile_with_config((const uint8_t *)probe_prog.insns, probe_prog.n * 8ULL,
                                           0ULL, 3U, &cfg_f, &probe_f) == 0);
    uint64_t probe_f_comp_ns = mono_ns() - t_pfc0;

    uint64_t probe_interp_ns = 0ULL, probe_quick_ns = 0ULL, probe_full_ns = 0ULL;
    uint32_t probe_stores = 0U;
    for (uint32_t i = 0U; i < W.n_probes; i++) {
        const LedgerAcct *pool_acc = ledger_find_const(&ref_ledger, W.pools[i & (N_POOLS - 1U)].b);
        assert(pool_acc != NULL);
        uint64_t rx  = rd64(pool_acc->data + 16);
        uint64_t ry  = rd64(pool_acc->data + 24);
        uint64_t bps = rd64(pool_acc->data + 32);
        uint64_t amt = 250000000ULL + (uint64_t)i * 19999999ULL;

        uint8_t pr_in[PROBE_BYTES], pq_in[PROBE_BYTES], pf_in[PROBE_BYTES];
        memset(pr_in, 0, PROBE_BYTES);
        wr64(pr_in + 0x00, DISC_READER_PROBE);
        wr64(pr_in + 0x08, rx);
        wr64(pr_in + 0x10, ry);
        wr64(pr_in + 0x18, amt);
        wr64(pr_in + 0x20, bps);
        memcpy(pq_in, pr_in, PROBE_BYTES);
        memcpy(pf_in, pr_in, PROBE_BYTES);

        TrjittNativeCtx cr, cq, cf;
        memset(&cr, 0, sizeof(cr));
        cr.regs[1]  = 0x400000000ULL;
        cr.regs[10] = 0x200001000ULL;
        cr.cu       = 50000LL;
        cq = cf = cr;
        scratch_reset(&xr, &cr); scratch_reset(&xq, &cq); scratch_reset(&xf, &cf);

        cr.input_ptr = cr.input_wptr = pr_in; cr.input_len = cr.input_wlen = PROBE_BYTES;
        cq.input_ptr = cq.input_wptr = pq_in; cq.input_len = cq.input_wlen = PROBE_BYTES;
        cf.input_ptr = cf.input_wptr = pf_in; cf.input_len = cf.input_wlen = PROBE_BYTES;

        uint64_t t0 = mono_ns();
        ref_sbpf_exec(probe_prog.insns, probe_prog.n, &cr, NULL, NULL);
        probe_interp_ns += mono_ns() - t0;

        t0 = mono_ns();
        (void)trjitt_host_exec(probe_q, &cq);
        probe_quick_ns += mono_ns() - t0;

        t0 = mono_ns();
        (void)trjitt_host_exec(probe_f, &cf);
        probe_full_ns += mono_ns() - t0;

        /* Check full 128-bit `r0:r1` + remaining CU + output memory parity! */
        if (cq.exit_code != cr.exit_code || cf.exit_code != cr.exit_code ||
            cq.regs[0] != cr.regs[0] || cf.regs[0] != cr.regs[0] ||
            cq.regs[1] != cr.regs[1] || cf.regs[1] != cr.regs[1] ||
            cq.cu != cr.cu || cf.cu != cr.cu ||
            scratch_differs(&xr, &xq) || scratch_differs(&xr, &xf) ||
            memcmp(pq_in, pr_in, PROBE_BYTES) != 0 ||
            memcmp(pf_in, pr_in, PROBE_BYTES) != 0) {
            fprintf(stderr, "FAIL [u128 Probe]: probe %u r0:r1/cu/mem mismatch\n", i);
            total_diffs++;
        }
        probe_stores += (uint32_t)stack_was_used(&xr);
    }
    if (probe_stores != W.n_probes || !scratch_clean(&xr) || !scratch_clean(&xq) || !scratch_clean(&xf) || !scratch_clean(&xh)) {
        fprintf(stderr, "FAIL [scratch]: %u of %u probes stored to the stack, or something wrote behind its frames\n", probe_stores, W.n_probes);
        total_diffs++;
    }

    /* Fast-Miss Pre-Guard Rejection Benchmark (`< 1 us` zero-copy miss!) */
    uint64_t poison_writes = 0ULL;
    uint32_t false_hits = 0U;
    double   fast_miss_ns_per_call = 0.0;
    uint64_t slot_miss_ns = 0ULL;
    {
        TrjittSimTx mtx = W.txs[0];
        uint8_t bad_ix_data[24];
        wr64(bad_ix_data + 0,  DISC_READER_PROBE); /* unrecorded reader-bot disc on 2-hop structure! */
        wr64(bad_ix_data + 8,  150000ULL);
        wr64(bad_ix_data + 16, 100ULL);
        TrjittSimCompiledIx mix = mtx.instructions[0];
        mix.data = bad_ix_data;
        mtx.instructions = &mix;
        mtx.host_rules   = TRJITT_SIM_HOST_LIMITS | TRJITT_SIM_HOST_FEE;
        mtx.cu_limit     = 400000U;
        mtx.heap_bytes   = 32768U;

        TrjittPathAccount mac[16];
        uint8_t pool_corrupt[POOL_BYTES];
        for (uint32_t a = 0U; a < mtx.static_accounts_len; a++) {
            LedgerAcct *r = ledger_find(&trace_ledger, mtx.static_accounts[a]);
            assert(r != NULL);
            mac[a] = (TrjittPathAccount){
                .lamports   = &r->lamports,
                .data       = r->data,
                .owner      = r->owner,
                .data_len   = r->len,
                .program    = r->prog,
                .executable = r->executable
            };
        }
        memcpy(pool_corrupt, mac[1].data, POOL_BYTES);
        wr64(pool_corrupt + 8, 2ULL); /* paused pool status = 2 -> account header guard miss! */

        const uint32_t timing_reps = 256U;
        TrjittPathOutcome mout;
        uint64_t t0 = mono_ns();
        for (uint32_t rep = 0U; rep < timing_reps; rep++) {
            for (uint32_t m = 0U; m < W.n_misses; m++) {
                if ((m & 1U) == 0U) {
                    wr64(bad_ix_data + 0, DISC_READER_PROBE + m);
                    mac[1].data = ledger_find(&trace_ledger, mtx.static_accounts[1])->data;
                    mtx.cu_limit = 400000U;
                } else if ((m & 3U) == 1U) {
                    wr64(bad_ix_data + 0, DISC_SWAP_2HOP);
                    mac[1].data = pool_corrupt;
                    mtx.cu_limit = 400000U;
                } else {
                    wr64(bad_ix_data + 0, DISC_SWAP_2HOP);
                    mac[1].data = ledger_find(&trace_ledger, mtx.static_accounts[1])->data;
                    mtx.cu_limit = 250U; /* CU-limit pre-guard miss */
                }
                int h = trjitt_path_run_write(pstore, &mtx, mac, NULL, &slot_clock, NULL,
                                              poison_write_cb, &poison_writes, &mout);
                if (h != 0) false_hits++;
            }
        }
        uint64_t elapsed = mono_ns() - t0;
        fast_miss_ns_per_call = (double)elapsed / (double)(timing_reps * W.n_misses);
        slot_miss_ns = (uint64_t)(fast_miss_ns_per_call * (double)W.n_misses);
    }

    if (false_hits != 0U || poison_writes != 0ULL) {
        fprintf(stderr, "FAIL [FastMiss]: false_hits=%u poison_writes=%" PRIu64 "\n",
                false_hits, poison_writes);
        total_diffs++;
    }
    if (getenv("TRJITT_TEST_TIMING") && fast_miss_ns_per_call >= 1000.0) {
        fprintf(stderr, "FAIL [FastMiss]: %.1f ns/miss exceeds 1000 ns (1 us) budget\n",
                fast_miss_ns_per_call);
        total_diffs++;
    }

    /* ========================================================================
     * 6. Aggregate Slot Cold + Warm Scoreboard
     * ======================================================================== */
    uint64_t interp_cold_total = interp_amm_cold_ns + subcall_interp_ns + dlmm_interp_ns + probe_interp_ns + slot_miss_ns;
    uint64_t interp_warm_total = interp_amm_warm_ns + subcall_interp_ns + dlmm_interp_ns + probe_interp_ns + slot_miss_ns;

    uint64_t quick_cold_total  = quick_amm_cold_ns + subcall_quick_ns + dlmm_q_comp_ns + dlmm_quick_ns +
                                 probe_q_comp_ns + probe_quick_ns + slot_miss_ns;
    uint64_t quick_warm_total  = quick_amm_warm_ns + subcall_quick_ns + dlmm_quick_ns + probe_quick_ns + slot_miss_ns;

    uint64_t full_cold_total   = full_amm_cold_ns + subcall_full_ns + dlmm_f_comp_ns + dlmm_full_ns +
                                 probe_f_comp_ns + probe_full_ns + slot_miss_ns;
    uint64_t full_warm_total   = full_amm_warm_ns + subcall_full_ns + dlmm_full_ns + probe_full_ns + slot_miss_ns;

    /* Proved Trace + KindHandover + FissionCut slot totals:
     *   - Cold: Full program compile + FissionCut extract/reduce/post + subcall trace record + KindHandover compile + probes
     *   - Warm (FissionCut): FissionCut warm reduce/post + warm subcall traces + warm KindHandover + probes + zero-copy misses
     *   - Warm (ProvedTrace): Proved whole-tx `trjitt_path_run_write` + subcall `trjitt_path_run_call` + KindHandover + probes + misses */
    uint64_t proved_fis_cold_total = full_compile_ns + fis_cold_ns + trace_record_ns + subcall_trace_ns +
                                     dlmm_cut_comp_ns + dlmm_hand_ns + probe_f_comp_ns + probe_full_ns + slot_miss_ns;
    uint64_t proved_fis_warm_total = fis_warm_ns + subcall_trace_ns + dlmm_hand_ns + probe_full_ns + slot_miss_ns;
    uint64_t proved_trc_warm_total = trace_amm_warm_ns + subcall_trace_ns + dlmm_hand_ns + probe_full_ns + slot_miss_ns;

    printf("====================================================================================================\n");
    printf(" Complected DeFi Slot Benchmark & Conformance Gate (%u calls, %u accounts, 16 Zipf pools)\n",
           total_slot_calls, W.init_ledger.count);
    printf("----------------------------------------------------------------------------------------------------\n");
    printf(" Workload Mix : %u 2-hop swaps (+%u inner T22/SPL CPIs), %u 1-hop swaps (+%u inner T22 CPIs),\n",
           W.n_2hop, W.n_2hop * 2U, W.n_1hop, W.n_1hop);
    printf("                %u standalone HOST_CALL(2) sub-calls, %u DLMM calls (%u cold = %.1f%% KindHandover),\n",
           W.n_subcalls, W.n_dlmm, dlmm_cold_calls, 100.0 * (double)dlmm_cold_calls / (double)W.n_dlmm);
    printf("                %u reader-bot u128 (r0:r1) probes, %u fast-miss guard probes\n",
           W.n_probes, W.n_misses);
    printf(" Zipf Hot Pools: pool[0]=%u swaps, pool[1]=%u swaps, pool[2]=%u swaps, pool[8]=%u swaps (Fission paths=%" PRIu64 ")\n",
           W.pool_hits[0], W.pool_hits[1], W.pool_hits[2], W.pool_hits[8],
           fstats.n_path0 + fstats.n_alt + fstats.n_noop);
    printf(" Fast-Miss Gate: %.1f ns/miss (zero-copy pre-guard prologue, %u false hits, %" PRIu64 " writes on miss)\n",
           fast_miss_ns_per_call, false_hits, poison_writes);
    printf("----------------------------------------------------------------------------------------------------\n");
    printf(" %-40s | %10s | %10s | %9s | %11s | %8s\n",
           "Execution Tier", "Cold (ms)", "Warm (ms)", "Warm/Call", "Warm Calls/s", "vs Interp");
    printf("----------------------------------------------------------------------------------------------------\n");
    printf(" %-40s | %10.3f | %10.3f | %7.2f us | %11.0f | %7.2fx\n",
           "Reference Interpreter (+Lean ExecSem)",
           (double)interp_cold_total / 1e6, (double)interp_warm_total / 1e6,
           (double)interp_warm_total / (1e3 * (double)total_slot_calls),
           1e9 * (double)total_slot_calls / (double)interp_warm_total,
           1.0);
    printf(" %-40s | %10.3f | %10.3f | %7.2f us | %11.0f | %7.2fx\n",
           "1-to-1 Native JIT (Quick)",
           (double)quick_cold_total / 1e6, (double)quick_warm_total / 1e6,
           (double)quick_warm_total / (1e3 * (double)total_slot_calls),
           1e9 * (double)total_slot_calls / (double)quick_warm_total,
           (double)interp_warm_total / (double)quick_warm_total);
    printf(" %-40s | %10.3f | %10.3f | %7.2f us | %11.0f | %7.2fx\n",
           "1-to-1 Native JIT (Full)",
           (double)full_cold_total / 1e6, (double)full_warm_total / 1e6,
           (double)full_warm_total / (1e3 * (double)total_slot_calls),
           1e9 * (double)total_slot_calls / (double)full_warm_total,
           (double)interp_warm_total / (double)full_warm_total);
    printf(" %-40s | %10.3f | %10.3f | %7.2f us | %11.0f | %7.2fx\n",
           "Proved Trace + KindHandover + FissionCut",
           (double)proved_fis_cold_total / 1e6, (double)proved_fis_warm_total / 1e6,
           (double)proved_fis_warm_total / (1e3 * (double)total_slot_calls),
           1e9 * (double)total_slot_calls / (double)proved_fis_warm_total,
           (double)interp_warm_total / (double)proved_fis_warm_total);
    printf(" %-40s | %10.3f | %10.3f | %7.2f us | %11.0f | %7.2fx\n",
           "Proved Whole-Tx/Sub-Call Trace + Handover",
           (double)(full_compile_ns + trace_record_ns + trace_amm_warm_ns + subcall_trace_ns +
                    dlmm_cut_comp_ns + dlmm_hand_ns + probe_f_comp_ns + probe_full_ns + slot_miss_ns) / 1e6,
           (double)proved_trc_warm_total / 1e6,
           (double)proved_trc_warm_total / (1e3 * (double)total_slot_calls),
           1e9 * (double)total_slot_calls / (double)proved_trc_warm_total,
           (double)interp_warm_total / (double)proved_trc_warm_total);
    printf("====================================================================================================\n");
    printf("PASS: complected_defi_slot (%u calls, %u trace hits, %.1f ns fast-miss, %u parity diffs)\n",
           total_slot_calls, trace_hits + W.n_subcalls, fast_miss_ns_per_call, total_diffs);

    /* Cleanup */
    scratch_free(&xh);
    scratch_free(&xf);
    scratch_free(&xq);
    scratch_free(&xr);
    trjitt_host_free(probe_f);
    trjitt_host_free(probe_q);
    trjitt_host_free(dlmm_cut);
    trjitt_host_free(dlmm_f);
    trjitt_host_free(dlmm_q);
    trjitt_path_store_free(pstore);
    for (int k = 0; k < 3; k++) if (full_progs[k]) trjitt_sim_program_release(full_progs[k]);
    trjitt_sim_snapshot_free(snap_full);
    trjitt_sim_program_store_free(full_store);
    ledger_free(&rec_state);
    ledger_free(&stamp_ledger);
    ledger_free(&trace_ledger);
    ledger_free(&fis_ledger);
    ledger_free(&full_ledger);
    ledger_free(&quick_ledger);
    ledger_free(&ref_ledger);
    free(full_out);
    free(quick_out);
    free(ref_out);
    free_defi_world(&W);

    return total_diffs == 0U ? 0 : 1;
}
