/* SPDX-License-Identifier: Apache-2.0 */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
/*
 * tests/diff_fuzz_gate.c
 *
 * Canonical hardened differential fuzzer gate across Quick, Full, Lazy (on x86-64),
 * formal Lean semantics (TRJITT_HOST_FLAG_EXEC_SEMANTICS), and a bit-exact C reference
 * interpreter over sBPF v0..v3:
 *
 *   - Exercises sBPF v0, v1, v2, and v3 encodings:
 *       * v3 dst-encoded `callx` (`0x8d`, reg in `dst`), v2 src-encoded `callx`,
 *         and v0/v1 imm-encoded `callx`;
 *       * internal `.callImm` (`0x85`, `src = 1`) DAGs and recursion up to depth 64
 *         (plus depth-overflow `TRJITT_HOST_EXIT_CALL_DEPTH`);
 *       * caller/callee stack-argument `[r10 + 0..+120]` and frame `[r10 - 256..-8]`
 *         loads/stores across fixed (`v0`/`v3`) and dynamic (`v1`/`v2`) frames;
 *       * `.rodata` constant and affine-offset loads (`0x0` on v3, `0x100000000` on v0..v2);
 *       * v2 moved memory classes, PQR (`uhmul`, `shmul`, `sdiv`, `smod`, `hor64`),
 *         `swapSubImm`, `explicitSignExt`, and v3 `JMP32`.
 *   - Exercises real host syscalls (`sol_memcpy_`, `sol_memmove_`, `sol_memset_`,
 *     `sol_memcmp_`, plus general C syscalls with deterministic argument and
 *     remaining-CU transcript hashing) and Copy-on-Write store retry (`wr_len = 0` /
 *     `TRJITT_EXT_REGION_COW` -> host stages private copy & opens writable view).
 *   - Sweeps CU budgets `0..max` verifying exact `OutOfCompute` (at instruction boundary)
 *     vs `SyscallAbort` (inside syscall) distinction, `halt_pc`, `fault_kind`, `r0`,
 *     remaining CUs, syscall transcript hash, and full writable guest memory.
 *   - Version, program family, reference, metering schedule and host wrapper are chosen independently
 *     (`strata_of`); a campaign fails unless every version x {DAG, deep recursion} cell was compared with
 *     the formal semantics and every legal opcode of every version was executed.
 *   - `--self-test-mutations`: runs reference, unmodified candidate and mutated candidate on the same program
 *     and budget. A mutation is killed only when the unmodified candidate agrees with the reference, the
 *     mutation was reached, and the two candidates differ in the observable the mutation aims at. Controls
 *     that must not count as kills, and faults planted in the generated programs' callee saves, are part of it.
 */

#include "trjitt_host.h"

#include <inttypes.h>
#include <pthread.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#define MM_RODATA_LEGACY UINT64_C(0x100000000)
#define MM_STACK_START   UINT64_C(0x200000000)
#define MM_HEAP_START    UINT64_C(0x300000000)
#define MM_INPUT_START   UINT64_C(0x400000000)

#define SYS_SOL_MEMCPY      0x717cc4a3U
#define SYS_SOL_MEMMOVE     0x434371f8U
#define SYS_SOL_MEMSET      0x3770fb22U
#define SYS_SOL_MEMCMP      0x5fdcde31U
#define SYS_TRANSCRIPT_MIX  0x11223344U
#define SYS_CALLEE_MUT      0x55667788U
#define SYS_COND_ABORT      0x99aabbccU
#define SYS_CALLX_ENTERED   0x2468ace1U   /* first instruction of a function that only callx enters */
#define SYS_PLANT_GUESSES   0x13579bdfU   /* same-page gate: the host writes the region guesses of its regime */
#define SYS_SEE_GUESSES     0x0fdb9753U   /* same-page gate: the host notes the guess the next access finds */

enum {
    MAX_SLOTS       = 1024,
    MAX_FUNCS       = 8,
    FRAME_SIZE      = 4096,
    MAX_DEPTH       = 64,
    MAX_STACK_BYTES = (MAX_DEPTH + 1) * FRAME_SIZE,
    RO_BYTES        = 256,
    HEAP_BYTES      = 512,
    ACCT_BYTES      = 256,
    NUM_ACCTS       = 3,
    INPUT_TOTAL     = NUM_ACCTS * ACCT_BYTES,
    MAX_EXT_REGIONS = 4,
    STACK_CANARY    = 64,
    SAVED_REGISTER_KILLS = 90,  /* percent of the programs in which a lost callee-saved register has to show */
    OPCODE_PROGRAMS = 5000      /* a campaign of this many executes every opcode */
};

enum {
    MUT_NONE             = 0,
    MUT_BAD_CALLX_REFUND = 1,
    MUT_CLOBBER_CALLEE   = 2,
    MUT_WRONG_SYS_OOC    = 3,
    MUT_STALE_COW        = 4,
    MUT_STALE_LAZY_READ  = 5,
    /* In the reference interpreter: a return leaves r6 + k as the callee had it. */
    MUT_LOSE_R6          = 6,
    MUT_LOSE_R9          = 9
};

/* The observable in which two outcomes differ first, in the order of `compare_outcomes`. */
typedef enum {
    DIFF_NONE       = 0,
    DIFF_HOST       = 1 << 0,
    DIFF_EXIT       = 1 << 1,
    DIFF_CU         = 1 << 2,
    DIFF_HALT       = 1 << 3,
    DIFF_R0         = 1 << 4,
    DIFF_FAULT      = 1 << 5,
    DIFF_TRANSCRIPT = 1 << 6,
    DIFF_STACK      = 1 << 7,
    DIFF_HEAP       = 1 << 8,
    DIFF_ACCT       = 1 << 9
} DiffKind;

static uint64_t mix64(uint64_t x) {
    x ^= x >> 30;
    x *= UINT64_C(0xBF58476D1CE4E5B9);
    x ^= x >> 27;
    x *= UINT64_C(0x94D049BB133111EB);
    return x ^ (x >> 31);
}

static uint64_t prng_next(uint64_t *state) {
    *state += UINT64_C(0x9E3779B97F4A7C15);
    return mix64(*state);
}

static uint32_t prng_u32(uint64_t *state, uint32_t bound) {
    return bound ? (uint32_t)(prng_next(state) % (uint64_t)bound) : 0U;
}

static double monotonic_sec(void) {
    struct timespec ts = {0, 0};
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

typedef struct {
    uint8_t  code[MAX_SLOTS * 8];
    uint8_t  is_lddw_hi[MAX_SLOTS];
    uint32_t n_slots;
    uint32_t sbpf_ver;
    uint32_t max_depth;
    uint64_t text_vaddr;
    uint64_t rodata_vaddr;
    uint32_t stack_len;
    int      flat_input_cow;
    int      heap_cow;
    int      lazy_read;
    int      use_answer_mem;
    uint8_t  ro_init[RO_BYTES];
    uint8_t  heap_init[HEAP_BYTES];
    uint8_t  in_init[INPUT_TOTAL];
    uint64_t reg_init[11];
} FuzzProg;

typedef struct {
    TrjittHostCtx   hctx;
    TrjittExtRegion ext[MAX_EXT_REGIONS];
    uint32_t        ext_count;
    _Alignas(16) uint8_t ro[RO_BYTES];
    _Alignas(16) uint8_t stack[MAX_STACK_BYTES];
    _Alignas(16) uint8_t heap_shared[HEAP_BYTES];
    _Alignas(16) uint8_t heap_priv[HEAP_BYTES];
    _Alignas(16) uint8_t in_shared[INPUT_TOTAL];
    _Alignas(16) uint8_t in_priv[INPUT_TOTAL];
    _Alignas(16) uint8_t blackhole[INPUT_TOTAL];
    uint32_t        stack_len;
    int             heap_upgraded;
    int             flat_in_upgraded;
    int             acct0_upgraded;
    uint64_t        transcript;
    uint32_t        cow_faults;
    uint32_t        sys_calls;
    int             mutation;
    uint32_t        mutation_fired;   /* times the active mutation changed something */
    uint32_t        callx_entries;    /* SYS_CALLX_ENTERED calls: functions entered by callx */
    uint64_t       *op_hits;          /* [256] opcodes the reference executed, or NULL */
} ExecWorld;

typedef struct {
    uint32_t exit_code;
    int64_t  cu;
    uint64_t halt_pc;
    uint32_t fault_kind;
    uint64_t fault_vaddr;
    uint32_t fault_len;
    uint64_t r0;
    uint64_t transcript;
} ExecSummary;

static void emit_raw(FuzzProg *p, uint8_t opc, uint8_t dst, uint8_t src, int16_t off, int32_t imm) {
    if (p->n_slots >= MAX_SLOTS) {
        fprintf(stderr, "diff_fuzz_gate: generated program exceeds %d slots\n", MAX_SLOTS);
        abort();
    }
    uint8_t *w = p->code + (size_t)p->n_slots * 8U;
    uint8_t regs = (uint8_t)(((src & 0x0FU) << 4) | (dst & 0x0FU));
    uint32_t uimm = (uint32_t)imm;
    w[0] = opc;
    w[1] = regs;
    memcpy(w + 2, &off, 2);
    memcpy(w + 4, &uimm, 4);
    p->is_lddw_hi[p->n_slots] = 0U;
    p->n_slots++;
}

static void emit_lddw(FuzzProg *p, uint8_t dst, uint64_t val) {
    if (p->sbpf_ver == 2U) {
        emit_raw(p, 0xb4U, dst, 0U, 0, (int32_t)(uint32_t)(val & UINT64_C(0xFFFFFFFF)));
        emit_raw(p, 0xf7U, dst, 0U, 0, (int32_t)(uint32_t)(val >> 32));
        return;
    }
    emit_raw(p, 0x18U, dst, 0U, 0, (int32_t)(uint32_t)(val & UINT64_C(0xFFFFFFFF)));
    emit_raw(p, 0x00U, 0U, 0U, 0, (int32_t)(uint32_t)(val >> 32));
    p->is_lddw_hi[p->n_slots - 1U] = 1U;
}

static uint8_t opc_ldx(uint32_t ver, unsigned w_idx) {
    static const uint8_t classic[4] = {0x71U, 0x69U, 0x61U, 0x79U};
    static const uint8_t moved[4]   = {0x2cU, 0x3cU, 0x8cU, 0x9cU};
    return (ver == 2U) ? moved[w_idx & 3U] : classic[w_idx & 3U];
}

static uint8_t opc_stx(uint32_t ver, unsigned w_idx) {
    static const uint8_t classic[4] = {0x73U, 0x6bU, 0x63U, 0x7bU};
    static const uint8_t moved[4]   = {0x2fU, 0x3fU, 0x8fU, 0x9fU};
    return (ver == 2U) ? moved[w_idx & 3U] : classic[w_idx & 3U];
}

static uint8_t opc_stimm(uint32_t ver, unsigned w_idx) {
    static const uint8_t classic[4] = {0x72U, 0x6aU, 0x62U, 0x7aU};
    static const uint8_t moved[4]   = {0x27U, 0x37U, 0x87U, 0x97U};
    return (ver == 2U) ? moved[w_idx & 3U] : classic[w_idx & 3U];
}

static void emit_callx(FuzzProg *p, uint8_t reg) {
    if (p->sbpf_ver == 3U) {
        emit_raw(p, 0x8dU, reg, 0U, 0, 0);
    } else if (p->sbpf_ver == 2U) {
        emit_raw(p, 0x8dU, 0U, reg, 0, 0);
    } else {
        emit_raw(p, 0x8dU, 0U, 0U, 0, (int32_t)reg);
    }
}

/* Prepare `ExecWorld` identically before running either the C reference interpreter or `trjitt_host_exec`. */
static void init_world(ExecWorld *w, const FuzzProg *p, int64_t cu, int mutation) {
    /* Everything but the stack, of which only the advertised frames and a canary behind them are defined. */
    memset(w, 0, offsetof(ExecWorld, stack));
    memset((uint8_t *)w + offsetof(ExecWorld, heap_shared), 0, sizeof(*w) - offsetof(ExecWorld, heap_shared));
    w->stack_len = p->stack_len;
    if (w->stack_len + STACK_CANARY <= MAX_STACK_BYTES) memset(w->stack + w->stack_len, 0xC3, STACK_CANARY);
    w->mutation  = mutation;
    w->transcript = UINT64_C(0xCBF29CE484222325);

    memcpy(w->ro, p->ro_init, RO_BYTES);
    memcpy(w->heap_shared, p->heap_init, HEAP_BYTES);
    memcpy(w->in_shared, p->in_init, INPUT_TOTAL);
    memset(w->stack, 0, w->stack_len);
    /* Seed caller stack-argument slots at entry frame so `[r10 + 0..+120]` loads see deterministic data. */
    uint64_t entry_r10 = p->reg_init[10];
    if (entry_r10 >= MM_STACK_START && (entry_r10 - MM_STACK_START) + 128ULL <= (uint64_t)w->stack_len) {
        size_t off = (size_t)(entry_r10 - MM_STACK_START);
        for (size_t i = 0; i < 128U; i++) {
            w->stack[off + i] = (uint8_t)(0xA5U ^ (uint8_t)(i * 13U));
        }
    }

    TrjittNativeCtx *c = &w->hctx.native;
    for (int i = 0; i < 11; i++) c->regs[i] = p->reg_init[i];
    c->cu           = cu;
    c->rodata_ptr   = w->ro;
    c->rodata_len   = RO_BYTES;
    c->rodata_vaddr = p->rodata_vaddr;
    c->stack_ptr    = w->stack;
    c->stack_len    = w->stack_len;
    c->stack_wptr   = w->stack;
    c->stack_wlen   = w->stack_len;

    uint32_t n_ext = 0U;
    if (p->heap_cow) {
        c->heap_ptr  = NULL;
        c->heap_len  = 0ULL;
        c->heap_wptr = NULL;
        c->heap_wlen = 0ULL;
        w->ext[n_ext] = (TrjittExtRegion){
            .vm_addr      = MM_HEAP_START,
            .len          = HEAP_BYTES,
            .host_ptr     = w->heap_shared,
            .flags        = TRJITT_EXT_REGION_COW,
            .region_index = n_ext
        };
        n_ext++;
    } else {
        memcpy(w->heap_priv, p->heap_init, HEAP_BYTES);
        w->heap_upgraded = 1;
        c->heap_ptr  = w->heap_priv;
        c->heap_len  = HEAP_BYTES;
        c->heap_wptr = w->heap_priv;
        c->heap_wlen = HEAP_BYTES;
    }

    if (p->flat_input_cow) {
        c->input_ptr  = NULL;
        c->input_len  = 0ULL;
        c->input_wptr = NULL;
        c->input_wlen = 0ULL;
        w->ext[n_ext] = (TrjittExtRegion){
            .vm_addr      = MM_INPUT_START,
            .len          = INPUT_TOTAL,
            .host_ptr     = w->in_shared,
            .flags        = TRJITT_EXT_REGION_COW,
            .region_index = n_ext
        };
        n_ext++;
    } else {
        c->input_ptr  = NULL;
        c->input_len  = 0ULL;
        c->input_wptr = NULL;
        c->input_wlen = 0ULL;
        /* Acct 0: pending COW (and optional LAZY_READ with len=0) at `0x400000000` (`256 B`) */
        w->ext[n_ext] = (TrjittExtRegion){
            .vm_addr      = MM_INPUT_START,
            .len          = p->lazy_read ? 0ULL : ACCT_BYTES,
            .host_ptr     = w->in_shared,
            .flags        = TRJITT_EXT_REGION_COW | (p->lazy_read ? TRJITT_EXT_REGION_LAZY_READ : 0U),
            .region_index = n_ext
        };
        n_ext++;
        /* Acct 1: directly writable at `0x400001000` (`256 B`) */
        memcpy(w->in_priv + ACCT_BYTES, w->in_shared + ACCT_BYTES, ACCT_BYTES);
        w->ext[n_ext] = (TrjittExtRegion){
            .vm_addr      = MM_INPUT_START + UINT64_C(0x1000),
            .len          = ACCT_BYTES,
            .host_ptr     = w->in_priv + ACCT_BYTES,
            .flags        = TRJITT_EXT_REGION_WRITABLE,
            .region_index = n_ext
        };
        n_ext++;
        /* Acct 2: read-only (optional LAZY_READ with len=0) at `0x400002000` (`256 B`) */
        w->ext[n_ext] = (TrjittExtRegion){
            .vm_addr      = MM_INPUT_START + UINT64_C(0x2000),
            .len          = p->lazy_read ? 0ULL : ACCT_BYTES,
            .host_ptr     = w->in_shared + 2U * ACCT_BYTES,
            .flags        = p->lazy_read ? TRJITT_EXT_REGION_LAZY_READ : 0U,
            .region_index = n_ext
        };
        n_ext++;
    }

    w->ext_count         = n_ext;
    c->ext_regions_ptr   = (n_ext > 0U) ? w->ext : NULL;
    c->ext_regions_count = n_ext;
    w->hctx.host_data    = w;
    c->user_data         = w;
    if (n_ext > 0U) trjitt_host_guess_regions(c);
}

static const uint8_t *active_heap_bytes(const ExecWorld *w) {
    return w->heap_upgraded ? w->heap_priv : w->heap_shared;
}

static const uint8_t *active_acct_bytes(const ExecWorld *w, int flat_input_cow, unsigned idx) {
    if (flat_input_cow) {
        const uint8_t *base = w->flat_in_upgraded ? w->in_priv : w->in_shared;
        return base + (size_t)idx * ACCT_BYTES;
    }
    if (idx == 0U) return w->acct0_upgraded ? w->in_priv : w->in_shared;
    if (idx == 1U) return w->in_priv + ACCT_BYTES;
    return w->in_shared + 2U * ACCT_BYTES;
}

static int upgrade_cow_entry(ExecWorld *w, TrjittNativeCtx *c, uint32_t idx) {
    TrjittExtRegion *r = &w->ext[idx];
    if ((r->flags & TRJITT_EXT_REGION_COW) == 0U) return 0;
    w->cow_faults++;

    if (w->mutation == MUT_STALE_COW) {
        /* Synthetic fault 4: flip flag to WRITABLE on a throwaway scratch buffer without
         * refreshing the committed private backing buffer, losing the CoW store! */
        if ((r->flags & TRJITT_EXT_REGION_LAZY_READ) != 0U) r->len = ACCT_BYTES;
        memcpy(w->blackhole, r->host_ptr, (size_t)r->len);
        w->mutation_fired++;
        r->host_ptr = w->blackhole;
        r->flags    = TRJITT_EXT_REGION_WRITABLE;
        trjitt_host_guess_regions(c);
        return 1;
    }

    if (r->vm_addr == MM_HEAP_START && r->len == HEAP_BYTES) {
        memcpy(w->heap_priv, w->heap_shared, HEAP_BYTES);
        w->heap_upgraded = 1;
        r->host_ptr      = w->heap_priv;
        r->flags         = TRJITT_EXT_REGION_WRITABLE;
        trjitt_host_guess_regions(c);
        return 1;
    }
    if (r->vm_addr == MM_INPUT_START && r->len == INPUT_TOTAL) {
        memcpy(w->in_priv, w->in_shared, INPUT_TOTAL);
        w->flat_in_upgraded = 1;
        r->host_ptr         = w->in_priv;
        r->flags            = TRJITT_EXT_REGION_WRITABLE;
        trjitt_host_guess_regions(c);
        return 1;
    }
    if (r->vm_addr == MM_INPUT_START &&
        (r->len == ACCT_BYTES || (r->len == 0ULL && (r->flags & TRJITT_EXT_REGION_LAZY_READ) != 0U))) {
        memcpy(w->in_priv, w->in_shared, ACCT_BYTES);
        w->acct0_upgraded = 1;
        r->host_ptr       = w->in_priv;
        r->len            = ACCT_BYTES;
        r->flags          = TRJITT_EXT_REGION_WRITABLE;
        trjitt_host_guess_regions(c);
        return 1;
    }
    return 0;
}

static int open_lazy_read_entry(ExecWorld *w, TrjittNativeCtx *c, uint32_t idx) {
    TrjittExtRegion *r = &w->ext[idx];
    if ((r->flags & TRJITT_EXT_REGION_LAZY_READ) == 0U) return 0;
    w->cow_faults++;
    if (w->mutation == MUT_STALE_LAZY_READ) {
        /* Synthetic fault 5: open lazy-read region pointing at zeroed scratch instead of backing bytes! */
        memset(w->blackhole + 2U * ACCT_BYTES, 0, ACCT_BYTES);
        w->mutation_fired++;
        r->host_ptr = w->blackhole + 2U * ACCT_BYTES;
        r->len      = ACCT_BYTES;
        r->flags   &= ~TRJITT_EXT_REGION_LAZY_READ;
        trjitt_host_guess_regions(c);
        return 1;
    }
    if ((r->vm_addr == MM_INPUT_START || r->vm_addr == MM_INPUT_START + UINT64_C(0x2000)) &&
        r->len == 0ULL) {
        r->len    = ACCT_BYTES;
        r->flags &= ~TRJITT_EXT_REGION_LAZY_READ;
        trjitt_host_guess_regions(c);
        return 1;
    }
    return 0;
}

static uint8_t *translate_slice(ExecWorld *w, TrjittNativeCtx *c, uint64_t vaddr, uint64_t len,
                                int is_store, int allow_cow_upgrade) {
    if (len == 0ULL) return NULL;
    if (vaddr >= MM_STACK_START && vaddr - MM_STACK_START <= c->stack_len &&
        len <= c->stack_len - (vaddr - MM_STACK_START)) {
        if (is_store && (c->stack_wptr == NULL || vaddr - MM_STACK_START > c->stack_wlen ||
                         len > c->stack_wlen - (vaddr - MM_STACK_START))) {
            return NULL;
        }
        return (is_store ? c->stack_wptr : c->stack_ptr) + (vaddr - MM_STACK_START);
    }
    if (c->input_len > 0ULL && vaddr >= MM_INPUT_START && vaddr - MM_INPUT_START <= c->input_len &&
        len <= c->input_len - (vaddr - MM_INPUT_START)) {
        if (!is_store) return c->input_ptr + (vaddr - MM_INPUT_START);
        if (c->input_wptr != NULL && vaddr - MM_INPUT_START <= c->input_wlen &&
            len <= c->input_wlen - (vaddr - MM_INPUT_START)) {
            return c->input_wptr + (vaddr - MM_INPUT_START);
        }
    }
    if (c->heap_len > 0ULL && vaddr >= MM_HEAP_START && vaddr - MM_HEAP_START <= c->heap_len &&
        len <= c->heap_len - (vaddr - MM_HEAP_START)) {
        if (!is_store) return c->heap_ptr + (vaddr - MM_HEAP_START);
        if (c->heap_wptr != NULL && vaddr - MM_HEAP_START <= c->heap_wlen &&
            len <= c->heap_wlen - (vaddr - MM_HEAP_START)) {
            return c->heap_wptr + (vaddr - MM_HEAP_START);
        }
    }
    if (!is_store && c->rodata_len > 0ULL && vaddr >= c->rodata_vaddr &&
        vaddr - c->rodata_vaddr <= c->rodata_len &&
        len <= c->rodata_len - (vaddr - c->rodata_vaddr)) {
        return c->rodata_ptr + (vaddr - c->rodata_vaddr);
    }
    for (uint32_t i = 0U; i < w->ext_count; i++) {
        TrjittExtRegion *r = &w->ext[i];
        if (vaddr < r->vm_addr) break;
        if (i + 1U < w->ext_count && vaddr >= w->ext[i + 1U].vm_addr) continue;
        if (allow_cow_upgrade && !is_store && (r->flags & TRJITT_EXT_REGION_LAZY_READ) != 0U) {
            (void)open_lazy_read_entry(w, c, i);
        } else if (allow_cow_upgrade && is_store && (r->flags & TRJITT_EXT_REGION_COW) != 0U &&
                   (r->flags & TRJITT_EXT_REGION_LAZY_READ) != 0U &&
                   vaddr - r->vm_addr <= ACCT_BYTES && len <= ACCT_BYTES - (vaddr - r->vm_addr)) {
            if (upgrade_cow_entry(w, c, i)) return r->host_ptr + (vaddr - r->vm_addr);
        }
        if (vaddr - r->vm_addr <= r->len && len <= r->len - (vaddr - r->vm_addr)) {
            if (!is_store) return r->host_ptr + (vaddr - r->vm_addr);
            if ((r->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) ==
                TRJITT_EXT_REGION_WRITABLE) {
                return r->host_ptr + (vaddr - r->vm_addr);
            }
            if (allow_cow_upgrade && (r->flags & TRJITT_EXT_REGION_COW) != 0U) {
                if (upgrade_cow_entry(w, c, i)) return r->host_ptr + (vaddr - r->vm_addr);
            }
            return NULL;
        }
    }
    return NULL;
}

static void record_transcript(ExecWorld *w, uint32_t sys_id, const uint64_t regs[11], int64_t cu) {
    uint64_t h = w->transcript;
    h = mix64(h ^ (uint64_t)sys_id);
    h = mix64(h ^ regs[1]);
    h = mix64(h ^ regs[2]);
    h = mix64(h ^ regs[3]);
    h = mix64(h ^ regs[4]);
    h = mix64(h ^ regs[5]);
    h = mix64(h ^ (uint64_t)cu);
    w->transcript = h;
}

static int64_t stop_with(TrjittNativeCtx *c, uint32_t code);

/* What every host does with a call the units do not pay for: it fails as a call, and none are left. */
static int64_t stop_unpaid(TrjittNativeCtx *c) {
    c->cu = 0;
    return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
}

static int64_t stop_with(TrjittNativeCtx *c, uint32_t code) {
    c->exit_code = code;
    return (int64_t)code;
}

static int64_t host_syscall_cb(TrjittNativeCtx *c) {
    ExecWorld *w = (ExecWorld *)c->user_data;
    if (w == NULL || (uintptr_t)w > UINT64_C(0x00007FFFFFFFFFFF)) {
        w = (ExecWorld *)trjitt_host_ctx_data(c);
    }

    if (c->fault_kind == TRJITT_FAULT_LOAD_AV) {
        uint8_t *p = translate_slice(w, c, c->fault_vaddr, c->fault_len, 0, 1);
        if (p == NULL) return stop_with(c, TRJITT_HOST_EXIT_ACCESS_VIOL);
        c->fault_kind  = 0U;
        c->fault_vaddr = 0ULL;
        c->fault_len   = 0U;
        c->exit_code   = 0U;
        return 0;
    }
    if (c->fault_kind == TRJITT_FAULT_STORE_AV) {
        uint8_t *p = translate_slice(w, c, c->fault_vaddr, c->fault_len, 1, 1);
        if (p == NULL) return stop_with(c, TRJITT_HOST_EXIT_ACCESS_VIOL);
        c->fault_kind  = 0U;
        c->fault_vaddr = 0ULL;
        c->fault_len   = 0U;
        c->exit_code   = 0U;
        return 0;
    }

    uint32_t id = c->syscall_id;
    if (id == SYS_CALLX_ENTERED) {
        w->callx_entries++;
        c->regs[0] = 0ULL;
        return 0;
    }
    w->sys_calls++;
    uint64_t a = c->regs[1], b = c->regs[2], n = c->regs[3], o = c->regs[4];

    if (id == SYS_SOL_MEMCPY || id == SYS_SOL_MEMMOVE ||
        id == SYS_SOL_MEMSET || id == SYS_SOL_MEMCMP) {
        uint64_t cost = (n / 250ULL > 10ULL) ? (n / 250ULL) : 10ULL;
        if (c->cu < 0 || (uint64_t)c->cu < cost) {
            if (w->mutation == MUT_WRONG_SYS_OOC) {
                /* Synthetic fault 3: report OOC instead of SYSCALL_ABORT on insufficient inside-syscall CU. */
                w->mutation_fired++;
                c->cu = 0;
                return stop_with(c, TRJITT_HOST_EXIT_OOC);
            }
            return stop_unpaid(c);
        }
        c->cu -= (int64_t)cost;
        if (id == SYS_SOL_MEMCMP) {
            const uint8_t *px = NULL, *py = NULL;
            if (n > 0ULL) {
                px = translate_slice(w, c, a, n, 0, 1);
                py = translate_slice(w, c, b, n, 0, 1);
                if (px == NULL || py == NULL) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
            }
            if ((o & 3ULL) != 0ULL) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
            uint8_t *out = translate_slice(w, c, o, 4ULL, 1, 1);
            if (out == NULL) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
            int32_t diff = 0;
            for (uint64_t i = 0ULL; i < n; i++) {
                if (px[i] != py[i]) {
                    diff = (int32_t)px[i] - (int32_t)py[i];
                    break;
                }
            }
            memcpy(out, &diff, 4);
            c->regs[0] = 0ULL;
            return 0;
        }
        if (n > 0ULL) {
            if (id == SYS_SOL_MEMCPY && ((a >= b ? a - b : b - a) < n)) {
                return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
            }
            const uint8_t *src = NULL;
            if (id != SYS_SOL_MEMSET) {
                src = translate_slice(w, c, b, n, 0, 1);
                if (src == NULL) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
            }
            uint8_t *dst = translate_slice(w, c, a, n, 1, 1);
            if (dst == NULL) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
            if (id == SYS_SOL_MEMSET) {
                memset(dst, (int)(b & 0xFFULL), (size_t)n);
            } else {
                /* Re-translate `src` after potential CoW upgrade of `dst` on shared backing memory. */
                src = translate_slice(w, c, b, n, 0, 1);
                memmove(dst, src, (size_t)n);
            }
        }
        c->regs[0] = 0ULL;
        return 0;
    }

    if (id == SYS_TRANSCRIPT_MIX) {
        if (w->mutation == MUT_BAD_CALLX_REFUND && w->callx_entries != 0U) {
            /* Synthetic fault 1: mis-account indirect-entry meter refund by +1 CU. */
            w->mutation_fired++;
            c->cu += 1;
        }
        record_transcript(w, id, c->regs, c->cu);
        uint64_t cost = 5ULL + (a & 7ULL);
        if (c->cu < 0 || (uint64_t)c->cu < cost) {
            return stop_unpaid(c);
        }
        c->cu -= (int64_t)cost;
        c->regs[0] = mix64(w->transcript ^ a ^ b ^ (uint64_t)c->cu);
        c->regs[1] = mix64(a + 1ULL);
        c->regs[2] = mix64(b + 2ULL);
        c->regs[3] = 0ULL;
        if (w->mutation == MUT_CLOBBER_CALLEE) {
            /* Synthetic fault 2: unexpected callee-saved register clobber across call/syscall. */
            w->mutation_fired++;
            c->regs[7] ^= UINT64_C(0xDEAD0000BEEF0001);
        }
        return 0;
    }

    if (id == SYS_CALLEE_MUT) {
        record_transcript(w, id, c->regs, c->cu);
        if (c->cu < 4) return stop_unpaid(c);
        c->cu -= 4;
        uint64_t k = mix64(c->regs[1] ^ c->regs[6] ^ c->regs[8] ^ (uint64_t)c->cu);
        c->regs[0] = k;
        c->regs[6] = mix64(k + 6ULL);
        c->regs[9] = mix64(k + 9ULL);
        return 0;
    }

    if (id == SYS_COND_ABORT) {
        record_transcript(w, id, c->regs, c->cu);
        if (c->cu < 3) return stop_unpaid(c);
        c->cu -= 3;
        if ((a & 3ULL) == 0ULL) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
        c->regs[0] = a + 1ULL;
        return 0;
    }

    return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
}

/* ============================================================================
 * Bit-Exact C Reference Interpreter for sBPF v0..v3 (matching Trjitt.Sbpf.runFuel)
 * ============================================================================ */

static uint64_t bswap16_u64(uint64_t x) {
    return ((x & 0x00FFULL) << 8) | ((x & 0xFF00ULL) >> 8);
}

static uint64_t bswap32_u64(uint64_t x) {
    return ((x & UINT64_C(0x000000FF)) << 24) |
           ((x & UINT64_C(0x0000FF00)) << 8)  |
           ((x & UINT64_C(0x00FF0000)) >> 8)  |
           ((x & UINT64_C(0xFF000000)) >> 24);
}

static uint64_t bswap64_u64(uint64_t x) {
    return (bswap32_u64(x & UINT64_C(0xFFFFFFFF)) << 32) | bswap32_u64(x >> 32);
}

static uint64_t arsh64_u64(uint64_t x, uint64_t sh) {
    uint64_t s = sh & 63ULL;
    uint64_t hi = x >> s;
    if ((x & UINT64_C(0x8000000000000000)) != 0ULL && s > 0ULL) {
        hi |= (~UINT64_C(0) << (64ULL - s));
    }
    return hi;
}

static uint64_t arsh32_u64(uint64_t x, uint64_t sh) {
    uint32_t x32 = (uint32_t)x;
    uint32_t s = (uint32_t)(sh & 31ULL);
    uint32_t hi = x32 >> s;
    if ((x32 & 0x80000000U) != 0U && s > 0U) {
        hi |= (~0U << (32U - s));
    }
    return (uint64_t)hi;
}

static int eval_jcc64(uint8_t hi_nib, uint64_t a, uint64_t b) {
    switch (hi_nib) {
    case 0x10U: return a == b;
    case 0x20U: return a > b;
    case 0x30U: return a >= b;
    case 0x40U: return (a & b) != 0ULL;
    case 0x50U: return a != b;
    case 0x60U: return (int64_t)a > (int64_t)b;
    case 0x70U: return (int64_t)a >= (int64_t)b;
    case 0xa0U: return a < b;
    case 0xb0U: return a <= b;
    case 0xc0U: return (int64_t)a < (int64_t)b;
    case 0xd0U: return (int64_t)a <= (int64_t)b;
    default:    return 0;
    }
}

static int eval_jcc32(uint8_t hi_nib, uint64_t a, uint64_t b) {
    uint32_t a32 = (uint32_t)a, b32 = (uint32_t)b;
    switch (hi_nib) {
    case 0x10U: return a32 == b32;
    case 0x20U: return a32 > b32;
    case 0x30U: return a32 >= b32;
    case 0x40U: return (a32 & b32) != 0U;
    case 0x50U: return a32 != b32;
    case 0x60U: return (int32_t)a32 > (int32_t)b32;
    case 0x70U: return (int32_t)a32 >= (int32_t)b32;
    case 0xa0U: return a32 < b32;
    case 0xb0U: return a32 <= b32;
    case 0xc0U: return (int32_t)a32 < (int32_t)b32;
    case 0xd0U: return (int32_t)a32 <= (int32_t)b32;
    default:    return 0;
    }
}

static ExecSummary run_ref_interp(const FuzzProg *p, ExecWorld *w) {
    typedef struct {
        uint64_t r6, r7, r8, r9, r10;
        uint32_t ret_pc;
    } RefFrame;

    RefFrame frames[MAX_DEPTH];
    memset(frames, 0, sizeof(frames));
    uint32_t depth = 0U;
    uint32_t pc = 0U;
    TrjittNativeCtx *c = &w->hctx.native;
    uint32_t ver = p->sbpf_ver;
    uint64_t frame_bump = (ver == 1U || ver == 2U) ? 0ULL : (uint64_t)FRAME_SIZE;

    for (;;) {
        if (c->cu <= 0) {
            c->exit_code = TRJITT_HOST_EXIT_OOC;
            c->halt_pc   = pc;
            break;
        }
        if (pc >= p->n_slots) {
            c->cu -= 1;
            c->exit_code = TRJITT_HOST_EXIT_OVERRUN;
            c->halt_pc   = pc;
            break;
        }
        if (p->is_lddw_hi[pc]) {
            c->cu -= 1;
            c->exit_code  = TRJITT_HOST_EXIT_INVALID_CALL;
            c->fault_kind = TRJITT_FAULT_UNSUPPORTED_INSN;
            c->halt_pc    = pc;
            break;
        }

        const uint8_t * raw = p->code + (size_t)pc * 8U;
        uint8_t opc = raw[0];
        uint8_t dst = raw[1] & 0x0FU;
        uint8_t src = (raw[1] >> 4) & 0x0FU;
        int16_t off = 0;
        int32_t simm = 0;
        memcpy(&off, raw + 2, 2);
        memcpy(&simm, raw + 4, 4);
        uint32_t uimm = (uint32_t)simm;
        uint64_t sext_imm = (uint64_t)(int64_t)simm;

        c->cu -= 1;
        if (w->op_hits != NULL) w->op_hits[opc]++;

        if (opc == 0x18U) {
            uint32_t hi = 0U;
            memcpy(&hi, raw + 12, 4);
            c->regs[dst] = (uint64_t)uimm | ((uint64_t)hi << 32);
            pc += 2U;
            continue;
        }

        uint32_t next_pc = pc + 1U;

        /* Memory loads & stores (classic v0/v1/v3 and moved v2). */
        int mem_kind = 0; /* 1=ldx, 2=stx, 3=stimm */
        uint32_t width = 0U;
        if (ver != 2U) {
            if (opc == 0x71U || opc == 0x69U || opc == 0x61U || opc == 0x79U) {
                mem_kind = 1;
                width = (opc == 0x71U) ? 1U : (opc == 0x69U) ? 2U : (opc == 0x61U) ? 4U : 8U;
            } else if (opc == 0x73U || opc == 0x6bU || opc == 0x63U || opc == 0x7bU) {
                mem_kind = 2;
                width = (opc == 0x73U) ? 1U : (opc == 0x6bU) ? 2U : (opc == 0x63U) ? 4U : 8U;
            } else if (opc == 0x72U || opc == 0x6aU || opc == 0x62U || opc == 0x7aU) {
                mem_kind = 3;
                width = (opc == 0x72U) ? 1U : (opc == 0x6aU) ? 2U : (opc == 0x62U) ? 4U : 8U;
            }
        } else {
            if (opc == 0x2cU || opc == 0x3cU || opc == 0x8cU || opc == 0x9cU) {
                mem_kind = 1;
                width = (opc == 0x2cU) ? 1U : (opc == 0x3cU) ? 2U : (opc == 0x8cU) ? 4U : 8U;
            } else if (opc == 0x2fU || opc == 0x3fU || opc == 0x8fU || opc == 0x9fU) {
                mem_kind = 2;
                width = (opc == 0x2fU) ? 1U : (opc == 0x3fU) ? 2U : (opc == 0x8fU) ? 4U : 8U;
            } else if (opc == 0x27U || opc == 0x37U || opc == 0x87U || opc == 0x97U) {
                mem_kind = 3;
                width = (opc == 0x27U) ? 1U : (opc == 0x37U) ? 2U : (opc == 0x87U) ? 4U : 8U;
            }
        }

        if (mem_kind == 1) {
            uint64_t addr = c->regs[src] + (uint64_t)(int64_t)off;
            uint8_t *ptr = translate_slice(w, c, addr, width, 0, 0);
            if (ptr == NULL) {
                c->fault_kind  = TRJITT_FAULT_LOAD_AV;
                c->fault_vaddr = addr;
                c->fault_len   = width;
                c->exit_code   = 0U;
                int64_t cb_rc  = host_syscall_cb(c);
                if (cb_rc == 0 && c->exit_code == 0U) {
                    ptr = translate_slice(w, c, addr, width, 0, 0);
                }
                if (ptr == NULL) {
                    c->exit_code   = TRJITT_HOST_EXIT_ACCESS_VIOL;
                    c->fault_kind  = TRJITT_FAULT_LOAD_AV;
                    c->fault_vaddr = addr;
                    c->fault_len   = width;
                    c->halt_pc     = pc;
                    break;
                }
            }
            uint64_t val = 0ULL;
            if (width == 1U) val = ptr[0];
            else if (width == 2U) { uint16_t t = 0; memcpy(&t, ptr, 2); val = t; }
            else if (width == 4U) { uint32_t t = 0; memcpy(&t, ptr, 4); val = t; }
            else { memcpy(&val, ptr, 8); }
            c->regs[dst] = val;
            pc = next_pc;
            continue;
        }
        if (mem_kind == 2 || mem_kind == 3) {
            uint64_t addr = c->regs[dst] + (uint64_t)(int64_t)off;
            uint64_t val  = (mem_kind == 2) ? c->regs[src] : sext_imm;
            uint8_t *ptr  = translate_slice(w, c, addr, width, 1, 0);
            if (ptr == NULL) {
                /* Attempt CoW store retry via `host_syscall_cb` (refunding 1 CU on retry). */
                c->fault_kind  = TRJITT_FAULT_STORE_AV;
                c->fault_vaddr = addr;
                c->fault_len   = width;
                c->exit_code   = 0U;
                int64_t cb_rc  = host_syscall_cb(c);
                if (cb_rc == 0 && c->exit_code == 0U) {
                    ptr = translate_slice(w, c, addr, width, 1, 0);
                }
                if (ptr == NULL) {
                    c->exit_code   = TRJITT_HOST_EXIT_ACCESS_VIOL;
                    c->fault_kind  = TRJITT_FAULT_STORE_AV;
                    c->fault_vaddr = addr;
                    c->fault_len   = width;
                    c->halt_pc     = pc;
                    break;
                }
            }
            if (width == 1U) ptr[0] = (uint8_t)val;
            else if (width == 2U) { uint16_t t = (uint16_t)val; memcpy(ptr, &t, 2); }
            else if (width == 4U) { uint32_t t = (uint32_t)val; memcpy(ptr, &t, 4); }
            else { memcpy(ptr, &val, 8); }
            pc = next_pc;
            continue;
        }

        /* Endianness (`0xd4` LE, `0xdc` BE). */
        if (opc == 0xd4U || opc == 0xdcU) {
            uint64_t x = c->regs[dst];
            if (opc == 0xd4U) {
                c->regs[dst] = (uimm == 16U) ? (x & 0xFFFFULL)
                             : (uimm == 32U) ? (x & UINT64_C(0xFFFFFFFF)) : x;
            } else {
                c->regs[dst] = (uimm == 16U) ? bswap16_u64(x)
                             : (uimm == 32U) ? bswap32_u64(x) : bswap64_u64(x);
            }
            pc = next_pc;
            continue;
        }

        /* Branches (`JA`, `JCC64`, and v3 `JCC32`). */
        if (opc == 0x05U) {
            pc = (uint32_t)((int32_t)next_pc + (int32_t)off);
            continue;
        }
        uint8_t cls = opc & 0x07U;
        if (cls == 0x05U && opc != 0x85U && opc != 0x95U && opc != 0x8dU) {
            int is_reg = (opc & 0x08U) != 0U;
            uint64_t rhs = is_reg ? c->regs[src] : sext_imm;
            if (eval_jcc64(opc & 0xF0U, c->regs[dst], rhs)) {
                pc = (uint32_t)((int32_t)next_pc + (int32_t)off);
            } else {
                pc = next_pc;
            }
            continue;
        }
        if (cls == 0x06U && ver == 3U) {
            int is_reg = (opc & 0x08U) != 0U;
            uint64_t rhs = is_reg ? c->regs[src] : sext_imm;
            if (eval_jcc32(opc & 0xF0U, c->regs[dst], rhs)) {
                pc = (uint32_t)((int32_t)next_pc + (int32_t)off);
            } else {
                pc = next_pc;
            }
            continue;
        }

        /* Calls & Exit. */
        if (opc == 0x85U) {
            if (src == 1U) {
                int64_t tgt_s = (int64_t)next_pc + (int64_t)simm;
                if (tgt_s < 0 || (uint64_t)tgt_s >= p->n_slots || p->is_lddw_hi[tgt_s]) {
                    c->exit_code  = TRJITT_HOST_EXIT_INVALID_CALL;
                    c->fault_kind = TRJITT_FAULT_UNSUPPORTED_INSN;
                    c->halt_pc    = pc;
                    break;
                }
                if (depth + 1U >= p->max_depth) {
                    c->exit_code = TRJITT_HOST_EXIT_CALL_DEPTH;
                    c->halt_pc   = pc;
                    break;
                }
                frames[depth] = (RefFrame){
                    c->regs[6], c->regs[7], c->regs[8], c->regs[9], c->regs[10], next_pc
                };
                depth++;
                c->regs[10] += frame_bump;
                pc = (uint32_t)tgt_s;
                continue;
            } else {
                c->syscall_id = uimm;
                c->fault_kind = 0U;
                c->exit_code  = 0U;
                int64_t cb_rc = host_syscall_cb(c);
                c->fault_kind = 0U;
                if (cb_rc != 0 || c->exit_code != 0U) {
                    if (c->exit_code == 0U) c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
                    c->halt_pc = pc;
                    break;
                }
                pc = next_pc;
                continue;
            }
        }
        if (opc == 0x8dU) {
            uint8_t r = (ver == 3U) ? dst : (ver == 2U) ? src : (uint8_t)uimm;
            if (depth + 1U >= p->max_depth) {
                c->exit_code = TRJITT_HOST_EXIT_CALL_DEPTH;
                c->halt_pc   = pc;
                break;
            }
            uint64_t vaddr = c->regs[r];
            if (vaddr < p->text_vaddr) {
                c->exit_code = TRJITT_HOST_EXIT_INVALID_CALL;
                c->halt_pc   = pc;
                break;
            }
            uint64_t tgt = (vaddr - p->text_vaddr) / 8ULL;
            if (tgt >= p->n_slots) {
                c->exit_code = TRJITT_HOST_EXIT_INVALID_CALL;
                c->halt_pc   = pc;
                break;
            }
            frames[depth] = (RefFrame){
                c->regs[6], c->regs[7], c->regs[8], c->regs[9], c->regs[10], next_pc
            };
            depth++;
            c->regs[10] += frame_bump;
            pc = (uint32_t)tgt;
            continue;
        }
        if (opc == 0x95U) {
            if (depth > 0U) {
                depth--;
                const int lost = (w->mutation >= MUT_LOSE_R6 && w->mutation <= MUT_LOSE_R9) ? w->mutation : 0;
                const uint64_t left = c->regs[lost];
                c->regs[6]  = frames[depth].r6;
                c->regs[7]  = frames[depth].r7;
                c->regs[8]  = frames[depth].r8;
                c->regs[9]  = frames[depth].r9;
                c->regs[10] = frames[depth].r10;
                if (lost != 0 && c->regs[lost] != left) {
                    w->mutation_fired++;
                    c->regs[lost] = left;
                }
                pc = frames[depth].ret_pc;
                continue;
            }
            c->exit_code = TRJITT_HOST_EXIT_OK;
            c->halt_pc   = pc;
            break;
        }

        /* v2 PQR class (`cls == 0x06`, `ver == 2`). */
        if (cls == 0x06U && ver == 2U) {
            int is_imm = (opc & 0x08U) == 0U;
            uint8_t hi = opc & 0xF0U;
            uint64_t a = c->regs[dst];
            uint64_t b = is_imm ? sext_imm : c->regs[src];
            uint32_t a32 = (uint32_t)a, b32 = (uint32_t)b;
            if (hi == 0x30U) {
                uint64_t d = is_imm ? (uint64_t)uimm : b;
                unsigned __int128 prod = (unsigned __int128)a * (unsigned __int128)d;
                c->regs[dst] = (uint64_t)(prod >> 64);
            } else if (hi == 0x40U) {
                if (b32 == 0U) {
                    c->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                    c->fault_kind = TRJITT_FAULT_DIV_BY_ZERO;
                    c->halt_pc = pc;
                    break;
                }
                c->regs[dst] = (uint64_t)(a32 / b32);
            } else if (hi == 0x50U) {
                uint64_t d = is_imm ? (uint64_t)uimm : b;
                if (d == 0ULL) {
                    c->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                    c->fault_kind = TRJITT_FAULT_DIV_BY_ZERO;
                    c->halt_pc = pc;
                    break;
                }
                c->regs[dst] = a / d;
            } else if (hi == 0x60U) {
                if (b32 == 0U) {
                    c->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                    c->fault_kind = TRJITT_FAULT_DIV_BY_ZERO;
                    c->halt_pc = pc;
                    break;
                }
                c->regs[dst] = (uint64_t)(a32 % b32);
            } else if (hi == 0x70U) {
                uint64_t d = is_imm ? (uint64_t)uimm : b;
                if (d == 0ULL) {
                    c->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                    c->fault_kind = TRJITT_FAULT_DIV_BY_ZERO;
                    c->halt_pc = pc;
                    break;
                }
                c->regs[dst] = a % d;
            } else if (hi == 0x80U) {
                c->regs[dst] = (uint64_t)(a32 * b32);
            } else if (hi == 0x90U) {
                c->regs[dst] = a * b;
            } else if (hi == 0xb0U) {
                __int128 prod = (__int128)(int64_t)a * (__int128)(int64_t)b;
                c->regs[dst] = (uint64_t)((unsigned __int128)prod >> 64);
            } else if (hi == 0xc0U || hi == 0xe0U) {
                if (b32 == 0U) {
                    c->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                    c->fault_kind = TRJITT_FAULT_DIV_BY_ZERO;
                    c->halt_pc = pc;
                    break;
                }
                if (a32 == 0x80000000U && b32 == 0xFFFFFFFFU) {
                    c->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                    c->fault_kind = TRJITT_FAULT_DIV_OVERFLOW;
                    c->halt_pc = pc;
                    break;
                }
                int32_t res = (hi == 0xc0U) ? ((int32_t)a32 / (int32_t)b32)
                                            : ((int32_t)a32 % (int32_t)b32);
                c->regs[dst] = (uint64_t)(uint32_t)res;
            } else if (hi == 0xd0U || hi == 0xf0U) {
                if (b == 0ULL) {
                    c->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                    c->fault_kind = TRJITT_FAULT_DIV_BY_ZERO;
                    c->halt_pc = pc;
                    break;
                }
                if (a == UINT64_C(0x8000000000000000) && b == UINT64_C(0xFFFFFFFFFFFFFFFF)) {
                    c->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                    c->fault_kind = TRJITT_FAULT_DIV_OVERFLOW;
                    c->halt_pc = pc;
                    break;
                }
                int64_t res = (hi == 0xd0U) ? ((int64_t)a / (int64_t)b)
                                            : ((int64_t)a % (int64_t)b);
                c->regs[dst] = (uint64_t)res;
            }
            pc = next_pc;
            continue;
        }

        /* Standard ALU32 (`cls == 0x04`) and ALU64 (`cls == 0x07`). */
        int is_imm = (opc & 0x08U) == 0U;
        uint8_t hi = opc & 0xF0U;
        if (cls == 0x04U) {
            uint32_t a32 = (uint32_t)c->regs[dst];
            uint32_t b32 = is_imm ? uimm : (uint32_t)c->regs[src];
            uint64_t out = 0ULL;
            if (hi == 0x00U) {
                uint32_t r = a32 + b32;
                out = (ver == 2U) ? (uint64_t)r : (uint64_t)(int64_t)(int32_t)r;
            } else if (hi == 0x10U) {
                uint32_t r = (is_imm && ver == 2U) ? (b32 - a32) : (a32 - b32);
                out = (ver == 2U) ? (uint64_t)r : (uint64_t)(int64_t)(int32_t)r;
            } else if (hi == 0x20U) {
                uint32_t r = a32 * b32;
                out = (ver == 2U) ? (uint64_t)r : (uint64_t)(int64_t)(int32_t)r;
            } else if (hi == 0x30U || hi == 0x90U) {
                if (b32 == 0U) {
                    c->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                    c->fault_kind = TRJITT_FAULT_DIV_BY_ZERO;
                    c->halt_pc = pc;
                    break;
                }
                out = (uint64_t)((hi == 0x30U) ? (a32 / b32) : (a32 % b32));
            } else if (hi == 0x40U) {
                out = (uint64_t)(a32 | b32);
            } else if (hi == 0x50U) {
                out = (uint64_t)(a32 & b32);
            } else if (hi == 0x60U) {
                out = (uint64_t)(a32 << (b32 & 31U));
            } else if (hi == 0x70U) {
                out = (uint64_t)(a32 >> (b32 & 31U));
            } else if (hi == 0x80U) {
                out = (uint64_t)(uint32_t)(0U - a32);
            } else if (hi == 0xa0U) {
                out = (uint64_t)(a32 ^ b32);
            } else if (hi == 0xb0U) {
                out = (!is_imm && ver == 2U) ? (uint64_t)(int64_t)(int32_t)b32 : (uint64_t)b32;
            } else if (hi == 0xc0U) {
                out = arsh32_u64(a32, b32);
            }
            c->regs[dst] = out;
            pc = next_pc;
            continue;
        }
        if (cls == 0x07U) {
            uint64_t a = c->regs[dst];
            uint64_t b = is_imm ? sext_imm : c->regs[src];
            uint64_t out = 0ULL;
            if (hi == 0x00U) {
                out = a + b;
            } else if (hi == 0x10U) {
                out = (is_imm && ver == 2U) ? (b - a) : (a - b);
            } else if (hi == 0x20U) {
                out = a * b;
            } else if (hi == 0x30U || hi == 0x90U) {
                if (b == 0ULL) {
                    c->exit_code = TRJITT_HOST_EXIT_DIV_ZERO;
                    c->fault_kind = TRJITT_FAULT_DIV_BY_ZERO;
                    c->halt_pc = pc;
                    break;
                }
                out = (hi == 0x30U) ? (a / b) : (a % b);
            } else if (hi == 0x40U) {
                out = a | b;
            } else if (hi == 0x50U) {
                out = a & b;
            } else if (hi == 0x60U) {
                out = a << (b & 63ULL);
            } else if (hi == 0x70U) {
                out = a >> (b & 63ULL);
            } else if (hi == 0x80U) {
                out = 0ULL - a;
            } else if (hi == 0xa0U) {
                out = a ^ b;
            } else if (hi == 0xb0U) {
                out = b;
            } else if (hi == 0xc0U) {
                out = arsh64_u64(a, b);
            } else if (hi == 0xf0U) {
                out = a | ((uint64_t)uimm << 32);
            }
            c->regs[dst] = out;
            pc = next_pc;
            continue;
        }

        fprintf(stderr, "diff_fuzz_gate: unhandled opcode 0x%02x at pc=%u ver=%u\n", opc, pc, ver);
        abort();
    }

    return (ExecSummary){
        .exit_code   = c->exit_code,
        .cu          = c->cu,
        .halt_pc     = c->halt_pc,
        .fault_kind  = c->fault_kind,
        .fault_vaddr = c->fault_vaddr,
        .fault_len   = c->fault_len,
        .r0          = c->regs[0],
        .transcript  = w->transcript
    };
}

/* `trjitt_host_exec` returns the guest's exit code, which is not negative, or an error of the host, which is.
 * 1: the program ran to a halt, and return value and context name the same exit code. */
static int exec_checked(const TrjittHostProgram *prog, TrjittNativeCtx *c, int64_t *rc_out) {
    const int64_t rc = trjitt_host_exec(prog, c);
    if (rc_out != NULL) *rc_out = rc;
    return rc >= 0 && rc == (int64_t)c->exit_code;
}

static ExecSummary run_jit_prog(const TrjittHostProgram *prog, const FuzzProg *p, ExecWorld *w,
                                int use_region_mem_wrap) {
    TrjittNativeCtx *c = &w->hctx.native;
    c->syscall_trampoline = host_syscall_cb;
    if (use_region_mem_wrap) {
        (void)trjitt_host_enable_region_mem(&w->hctx, 10ULL, 250ULL);
    }
    if (p->use_answer_mem) {
        c->halt_pc = TRJITT_HOST_ANSWER_MEM;
    }
    int64_t rc = 0;
    if (!exec_checked(prog, c, &rc)) {
        return (ExecSummary){ .exit_code = UINT32_MAX, .cu = rc };
    }
    return (ExecSummary){
        .exit_code   = c->exit_code,
        .cu          = c->cu,
        .halt_pc     = c->halt_pc,
        .fault_kind  = c->fault_kind,
        .fault_vaddr = c->fault_vaddr,
        .fault_len   = c->fault_len,
        .r0          = c->regs[0],
        .transcript  = w->transcript
    };
}

static DiffKind compare_outcomes(const FuzzProg *p, const ExecSummary *ref, const ExecWorld *rw,
                            const ExecSummary *got, const ExecWorld *gw, int exact,
                            char *why, size_t why_cap) {
    if (got->exit_code == UINT32_MAX || ref->exit_code == UINT32_MAX) {
        snprintf(why, why_cap, "host error rc got=%" PRId64 " ref=%" PRId64, got->cu, ref->cu);
        return DIFF_HOST;
    }
    if (got->exit_code != ref->exit_code) {
        snprintf(why, why_cap, "exit_code got=%u ref=%u (cu got=%" PRId64 " ref=%" PRId64 ")",
                 got->exit_code, ref->exit_code, got->cu, ref->cu);
        return DIFF_EXIT;
    }
    if (got->cu != ref->cu) {
        snprintf(why, why_cap, "cu got=%" PRId64 " ref=%" PRId64 " (exit=%u)",
                 got->cu, ref->cu, got->exit_code);
        return DIFF_CU;
    }
    /* An image that runs out of units answers for the code, the meter and its system calls. An interpreter (`exact`) for everything. */
    if (!exact && ref->exit_code == TRJITT_HOST_EXIT_OOC) {
        if (got->transcript == ref->transcript) return DIFF_NONE;
        snprintf(why, why_cap, "syscall transcript got=0x%" PRIx64 " ref=0x%" PRIx64 " (out of units)", got->transcript, ref->transcript);
        return DIFF_TRANSCRIPT;
    }
    if (got->halt_pc != ref->halt_pc) {
        snprintf(why, why_cap, "halt_pc got=%" PRIu64 " ref=%" PRIu64 " (exit=%u)",
                 got->halt_pc, ref->halt_pc, got->exit_code);
        return DIFF_HALT;
    }
    if (ref->exit_code == TRJITT_HOST_EXIT_OK && got->r0 != ref->r0) {
        snprintf(why, why_cap, "r0 got=0x%" PRIx64 " ref=0x%" PRIx64, got->r0, ref->r0);
        return DIFF_R0;
    }
    if ((ref->exit_code == TRJITT_HOST_EXIT_ACCESS_VIOL ||
         ref->exit_code == TRJITT_HOST_EXIT_DIV_ZERO) &&
        got->fault_kind != ref->fault_kind) {
        snprintf(why, why_cap, "fault_kind got=%u ref=%u", got->fault_kind, ref->fault_kind);
        return DIFF_FAULT;
    }
    if (ref->exit_code == TRJITT_HOST_EXIT_ACCESS_VIOL &&
        (got->fault_vaddr != ref->fault_vaddr || got->fault_len != ref->fault_len)) {
        snprintf(why, why_cap, "fault_addr/len got=(0x%" PRIx64 ",%u) ref=(0x%" PRIx64 ",%u)",
                 got->fault_vaddr, got->fault_len, ref->fault_vaddr, ref->fault_len);
        return DIFF_FAULT;
    }
    if (got->transcript != ref->transcript) {
        snprintf(why, why_cap, "syscall transcript got=0x%" PRIx64 " ref=0x%" PRIx64,
                 got->transcript, ref->transcript);
        return DIFF_TRANSCRIPT;
    }
    if (memcmp(gw->stack, rw->stack, p->stack_len) != 0) {
        for (uint32_t i = 0U; i < p->stack_len; i++) {
            if (gw->stack[i] != rw->stack[i]) {
                snprintf(why, why_cap, "stack[0x%x] got=0x%02x ref=0x%02x",
                         i, gw->stack[i], rw->stack[i]);
                break;
            }
        }
        return DIFF_STACK;
    }
    if (p->stack_len + STACK_CANARY <= MAX_STACK_BYTES) {
        for (uint32_t i = p->stack_len; i < p->stack_len + STACK_CANARY; i++) {
            if (gw->stack[i] != 0xC3U || rw->stack[i] != 0xC3U) {
                snprintf(why, why_cap, "a write behind the advertised stack at 0x%x", i);
                return DIFF_STACK;
            }
        }
    }
    const uint8_t *gh = active_heap_bytes(gw);
    const uint8_t *rh = active_heap_bytes(rw);
    if (memcmp(gh, rh, HEAP_BYTES) != 0) {
        snprintf(why, why_cap, "heap memory mismatch (upgraded got=%d ref=%d)",
                 gw->heap_upgraded, rw->heap_upgraded);
        return DIFF_HEAP;
    }
    for (unsigned a = 0U; a < NUM_ACCTS; a++) {
        const uint8_t *ga = active_acct_bytes(gw, p->flat_input_cow, a);
        const uint8_t *ra = active_acct_bytes(rw, p->flat_input_cow, a);
        if (memcmp(ga, ra, ACCT_BYTES) != 0) {
            snprintf(why, why_cap, "acct[%u] memory mismatch", a);
            return DIFF_ACCT;
        }
    }
    return DIFF_NONE;
}

/* ============================================================================
 * Structured sBPF v0..v3 Program Generator
 * ============================================================================ */

static void emit_mem_syscall_seq(FuzzProg *p, uint64_t *rng, uint32_t ver) {
    uint32_t which = prng_u32(rng, 4U);
    uint64_t dst_va = (prng_u32(rng, 3U) == 0U)
                        ? (MM_HEAP_START + 8ULL * (uint64_t)prng_u32(rng, 24U))
                        : (p->flat_input_cow
                             ? (MM_INPUT_START + 8ULL * (uint64_t)prng_u32(rng, 48U))
                             : (MM_INPUT_START + (prng_u32(rng, 2U) ? UINT64_C(0x1000) : 0ULL) +
                                8ULL * (uint64_t)prng_u32(rng, 16U)));
    uint64_t src_va = (prng_u32(rng, 3U) == 0U)
                        ? (p->rodata_vaddr + 8ULL * (uint64_t)prng_u32(rng, 16U))
                        : (p->flat_input_cow
                             ? (MM_INPUT_START + 8ULL * (uint64_t)prng_u32(rng, 48U))
                             : (MM_INPUT_START + UINT64_C(0x2000) + 8ULL * (uint64_t)prng_u32(rng, 16U)));
    uint32_t len = 8U * (1U + prng_u32(rng, 6U));

    /* Occasionally force overlapping `sol_memmove_` or `sol_memcpy_` or RO write refusal. */
    if (prng_u32(rng, 10U) == 0U) {
        src_va = dst_va + 4ULL;
    } else if (prng_u32(rng, 16U) == 0U && !p->flat_input_cow) {
        dst_va = MM_INPUT_START + UINT64_C(0x2000) + 8ULL; /* read-only acct 2 */
    }

    if (which == 0U || which == 1U) {
        emit_lddw(p, 1U, dst_va);
        emit_lddw(p, 2U, src_va);
        emit_raw(p, 0xb7U, 3U, 0U, 0, (int32_t)len);
        emit_raw(p, 0x85U, 0U, 0U, 0,
                 (int32_t)((which == 0U) ? SYS_SOL_MEMCPY : SYS_SOL_MEMMOVE));
    } else if (which == 2U) {
        emit_lddw(p, 1U, dst_va);
        emit_raw(p, 0xb7U, 2U, 0U, 0, (int32_t)(0x11U + prng_u32(rng, 200U)));
        emit_raw(p, 0xb7U, 3U, 0U, 0, (int32_t)len);
        emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)SYS_SOL_MEMSET);
    } else {
        emit_lddw(p, 1U, dst_va);
        emit_lddw(p, 2U, src_va);
        emit_raw(p, 0xb7U, 3U, 0U, 0, (int32_t)len);
        emit_raw(p, 0xbfU, 4U, 10U, 0, 0);
        emit_raw(p, 0x07U, 4U, 0U, 0, -16);
        emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)SYS_SOL_MEMCMP);
        emit_raw(p, opc_ldx(ver, 2U), 0U, 10U, -16, 0);
    }
}

/* What a program index stands for. Four consecutive programs form a block and differ in the version only; every other choice
 * depends on the block, with periods that share no factor, so that no choice implies another. Any 1000 programs from 0 on
 * reach every version x family x reference cell. */
typedef struct {
    uint32_t ver;
    uint32_t ordinal;     /* of the block among the blocks of its family */
    int      recursion;
    int      semantics;   /* compared with the formal semantics too */
    int      dense;       /* every budget from 0 on, not a few of them */
    int      region_mem;  /* memory system calls answered by the library's own handler, where the memory allows it */
} Strata;

static Strata strata_of(uint32_t prog_idx) {
    const uint32_t block = prog_idx >> 2;
    Strata st = { .ver = prog_idx & 3U, .ordinal = block, .recursion = (block % 32U) == 0U };
    if (st.recursion) st.ordinal = block / 32U;
    st.semantics  = st.recursion ? (st.ordinal % 3U) == 0U : (block % 61U) == 5U;
    st.dense      = block < 16U || (block % 241U) == 7U;
    st.region_mem = (block % 7U) == 3U;
    return st;
}

/* Every opcode the verifier of version `ver` accepts; the second word of `lddw` is no opcode. */
static int legal_opcode(uint32_t ver, uint32_t opc) {
    static const uint8_t all[] = {
        0x04U, 0x14U, 0x44U, 0x54U, 0x64U, 0x74U, 0xa4U, 0xb4U, 0xc4U, 0x0cU, 0x1cU, 0x4cU, 0x5cU, 0x6cU, 0x7cU, 0xacU, 0xbcU, 0xccU,
        0x07U, 0x17U, 0x47U, 0x57U, 0x67U, 0x77U, 0xa7U, 0xb7U, 0xc7U, 0x0fU, 0x1fU, 0x4fU, 0x5fU, 0x6fU, 0x7fU, 0xafU, 0xbfU, 0xcfU,
        0x05U, 0x15U, 0x25U, 0x35U, 0x45U, 0x55U, 0x65U, 0x75U, 0xa5U, 0xb5U, 0xc5U, 0xd5U,
        0x1dU, 0x2dU, 0x3dU, 0x4dU, 0x5dU, 0x6dU, 0x7dU, 0xadU, 0xbdU, 0xcdU, 0xddU, 0xdcU, 0x85U, 0x8dU, 0x95U
    };
    static const uint8_t classic[] = {   /* v0, v1, v3 */
        0x18U, 0x24U, 0x34U, 0x84U, 0x94U, 0x2cU, 0x3cU, 0x9cU, 0x27U, 0x37U, 0x87U, 0x97U, 0x2fU, 0x3fU, 0x9fU, 0xd4U,
        0x61U, 0x69U, 0x71U, 0x79U, 0x62U, 0x6aU, 0x72U, 0x7aU, 0x63U, 0x6bU, 0x73U, 0x7bU
    };
    static const uint8_t v2[] = {
        0xf7U, 0x2cU, 0x3cU, 0x8cU, 0x9cU, 0x27U, 0x37U, 0x87U, 0x97U, 0x2fU, 0x3fU, 0x8fU, 0x9fU,
        0x36U, 0x46U, 0x56U, 0x66U, 0x76U, 0x86U, 0x96U, 0xb6U, 0xc6U, 0xd6U, 0xe6U, 0xf6U,
        0x3eU, 0x4eU, 0x5eU, 0x6eU, 0x7eU, 0x8eU, 0x9eU, 0xbeU, 0xceU, 0xdeU, 0xeeU, 0xfeU
    };
    static const uint8_t v3[] = {
        0x16U, 0x26U, 0x36U, 0x46U, 0x56U, 0x66U, 0x76U, 0xa6U, 0xb6U, 0xc6U, 0xd6U,
        0x1eU, 0x2eU, 0x3eU, 0x4eU, 0x5eU, 0x6eU, 0x7eU, 0xaeU, 0xbeU, 0xceU, 0xdeU
    };
    if (memchr(all, (int)opc, sizeof(all)) != NULL) return 1;
    if (memchr(ver == 2U ? v2 : classic, (int)opc, ver == 2U ? sizeof(v2) : sizeof(classic)) != NULL) return 1;
    return ver == 3U && memchr(v3, (int)opc, sizeof(v3)) != NULL;
}

/* Behind a call, before the pointers are set up again: r6..r9 go into the frame, where a later write to r0 cannot hide them,
 * and at times into r0 as well. */
static void emit_observe_saved(FuzzProg *p, uint64_t *rng, uint32_t ver) {
    const int16_t bank = (int16_t)(32 * (int)prng_u32(rng, 3U));
    const int16_t at = (int16_t)((ver == 1U || ver == 2U) ? 136 + bank : -160 - bank);
    for (uint8_t k = 0U; k < 4U; k++) emit_raw(p, opc_stx(ver, 3U), 10U, (uint8_t)(6U + k), (int16_t)(at + 8 * k), 0);
    if (prng_u32(rng, 2U) == 0U) {
        emit_raw(p, 0xafU, 0U, 7U, 0, 0);
        emit_raw(p, 0x0fU, 0U, 8U, 0, 0);
        emit_raw(p, 0xafU, 0U, 9U, 0, 0);
    }
}

static void generate_deep_recursion_prog(FuzzProg *p, uint64_t *rng, uint32_t prog_idx) {
    const Strata st = strata_of(prog_idx);
    uint32_t ver = st.ver;
    memset(p, 0, sizeof(*p));
    p->sbpf_ver      = ver;
    p->max_depth     = MAX_DEPTH;
    p->text_vaddr    = (ver == 3U && (st.ordinal & 2U)) ? 0ULL : MM_RODATA_LEGACY;
    p->rodata_vaddr  = (ver == 3U) ? 0ULL : MM_RODATA_LEGACY;
    p->stack_len     = (ver == 1U || ver == 2U) ? (32U * FRAME_SIZE) : ((MAX_DEPTH + 1U) * FRAME_SIZE);
    p->flat_input_cow = (int)(prng_u32(rng, 2U));
    p->heap_cow       = 1;
    p->use_answer_mem = 0;

    for (size_t i = 0; i < RO_BYTES; i++) p->ro_init[i] = (uint8_t)prng_next(rng);
    for (size_t i = 0; i < HEAP_BYTES; i++) p->heap_init[i] = (uint8_t)prng_next(rng);
    for (size_t i = 0; i < INPUT_TOTAL; i++) p->in_init[i] = (uint8_t)prng_next(rng);

    /* Target recursion depth: either 63 calls (64 active frames -> OK!) or 64 calls (65 -> CALL_DEPTH!). */
    uint32_t target_calls = (st.ordinal & 1U) ? 64U : 63U;
    for (int r = 1; r < 10; r++) p->reg_init[r] = mix64((uint64_t)prog_idx * 17ULL + (uint64_t)r);
    p->reg_init[1]  = target_calls;
    p->reg_init[10] = (ver == 1U || ver == 2U)
                        ? (MM_STACK_START + (uint64_t)p->stack_len - 256ULL)
                        : (MM_STACK_START + (uint64_t)FRAME_SIZE);

    /* Recursive function at pc=0:
     *   if v1/v2: add64 r10, -256
     *   save r6, store caller arg `[r10 + 16]` & frame `[r10 - 8]`,
     *   if r1 == 0 goto base_case
     *   r1 -= 1; call self (either `.callImm 0` or `callx`); r0 += r6
     *   base_case: if v1/v2: add64 r10, +256; exit */
    if (ver == 1U || ver == 2U) emit_raw(p, 0x07U, 10U, 0U, 0, -256);
    emit_raw(p, 0xbfU, 6U, 1U, 0, 0);
    emit_raw(p, opc_stx(ver, 3U), 10U, 6U, -8, 0);
    emit_raw(p, opc_stx(ver, 3U), 10U, 6U, 16, 0);
    uint32_t jcc_pc = p->n_slots;
    emit_raw(p, 0x15U, 1U, 0U, 0, 0); /* patched to base_pc */
    emit_raw(p, 0x07U, 1U, 0U, 0, -1);
    if (prng_u32(rng, 2U) == 0U) {
        int32_t rel = -(int32_t)p->n_slots - 1;
        emit_raw(p, 0x85U, 0U, 1U, 0, rel);
    } else {
        emit_lddw(p, 5U, p->text_vaddr);
        emit_callx(p, 5U);
    }
    emit_raw(p, opc_ldx(ver, 3U), 7U, 10U, -8, 0);
    emit_raw(p, 0x0fU, 0U, 7U, 0, 0);
    emit_raw(p, 0x0fU, 0U, 6U, 0, 0);
    uint32_t jmp_done_pc = p->n_slots;
    emit_raw(p, 0x05U, 0U, 0U, 0, 0); /* patched to epilogue */

    uint32_t base_pc = p->n_slots;
    /* At deepest leaf, write to CoW heap & CoW account 0 and invoke transcript syscall! */
    emit_lddw(p, 8U, MM_HEAP_START + 16ULL);
    emit_raw(p, opc_stimm(ver, 3U), 8U, 0U, 0, 0x13572468);
    emit_lddw(p, 8U, MM_INPUT_START + 24ULL);
    emit_raw(p, opc_stx(ver, 3U), 8U, 6U, 0, 0);
    emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)SYS_TRANSCRIPT_MIX);

    uint32_t epi_pc = p->n_slots;
    if (ver == 1U || ver == 2U) emit_raw(p, 0x07U, 10U, 0U, 0, 256);
    emit_raw(p, 0x95U, 0U, 0U, 0, 0);

    int16_t jcc_off = (int16_t)((int32_t)base_pc - (int32_t)jcc_pc - 1);
    int16_t jmp_off = (int16_t)((int32_t)epi_pc - (int32_t)jmp_done_pc - 1);
    memcpy(p->code + (size_t)jcc_pc * 8U + 2U, &jcc_off, 2);
    memcpy(p->code + (size_t)jmp_done_pc * 8U + 2U, &jmp_off, 2);
}

/* A callx operand, in bytes from the start of the text, that leads to no instruction, or to one from a crooked address. */
static int32_t aim_badly(const FuzzProg *p, uint64_t *rng, uint32_t good) {
    switch (prng_u32(rng, 4U)) {
    case 0: return (int32_t)(8U * p->n_slots + prng_u32(rng, 64U));     /* behind the text, from its very end on */
    case 1: return -(int32_t)(1U + prng_u32(rng, 64U));                 /* in front of it */
    case 2:
        for (uint32_t k = 0U, at = prng_u32(rng, p->n_slots); k < p->n_slots; k++, at = (at + 1U) % p->n_slots) {
            if (p->is_lddw_hi[at]) return (int32_t)(8U * at);           /* the second slot of an lddw */
        }
        /* fall through */
    default: return (int32_t)(8U * good + 1U + prng_u32(rng, 7U));      /* rounded down to a good one */
    }
}

static void generate_prog(FuzzProg *p, uint32_t prog_idx, uint64_t base_seed) {
    uint64_t rng = mix64(base_seed ^ ((uint64_t)prog_idx * UINT64_C(0x9E3779B97F4A7C15))) | 1ULL;
    const Strata st = strata_of(prog_idx);
    if (st.recursion) {
        generate_deep_recursion_prog(p, &rng, prog_idx);
        return;
    }

    uint32_t ver = st.ver;
    memset(p, 0, sizeof(*p));
    p->sbpf_ver       = ver;
    p->max_depth      = 8U;
    p->text_vaddr     = (ver == 3U && (st.ordinal & 1U)) ? 0ULL : MM_RODATA_LEGACY;
    p->rodata_vaddr   = (ver == 3U) ? 0ULL : MM_RODATA_LEGACY;
    p->stack_len      = (ver == 1U || ver == 2U) ? (16U * FRAME_SIZE) : ((p->max_depth + 1U) * FRAME_SIZE);
    p->flat_input_cow = (int)(prng_u32(&rng, 3U) == 0U);
    p->heap_cow       = (int)(prng_u32(&rng, 2U) == 0U);
#if defined(__x86_64__) || defined(__aarch64__)
    p->lazy_read      = (!p->flat_input_cow) ? (int)(prng_u32(&rng, 2U) == 0U) : 0;
#else
    p->lazy_read      = 0;
#endif
    p->use_answer_mem = (!p->heap_cow && !p->flat_input_cow) ? (int)(prng_u32(&rng, 2U) == 0U) : 0;

    for (size_t i = 0; i < RO_BYTES; i++) p->ro_init[i] = (uint8_t)prng_next(&rng);
    /* Plant a valid in-bounds `.rodata` offset in `ro_init[0..8)` for chained rodata load tests. */
    uint64_t chained_ro_va = p->rodata_vaddr + 64ULL + 8ULL * (uint64_t)prng_u32(&rng, 16U);
    memcpy(p->ro_init, &chained_ro_va, 8);

    for (size_t i = 0; i < HEAP_BYTES; i++) p->heap_init[i] = (uint8_t)prng_next(&rng);
    for (size_t i = 0; i < INPUT_TOTAL; i++) p->in_init[i] = (uint8_t)prng_next(&rng);
    for (int r = 1; r < 10; r++) p->reg_init[r] = mix64(rng + (uint64_t)r * 31ULL);
    p->reg_init[10] = (ver == 1U || ver == 2U)
                        ? (MM_STACK_START + (uint64_t)p->stack_len - 256ULL)
                        : (MM_STACK_START + (uint64_t)FRAME_SIZE);

    uint32_t n_funcs = 2U + prng_u32(&rng, 3U); /* 2..4 functions in topological call DAG */
    uint32_t fn_start[MAX_FUNCS] = {0};

    typedef struct {
        uint32_t slot;
        uint32_t target_fn;
        int      is_callx_addr;
    } CallPatch;
    CallPatch patches[64];
    memset(patches, 0, sizeof(patches));
    uint32_t n_patches = 0U;

    typedef struct {
        uint32_t slot;
        uint32_t max_skip;
    } FwdJmp;

    for (uint32_t fn = 0U; fn < n_funcs; fn++) {
        fn_start[fn] = p->n_slots;
        if (ver == 1U || ver == 2U) {
            emit_raw(p, 0x07U, 10U, 0U, 0, -256);
        }

        /* Optional standard 4/5-slot memcpy/memset wrapper as the last leaf function. */
        if (fn + 1U == n_funcs && prng_u32(&rng, 3U) == 0U && ver != 1U && ver != 2U) {
            if (prng_u32(&rng, 2U) == 0U) {
                emit_raw(p, 0xbfU, 6U, 1U, 0, 0);
                emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)SYS_SOL_MEMCPY);
                emit_raw(p, 0xbfU, 0U, 6U, 0, 0);
                emit_raw(p, 0x95U, 0U, 0U, 0, 0);
            } else {
                emit_raw(p, 0xbfU, 6U, 1U, 0, 0);
                emit_raw(p, 0x57U, 2U, 0U, 0, 255);
                emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)SYS_SOL_MEMSET);
                emit_raw(p, 0xbfU, 0U, 6U, 0, 0);
                emit_raw(p, 0x95U, 0U, 0U, 0, 0);
            }
            continue;
        }

        /* Stage 3 base pointers in `r7` (heap), `r8` (CoW/writable input), `r9` (rodata)
         * to stress overlapping `.fastWin*` window allocation alongside `[r10 + off]`! */
        emit_lddw(p, 7U, MM_HEAP_START + 8ULL * (uint64_t)prng_u32(&rng, 16U));
        uint64_t acct_base = p->flat_input_cow
                               ? (MM_INPUT_START + 8ULL * (uint64_t)prng_u32(&rng, 16U))
                               : (MM_INPUT_START + (prng_u32(&rng, 2U) ? UINT64_C(0x1000) : 0ULL));
        emit_lddw(p, 8U, acct_base);
        /* Not the same in every function, or nobody would see that a call did not give r9 back. */
        const int16_t ro_skip = (int16_t)(8 * (int)prng_u32(&rng, 8U));
        const uint64_t ro_base = p->rodata_vaddr + (uint64_t)ro_skip;
        emit_lddw(p, 9U, ro_base);

        FwdJmp jmps[16];
        memset(jmps, 0, sizeof(jmps));
        uint32_t n_jmps = 0U;

        uint32_t body_ops = 6U + prng_u32(&rng, 10U);
        for (uint32_t k = 0U; k < body_ops && p->n_slots + 64U < MAX_SLOTS; k++) {
            uint32_t choice = prng_u32(&rng, 16U);
            uint8_t dst = (uint8_t)prng_u32(&rng, 7U); /* r0..r6, keeping r7..r9 mostly as pointers */
            uint8_t src = (uint8_t)prng_u32(&rng, 10U);

            switch (choice) {
            case 0: { /* Caller outgoing / incoming stack-argument `[r10 + 0..+120]` load & store! */
                int16_t pos_off = (int16_t)(8 * (int)prng_u32(&rng, 16U)); /* 0..120 */
                unsigned w_idx = prng_u32(&rng, 4U);
                if (prng_u32(&rng, 2U) == 0U) {
                    emit_raw(p, opc_stx(ver, w_idx), 10U, src, pos_off, 0);
                } else {
                    emit_raw(p, opc_ldx(ver, w_idx), dst, 10U, pos_off, 0);
                }
                break;
            }
            case 1: { /* Own stack frame `[r10 - 128 .. -8]` load / store / stImm. */
                int16_t neg_off = (int16_t)(-8 * (int)(1U + prng_u32(&rng, 16U)));
                unsigned w_idx = prng_u32(&rng, 4U);
                uint32_t sub = prng_u32(&rng, 3U);
                if (sub == 0U) emit_raw(p, opc_stx(ver, w_idx), 10U, src, neg_off, 0);
                else if (sub == 1U) emit_raw(p, opc_stimm(ver, w_idx), 10U, 0U, neg_off, (int32_t)prng_next(&rng));
                else emit_raw(p, opc_ldx(ver, w_idx), dst, 10U, neg_off, 0);
                break;
            }
            case 2: { /* `.rodata` direct + chained constant load (exercising RodataFold & runtime rodata). */
                int16_t ro_off = (int16_t)(8 * (int)prng_u32(&rng, 20U));
                unsigned w_idx = prng_u32(&rng, 4U);
                emit_raw(p, opc_ldx(ver, w_idx), dst, 9U, ro_off, 0);
                if (prng_u32(&rng, 2U) == 0U) {
                    /* Chained rodata load via `ro_init[0..8)`! */
                    emit_raw(p, opc_ldx(ver, 3U), 5U, 9U, (int16_t)-ro_skip, 0);
                    emit_raw(p, opc_ldx(ver, 2U), dst, 5U, 4, 0);
                }
                break;
            }
            case 3: { /* CoW / writable heap `[r7 + 0..64]` store & loadback. */
                int16_t hoff = (int16_t)(8 * (int)prng_u32(&rng, 8U));
                unsigned w_idx = prng_u32(&rng, 4U);
                emit_raw(p, opc_stx(ver, w_idx), 7U, src, hoff, 0);
                emit_raw(p, opc_ldx(ver, w_idx), dst, 7U, hoff, 0);
                break;
            }
            case 4: { /* CoW / writable account `[r8 + 0..120]` store & loadback. */
                int16_t aoff = (int16_t)(8 * (int)prng_u32(&rng, 15U));
                unsigned w_idx = prng_u32(&rng, 4U);
                if (prng_u32(&rng, 3U) == 0U) {
                    emit_raw(p, opc_stimm(ver, w_idx), 8U, 0U, aoff, (int32_t)prng_next(&rng));
                } else {
                    emit_raw(p, opc_stx(ver, w_idx), 8U, src, aoff, 0);
                }
                emit_raw(p, opc_ldx(ver, w_idx), dst, 8U, aoff, 0);
                break;
            }
            case 5: { /* ALU64 reg & imm (including v2 `swapSubImm` on `0x17`). */
                static const uint8_t alu64_imms[] = {0x07U, 0x17U, 0x47U, 0x57U, 0xa7U, 0xb7U};
                static const uint8_t alu64_regs[] = {0x0fU, 0x1fU, 0x4fU, 0x5fU, 0xafU, 0xbfU};
                if (prng_u32(&rng, 2U) == 0U) {
                    uint8_t op = alu64_imms[prng_u32(&rng, sizeof(alu64_imms))];
                    emit_raw(p, op, dst, 0U, 0, (int32_t)prng_next(&rng));
                } else {
                    uint8_t op = alu64_regs[prng_u32(&rng, sizeof(alu64_regs))];
                    emit_raw(p, op, dst, src, 0, 0);
                }
                static const uint8_t sh64[] = {0x67U, 0x77U, 0xc7U, 0x6fU, 0x7fU, 0xcfU};
                uint8_t sh_op = sh64[prng_u32(&rng, sizeof(sh64))];
                if ((sh_op & 0x08U) != 0U) emit_raw(p, sh_op, dst, src, 0, 0);
                else emit_raw(p, sh_op, dst, 0U, 0, (int32_t)prng_u32(&rng, 64U));
                break;
            }
            case 6: { /* ALU32 sign/zero extension & shifts (`v2` vs `v0/v1/v3`). */
                static const uint8_t alu32_imms[] = {0x04U, 0x14U, 0x44U, 0x54U, 0xa4U, 0xb4U};
                static const uint8_t alu32_regs[] = {0x0cU, 0x1cU, 0x4cU, 0x5cU, 0xacU, 0xbcU};
                if (prng_u32(&rng, 2U) == 0U) {
                    uint8_t op = alu32_imms[prng_u32(&rng, sizeof(alu32_imms))];
                    emit_raw(p, op, dst, 0U, 0, (int32_t)prng_next(&rng));
                } else {
                    uint8_t op = alu32_regs[prng_u32(&rng, sizeof(alu32_regs))];
                    emit_raw(p, op, dst, src, 0, 0);
                }
                static const uint8_t sh32[] = {0x64U, 0x74U, 0xc4U, 0x6cU, 0x7cU, 0xccU};
                uint8_t sh_op = sh32[prng_u32(&rng, sizeof(sh32))];
                if ((sh_op & 0x08U) != 0U) emit_raw(p, sh_op, dst, src, 0, 0);
                else emit_raw(p, sh_op, dst, 0U, 0, (int32_t)prng_u32(&rng, 32U));
                break;
            }
            case 7: { /* Multiply / Divide / Modulo / v2 PQR / Endian / Neg. */
                static const int32_t widths[3] = {16, 32, 64};
                if (ver == 2U && prng_u32(&rng, 6U) == 0U) {
                    emit_raw(p, 0xdcU, dst, 0U, 0, widths[prng_u32(&rng, 3U)]);
                } else if (ver == 2U) {
                    static const uint8_t pqr_imm[] = {0x36U, 0x46U, 0x56U, 0x66U, 0x76U, 0x86U, 0x96U, 0xb6U, 0xc6U, 0xd6U, 0xe6U, 0xf6U};
                    static const uint8_t pqr_reg[] = {0x3eU, 0x4eU, 0x5eU, 0x6eU, 0x7eU, 0x8eU, 0x9eU, 0xbeU, 0xceU, 0xdeU, 0xeeU, 0xfeU};
                    if (prng_u32(&rng, 2U) == 0U) {
                        uint8_t op = pqr_imm[prng_u32(&rng, sizeof(pqr_imm))];
                        int32_t imm = (int32_t)(1U + prng_u32(&rng, 10000U));
                        if (prng_u32(&rng, 2U) == 0U) imm = -imm;
                        emit_raw(p, op, dst, 0U, 0, imm);
                    } else {
                        uint8_t op = pqr_reg[prng_u32(&rng, sizeof(pqr_reg))];
                        emit_raw(p, op, dst, src, 0, 0);
                    }
                } else {
                    static const uint8_t imms[] = {0x24U, 0x34U, 0x94U, 0x27U, 0x37U, 0x97U};
                    static const uint8_t regs[] = {0x2cU, 0x3cU, 0x9cU, 0x2fU, 0x3fU, 0x9fU};
                    uint32_t sub = prng_u32(&rng, 4U);
                    if (sub == 0U) {
                        emit_raw(p, regs[prng_u32(&rng, sizeof(regs))], dst, src, 0, 0);
                    } else if (sub == 1U) {
                        int32_t d = (int32_t)(1U + prng_u32(&rng, 997U));
                        if (prng_u32(&rng, 2U) == 0U) d = -d;
                        emit_raw(p, imms[prng_u32(&rng, sizeof(imms))], dst, 0U, 0, d);
                    } else if (sub == 2U) {
                        emit_raw(p, prng_u32(&rng, 2U) ? 0x87U : 0x84U, dst, 0U, 0, 0); /* neg64/32 */
                    } else {
                        uint8_t eop = prng_u32(&rng, 2U) ? 0xd4U : 0xdcU;
                        emit_raw(p, eop, dst, 0U, 0, widths[prng_u32(&rng, 3U)]);
                    }
                }
                break;
            }
            case 8: { /* Forward branch: `JA`, `JCC64`, and `JMP32` on v3. */
                if (n_jmps < 16U) {
                    static const uint8_t hi_conds[] = {
                        0x10U, 0x20U, 0x30U, 0x40U, 0x50U, 0x60U, 0x70U, 0xa0U, 0xb0U, 0xc0U, 0xd0U
                    };
                    uint8_t hi = hi_conds[prng_u32(&rng, sizeof(hi_conds))];
                    uint8_t cls_j = (ver == 3U && prng_u32(&rng, 2U) == 0U) ? 0x06U : 0x05U;
                    int is_reg = (int)prng_u32(&rng, 2U);
                    uint8_t op = (uint8_t)(hi | (is_reg ? 0x08U : 0x00U) | cls_j);
                    jmps[n_jmps++] = (FwdJmp){ .slot = p->n_slots, .max_skip = 1U + prng_u32(&rng, 5U) };
                    if (prng_u32(&rng, 6U) == 0U) emit_raw(p, 0x05U, 0U, 0U, 0, 0);
                    else emit_raw(p, op, dst, is_reg ? src : 0U, 0, is_reg ? 0 : (int32_t)prng_u32(&rng, 256U));
                }
                break;
            }
            case 9:
            case 10: { /* Direct `.callImm` (`0x85, src=1`) to a higher-index function in the DAG. */
                if (fn + 1U < n_funcs && n_patches < 64U) {
                    uint32_t callee = fn + 1U + prng_u32(&rng, n_funcs - fn - 1U);
                    emit_lddw(p, 1U, MM_HEAP_START + 8ULL * (uint64_t)prng_u32(&rng, 16U));
                    emit_lddw(p, 2U, p->rodata_vaddr + 8ULL * (uint64_t)prng_u32(&rng, 8U));
                    emit_raw(p, 0xb7U, 3U, 0U, 0, 16);
                    patches[n_patches++] = (CallPatch){
                        .slot = p->n_slots, .target_fn = callee, .is_callx_addr = 0
                    };
                    emit_raw(p, 0x85U, 0U, 1U, 0, 0);
                    emit_observe_saved(p, &rng, ver);
                    /* Re-establish `r7..r9` base pointers after callee returns & fold `r6` into `r0`. */
                    emit_lddw(p, 7U, MM_HEAP_START);
                    emit_lddw(p, 8U, acct_base);
                    emit_lddw(p, 9U, ro_base);
                    emit_raw(p, 0xafU, 0U, 6U, 0, 0);
                }
                break;
            }
            case 11:
            case 12: { /* Indirect `callx` / `.callReg` (`0x8d`) — v3 `dst`, v2 `src`, v0/v1 `imm`! */
                if (fn + 1U < n_funcs && n_patches < 64U) {
                    uint32_t callee = fn + 1U + prng_u32(&rng, n_funcs - fn - 1U);
                    uint8_t call_reg = (uint8_t)(4U + prng_u32(&rng, 2U)); /* r4..r5 */
                    emit_lddw(p, 1U, MM_HEAP_START + 8ULL * (uint64_t)prng_u32(&rng, 16U));
                    emit_lddw(p, 2U, p->rodata_vaddr + 8ULL * (uint64_t)prng_u32(&rng, 8U));
                    emit_raw(p, 0xb7U, 3U, 0U, 0, 16);
                    uint32_t hi32 = (uint32_t)(p->text_vaddr >> 32);
                    emit_raw(p, 0xb7U, call_reg, 0U, 0, (int32_t)hi32);
                    emit_raw(p, 0x67U, call_reg, 0U, 0, 32);
                    patches[n_patches++] = (CallPatch){
                        .slot = p->n_slots, .target_fn = callee, .is_callx_addr = 1
                    };
                    emit_raw(p, 0x07U, call_reg, 0U, 0, 0); /* patched to `8 * target_slot` */
                    emit_callx(p, call_reg);
                    emit_observe_saved(p, &rng, ver);
                    emit_lddw(p, 7U, MM_HEAP_START);
                    emit_lddw(p, 8U, acct_base);
                    emit_lddw(p, 9U, ro_base);
                    emit_raw(p, 0x0fU, 0U, 6U, 0, 0);
                }
                break;
            }
            case 13: { /* Real memory syscall (`sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_`). */
                emit_mem_syscall_seq(p, &rng, ver);
                break;
            }
            case 14: { /* General C syscall with argument + remaining-CU transcript hashing. */
                uint32_t sys_id = (prng_u32(&rng, 4U) == 0U) ? SYS_CALLEE_MUT
                                : (prng_u32(&rng, 6U) == 0U) ? SYS_COND_ABORT
                                                             : SYS_TRANSCRIPT_MIX;
                emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)sys_id);
                if (sys_id == SYS_CALLEE_MUT) {
                    emit_lddw(p, 9U, ro_base);
                }
                break;
            }
            default: { /* Intentional edge-case fault probe (1 in 12: RO store AV or OOB load AV). */
                uint32_t rare = prng_u32(&rng, 12U);
                if (rare == 0U && !p->flat_input_cow) {
                    /* Store to read-only account 2 -> TRJITT_FAULT_STORE_AV */
                    emit_lddw(p, 5U, MM_INPUT_START + UINT64_C(0x2000) + 8ULL);
                    emit_raw(p, opc_stx(ver, 3U), 5U, 0U, 0, 0);
                } else if (rare == 1U) {
                    /* Load from unmapped inter-region hole -> TRJITT_FAULT_LOAD_AV */
                    emit_lddw(p, 5U, MM_INPUT_START + UINT64_C(0x9000));
                    emit_raw(p, opc_ldx(ver, 3U), dst, 5U, 0, 0);
                } else {
                    emit_raw(p, 0x0fU, 0U, src, 0, 0);
                }
                break;
            }
            }
        }

        uint32_t epi_slot = p->n_slots;
        /* Fold live registers & pointer-loaded data into `r0` before epilogue so every computation is observable! */
        emit_raw(p, 0xafU, 0U, 6U, 0, 0);
        emit_raw(p, 0x0fU, 0U, 7U, 0, 0);
        emit_raw(p, 0xafU, 0U, 8U, 0, 0);
        emit_raw(p, 0x0fU, 0U, 9U, 0, 0);
        if (ver == 1U || ver == 2U) {
            emit_raw(p, 0x07U, 10U, 0U, 0, 256);
        }
        emit_raw(p, 0x95U, 0U, 0U, 0, 0);

        /* Patch intra-function forward branches so none land on LDDW slot 2 or past `epi_slot`. */
        for (uint32_t j = 0U; j < n_jmps; j++) {
            uint32_t from = jmps[j].slot;
            uint32_t tgt  = from + 1U + jmps[j].max_skip;
            if (tgt > epi_slot) tgt = epi_slot;
            if (p->is_lddw_hi[tgt]) {
                tgt = (tgt + 1U <= epi_slot) ? (tgt + 1U) : (tgt - 1U);
            }
            int16_t off = (int16_t)((int32_t)tgt - (int32_t)from - 1);
            memcpy(p->code + (size_t)from * 8U + 2U, &off, 2);
        }
    }

    /* Resolve inter-function `.callImm` and `callx` target patches. */
    for (uint32_t i = 0U; i < n_patches; i++) {
        uint32_t slot = patches[i].slot;
        uint32_t tgt  = fn_start[patches[i].target_fn];
        if (patches[i].is_callx_addr) {
            /* For fixed-frame v0/v3, occasionally enter 1..2 instructions inside the target function
             * (skipping LDDW slot 2) to exercise arbitrary mid-function indirect `callx` entries! */
            if ((ver == 0U || ver == 3U) && prng_u32(&rng, 3U) == 0U && tgt + 2U < p->n_slots) {
                uint32_t cand = tgt + 1U;
                if (!p->is_lddw_hi[cand] && p->code[(size_t)cand * 8U] != 0x95U) tgt = cand;
            }
            int32_t byte_off = (int32_t)(tgt * 8U);
            if (prng_u32(&rng, 24U) == 0U) byte_off = aim_badly(p, &rng, tgt);
            memcpy(p->code + (size_t)slot * 8U + 4U, &byte_off, 4);
        } else {
            int32_t rel = (int32_t)tgt - (int32_t)slot - 1;
            /* The v3 verifier lets a call leave the text; it fails when it runs. */
            if (ver == 3U && prng_u32(&rng, 24U) == 0U) rel = (prng_u32(&rng, 2U) ? (int32_t)p->n_slots : -1 - (int32_t)prng_u32(&rng, 9U)) - (int32_t)slot - 1;
            memcpy(p->code + (size_t)slot * 8U + 4U, &rel, 4);
        }
    }
}

/* ============================================================================
 * Synthetic Fault Self-Test (`--self-test-mutations`): reference, unmodified and mutated candidate
 * ============================================================================ */

typedef enum {
    PROBE_KILLED,
    PROBE_SURVIVED,          /* the mutation was reached, or there is none, and no outcome differs */
    PROBE_NOT_EXERCISED,     /* no budget reached the mutation */
    PROBE_BASELINE_FAILURE,  /* the unmodified candidate differs from the reference: says nothing of the mutation */
    PROBE_MISATTRIBUTED,     /* the outcome differs elsewhere than the mutation aims at */
    PROBE_INVALID            /* the program does not compile, or never enters its indirect call */
} ProbeVerdict;

static const char *const PROBE_NAME[] = {
    "KILLED", "SURVIVED", "NOT_EXERCISED", "BASELINE_FAILURE", "MISATTRIBUTED", "INVALID"
};

/* Function 0 (slot 0) stores to the pending-CoW account 0, loads from the lazily opened account 2, copies, enters function 1 and
 * folds the callee-saved r7 and the loaded r8 into r0. Function 1 (slot PROBE_FN) reports its entry when callx goes to its first
 * slot; with `indirect` 0 a relative call enters it behind that report. */
enum { PROBE_FN = 20 };

static void build_probe_prog(FuzzProg *p, int indirect) {
    memset(p, 0, sizeof(*p));
    p->sbpf_ver       = 3U;
    p->max_depth      = 8U;
    p->text_vaddr     = MM_RODATA_LEGACY;
    p->rodata_vaddr   = 0ULL;
    p->stack_len      = 9U * FRAME_SIZE;
    p->heap_cow       = 1;
#if defined(__x86_64__) || defined(__aarch64__)
    p->lazy_read      = 1;
#endif
    for (size_t i = 0; i < RO_BYTES; i++) p->ro_init[i] = (uint8_t)(i + 1U);
    for (size_t i = 0; i < HEAP_BYTES; i++) p->heap_init[i] = (uint8_t)(0x40U + (i & 63U));
    for (size_t i = 0; i < INPUT_TOTAL; i++) p->in_init[i] = (uint8_t)(0x80U + (i & 63U));
    for (int r = 1; r < 10; r++) p->reg_init[r] = UINT64_C(0x1000) + (uint64_t)r;
    p->reg_init[7]  = UINT64_C(0x777788889999AAAA);
    p->reg_init[10] = MM_STACK_START + FRAME_SIZE;

    emit_lddw(p, 1U, MM_INPUT_START);
    emit_raw(p, 0x7bU, 1U, 7U, 0, 0);              /* CoW store `[0x400000000] = r7` */
    emit_lddw(p, 8U, MM_INPUT_START + UINT64_C(0x2000));
    emit_raw(p, 0x79U, 8U, 8U, 0, 0);              /* lazy-read load `r8 = [0x400002000]` */
    emit_lddw(p, 1U, MM_HEAP_START);
    emit_lddw(p, 2U, MM_INPUT_START);
    emit_raw(p, 0xb7U, 3U, 0U, 0, 16);
    emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)SYS_SOL_MEMCPY);
    emit_lddw(p, 5U, p->text_vaddr + (uint64_t)PROBE_FN * 8ULL);
    if (indirect) emit_callx(p, 5U);
    else emit_raw(p, 0x85U, 0U, 1U, 0, PROBE_FN - (int32_t)p->n_slots);   /* to PROBE_FN + 1 */
    emit_raw(p, 0x0fU, 0U, 7U, 0, 0);
    emit_raw(p, 0x0fU, 0U, 8U, 0, 0);
    emit_raw(p, 0x95U, 0U, 0U, 0, 0);
    while (p->n_slots < PROBE_FN) emit_raw(p, 0x07U, 0U, 0U, 0, 1);
    emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)SYS_CALLX_ENTERED);
    emit_raw(p, 0xb7U, 1U, 0U, 0, 3);
    emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)SYS_TRANSCRIPT_MIX);
    emit_raw(p, 0x0fU, 0U, 7U, 0, 0);
    emit_raw(p, 0x95U, 0U, 0U, 0, 0);
}

typedef struct {
    const char *name;
    int         mutation;
    int         expect;          /* DIFF_* in which the mutation has to show first */
    int         indirect;        /* the probe enters function 1 by callx */
    int         baseline_skew;   /* a difference from the reference in both candidates */
    ProbeVerdict want;
} ProbeCase;

/* Reference R, unmodified candidate B and mutated candidate M on every budget: killed when B = R, the mutation changed something,
 * and M differs from B in an observable of `expect`. */
static ProbeVerdict run_probe(const ProbeCase *pc, char *why, size_t why_cap) {
    FuzzProg p;
    build_probe_prog(&p, pc->indirect);
    TrjittHostConfig cfg = {
        .text_vaddr = p.text_vaddr, .max_call_depth = p.max_depth, .stack_frame_size = FRAME_SIZE, .flags = 0U
    };
    TrjittHostProgram *prog = NULL;
    if (trjitt_host_compile_with_config(p.code, (uint64_t)p.n_slots * 8ULL, 0ULL, p.sbpf_ver, &cfg, &prog) != 0) {
        snprintf(why, why_cap, "does not compile");
        return PROBE_INVALID;
    }
    ExecWorld *rw = (ExecWorld *)calloc(1, sizeof(*rw));
    ExecWorld *bw = (ExecWorld *)calloc(1, sizeof(*bw));
    ExecWorld *mw = (ExecWorld *)calloc(1, sizeof(*mw));
    if (!rw || !bw || !mw) abort();

    ProbeVerdict v = PROBE_SURVIVED;
    uint32_t fired = 0U, finished = 0U;
    snprintf(why, why_cap, "no outcome differs");
    for (int64_t cu = 0; cu <= 60 && v == PROBE_SURVIVED; cu++) {
        init_world(rw, &p, cu, MUT_NONE);
        const ExecSummary ref = run_ref_interp(&p, rw);
        if (ref.exit_code == TRJITT_HOST_EXIT_OK) finished++;

        init_world(bw, &p, cu, MUT_NONE);
        if (pc->baseline_skew) bw->hctx.native.regs[7] += 1ULL;
        const ExecSummary base = run_jit_prog(prog, &p, bw, 0);
        char diff[120] = {0};
        if (compare_outcomes(&p, &ref, rw, &base, bw, 0, diff, sizeof(diff)) != DIFF_NONE ||
            bw->callx_entries != rw->callx_entries) {
            snprintf(why, why_cap, "cu %" PRId64 ": %s", cu, diff[0] ? diff : "callx entries differ");
            v = PROBE_BASELINE_FAILURE;
            break;
        }
        if (ref.exit_code == TRJITT_HOST_EXIT_OK && (rw->callx_entries != 0U) != (pc->indirect != 0)) {
            snprintf(why, why_cap, "%u entries by callx", rw->callx_entries);
            v = PROBE_INVALID;
            break;
        }

        init_world(mw, &p, cu, pc->mutation);
        if (pc->baseline_skew) mw->hctx.native.regs[7] += 1ULL;
        const ExecSummary got = run_jit_prog(prog, &p, mw, 0);
        fired += mw->mutation_fired;
        const DiffKind d = compare_outcomes(&p, &base, bw, &got, mw, 0, diff, sizeof(diff));
        if (d == DIFF_NONE) continue;
        snprintf(why, why_cap, "cu %" PRId64 ": %s", cu, diff);
        v = (mw->mutation_fired != 0U && ((int)d & pc->expect) != 0) ? PROBE_KILLED : PROBE_MISATTRIBUTED;
    }
    if (v == PROBE_SURVIVED && finished == 0U) {
        snprintf(why, why_cap, "no budget lets the program finish");
        v = PROBE_INVALID;
    } else if (v == PROBE_SURVIVED && pc->mutation != MUT_NONE && fired == 0U) {
        snprintf(why, why_cap, "the mutation was never reached");
        v = PROBE_NOT_EXERCISED;
    }
    free(rw);
    free(bw);
    free(mw);
    trjitt_host_free(prog);
    return v;
}

/* What the generated programs show of a callee-saved register that a call does not give back: the reference with that fault
 * against the reference without, on whole runs. The unmodified candidate, in a world whose undefined bytes hold a pattern, has to
 * agree with the latter, or the case counts for nothing. */
static int run_saved_register_sensitivity(void) {
    enum { PROGRAMS = 600 };
    uint32_t fired[4][4] = {{0}}, killed[4][4] = {{0}};   /* version, register - 6 */
    FuzzProg  *p  = (FuzzProg *)calloc(1, sizeof(*p));
    ExecWorld *rw = (ExecWorld *)calloc(1, sizeof(*rw));
    ExecWorld *gw = (ExecWorld *)calloc(1, sizeof(*gw));
    if (!p || !rw || !gw) abort();
    int bad = 0;
    for (uint32_t idx = 4U; idx < 4U + PROGRAMS && !bad; idx++) {
        char why[160] = {0};
        if (strata_of(idx).recursion) continue;
        generate_prog(p, idx, UINT64_C(0x5EED0F5A7ED4E6));
        init_world(rw, p, 2000, MUT_NONE);
        const ExecSummary ref = run_ref_interp(p, rw);

        TrjittHostConfig cfg = {
            .text_vaddr = p->text_vaddr, .max_call_depth = p->max_depth, .stack_frame_size = FRAME_SIZE, .flags = 0U
        };
        TrjittHostProgram *prog = NULL;
        if (trjitt_host_compile_with_config(p->code, (uint64_t)p->n_slots * 8ULL, 0ULL, p->sbpf_ver, &cfg, &prog) != 0) {
            fprintf(stderr, "saved-register self-test: program %u does not compile\n", idx);
            bad = 1;
            break;
        }
        memset(gw, 0xA5, sizeof(*gw));
        init_world(gw, p, 2000, MUT_NONE);
        const ExecSummary base = run_jit_prog(prog, p, gw, 0);
        trjitt_host_free(prog);
        if (compare_outcomes(p, &ref, rw, &base, gw, 0, why, sizeof(why)) != DIFF_NONE) {
            fprintf(stderr, "saved-register self-test: BASELINE_FAILURE program %u: %s\n", idx, why);
            bad = 1;
            break;
        }
        for (int m = MUT_LOSE_R6; m <= MUT_LOSE_R9; m++) {
            init_world(gw, p, 2000, m);
            const ExecSummary got = run_ref_interp(p, gw);
            if (gw->mutation_fired == 0U) continue;
            fired[p->sbpf_ver][m - MUT_LOSE_R6]++;
            killed[p->sbpf_ver][m - MUT_LOSE_R6] +=
                (uint32_t)(compare_outcomes(p, &ref, rw, &got, gw, 0, why, sizeof(why)) != DIFF_NONE);
        }
    }
    for (uint32_t v = 0U; v < 4U && !bad; v++) {
        for (uint32_t k = 0U; k < 4U; k++) {
            if (fired[v][k] >= 10U && killed[v][k] * 100U >= fired[v][k] * SAVED_REGISTER_KILLS) continue;
            fprintf(stderr, "saved-register self-test: v%u r%u lost across a call: seen in %u of %u programs\n",
                    v, 6U + k, killed[v][k], fired[v][k]);
            bad = 1;
        }
    }
    printf("[self-test] a register a call does not give back shows (r6 r7 r8 r9):");
    for (uint32_t v = 0U; v < 4U; v++) {
        printf(" v%u", v);
        for (uint32_t k = 0U; k < 4U; k++) printf(" %u/%u", killed[v][k], fired[v][k]);
    }
    printf("\n");
    free(p);
    free(rw);
    free(gw);
    return bad;
}

static int run_self_test_mutations(void) {
    static const ProbeCase cases[] = {
        /* The transcript records the units a call saw. An unpaid call takes them all, whatever was refunded. */
        { "bad-callx-meter-refund",     MUT_BAD_CALLX_REFUND, DIFF_CU | DIFF_TRANSCRIPT, 1, 0, PROBE_KILLED },
        { "callee-saved-r7-clobber",    MUT_CLOBBER_CALLEE,   DIFF_R0,   1, 0, PROBE_KILLED },
        { "wrong-syscall-ooc-vs-abort", MUT_WRONG_SYS_OOC,    DIFF_EXIT, 1, 0, PROBE_KILLED },
        { "stale-cow-region-view",      MUT_STALE_COW,        DIFF_ACCT, 1, 0, PROBE_KILLED },
#if defined(__x86_64__) || defined(__aarch64__)
        { "stale-lazy-read-view",       MUT_STALE_LAZY_READ,  DIFF_R0,   1, 0, PROBE_KILLED },
#endif
        /* Controls of the harness itself. */
        { "no mutation",                MUT_NONE,             ~0,        1, 0, PROBE_SURVIVED },
        { "refund, but no callx runs",  MUT_BAD_CALLX_REFUND, ~0,        0, 0, PROBE_NOT_EXERCISED },
        { "both candidates differ",     MUT_CLOBBER_CALLEE,   ~0,        1, 1, PROBE_BASELINE_FAILURE },
        { "refund, expected in r0",     MUT_BAD_CALLX_REFUND, DIFF_R0,   1, 0, PROBE_MISATTRIBUTED },
    };
    const double t0 = monotonic_sec();
    uint32_t wrong = 0U, kills = 0U, mutations = 0U;
    for (size_t i = 0; i < sizeof(cases) / sizeof(cases[0]); i++) {
        char why[160] = {0};
        const ProbeVerdict v = run_probe(&cases[i], why, sizeof(why));
        printf("[self-test] %-16s %-28s (%s)\n", PROBE_NAME[v], cases[i].name, why);
        mutations += cases[i].want == PROBE_KILLED;
        kills     += cases[i].want == PROBE_KILLED && v == PROBE_KILLED;
        if (v != cases[i].want) {
            fprintf(stderr, "SELF-TEST FAILED: `%s` is %s, not %s\n", cases[i].name, PROBE_NAME[v], PROBE_NAME[cases[i].want]);
            wrong++;
        }
    }
    const double dt = monotonic_sec() - t0;
    if (run_saved_register_sensitivity() != 0) wrong++;
    printf("[self-test] killed %u/%u synthetic faults, %zu controls, %u wrong verdicts in %.3f s\n",
           kills, mutations, sizeof(cases) / sizeof(cases[0]) - mutations, wrong, dt);
    if (wrong != 0U) return 1;
    if (dt >= 1.0 && getenv("TRJITT_TEST_TIMING") != NULL) {
        fprintf(stderr, "SELF-TEST TIMING FAILED: %.3f s >= 1.0 s\n", dt);
        return 1;
    }
    return 0;
}

/* ============================================================================
 * Multi-Threaded Differential Fuzz Worker Pool (Quick / Full / Lazy / ExecSem)
 * ============================================================================ */

typedef struct {
    const char *name;
    uint32_t    flag;
} ModeSpec;

static const ModeSpec ALL_MODES[] = {
    { "ExecSem", TRJITT_HOST_FLAG_EXEC_SEMANTICS },
    { "Quick",   TRJITT_HOST_FLAG_QUICK          },
    { "Full",    0U                              },
#if defined(__x86_64__)
    { "Lazy",    TRJITT_HOST_FLAG_LAZY           },
#endif
};
enum { N_ALL_MODES = sizeof(ALL_MODES) / sizeof(ALL_MODES[0]) };

/* The stack premise of native entries that `trjitt_host_fn_ptr` leaves to its caller (include/trjitt_host.h). */
static int stack_premise(const TrjittNativeCtx *c, uint32_t max_call_depth, int internal_calls) {
    const uint64_t deeper = internal_calls ? (uint64_t)(max_call_depth - 1U) * FRAME_SIZE : 0ULL;
    return c->regs[10] >= MM_STACK_START + FRAME_SIZE && c->regs[10] + deeper <= MM_STACK_START + c->stack_len &&
           c->stack_wptr == c->stack_ptr;
}

/* The first word supplies the length checked by the guest. A wide probe may
 * fail even though the executed accesses all fit. Lying about the length
 * must instead fault at the first bad load, with the original width and CU. */
static int run_window_fallthrough_gate(void) {
    static const uint16_t ends[] = {24, 128};
    for (size_t w = 0; w < sizeof ends / sizeof ends[0]; ++w) {
        const uint16_t off = ends[w];
        FuzzProg p = {0};
        emit_raw(&p, 0x79, 0, 1, 0, 0);            /* r0 = [r1] */
        emit_raw(&p, 0xa5, 0, 0, 3, off + 8);      /* short -> exit */
        emit_raw(&p, 0x79, 3, 1, 8, 0);
        emit_raw(&p, 0x55, 3, 0, 1, 0);            /* tagged -> exit */
        emit_raw(&p, 0x79, 0, 1, off, 0);
        emit_raw(&p, 0x95, 0, 0, 0, 0);
        for (size_t m = 0; m < N_ALL_MODES; ++m) {
            TrjittHostConfig cfg = {.max_call_depth = 8, .stack_frame_size = FRAME_SIZE,
                                    .flags = ALL_MODES[m].flag};
            TrjittHostProgram *prog = NULL;
            if (trjitt_host_compile_with_config(p.code, 8U * p.n_slots, 0, 3, &cfg, &prog) != 0) return 1;
            for (unsigned path = 0; path < 6; ++path) {
                uint64_t words[17] = {path == 0 ? 16 : 136, path == 1};
                words[off / 8] = 123;
                const uint64_t lengths[] = {16, 16, 16, 8, 7, sizeof words};
                const unsigned stop[] = {5, 5, 4, 2, 0, 5};
                const unsigned cost[] = {3, 5, 5, 3, 1, 6};
                const unsigned addr[] = {0, 0, off, 8, 0, 0};
                for (unsigned budget = 0; budget <= 7; ++budget) {
                    TrjittNativeCtx c = {.cu = budget, .input_ptr = (uint8_t *)words, .input_len = lengths[path]};
                    c.regs[1] = MM_INPUT_START;
                    c.regs[10] = MM_STACK_START + FRAME_SIZE;
                    const int ooc = budget < cost[path];
                    const int fault = stop[path] != 5;
                    const unsigned want = ooc ? TRJITT_HOST_EXIT_OOC :
                        fault ? TRJITT_HOST_EXIT_ACCESS_VIOL : TRJITT_HOST_EXIT_OK;
                    if (!exec_checked(prog, &c, NULL) || c.exit_code != want ||
                        c.cu != (ooc ? 0 : budget - cost[path]) ||
                        (!ooc && (c.halt_pc != stop[path] ||
                         (fault ? (c.fault_vaddr != MM_INPUT_START + addr[path] ||
                                   c.fault_kind != TRJITT_FAULT_LOAD_AV || c.fault_len != 8)
                                : c.regs[0] != (path == 5 ? 123 : words[0]))))) {
                        fprintf(stderr, "window fallthrough %s off=%u path=%u budget=%u exit=%u pc=%" PRIu64
                            " cu=%" PRId64 " addr=%" PRIx64 " len=%u r0=%" PRIu64 "\n",
                            ALL_MODES[m].name, off, path, budget, c.exit_code, c.halt_pc, c.cu,
                            c.fault_vaddr, c.fault_len, c.regs[0]);
                        trjitt_host_free(prog);
                        return 1;
                    }
                }
            }
            trjitt_host_free(prog);
        }
    }
    puts("[window-fallthrough] short, tagged, faulting and complete reads passed at every budget");
    return 0;
}

/* What `trjitt_host_exec` returns: out of units is a halt of the guest, and for native code a stack too short for the call depth
 * is an error of the host. */
static int run_halt_contract_gate(void) {
    static uint8_t stack[8 * FRAME_SIZE];
    for (uint32_t ver = 0U; ver < 4U; ver++) {
        for (size_t m = 0; m < N_ALL_MODES; m++) {
            FuzzProg fp;
            memset(&fp, 0, sizeof(fp));
            emit_raw(&fp, 0x95U, 0U, 0U, 0, 0);
            TrjittHostConfig cfg = {
                .text_vaddr = MM_RODATA_LEGACY, .max_call_depth = 8U, .stack_frame_size = FRAME_SIZE, .flags = ALL_MODES[m].flag
            };
            TrjittHostProgram *prog = NULL;
            if (trjitt_host_compile_with_config(fp.code, 8ULL, 0ULL, ver, &cfg, &prog) != 0) return 1;
            for (int64_t cu = 0; cu <= 1; cu++) {
                TrjittNativeCtx c;
                memset(&c, 0, sizeof(c));
                c.cu = cu;
                int64_t rc = 0;
                const uint32_t want = cu == 0 ? TRJITT_HOST_EXIT_OOC : TRJITT_HOST_EXIT_OK;
                if (!exec_checked(prog, &c, &rc) || c.exit_code != want || c.cu != 0 || c.halt_pc != 0ULL) {
                    fprintf(stderr, "halt-contract-gate: v%u %s cu=%" PRId64 ": rc=%" PRId64 " exit=%u rem_cu=%" PRId64
                            " halt=%" PRIu64 "\n", ver, ALL_MODES[m].name, cu, rc, c.exit_code, c.cu, c.halt_pc);
                    return 1;
                }
            }
            trjitt_host_free(prog);

            if (ver != 0U && ver != 3U) continue;
            memset(&fp, 0, sizeof(fp));
            emit_raw(&fp, 0x7bU, 10U, 1U, -8, 0);
            emit_raw(&fp, 0x85U, 0U, 1U, 0, 1);
            emit_raw(&fp, 0x95U, 0U, 0U, 0, 0);
            emit_raw(&fp, 0x95U, 0U, 0U, 0, 0);
            if (trjitt_host_compile_with_config(fp.code, (uint64_t)fp.n_slots * 8ULL, 0ULL, ver, &cfg, &prog) != 0) return 1;
            for (uint32_t frames = 7U; frames <= 8U; frames++) {
                TrjittNativeCtx c;
                memset(&c, 0, sizeof(c));
                c.cu = 100;
                c.regs[10]  = MM_STACK_START + FRAME_SIZE;
                c.stack_ptr = c.stack_wptr = stack;
                c.stack_len = c.stack_wlen = (uint64_t)frames * FRAME_SIZE;
                int64_t rc = 0;
                const int ran = exec_checked(prog, &c, &rc);
                const int native = ALL_MODES[m].flag != TRJITT_HOST_FLAG_EXEC_SEMANTICS;   /* the semantics check each access */
                if (ran != (!native || stack_premise(&c, 8U, 1)) || (!ran && rc != -10) ||
                    (ran && (c.exit_code != TRJITT_HOST_EXIT_OK || c.cu != 96))) {
                    fprintf(stderr, "halt-contract-gate: v%u %s with %u of 8 frames: rc=%" PRId64 " exit=%u rem_cu=%" PRId64 "\n",
                            ver, ALL_MODES[m].name, frames, rc, c.exit_code, c.cu);
                    return 1;
                }
            }
            trjitt_host_free(prog);
        }
    }
    printf("[halt-contract-gate] v0..v3 out of units at the first instruction, and a refused short stack PASSED\n");
    return 0;
}

/* ============================================================================
 * Dedicated Multi-Region Same-4K-Page Header+Data Ping-Pong & Bad-Guess Gate
 * ============================================================================
 *
 * Exercises 4 contiguous account regions inside a single 4 KiB guest page
 * (`0x400000000 .. 0x400000200`, all mapping to `region_guess[0]`):
 *   - `ext[0]`: `[0x400000000, +96)`  account 0 header (CoW -> upgraded to writable)
 *   - `ext[1]`: `[0x400000060, +160)` account 0 data   (directly writable)
 *   - `ext[2]`: `[0x400000100, +96)`  account 1 header (read-only)
 *   - `ext[3]`: `[0x400000160, +160)` account 1 data   (directly writable)
 */

typedef struct {
    TrjittHostCtx   hctx;
    TrjittExtRegion ext[4];
    _Alignas(16) uint8_t stack[MAX_STACK_BYTES];
    _Alignas(16) uint8_t r0_shared[96];
    _Alignas(16) uint8_t r0_priv[96];
    _Alignas(16) uint8_t r1_data[160];
    _Alignas(16) uint8_t r2_hdr[96];
    _Alignas(16) uint8_t r3_data[160];
    int             r0_upgraded;
    uint32_t        cow_faults;
    int             plant;        /* regime SYS_PLANT_GUESSES writes, or -1 */
    uint32_t        seen;         /* region_guess[0] at SYS_SEE_GUESSES */
} SamePageWorld;

/* Regime 0 is what `trjitt_host_guess_regions` makes of the table; the others point elsewhere, or nowhere. */
static void plant_guesses(TrjittNativeCtx *c, int regime) {
    static const uint32_t words[6] = {
        0U, 0xFFFFFFFFU, (0U << 16) | 1U, (2U << 16) | 3U, (0xDEADU << 16) | 2U, 0x00000000U
    };
    if (regime == 0) return;
    for (size_t s = 0; s < TRJITT_REGION_GUESS_COUNT; s++) c->region_guess[s] = words[regime];
}

static uint8_t *same_page_lookup(TrjittNativeCtx *c, uint64_t va, uint64_t n, int store) {
    if ((va >> 32) == 2ULL) {
        uint64_t off = va & 0xFFFFFFFFULL;
        if (n <= c->stack_len && off <= c->stack_len - n) return c->stack_wptr + off;
        return NULL;
    }
    for (uint64_t i = 0; i < c->ext_regions_count; i++) {
        const TrjittExtRegion *r = &c->ext_regions_ptr[i];
        if (va >= r->vm_addr && n <= r->len && va - r->vm_addr <= r->len - n) {
            if (store && (r->flags & (TRJITT_EXT_REGION_WRITABLE | TRJITT_EXT_REGION_COW)) !=
                             TRJITT_EXT_REGION_WRITABLE) return NULL;
            return r->host_ptr + (va - r->vm_addr);
        }
    }
    return NULL;
}

static int64_t same_page_host_cb(TrjittNativeCtx *c) {
    SamePageWorld *w = (SamePageWorld *)c->user_data;
    if (c->fault_kind == TRJITT_FAULT_STORE_AV) {
        if (c->fault_vaddr >= MM_INPUT_START && c->fault_vaddr + c->fault_len <= MM_INPUT_START + 96ULL &&
            (w->ext[0].flags & TRJITT_EXT_REGION_COW) != 0U) {
            memcpy(w->r0_priv, w->r0_shared, 96U);
            w->r0_upgraded     = 1;
            w->cow_faults     += 1U;
            w->ext[0].host_ptr = w->r0_priv;
            w->ext[0].flags    = TRJITT_EXT_REGION_WRITABLE;
            c->fault_kind      = TRJITT_FAULT_NONE;
            c->fault_vaddr     = 0ULL;
            c->fault_len       = 0U;
            c->exit_code       = TRJITT_HOST_EXIT_OK;
            return 0;
        }
        return stop_with(c, TRJITT_HOST_EXIT_ACCESS_VIOL);
    }
    if (c->fault_kind == TRJITT_FAULT_LOAD_AV) {
        return stop_with(c, TRJITT_HOST_EXIT_ACCESS_VIOL);
    }
    uint32_t imm = c->syscall_id;
    c->exit_code = TRJITT_HOST_EXIT_OK;
    if (imm == SYS_PLANT_GUESSES) {
        if (w->plant >= 0) plant_guesses(c, w->plant);
        return 0;
    }
    if (imm == SYS_SEE_GUESSES) {
        w->seen = c->region_guess[0];
        return 0;
    }
    if (imm == SYS_SOL_MEMCPY || imm == SYS_SOL_MEMCMP) {
        uint64_t n = c->regs[3];
        uint64_t cost = 10ULL > (n / 250ULL) ? 10ULL : (n / 250ULL);
        if (c->cu < 0 || (uint64_t)c->cu < cost) {
            return stop_unpaid(c);
        }
        c->cu -= (int64_t)cost;
        uint8_t *p1 = same_page_lookup(c, c->regs[1], n, imm == SYS_SOL_MEMCPY);
        uint8_t *p2 = same_page_lookup(c, c->regs[2], n, 0);
        if (!p1 || !p2) {
            return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
        }
        if (imm == SYS_SOL_MEMCPY) {
            if ((c->regs[1] < c->regs[2] + n) && (c->regs[2] < c->regs[1] + n)) {
                return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
            }
            memcpy(p1, p2, (size_t)n);
            c->regs[0] = c->regs[1];
        } else {
            if ((c->regs[4] & 3ULL) != 0ULL) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
            uint8_t *pr = same_page_lookup(c, c->regs[4], 4ULL, 1);
            if (!pr) {
                return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
            }
            int32_t d = 0;
            for (uint64_t i = 0; i < n; i++) {
                if (p1[i] != p2[i]) { d = (int32_t)p1[i] - (int32_t)p2[i]; break; }
            }
            memcpy(pr, &d, 4U);
            c->regs[0] = 0ULL;
        }
        return 0;
    }
    return stop_with(c, TRJITT_HOST_EXIT_INVALID_CALL);
}

static void init_same_page_world(SamePageWorld *w, int guess_mode) {
    memset(w, 0, sizeof(*w));
    for (size_t i = 0; i < 96U; i++) {
        w->r0_shared[i] = (uint8_t)(0xA0U + (i * 3U));
        w->r2_hdr[i]    = (uint8_t)(0x50U + (i * 5U));
    }
    for (size_t i = 0; i < 160U; i++) {
        w->r1_data[i] = (uint8_t)(0x11U + (i * 7U));
        w->r3_data[i] = (uint8_t)(0xC3U ^ (uint8_t)i);
    }
    w->ext[0] = (TrjittExtRegion){
        .vm_addr = MM_INPUT_START + 0ULL, .len = 96ULL,
        .host_ptr = w->r0_shared, .flags = TRJITT_EXT_REGION_COW, .region_index = 0U
    };
    w->ext[1] = (TrjittExtRegion){
        .vm_addr = MM_INPUT_START + 96ULL, .len = 160ULL,
        .host_ptr = w->r1_data, .flags = TRJITT_EXT_REGION_WRITABLE, .region_index = 1U
    };
    w->ext[2] = (TrjittExtRegion){
        .vm_addr = MM_INPUT_START + 256ULL, .len = 96ULL,
        .host_ptr = w->r2_hdr, .flags = 0U, .region_index = 2U
    };
    w->ext[3] = (TrjittExtRegion){
        .vm_addr = MM_INPUT_START + 352ULL, .len = 160ULL,
        .host_ptr = w->r3_data, .flags = TRJITT_EXT_REGION_WRITABLE, .region_index = 3U
    };

    TrjittNativeCtx *c = &w->hctx.native;
    c->regs[1]            = MM_INPUT_START;
    c->regs[10]           = MM_STACK_START + FRAME_SIZE;
    c->cu                 = 500;
    c->halt_pc            = TRJITT_HOST_ANSWER_MEM;
    c->syscall_trampoline = same_page_host_cb;
    c->user_data          = w;
    c->stack_ptr          = w->stack;
    c->stack_wptr         = w->stack;
    c->stack_len          = MAX_STACK_BYTES;
    c->stack_wlen         = MAX_STACK_BYTES;
    c->ext_regions_ptr    = w->ext;
    c->ext_regions_count  = 4ULL;
    w->hctx.host_data     = w;

    trjitt_host_guess_regions(c);
    if (guess_mode == 0) {
        if (c->region_guess[0] != ((1U << 16) | 0U)) {
            fprintf(stderr, "same-page-gate: expected pre-seeded region_guess[0]=0x00010000, got 0x%08x\n",
                    c->region_guess[0]);
            abort();
        }
    }
    plant_guesses(c, guess_mode);
    w->plant = -1;
}

static int run_same_page_mru_and_bad_guess_gate(void) {
    FuzzProg fp;
    memset(&fp, 0, sizeof(fp));
    fp.sbpf_ver   = 3U;
    fp.max_depth  = 64U;
    fp.text_vaddr = MM_RODATA_LEGACY;

    emit_raw(&fp, 0x85, 0, 0, 0, (int32_t)SYS_PLANT_GUESSES);
    emit_raw(&fp, 0x85, 0, 0, 0, (int32_t)SYS_SEE_GUESSES);
    emit_raw(&fp, 0xbf, 6, 1, 0, 0);               /* mov64 r6, r1 */
    emit_raw(&fp, 0x79, 0, 6, 0, 0);               /* ldx64 r0, [r6 + 0]   (ext[0]) */
    emit_raw(&fp, 0x79, 2, 6, 96, 0);              /* ldx64 r2, [r6 + 96]  (ext[1]) */
    emit_raw(&fp, 0xaf, 0, 2, 0, 0);               /* xor64 r0, r2 */
    emit_raw(&fp, 0x79, 3, 6, 8, 0);               /* ldx64 r3, [r6 + 8]   (ext[0]) */
    emit_raw(&fp, 0x79, 4, 6, 104, 0);             /* ldx64 r4, [r6 + 104] (ext[1]) */
    emit_raw(&fp, 0xaf, 3, 4, 0, 0);               /* xor64 r3, r4 */
    emit_raw(&fp, 0x0f, 0, 3, 0, 0);               /* add64 r0, r3 */
    emit_raw(&fp, 0x7b, 6, 0, 112, 0);             /* stx64 [r6 + 112], r0 (ext[1]) */
    emit_raw(&fp, 0x7b, 6, 0, 16, 0);              /* stx64 [r6 + 16],  r0 (ext[0] CoW!) */
    emit_raw(&fp, 0x79, 2, 6, 16, 0);              /* ldx64 r2, [r6 + 16]  (ext[0]) */
    emit_raw(&fp, 0x79, 3, 6, 256, 0);             /* ldx64 r3, [r6 + 256] (ext[2]) */
    emit_raw(&fp, 0x79, 4, 6, 352, 0);             /* ldx64 r4, [r6 + 352] (ext[3]) */
    emit_raw(&fp, 0x7b, 6, 3, 360, 0);             /* stx64 [r6 + 360], r3 (ext[3]) */
    emit_raw(&fp, 0xbf, 7, 0, 0, 0);               /* mov64 r7, r0 */
    emit_raw(&fp, 0xaf, 7, 2, 0, 0);               /* xor64 r7, r2 */
    emit_raw(&fp, 0xaf, 7, 3, 0, 0);               /* xor64 r7, r3 */
    emit_raw(&fp, 0xaf, 7, 4, 0, 0);               /* xor64 r7, r4 */
    /* sol_memcpy_(r6 + 352, r6 + 96, 32) */
    emit_raw(&fp, 0xbf, 1, 6, 0, 0);
    emit_raw(&fp, 0x07, 1, 0, 0, 352);
    emit_raw(&fp, 0xbf, 2, 6, 0, 0);
    emit_raw(&fp, 0x07, 2, 0, 0, 96);
    emit_raw(&fp, 0xb7, 3, 0, 0, 32);
    emit_raw(&fp, 0x85, 0, 0, 0, (int32_t)SYS_SOL_MEMCPY);
    /* sol_memcmp_(r6 + 352, r6 + 96, 32, r10 - 8) */
    emit_raw(&fp, 0xbf, 1, 6, 0, 0);
    emit_raw(&fp, 0x07, 1, 0, 0, 352);
    emit_raw(&fp, 0xbf, 2, 6, 0, 0);
    emit_raw(&fp, 0x07, 2, 0, 0, 96);
    emit_raw(&fp, 0xb7, 3, 0, 0, 32);
    emit_raw(&fp, 0xbf, 4, 10, 0, 0);
    emit_raw(&fp, 0x07, 4, 0, 0, -8);
    emit_raw(&fp, 0x85, 0, 0, 0, (int32_t)SYS_SOL_MEMCMP);
    emit_raw(&fp, 0x61, 2, 10, -8, 0);             /* ldx32 r2, [r10 - 8] */
    emit_raw(&fp, 0x79, 3, 6, 368, 0);             /* ldx64 r3, [r6 + 368] (copied from +112!) */
    emit_raw(&fp, 0xbf, 0, 7, 0, 0);
    emit_raw(&fp, 0x0f, 0, 2, 0, 0);
    emit_raw(&fp, 0x0f, 0, 3, 0, 0);
    emit_raw(&fp, 0x95, 0, 0, 0, 0);               /* exit */

    const ModeSpec *const modes = ALL_MODES;
    const size_t n_modes = N_ALL_MODES;
    TrjittHostProgram *progs[4] = {NULL, NULL, NULL, NULL};

    for (size_t m = 0; m < n_modes; m++) {
        TrjittHostConfig cfg = {
            .text_vaddr = fp.text_vaddr, .max_call_depth = 64U,
            .stack_frame_size = FRAME_SIZE, .flags = modes[m].flag
        };
        if (trjitt_host_compile_with_config(fp.code, (uint64_t)fp.n_slots * 8ULL, 0ULL, 3U, &cfg, &progs[m]) != 0) {
            fprintf(stderr, "same-page-gate: compile failed for mode %s\n", modes[m].name);
            return 1;
        }
    }

    SamePageWorld *ref_w = (SamePageWorld *)calloc(1, sizeof(*ref_w));
    SamePageWorld *got_w = (SamePageWorld *)calloc(1, sizeof(*got_w));
    if (!ref_w || !got_w) abort();

    init_same_page_world(ref_w, 0);
    ref_w->hctx.native.halt_pc = 0ULL;
    if (trjitt_host_exec(progs[0], &ref_w->hctx.native) != 0 ||
        ref_w->hctx.native.exit_code != TRJITT_HOST_EXIT_OK ||
        ref_w->r0_upgraded != 1) {
        fprintf(stderr, "same-page-gate: ExecSem baseline failed (exit=%u)\n", ref_w->hctx.native.exit_code);
        return 1;
    }

    /* `trjitt_host_exec` writes the guesses anew. So each regime is there from the native entry on where a mode has one to call, and
     * in every mode it is planted by the program's first system call. The second notes what the first access will find. */
    uint32_t found[6] = {0};
    for (int gm = 0; gm < 12; gm++) {
        const int regime = gm % 6, by_call = gm >= 6;
        for (size_t m = 1; m < n_modes; m++) {
            TrjittNativeCtx *gc = &got_w->hctx.native;
            const trjitt_fn_t fn = trjitt_host_fn_ptr(progs[m]);
            init_same_page_world(got_w, by_call ? 0 : regime);
            if (by_call) {
                got_w->plant = regime;
                if (!exec_checked(progs[m], gc, NULL)) {
                    fprintf(stderr, "same-page-gate: exec error mode=%s guess_mode=%d\n", modes[m].name, gm);
                    return 1;
                }
            } else if (fn != NULL) {
                if (!stack_premise(gc, 64U, 0)) return 1;
                gc->exit_code   = 0U;
                gc->fault_vaddr = 0ULL;
                gc->fault_len   = 0U;
                gc->fault_kind  = TRJITT_FAULT_NONE;
                fn(gc);
            } else if (modes[m].flag == TRJITT_HOST_FLAG_LAZY) {
                continue;
            } else {
                fprintf(stderr, "same-page-gate: no native entry for mode %s\n", modes[m].name);
                return 1;
            }
            if (m == 1 && !by_call) found[regime] = got_w->seen;
            if (got_w->seen != found[regime]) {
                fprintf(stderr, "same-page-gate: mode=%s guess_mode=%d finds 0x%08x, not 0x%08x\n",
                        modes[m].name, gm, got_w->seen, found[regime]);
                return 1;
            }
            if (got_w->hctx.native.exit_code != TRJITT_HOST_EXIT_OK ||
                got_w->hctx.native.cu != ref_w->hctx.native.cu ||
                got_w->hctx.native.regs[0] != ref_w->hctx.native.regs[0] ||
                got_w->r0_upgraded != 1 ||
                memcmp(got_w->r0_priv, ref_w->r0_priv, 96U) != 0 ||
                memcmp(got_w->r1_data, ref_w->r1_data, 160U) != 0 ||
                memcmp(got_w->r2_hdr, ref_w->r2_hdr, 96U) != 0 ||
                memcmp(got_w->r3_data, ref_w->r3_data, 160U) != 0 ||
                got_w->hctx.native.halt_pc != ref_w->hctx.native.halt_pc ||
                memcmp(got_w->stack, ref_w->stack, MAX_STACK_BYTES) != 0) {
                fprintf(stderr,
                        "same-page-gate: MISMATCH mode=%s guess_mode=%d exit=%u/%u cu=%" PRId64 "/%" PRId64
                        " r0=0x%" PRIx64 "/0x%" PRIx64 "\n",
                        modes[m].name, gm,
                        got_w->hctx.native.exit_code, ref_w->hctx.native.exit_code,
                        got_w->hctx.native.cu, ref_w->hctx.native.cu,
                        got_w->hctx.native.regs[0], ref_w->hctx.native.regs[0]);
                return 1;
            }
        }
    }

    for (int a = 0; a < 6; a++) {
        for (int b = 0; b < a; b++) {
            if (found[a] == found[b]) {
                fprintf(stderr, "same-page-gate: guess regimes %d and %d are alike (0x%08x)\n", b, a, found[a]);
                return 1;
            }
        }
    }

    for (size_t m = 0; m < n_modes; m++) trjitt_host_free(progs[m]);

    /* Seam-straddling load (`0x40000005C..0x400000064` across ext[0] and ext[1]) MUST fault! */
    FuzzProg seam;
    memset(&seam, 0, sizeof(seam));
    emit_raw(&seam, 0x79, 0, 1, 92, 0);
    emit_raw(&seam, 0x95, 0, 0, 0, 0);
    for (size_t m = 0; m < n_modes; m++) {
        TrjittHostConfig cfg = {
            .text_vaddr = MM_RODATA_LEGACY, .max_call_depth = 64U,
            .stack_frame_size = FRAME_SIZE, .flags = modes[m].flag
        };
        TrjittHostProgram *sp = NULL;
        if (trjitt_host_compile_with_config(seam.code, (uint64_t)seam.n_slots * 8ULL, 0ULL, 3U, &cfg, &sp) != 0) {
            fprintf(stderr, "same-page-gate: seam compile failed for %s\n", modes[m].name);
            return 1;
        }
        init_same_page_world(got_w, 0);
        const int ran = exec_checked(sp, &got_w->hctx.native, NULL);
        trjitt_host_free(sp);
        if (!ran || got_w->hctx.native.exit_code != TRJITT_HOST_EXIT_ACCESS_VIOL ||
            got_w->hctx.native.fault_vaddr != MM_INPUT_START + 92ULL || got_w->hctx.native.cu != 499) {
            fprintf(stderr, "same-page-gate: seam load did NOT fault in %s (exit=%u)\n",
                    modes[m].name, got_w->hctx.native.exit_code);
            return 1;
        }
    }

    free(ref_w);
    free(got_w);
    printf("[same-page-mru-gate] 4-region same-4K-page ping-pong + 6 bad-guess regimes + seam AV PASSED\n");
    return 0;
}

/* The frames both wrapper programs may use: their greatest call depth, and all of the stack the host advertises. */
#ifndef WRAPPER_DEPTH // div64_stub.c includes this file and goes to the depth limit
#define WRAPPER_DEPTH 8
#endif

typedef struct {
    TrjittHostCtx   hctx;
    TrjittExtRegion ext[4];
    _Alignas(16) uint8_t ro[RO_BYTES];
    _Alignas(16) uint8_t stack[WRAPPER_DEPTH * FRAME_SIZE];
    _Alignas(16) uint8_t heap[HEAP_BYTES];
    _Alignas(16) uint8_t r0_hdr[96];
    _Alignas(16) uint8_t r1_lazy[160];
    _Alignas(16) uint8_t r2_cow_sh[160];
    _Alignas(16) uint8_t r2_cow_pr[160];
    _Alignas(16) uint8_t r3_wr[256];
    int             r1_opened;
    int             r2_upgraded;
    uint32_t        sys_calls;
    uint32_t        lazy_faults;
    uint32_t        cow_faults;
} WrapperGateWorld;

static uint8_t *wrap_resolve_slice(WrapperGateWorld *w, uint64_t va, uint64_t len, int wr) {
    TrjittNativeCtx *c = &w->hctx.native;
    uint64_t tag = va >> 32;
    uint64_t off = va & UINT64_C(0xFFFFFFFF);
    if (tag == 0ULL || tag == 1ULL) {
        if (!wr && va >= c->rodata_vaddr && va - c->rodata_vaddr <= c->rodata_len &&
            len <= c->rodata_len - (va - c->rodata_vaddr)) {
            return c->rodata_ptr + (va - c->rodata_vaddr);
        }
    }
    if (tag == 2ULL) {
        uint64_t lim = wr ? c->stack_wlen : c->stack_len;
        if (off <= lim && len <= lim - off) return (wr ? c->stack_wptr : c->stack_ptr) + off;
        return NULL;
    }
    if (tag == 3ULL) {
        uint64_t lim = wr ? c->heap_wlen : c->heap_len;
        if (off <= lim && len <= lim - off) return (wr ? c->heap_wptr : c->heap_ptr) + off;
        return NULL;
    }
    for (uint64_t i = 0; i < c->ext_regions_count; i++) {
        TrjittExtRegion *er = &w->ext[i];
        uint64_t cap = (i == 1ULL) ? 160ULL : er->len;
        if (va >= er->vm_addr && va - er->vm_addr <= cap && len <= cap - (va - er->vm_addr)) {
            if (!wr && er->len == 0ULL && (er->flags & TRJITT_EXT_REGION_LAZY_READ) != 0U) {
                er->len = 160ULL;
                er->flags &= ~TRJITT_EXT_REGION_LAZY_READ;
                w->r1_opened = 1;
            }
            if (wr) {
                if ((er->flags & TRJITT_EXT_REGION_COW) != 0U) {
                    memcpy(w->r2_cow_pr, w->r2_cow_sh, 160U);
                    er->host_ptr = w->r2_cow_pr;
                    er->flags = TRJITT_EXT_REGION_WRITABLE;
                    w->r2_upgraded = 1;
                } else if ((er->flags & TRJITT_EXT_REGION_WRITABLE) == 0U) {
                    return NULL;
                }
            }
            return (uint8_t *)er->host_ptr + (va - er->vm_addr);
        }
    }
    return NULL;
}

static int64_t wrapper_gate_host_cb(TrjittNativeCtx *c) {
    WrapperGateWorld *w = (WrapperGateWorld *)c->user_data;
    if (c->fault_kind == TRJITT_FAULT_LOAD_AV) {
        w->lazy_faults++;
        uint64_t va  = c->fault_vaddr;
        uint64_t len = c->fault_len;
        if (!w->r1_opened && va >= w->ext[1].vm_addr &&
            va + len <= w->ext[1].vm_addr + 160ULL) {
            w->ext[1].len = 160ULL;
            w->ext[1].flags &= ~TRJITT_EXT_REGION_LAZY_READ;
            w->r1_opened = 1;
            c->exit_code = TRJITT_HOST_EXIT_OK;
            return 0;
        }
        return stop_with(c, TRJITT_HOST_EXIT_ACCESS_VIOL);
    }
    if (c->fault_kind == TRJITT_FAULT_STORE_AV) {
        w->cow_faults++;
        uint64_t va  = c->fault_vaddr;
        uint64_t len = c->fault_len;
        if (!w->r2_upgraded && va >= w->ext[2].vm_addr &&
            va + len <= w->ext[2].vm_addr + 160ULL) {
            memcpy(w->r2_cow_pr, w->r2_cow_sh, 160U);
            w->ext[2].host_ptr = w->r2_cow_pr;
            w->ext[2].flags    = TRJITT_EXT_REGION_WRITABLE;
            w->r2_upgraded      = 1;
            c->exit_code       = TRJITT_HOST_EXIT_OK;
            return 0;
        }
        return stop_with(c, TRJITT_HOST_EXIT_ACCESS_VIOL);
    }
    w->sys_calls++;
    uint32_t sid = c->syscall_id;
    uint64_t n   = c->regs[3];
    int64_t cost = (int64_t)((n / 250ULL > 10ULL) ? (n / 250ULL) : 10ULL);
    if (c->cu < cost) {
        return stop_unpaid(c);
    }
    c->cu -= cost;
    if (sid == SYS_SOL_MEMCPY || sid == SYS_SOL_MEMMOVE) {
        if (sid == SYS_SOL_MEMCPY) {
            uint64_t diff = (c->regs[1] >= c->regs[2]) ? (c->regs[1] - c->regs[2]) : (c->regs[2] - c->regs[1]);
            if (diff < n) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
        }
        if (n > 0ULL) {
            uint8_t *src = wrap_resolve_slice(w, c->regs[2], n, 0);
            uint8_t *dst = wrap_resolve_slice(w, c->regs[1], n, 1);
            if (!src || !dst) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
            memmove(dst, src, (size_t)n);
        }
        c->regs[0] = 0ULL;
        return 0;
    }
    if (sid == SYS_SOL_MEMSET) {
        if (n > 0ULL) {
            uint8_t *dst = wrap_resolve_slice(w, c->regs[1], n, 1);
            if (!dst) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
            memset(dst, (int)(c->regs[2] & 0xFFULL), (size_t)n);
        }
        c->regs[0] = 0ULL;
        return 0;
    }
    if (sid == SYS_SOL_MEMCMP) {
        if ((c->regs[4] & 3ULL) != 0ULL) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
        uint8_t *res = wrap_resolve_slice(w, c->regs[4], 4ULL, 1);
        if (!res) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
        int32_t d = 0;
        if (n > 0ULL) {
            uint8_t *s1 = wrap_resolve_slice(w, c->regs[1], n, 0);
            uint8_t *s2 = wrap_resolve_slice(w, c->regs[2], n, 0);
            if (!s1 || !s2) return stop_with(c, TRJITT_HOST_EXIT_SYSCALL_ABORT);
            for (uint64_t i = 0; i < n; i++) {
                if (s1[i] != s2[i]) { d = (int32_t)s1[i] - (int32_t)s2[i]; break; }
            }
        }
        memcpy(res, &d, 4U);
        c->regs[0] = 0ULL;
        return 0;
    }
    return stop_with(c, TRJITT_HOST_EXIT_INVALID_CALL);
}

static void init_wrapper_gate_world(WrapperGateWorld *w, uint32_t ver, int64_t cu, int answer_mem) {
    memset(w, 0, sizeof(*w));
    for (size_t i = 0; i < RO_BYTES; i++) w->ro[i] = (uint8_t)(0x33U + i * 9U);
    for (size_t i = 0; i < HEAP_BYTES; i++) w->heap[i] = (uint8_t)(0x71U ^ (uint8_t)(i * 3U));
    for (size_t i = 0; i < 96U; i++) w->r0_hdr[i] = (uint8_t)(0xA5U + i);
    for (size_t i = 0; i < 160U; i++) {
        w->r1_lazy[i]   = (uint8_t)(0x10U + i * 5U);
        w->r2_cow_sh[i] = (uint8_t)(0xC0U + i * 3U);
    }
    for (size_t i = 0; i < 256U; i++) w->r3_wr[i] = (uint8_t)(0x5AU ^ (uint8_t)i);

    w->ext[0] = (TrjittExtRegion){
        .vm_addr = MM_INPUT_START + 0ULL, .len = 96ULL,
        .host_ptr = w->r0_hdr, .flags = 0U, .region_index = 0U
    };
    w->ext[1] = (TrjittExtRegion){
        .vm_addr = MM_INPUT_START + 96ULL, .len = 0ULL,
        .host_ptr = w->r1_lazy, .flags = TRJITT_EXT_REGION_LAZY_READ, .region_index = 1U
    };
    w->ext[2] = (TrjittExtRegion){
        .vm_addr = MM_INPUT_START + 256ULL, .len = 160ULL,
        .host_ptr = w->r2_cow_sh, .flags = TRJITT_EXT_REGION_COW, .region_index = 2U
    };
    w->ext[3] = (TrjittExtRegion){
        .vm_addr = MM_INPUT_START + 416ULL, .len = 256ULL,
        .host_ptr = w->r3_wr, .flags = TRJITT_EXT_REGION_WRITABLE, .region_index = 3U
    };

    TrjittNativeCtx *c = &w->hctx.native;
    c->regs[10]           = MM_STACK_START + FRAME_SIZE;
    c->cu                 = cu;
    c->halt_pc            = answer_mem ? TRJITT_HOST_ANSWER_MEM : 0ULL;
    c->syscall_trampoline = wrapper_gate_host_cb;
    c->user_data          = w;
    c->rodata_ptr         = w->ro;
    c->rodata_len         = RO_BYTES;
    c->rodata_vaddr       = (ver == 3U) ? 0ULL : MM_RODATA_LEGACY;
    c->stack_ptr          = w->stack;
    c->stack_wptr         = w->stack;
    c->stack_len          = sizeof(w->stack);
    c->stack_wlen         = sizeof(w->stack);
    c->heap_ptr           = w->heap;
    c->heap_wptr          = w->heap;
    c->heap_len           = HEAP_BYTES;
    c->heap_wlen          = HEAP_BYTES;
    c->ext_regions_ptr    = w->ext;
    c->ext_regions_count  = 4ULL;
    w->hctx.host_data     = w;
    trjitt_host_guess_regions(c);
}

static void emit_mem_wrappers(FuzzProg *p, uint32_t ver,
                              uint32_t *pc_cpy, uint32_t *pc_mov,
                              uint32_t *pc_set, uint32_t *pc_cmp) {
    /* sol_memcpy_ wrapper (4 slots) */
    *pc_cpy = p->n_slots;
    emit_raw(p, 0xbfU, 6U, 1U, 0, 0);
    emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)SYS_SOL_MEMCPY);
    emit_raw(p, 0xbfU, 0U, 6U, 0, 0);
    emit_raw(p, 0x95U, 0U, 0U, 0, 0);

    /* sol_memmove_ wrapper (4 slots) */
    *pc_mov = p->n_slots;
    emit_raw(p, 0xbfU, 6U, 1U, 0, 0);
    emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)SYS_SOL_MEMMOVE);
    emit_raw(p, 0xbfU, 0U, 6U, 0, 0);
    emit_raw(p, 0x95U, 0U, 0U, 0, 0);

    /* sol_memset_ wrapper (5 slots) */
    *pc_set = p->n_slots;
    emit_raw(p, 0xbfU, 6U, 1U, 0, 0);
    emit_raw(p, 0x57U, 2U, 0U, 0, 255);
    emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)SYS_SOL_MEMSET);
    emit_raw(p, 0xbfU, 0U, 6U, 0, 0);
    emit_raw(p, 0x95U, 0U, 0U, 0, 0);

    /* sol_memcmp_ wrapper (8 slots) */
    *pc_cmp = p->n_slots;
    emit_raw(p, opc_stimm(ver, 2U), 10U, 0U, -4, 0);
    emit_raw(p, 0xbfU, 4U, 10U, 0, 0);
    emit_raw(p, 0x07U, 4U, 0U, 0, -4);
    emit_raw(p, 0x85U, 0U, 0U, 0, (int32_t)SYS_SOL_MEMCMP);
    emit_raw(p, opc_ldx(ver, 2U), 0U, 10U, -4, 0);
    emit_raw(p, 0x67U, 0U, 0U, 0, 32);
    emit_raw(p, 0xc7U, 0U, 0U, 0, 32);
    emit_raw(p, 0x95U, 0U, 0U, 0, 0);
}

/* Every observable of a wrapper run, for every exit but out of units, where place and memory mean nothing; r0 counts when the program ends well, the fault when it ends in one. */
static DiffKind compare_wrapper_worlds(const WrapperGateWorld *ref, const WrapperGateWorld *got) {
    const TrjittNativeCtx *rc = &ref->hctx.native, *gc = &got->hctx.native;
    if (gc->exit_code != rc->exit_code) return DIFF_EXIT;
    if (gc->cu != rc->cu) return DIFF_CU;
    if (rc->exit_code == TRJITT_HOST_EXIT_OOC) return DIFF_NONE;
    if (gc->halt_pc != rc->halt_pc) return DIFF_HALT;
    if (rc->exit_code == TRJITT_HOST_EXIT_OK && gc->regs[0] != rc->regs[0]) return DIFF_R0;
    if (rc->exit_code == TRJITT_HOST_EXIT_ACCESS_VIOL &&
        (gc->fault_kind != rc->fault_kind || gc->fault_vaddr != rc->fault_vaddr || gc->fault_len != rc->fault_len)) return DIFF_FAULT;
    if (memcmp(got->stack, ref->stack, sizeof(ref->stack)) != 0) return DIFF_STACK;
    if (memcmp(got->heap, ref->heap, HEAP_BYTES) != 0) return DIFF_HEAP;
    if (memcmp(got->r0_hdr, ref->r0_hdr, sizeof(ref->r0_hdr)) != 0 || memcmp(got->r1_lazy, ref->r1_lazy, sizeof(ref->r1_lazy)) != 0 ||
        memcmp(got->r2_cow_sh, ref->r2_cow_sh, sizeof(ref->r2_cow_sh)) != 0 || got->r2_upgraded != ref->r2_upgraded ||
        got->r1_opened != ref->r1_opened || memcmp(got->r2_cow_pr, ref->r2_cow_pr, sizeof(ref->r2_cow_pr)) != 0 ||
        memcmp(got->r3_wr, ref->r3_wr, sizeof(ref->r3_wr)) != 0) return DIFF_ACCT;
    return DIFF_NONE;
}

/* The comparison tells each observable from the others, on halts of both kinds, and lets them pass where a run is out of units. */
static int check_wrapper_comparator(WrapperGateWorld *a, WrapperGateWorld *b) {
    for (uint32_t code = TRJITT_HOST_EXIT_OK; code <= TRJITT_HOST_EXIT_DIV_ZERO; code++) {
        for (int field = 0; field < 9; field++) {
            static const DiffKind want[9] = {
                DIFF_NONE, DIFF_EXIT, DIFF_CU, DIFF_HALT, DIFF_STACK, DIFF_HEAP, DIFF_ACCT, DIFF_ACCT, DIFF_ACCT
            };
            init_wrapper_gate_world(a, 0U, 7, 0);
            init_wrapper_gate_world(b, 0U, 7, 0);
            a->hctx.native.exit_code = b->hctx.native.exit_code = code;
            switch (field) {
            case 1: b->hctx.native.exit_code = TRJITT_HOST_EXIT_CALL_DEPTH; break;
            case 2: b->hctx.native.cu++; break;
            case 3: b->hctx.native.halt_pc++; break;
            case 4: b->stack[sizeof(b->stack) - 1U] ^= 1U; break;
            case 5: b->heap[HEAP_BYTES - 1] ^= 1U; break;
            case 6: b->r0_hdr[0] ^= 1U; break;
            case 7: b->r1_opened ^= 1; break;
            case 8: b->r3_wr[255] ^= 1U; break;
            default: break;
            }
            if (compare_wrapper_worlds(a, b) != (code == TRJITT_HOST_EXIT_OOC && field > 2 ? DIFF_NONE : want[field])) {
                fprintf(stderr, "wrapper-mem-call-gate: the comparison misses field %d at exit %u\n", field, code);
                return 1;
            }
        }
    }
    return 0;
}

static int run_wrapper_mem_call_gate(void) {
    static const uint32_t vers[2] = { 0U, 3U };
    const ModeSpec *const modes = ALL_MODES;
    const size_t n_modes = N_ALL_MODES;
    WrapperGateWorld *ref_w = (WrapperGateWorld *)calloc(1, sizeof(*ref_w));
    WrapperGateWorld *got_w = (WrapperGateWorld *)calloc(1, sizeof(*got_w));
    if (!ref_w || !got_w) abort();
    if (check_wrapper_comparator(ref_w, got_w) != 0) return 1;
    uint64_t halts[8] = {0};

    for (size_t vi = 0; vi < 2U; vi++) {
        uint32_t ver = vers[vi];
        FuzzProg fp;
        memset(&fp, 0, sizeof(fp));
        fp.sbpf_ver   = ver;
        fp.max_depth  = 8U;
        fp.text_vaddr = MM_RODATA_LEGACY;

        uint32_t patch_pcs[12];
        uint32_t patch_kind[12];
        size_t n_patches = 0U;

        emit_raw(&fp, 0xbfU, 7U, 3U, 0, 0);
        emit_raw(&fp, 0xbfU, 1U, 10U, 0, 0);
        emit_raw(&fp, 0x07U, 1U, 0U, 0, -64);
        emit_raw(&fp, 0xb7U, 2U, 0U, 0, 0x1AB);
        emit_raw(&fp, 0xb7U, 3U, 0U, 0, 32);
        patch_pcs[n_patches] = fp.n_slots; patch_kind[n_patches++] = 2U;
        emit_raw(&fp, 0x85U, 0U, 1U, 0, 0);
        emit_raw(&fp, 0xbfU, 8U, 0U, 0, 0);

        emit_lddw(&fp, 1U, MM_HEAP_START + 16ULL);
        emit_lddw(&fp, 2U, ((ver == 3U) ? 0ULL : MM_RODATA_LEGACY) + 8ULL);
        emit_raw(&fp, 0xb7U, 3U, 0U, 0, 32);
        patch_pcs[n_patches] = fp.n_slots; patch_kind[n_patches++] = 0U;
        emit_raw(&fp, 0x85U, 0U, 1U, 0, 0);
        emit_raw(&fp, 0xafU, 8U, 0U, 0, 0);

        emit_lddw(&fp, 1U, MM_HEAP_START + 16ULL);
        emit_lddw(&fp, 2U, ((ver == 3U) ? 0ULL : MM_RODATA_LEGACY) + 8ULL);
        emit_raw(&fp, 0xb7U, 3U, 0U, 0, 32);
        patch_pcs[n_patches] = fp.n_slots; patch_kind[n_patches++] = 3U;
        emit_raw(&fp, 0x85U, 0U, 1U, 0, 0);
        emit_raw(&fp, 0x0fU, 8U, 0U, 0, 0);

        emit_lddw(&fp, 1U, MM_HEAP_START + 16ULL);
        emit_raw(&fp, 0xbfU, 2U, 10U, 0, 0);
        emit_raw(&fp, 0x07U, 2U, 0U, 0, -64);
        emit_raw(&fp, 0xb7U, 3U, 0U, 0, 32);
        patch_pcs[n_patches] = fp.n_slots; patch_kind[n_patches++] = 3U;
        emit_raw(&fp, 0x85U, 0U, 1U, 0, 0);
        emit_raw(&fp, 0x0fU, 8U, 0U, 0, 0);

        emit_lddw(&fp, 1U, MM_INPUT_START + 416ULL);
        emit_lddw(&fp, 2U, MM_INPUT_START + 96ULL);
        emit_raw(&fp, 0xb7U, 3U, 0U, 0, 48);
        patch_pcs[n_patches] = fp.n_slots; patch_kind[n_patches++] = 0U;
        emit_raw(&fp, 0x85U, 0U, 1U, 0, 0);

        emit_lddw(&fp, 1U, MM_INPUT_START + 480ULL);
        emit_lddw(&fp, 2U, MM_INPUT_START + 96ULL);
        emit_raw(&fp, 0xb7U, 3U, 0U, 0, 48);
        patch_pcs[n_patches] = fp.n_slots; patch_kind[n_patches++] = 0U;
        emit_raw(&fp, 0x85U, 0U, 1U, 0, 0);

        emit_lddw(&fp, 1U, MM_INPUT_START + 256ULL);
        emit_lddw(&fp, 2U, MM_INPUT_START + 0ULL);
        emit_raw(&fp, 0xb7U, 3U, 0U, 0, 24);
        patch_pcs[n_patches] = fp.n_slots; patch_kind[n_patches++] = 1U;
        emit_raw(&fp, 0x85U, 0U, 1U, 0, 0);

        emit_lddw(&fp, 1U, MM_HEAP_START + 128ULL);
        emit_lddw(&fp, 2U, MM_INPUT_START + 416ULL);
        emit_raw(&fp, 0xbfU, 3U, 7U, 0, 0);
        patch_pcs[n_patches] = fp.n_slots; patch_kind[n_patches++] = 0U;
        emit_raw(&fp, 0x85U, 0U, 1U, 0, 0);

        emit_lddw(&fp, 1U, MM_HEAP_START + 128ULL);
        emit_lddw(&fp, 2U, MM_INPUT_START + 416ULL);
        emit_raw(&fp, 0xbfU, 3U, 7U, 0, 0);
        patch_pcs[n_patches] = fp.n_slots; patch_kind[n_patches++] = 3U;
        emit_raw(&fp, 0x85U, 0U, 1U, 0, 0);
        emit_raw(&fp, 0x0fU, 8U, 0U, 0, 0);

        emit_raw(&fp, 0xbfU, 0U, 8U, 0, 0);
        emit_raw(&fp, 0x95U, 0U, 0U, 0, 0);

        uint32_t w_pcs[4];
        emit_mem_wrappers(&fp, ver, &w_pcs[0], &w_pcs[1], &w_pcs[2], &w_pcs[3]);
        for (size_t pi = 0; pi < n_patches; pi++) {
            uint32_t cpc = patch_pcs[pi];
            int32_t rel = (int32_t)w_pcs[patch_kind[pi]] - (int32_t)cpc - 1;
            uint32_t urel = (uint32_t)rel;
            memcpy(fp.code + (size_t)cpc * 8U + 4U, &urel, 4U);
        }

        for (uint32_t max_d = 1U; max_d <= 4U; max_d += 3U) {
            TrjittHostProgram *progs[4] = {NULL, NULL, NULL, NULL};
            for (size_t m = 0; m < n_modes; m++) {
                TrjittHostConfig cfg = {
                    .text_vaddr = fp.text_vaddr, .max_call_depth = max_d,
                    .stack_frame_size = FRAME_SIZE, .flags = modes[m].flag
                };
                if (trjitt_host_compile_with_config(fp.code, (uint64_t)fp.n_slots * 8ULL, 0ULL, ver, &cfg, &progs[m]) != 0) {
                    fprintf(stderr, "wrapper-mem-call-gate: compile failed ver=%u mode=%s\n", ver, modes[m].name);
                    return 1;
                }
            }

            /* The last length runs past the end of the region it reads. */
            static const uint64_t dyn_lens[5] = { 0ULL, 19ULL, 64ULL, 120ULL, 257ULL };
            for (size_t li = 0; li < 5U; li++) {
                for (int64_t cu = 0; cu <= 220; cu += (cu < 45 ? 1 : 35)) {
                    init_wrapper_gate_world(ref_w, ver, cu, 0);
                    ref_w->hctx.native.regs[3] = dyn_lens[li];
                    int64_t rrc = 0;
                    if (!exec_checked(progs[0], &ref_w->hctx.native, &rrc)) {
                        fprintf(stderr, "wrapper-mem-call-gate: ver=%u cu=%" PRId64 ": ExecSem rc=%" PRId64 "\n", ver, cu, rrc);
                        return 1;
                    }
                    halts[ref_w->hctx.native.exit_code & 7U]++;

                    for (int ans = 0; ans <= 1; ans++) {
                        for (size_t m = 1; m < n_modes; m++) {
                            init_wrapper_gate_world(got_w, ver, cu, ans);
                            got_w->hctx.native.regs[3] = dyn_lens[li];
                            int64_t grc = 0;
                            const TrjittNativeCtx *rc = &ref_w->hctx.native;
                            const TrjittNativeCtx *gc = &got_w->hctx.native;
                            const DiffKind d = exec_checked(progs[m], &got_w->hctx.native, &grc)
                                                   ? compare_wrapper_worlds(ref_w, got_w) : DIFF_HOST;
                            if (d != DIFF_NONE) {
                                fprintf(stderr,
                                        "wrapper-mem-call-gate: MISMATCH 0x%x rc=%" PRId64 " ver=%u depth=%u mode=%s ans=%d len=%" PRIu64
                                        " cu=%" PRId64 " exit=%u/%u rem_cu=%" PRId64 "/%" PRId64
                                        " halt=%" PRIu64 "/%" PRIu64 " r0=0x%" PRIx64 "/0x%" PRIx64 "\n",
                                        (unsigned)d, grc, ver, max_d, modes[m].name, ans, dyn_lens[li], cu,
                                        gc->exit_code, rc->exit_code, gc->cu, rc->cu,
                                        gc->halt_pc, rc->halt_pc, gc->regs[0], rc->regs[0]);
                                return 1;
                            }
                        }
                    }
                }
            }
            for (size_t m = 0; m < n_modes; m++) trjitt_host_free(progs[m]);
        }

        FuzzProg fast_fp;
        memset(&fast_fp, 0, sizeof(fast_fp));
        fast_fp.sbpf_ver   = ver;
        fast_fp.max_depth  = WRAPPER_DEPTH;
        fast_fp.text_vaddr = MM_RODATA_LEGACY;

        uint32_t fp_pcs[4];
        emit_raw(&fast_fp, 0xbfU, 1U, 10U, 0, 0);
        emit_raw(&fast_fp, 0x07U, 1U, 0U, 0, -64);
        emit_raw(&fast_fp, 0xb7U, 2U, 0U, 0, 0x5CU);
        emit_raw(&fast_fp, 0xb7U, 3U, 0U, 0, 32);
        fp_pcs[0] = fast_fp.n_slots; emit_raw(&fast_fp, 0x85U, 0U, 1U, 0, 0);

        emit_lddw(&fast_fp, 1U, MM_INPUT_START + 416ULL);
        emit_raw(&fast_fp, 0xbfU, 2U, 10U, 0, 0);
        emit_raw(&fast_fp, 0x07U, 2U, 0U, 0, -64);
        emit_raw(&fast_fp, 0xb7U, 3U, 0U, 0, 32);
        fp_pcs[1] = fast_fp.n_slots; emit_raw(&fast_fp, 0x85U, 0U, 1U, 0, 0);

        emit_lddw(&fast_fp, 1U, MM_HEAP_START + 64ULL);
        emit_lddw(&fast_fp, 2U, MM_INPUT_START + 416ULL);
        emit_raw(&fast_fp, 0xb7U, 3U, 0U, 0, 32);
        fp_pcs[2] = fast_fp.n_slots; emit_raw(&fast_fp, 0x85U, 0U, 1U, 0, 0);

        emit_lddw(&fast_fp, 1U, MM_HEAP_START + 64ULL);
        emit_lddw(&fast_fp, 2U, MM_INPUT_START + 416ULL);
        emit_raw(&fast_fp, 0xb7U, 3U, 0U, 0, 32);
        fp_pcs[3] = fast_fp.n_slots; emit_raw(&fast_fp, 0x85U, 0U, 1U, 0, 0);

        emit_raw(&fast_fp, 0x95U, 0U, 0U, 0, 0);
        uint32_t fw_pcs[4];
        emit_mem_wrappers(&fast_fp, ver, &fw_pcs[0], &fw_pcs[1], &fw_pcs[2], &fw_pcs[3]);
        static const uint32_t fkinds[4] = { 2U, 0U, 1U, 3U };
        for (size_t pi = 0; pi < 4U; pi++) {
            int32_t rel = (int32_t)fw_pcs[fkinds[pi]] - (int32_t)fp_pcs[pi] - 1;
            uint32_t urel = (uint32_t)rel;
            memcpy(fast_fp.code + (size_t)fp_pcs[pi] * 8U + 4U, &urel, 4U);
        }

        TrjittHostConfig fcfg = {
            .text_vaddr = fast_fp.text_vaddr, .max_call_depth = WRAPPER_DEPTH,
            .stack_frame_size = FRAME_SIZE, .flags = 0U
        };
        /* 19 instructions here; the wrappers of memset, memcpy, memmove and memcmp use 15, 14, 14 and 18 units. */
        const int64_t budget = 200, spent = 19 + 15 + 14 + 14 + 18;
        TrjittHostProgram *fsem = NULL, *fprog = NULL;
        TrjittHostConfig scfg = fcfg;
        scfg.flags = TRJITT_HOST_FLAG_EXEC_SEMANTICS;
        if (trjitt_host_compile_with_config(fast_fp.code, (uint64_t)fast_fp.n_slots * 8ULL, 0ULL, ver, &scfg, &fsem) != 0 ||
            trjitt_host_compile_with_config(fast_fp.code, (uint64_t)fast_fp.n_slots * 8ULL, 0ULL, ver, &fcfg, &fprog) != 0) {
            fprintf(stderr, "wrapper-mem-call-gate: fast path compile failed ver=%u\n", ver);
            return 1;
        }
        init_wrapper_gate_world(ref_w, ver, budget, 0);
        if (!exec_checked(fsem, &ref_w->hctx.native, NULL) || ref_w->sys_calls != 4U) {
            fprintf(stderr, "wrapper-mem-call-gate: fast path reference ver=%u sys=%u\n", ver, ref_w->sys_calls);
            return 1;
        }
        const trjitt_fn_t ffn = trjitt_host_fn_ptr(fprog);
        for (int direct = 0; direct <= 1; direct++) {
            TrjittNativeCtx *gc = &got_w->hctx.native;
            init_wrapper_gate_world(got_w, ver, budget, 1);
            int64_t rc = 0;
            if (direct) {
                if (ffn == NULL || !stack_premise(gc, WRAPPER_DEPTH, 1)) {
                    fprintf(stderr, "wrapper-mem-call-gate: no native entry ver=%u\n", ver);
                    return 1;
                }
                gc->region_guess[0] = (3U << 16) | 0U;
                ffn(gc);
                rc = (int64_t)gc->exit_code;
            } else {
                rc = trjitt_host_exec(fprog, gc);
            }
            uint8_t filled[32];
            memset(filled, 0x5C, sizeof(filled));
            const DiffKind d = rc == 0 ? compare_wrapper_worlds(ref_w, got_w) : DIFF_HOST;
            if (d != DIFF_NONE || gc->exit_code != TRJITT_HOST_EXIT_OK || gc->regs[0] != 0ULL || gc->cu != budget - spent ||
                got_w->sys_calls != 0U || got_w->lazy_faults != 0U || got_w->cow_faults != 0U ||
                memcmp(got_w->stack + FRAME_SIZE - 64, filled, 32U) != 0 || memcmp(got_w->r3_wr, filled, 32U) != 0 ||
                memcmp(got_w->heap + 64, filled, 32U) != 0) {
                fprintf(stderr, "wrapper-mem-call-gate: fast path ver=%u direct=%d: rc=%" PRId64 " diff=0x%x exit=%u r0=%" PRIu64
                        " rem_cu=%" PRId64 " (want %" PRId64 ") sys=%u\n", ver, direct, rc, (unsigned)d, gc->exit_code, gc->regs[0],
                        gc->cu, budget - spent, got_w->sys_calls);
                return 1;
            }
        }
        trjitt_host_free(fsem);
        trjitt_host_free(fprog);

        /* A store into the copy-on-write row while that row is the page's guess, first or second: only the host may open it. */
        FuzzProg cow_fp;
        memset(&cow_fp, 0, sizeof(cow_fp));
        cow_fp.sbpf_ver = ver;
        cow_fp.max_depth = WRAPPER_DEPTH;
        cow_fp.text_vaddr = MM_RODATA_LEGACY;
        emit_lddw(&cow_fp, 1U, MM_INPUT_START + 256ULL);
        emit_raw(&cow_fp, 0xb7U, 2U, 0U, 0, 0x5CU);
        emit_raw(&cow_fp, 0xb7U, 3U, 0U, 0, 32);
        const uint32_t cow_pc = cow_fp.n_slots;
        emit_raw(&cow_fp, 0x85U, 0U, 1U, 0, 0);
        emit_raw(&cow_fp, 0x95U, 0U, 0U, 0, 0);
        uint32_t cw_pcs[4];
        emit_mem_wrappers(&cow_fp, ver, &cw_pcs[0], &cw_pcs[1], &cw_pcs[2], &cw_pcs[3]);
        const uint32_t cow_rel = cw_pcs[2] - cow_pc - 1U;
        memcpy(cow_fp.code + (size_t)cow_pc * 8U + 4U, &cow_rel, 4U);
        TrjittHostProgram *csem = NULL, *cprog = NULL;
        if (trjitt_host_compile_with_config(cow_fp.code, (uint64_t)cow_fp.n_slots * 8ULL, 0ULL, ver, &scfg, &csem) != 0 ||
            trjitt_host_compile_with_config(cow_fp.code, (uint64_t)cow_fp.n_slots * 8ULL, 0ULL, ver, &fcfg, &cprog) != 0) {
            fprintf(stderr, "wrapper-mem-call-gate: copy-on-write compile failed ver=%u\n", ver);
            return 1;
        }
        init_wrapper_gate_world(ref_w, ver, budget, 0);
        if (!exec_checked(csem, &ref_w->hctx.native, NULL) || !ref_w->r2_upgraded) {
            fprintf(stderr, "wrapper-mem-call-gate: copy-on-write reference ver=%u\n", ver);
            return 1;
        }
        static const uint32_t cow_guess[2] = { 0xFFFF0002U, 0x0002FFFFU };
        for (size_t gi = 0; gi < 2U; gi++) {
            TrjittNativeCtx *gc = &got_w->hctx.native;
            init_wrapper_gate_world(got_w, ver, budget, 1);
            const trjitt_fn_t cfn = trjitt_host_fn_ptr(cprog);
            if (cfn == NULL || !stack_premise(gc, WRAPPER_DEPTH, 1)) return 1;
            gc->region_guess[0] = cow_guess[gi];
            cfn(gc);
            const DiffKind d = compare_wrapper_worlds(ref_w, got_w);
            if (d != DIFF_NONE) {
                fprintf(stderr, "wrapper-mem-call-gate: MISMATCH 0x%x copy-on-write row guessed ver=%u guess=0x%08x upgraded=%d\n",
                        (unsigned)d, ver, cow_guess[gi], got_w->r2_upgraded);
                return 1;
            }
        }
        trjitt_host_free(csem);
        trjitt_host_free(cprog);
    }

    free(ref_w);
    free(got_w);
    if (!halts[TRJITT_HOST_EXIT_OK] || !halts[TRJITT_HOST_EXIT_OOC] || !halts[TRJITT_HOST_EXIT_CALL_DEPTH]) {
        fprintf(stderr, "wrapper-mem-call-gate: an exit was never reached\n");
        return 1;
    }
    printf("[wrapper-mem-call-gate] v0/v3 memcpy/memmove/memset/memcmp wrapper calls + OOC/depth/LAZY_READ/CoW + 0-syscall fast hit PASSED\n");
    return 0;
}

typedef struct {
    uint32_t          total_progs;
    uint64_t          seed;
    int               only_prog;
    volatile uint32_t next_idx;
    volatile uint32_t failures;
    pthread_mutex_t   io_lock;
    uint64_t          total_runs;
    uint64_t          total_cow;
    uint64_t          total_sys;
    uint64_t          exit_hist[8];
    uint64_t          ver_hist[4];
    /* Completed comparisons by version. */
    uint64_t          sem_by_ver[4];        /* of ordinary programs with the formal semantics */
    uint64_t          rec_sem_by_ver[4];    /* of deep recursion with the formal semantics */
    uint64_t          rec_by_ver[4];        /* of deep recursion with native code */
    uint64_t          dense_by_ver[4];
    uint64_t          region_mem_by_ver[4];
    uint64_t          op_hits[4][256];      /* opcodes the reference executed */
} FuzzShared;

static void *fuzz_worker(void *arg) {
    FuzzShared *sh = (FuzzShared *)arg;
    static const ModeSpec modes[] = {
        { "Quick", TRJITT_HOST_FLAG_QUICK },
        { "Full",  0U                     },
#if defined(__x86_64__)
        { "Lazy",  TRJITT_HOST_FLAG_LAZY  },
#endif
    };
    const size_t n_modes = sizeof(modes) / sizeof(modes[0]);

    FuzzProg  *p  = (FuzzProg *)calloc(1, sizeof(*p));
    ExecWorld *rw = (ExecWorld *)calloc(1, sizeof(*rw));
    ExecWorld *gw = (ExecWorld *)calloc(1, sizeof(*gw));
    if (!p || !rw || !gw) abort();

    uint64_t loc_runs = 0ULL, loc_cow = 0ULL, loc_sys = 0ULL;
    uint64_t loc_sem[2][4] = {{0}}, loc_rec[4] = {0}, loc_dense[4] = {0}, loc_rm[4] = {0};
    uint64_t (*loc_ops)[256] = calloc(4, sizeof(*loc_ops));
    if (!loc_ops) abort();
    uint64_t loc_exits[8] = {0}, loc_vers[4] = {0};

    for (;;) {
        if (__atomic_load_n(&sh->failures, __ATOMIC_RELAXED) != 0U) break;
        uint32_t idx = __atomic_fetch_add(&sh->next_idx, 1U, __ATOMIC_RELAXED);
        if (idx >= sh->total_progs) break;
        if (sh->only_prog >= 0 && (int)idx != sh->only_prog) continue;

        generate_prog(p, idx, sh->seed);
        const Strata   st  = strata_of(idx);
        const uint32_t ver = p->sbpf_ver;
        loc_vers[ver]++;

        /* Probe full budget on C reference interpreter to determine `used_cu` for the 0..max CU sweep. */
        int64_t probe_max = st.recursion ? 1600 : 400;
        init_world(rw, p, probe_max, MUT_NONE);
        ExecSummary full_ref = run_ref_interp(p, rw);
        int64_t used_cu = probe_max - full_ref.cu;
        if (used_cu < 0) used_cu = 0;

        int64_t budgets[64];
        size_t n_budgets = 0U;
        if (st.dense) {
            /* Exhaustive unit-by-unit CU sweep `0 .. min(used_cu + 2, 62)`! */
            int64_t lim = used_cu + 2;
            if (lim > 62) lim = 62;
            for (int64_t b = 0; b <= lim; b++) budgets[n_budgets++] = b;
            if (used_cu + 2 > lim) budgets[n_budgets++] = used_cu + 2;
        } else {
            budgets[n_budgets++] = 0;
            budgets[n_budgets++] = 1;
            if (used_cu > 3) budgets[n_budgets++] = used_cu / 3;
            if (used_cu > 1) budgets[n_budgets++] = (used_cu * 2) / 3;
            if (used_cu > 0) budgets[n_budgets++] = used_cu - 1;
            budgets[n_budgets++] = used_cu + 4;
        }

        TrjittHostProgram *compiled[4] = {NULL, NULL, NULL, NULL};
        int compile_bad = 0;
        for (size_t m = 0U; m < n_modes; m++) {
            TrjittHostConfig cfg = {
                .text_vaddr       = p->text_vaddr,
                .max_call_depth   = p->max_depth,
                .stack_frame_size = FRAME_SIZE,
                .flags            = modes[m].flag
            };
            int64_t rc = trjitt_host_compile_with_config(
                p->code, (uint64_t)p->n_slots * 8ULL, 0ULL, p->sbpf_ver, &cfg, &compiled[m]);
            if (rc != 0) {
                pthread_mutex_lock(&sh->io_lock);
                if (__atomic_fetch_add(&sh->failures, 1U, __ATOMIC_RELAXED) < 5U) {
                    fprintf(stderr, "COMPILE FAIL prog=%u ver=v%u mode=%s slots=%u rc=%" PRId64 "\n",
                            idx, p->sbpf_ver, modes[m].name, p->n_slots, rc);
                }
                pthread_mutex_unlock(&sh->io_lock);
                compile_bad = 1;
                break;
            }
        }

        /* Stratified 4-way check against formal Lean `TRJITT_HOST_FLAG_EXEC_SEMANTICS`. */
        TrjittHostProgram *sem_prog = NULL;
        if (!compile_bad && st.semantics) {
            TrjittHostConfig scfg = {
                .text_vaddr       = p->text_vaddr,
                .max_call_depth   = p->max_depth,
                .stack_frame_size = FRAME_SIZE,
                .flags            = TRJITT_HOST_FLAG_EXEC_SEMANTICS
            };
            if (trjitt_host_compile_with_config(
                    p->code, (uint64_t)p->n_slots * 8ULL, 0ULL, p->sbpf_ver, &scfg, &sem_prog) != 0) {
                pthread_mutex_lock(&sh->io_lock);
                fprintf(stderr, "EXEC_SEMANTICS PREPARE FAIL prog=%u ver=v%u\n", idx, p->sbpf_ver);
                pthread_mutex_unlock(&sh->io_lock);
                __atomic_fetch_add(&sh->failures, 1U, __ATOMIC_RELAXED);
                compile_bad = 1;
            }
        }

        if (!compile_bad) {
            int use_rm_wrap = st.region_mem && !p->heap_cow && !p->flat_input_cow && !p->lazy_read;
            for (size_t bi = 0U; bi < n_budgets; bi++) {
                int64_t cu = budgets[bi];
                init_world(rw, p, cu, MUT_NONE);
                rw->op_hits = loc_ops[ver];
                ExecSummary ref = run_ref_interp(p, rw);
                if (ref.exit_code < 8U) loc_exits[ref.exit_code]++;
                loc_cow += rw->cow_faults;
                loc_sys += rw->sys_calls;

                if (sem_prog != NULL && (bi == 0U || bi + 1U == n_budgets || bi == n_budgets / 2U)) {
                    char why[160] = {0};
                    init_world(gw, p, cu, MUT_NONE);
                    ExecSummary sem = run_jit_prog(sem_prog, p, gw, 0);
                    loc_sem[st.recursion][ver]++;
                    if (compare_outcomes(p, &ref, rw, &sem, gw, 1, why, sizeof(why)) != DIFF_NONE) {
                        pthread_mutex_lock(&sh->io_lock);
                        if (__atomic_fetch_add(&sh->failures, 1U, __ATOMIC_RELAXED) < 5U) {
                            fprintf(stderr, "MISMATCH prog=%u ver=v%u mode=ExecSem cu=%" PRId64 ": %s\n",
                                    idx, p->sbpf_ver, cu, why);
                        }
                        pthread_mutex_unlock(&sh->io_lock);
                        break;
                    }
                }

                for (size_t m = 0U; m < n_modes; m++) {
                    char why[160] = {0};
                    init_world(gw, p, cu, MUT_NONE);
                    ExecSummary got = run_jit_prog(compiled[m], p, gw, use_rm_wrap);
                    loc_runs++;
                    loc_rec[ver]   += (uint64_t)st.recursion;
                    loc_dense[ver] += (uint64_t)st.dense;
                    loc_rm[ver]    += (uint64_t)use_rm_wrap;
                    if (compare_outcomes(p, &ref, rw, &got, gw, 0, why, sizeof(why)) != DIFF_NONE) {
                        pthread_mutex_lock(&sh->io_lock);
                        if (__atomic_fetch_add(&sh->failures, 1U, __ATOMIC_RELAXED) < 5U) {
                            fprintf(stderr, "MISMATCH prog=%u ver=v%u mode=%s cu=%" PRId64 ": %s\n",
                                    idx, p->sbpf_ver, modes[m].name, cu, why);
                        }
                        pthread_mutex_unlock(&sh->io_lock);
                        break;
                    }
                }
            }
        }

        if (sem_prog != NULL) trjitt_host_free(sem_prog);
        for (size_t m = 0U; m < n_modes; m++) {
            if (compiled[m] != NULL) trjitt_host_free(compiled[m]);
        }
    }

    pthread_mutex_lock(&sh->io_lock);
    sh->total_runs += loc_runs;
    sh->total_cow  += loc_cow;
    sh->total_sys  += loc_sys;
    for (size_t i = 0; i < 8U; i++) sh->exit_hist[i] += loc_exits[i];
    for (size_t i = 0; i < 4U; i++) {
        sh->ver_hist[i]          += loc_vers[i];
        sh->sem_by_ver[i]        += loc_sem[0][i];
        sh->rec_sem_by_ver[i]    += loc_sem[1][i];
        sh->rec_by_ver[i]        += loc_rec[i];
        sh->dense_by_ver[i]      += loc_dense[i];
        sh->region_mem_by_ver[i] += loc_rm[i];
        for (size_t o = 0; o < 256U; o++) sh->op_hits[i][o] += loc_ops[i][o];
    }
    pthread_mutex_unlock(&sh->io_lock);

    free(loc_ops);
    free(p);
    free(rw);
    free(gw);
    return NULL;
}

int main(int argc, char **argv) {
    uint32_t programs = 50000U;
    uint64_t seed     = UINT64_C(0x20261225A11CE001);
    uint32_t threads  = 0U;
    int      only_idx = -1;
    int      self_mut = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--self-test-mutations") == 0) {
            self_mut = 1;
        } else if (strcmp(argv[i], "--programs") == 0 && i + 1 < argc) {
            programs = (uint32_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
            seed = strtoull(argv[++i], NULL, 0);
        } else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            threads = (uint32_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--only") == 0 && i + 1 < argc) {
            only_idx = atoi(argv[++i]);
        } else {
            fprintf(stderr,
                    "usage: %s [--self-test-mutations] [--programs N] [--seed S] [--threads T] [--only IDX]\n",
                    argv[0]);
            return 1;
        }
    }

    if (self_mut) {
        if (run_halt_contract_gate() != 0) return 1;
        if (run_same_page_mru_and_bad_guess_gate() != 0) return 1;
        if (run_wrapper_mem_call_gate() != 0) return 1;
        return run_self_test_mutations();
    }
    if (only_idx < 0 &&
        (run_halt_contract_gate() != 0 || run_window_fallthrough_gate() != 0 ||
         run_same_page_mru_and_bad_guess_gate() != 0 || run_wrapper_mem_call_gate() != 0)) {
        return 1;
    }

    if (threads == 0U) {
        long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
        threads = (ncpu > 1L) ? (uint32_t)ncpu : 4U;
        if (threads > 16U) threads = 16U;
    }
    if (only_idx >= 0) {
        if ((uint32_t)only_idx >= programs) programs = (uint32_t)only_idx + 1U;
        threads = 1U;
    }

    FuzzShared sh;
    memset(&sh, 0, sizeof(sh));
    sh.total_progs = programs;
    sh.seed        = seed;
    sh.only_prog   = only_idx;
    pthread_mutex_init(&sh.io_lock, NULL);

    double t0 = monotonic_sec();
    pthread_t tids[32];
    memset(tids, 0, sizeof(tids));
    if (threads > 32U) threads = 32U;
    for (uint32_t t = 0U; t < threads; t++) {
        if (pthread_create(&tids[t], NULL, fuzz_worker, &sh) != 0) {
            fprintf(stderr, "diff_fuzz_gate: pthread_create failed\n");
            return 1;
        }
    }
    for (uint32_t t = 0U; t < threads; t++) {
        (void)pthread_join(tids[t], NULL);
    }
    pthread_mutex_destroy(&sh.io_lock);
    double dt = monotonic_sec() - t0;

    static const char *const CELLS[] = {
        "programs against the formal semantics", "deep recursion against the formal semantics", "deep recursion",
        "every budget", "library memory handler"
    };
    const uint64_t *const cells[] = { sh.sem_by_ver, sh.rec_sem_by_ver, sh.rec_by_ver, sh.dense_by_ver, sh.region_mem_by_ver };
    uint32_t missing = 0U;
    uint64_t sem_checks = 0ULL;
    printf("comparisons by version (v0 v1 v2 v3):");
    for (size_t i = 0; i < sizeof(cells) / sizeof(cells[0]); i++) {
        printf("%s %s", i ? ";" : "", CELLS[i]);
        for (size_t v = 0; v < 4U; v++) {
            printf(" %" PRIu64, cells[i][v]);
            missing += cells[i][v] == 0ULL;
            if (i < 2U) sem_checks += cells[i][v];
        }
    }
    printf("; opcodes executed");
    for (uint32_t v = 0U; v < 4U; v++) {
        uint32_t seen = 0U, legal = 0U;
        for (uint32_t o = 0U; o < 256U; o++) {
            if (!legal_opcode(v, o)) continue;
            legal++;
            seen += sh.op_hits[v][o] != 0ULL;
        }
        printf(" %u/%u", seen, legal);
    }
    printf("\n");
    printf("diff_fuzz_gate: progs=%u (v0=%" PRIu64 " v1=%" PRIu64 " v2=%" PRIu64 " v3=%" PRIu64 ") "
           "jit_runs=%" PRIu64 " exec_sem_runs=%" PRIu64 " cow_retries=%" PRIu64 " syscalls=%" PRIu64 " "
           "exits[ok=%" PRIu64 " ooc=%" PRIu64 " div0=%" PRIu64 " av=%" PRIu64 " depth=%" PRIu64 " "
           "badcall=%" PRIu64 " abort=%" PRIu64 "] failures=%u in %.2f s\n",
           programs, sh.ver_hist[0], sh.ver_hist[1], sh.ver_hist[2], sh.ver_hist[3],
           sh.total_runs, sem_checks, sh.total_cow, sh.total_sys,
           sh.exit_hist[TRJITT_HOST_EXIT_OK],
           sh.exit_hist[TRJITT_HOST_EXIT_OOC],
           sh.exit_hist[TRJITT_HOST_EXIT_DIV_ZERO],
           sh.exit_hist[TRJITT_HOST_EXIT_ACCESS_VIOL],
           sh.exit_hist[TRJITT_HOST_EXIT_CALL_DEPTH],
           sh.exit_hist[TRJITT_HOST_EXIT_INVALID_CALL],
           sh.exit_hist[TRJITT_HOST_EXIT_SYSCALL_ABORT],
           sh.failures, dt);

    if (sh.failures != 0U) return 1;
    if (only_idx < 0 && programs >= 1000U) {
        if (!sh.ver_hist[0] || !sh.ver_hist[1] || !sh.ver_hist[2] || !sh.ver_hist[3] ||
            !sh.exit_hist[TRJITT_HOST_EXIT_OK] || !sh.exit_hist[TRJITT_HOST_EXIT_OOC] ||
            !sh.exit_hist[TRJITT_HOST_EXIT_SYSCALL_ABORT] || !sh.exit_hist[TRJITT_HOST_EXIT_CALL_DEPTH] || !sh.exit_hist[TRJITT_HOST_EXIT_INVALID_CALL] ||
            !sh.total_cow || !sh.total_sys || missing != 0U) {
            fprintf(stderr, "diff_fuzz_gate: insufficient coverage in exit/version/CoW/syscall/semantics histogram\n");
            return 1;
        }
        for (uint32_t v = 0U; v < 4U; v++) {
            for (uint32_t o = 0U; o < 256U; o++) {
                if (!legal_opcode(v, o) || sh.op_hits[v][o] != 0ULL) continue;
                fprintf(stderr, "diff_fuzz_gate: v%u opcode 0x%02x was never executed\n", v, o);
                missing++;
            }
        }
        if (missing != 0U && programs >= OPCODE_PROGRAMS) return 1;
    }
    return 0;
}
