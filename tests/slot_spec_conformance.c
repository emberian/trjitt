/*
 * tests/slot_spec_conformance.c
 * Conformance and timing test for per-slot partial evaluation through the host C ABI
 * (`trjitt_host_specialize_for_slot` and `trjitt_host_specialize_resume`, include/trjitt_host.h),
 * on the unmodified mainnet images
 *
 *   corpus/mainnet/spl_token.so       TransferChecked
 *   corpus/mainnet/spl_token_2022.so  TransferChecked, mint carrying a TransferFeeConfig extension
 *   corpus/mainnet/spl_token_2022.so  TransferChecked, plain mint and token accounts (no extensions)
 *
 * An envelope is N calls with the same accounts and instruction shape and different amounts and
 * balances. For each envelope:
 *
 *   1. the image is loaded and relocated here, cross-checked against `lean_svm_jit_parse_elf`,
 *      compiled with `trjitt_host_compile_with_config` and run on every call; each run must match
 *      the ELF-path handle (`lean_svm_jit_compile_program_with_mode` + `trjitt_host_exec_program`)
 *      and the expected token accounting;
 *   2. the unknown-input mask is derived from observations only: a byte is unknown iff it differs
 *      between two calls' initial inputs or a call changes it; everything else is frozen;
 *   3. `trjitt_host_specialize_for_slot` is called with call 0 as the template; the result must
 *      be certified for spl_token.so (Token-2022 may return the unspecialized program);
 *   4. on every call and at selected budgets of call 0 from 0 to used + 1 (all of them when
 *      used <= 8192), compare rc, exit code and remaining CU. Except on out-of-compute (OOC),
 *      also require halt pc, input, stack and heap, plus r0 on success. The budget sweep
 *      reports differences in the other fields separately;
 *   5. a control flips one frozen instruction-data byte and reports whether the two programs
 *      then agree (informational: such a context is outside the environment);
 *   6. `trjitt_host_specialize_resume` is called with the same template and mask, once with
 *      flags 0 and once with `TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS` (the syscall callback below
 *      gives the memory and logging syscalls their standard effect on registers and memory).
 *      A call is run as a host runs it: registers, stack and heap from the snapshot and the
 *      budget less `skipped_steps`, or the generic program when the budget is smaller than
 *      that. Every call and every swept budget of call 0 must reproduce the generic outcome.
 *      `trjitt_host_specialize_slot` is a third variant: it also gets the clock sysvar the
 *      callback serves, and must specialize every envelope with no invocation left;
 *   7. the programs are timed on call 0, best of 5 interleaved rounds; before each execution
 *      memcpy restores every byte a run changes (checked against the full buffers each round),
 *      from the snapshot for a resume program.
 *
 * Build and run from the repository root:
 *   cc -std=c11 -O2 -Wall -Wextra -Iinclude tests/slot_spec_conformance.c -L.lake/build/lib \
 *      -Wl,-rpath,$PWD/.lake/build/lib -lleansvm_jit -o slot_spec_conformance && ./slot_spec_conformance
 *
 * With `--recorded <program.so> <file.env>...` it runs recorded calls instead (envelope files are
 * described in Trjitt/SlotSpecEnvelope.lean, scripts/slot-spec-envelopes writes them): system calls
 * are served from the recording, the generic program must reproduce each recorded outcome, and the
 * residual of `trjitt_host_specialize_slot` must reproduce the generic one on every call and over the
 * compute budgets of call 0. Every system call must be made with the recorded argument registers and, where the host reads
 * plain memory for it, on the same bytes; every recorded one must be made, or be one that the flags let a residual leave out,
 * and the messages left out must be those of `skipped_log`. The Token-2022 envelopes are recorded here and replayed this way
 * in the ordinary run too, and once more with a falsified recording, which must be noticed.
 *
 * `-DSLOT_SPEC_TIMING_ITERS=<n>` changes the executions per timing round (default 20000) and
 * `-DSLOT_SPEC_MAX_PREFIX_STEPS=<n>` the ahead-of-time evaluation bound (default 16384).
 */
#define _POSIX_C_SOURCE 200809L
#include "lean_svm_jit.h"
#include "trjitt_host.h"
#include "elf_image.h"

#include <inttypes.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef SLOT_SPEC_TIMING_ITERS
#define SLOT_SPEC_TIMING_ITERS 20000U
#endif
#ifndef SLOT_SPEC_MAX_PREFIX_STEPS
#define SLOT_SPEC_MAX_PREFIX_STEPS 16384U
#endif

#define N_CALLS       8
#define TIMING_ROUNDS 5
#define CU_LIMIT      200000
#define INPUT_CAP     65536U
#define STACK_CAP     262144U
#define HEAP_CAP      65536U

#define MM_STACK 0x200000000ULL
#define MM_HEAP  0x300000000ULL
#define MM_INPUT 0x400000000ULL

static int g_failures;
static int g_quiet;             /* a falsified recording is replayed: failures are what is expected */

__attribute__((format(printf, 1, 2)))
static void fail(const char *fmt, ...) {
    va_list ap;
    if (g_quiet) { g_failures++; return; }
    printf("  [FAIL] ");
    va_start(ap, fmt);
    vprintf(fmt, ap);
    va_end(ap);
    printf("\n");
    g_failures++;
}

#if defined(__APPLE__)
extern uint64_t clock_gettime_nsec_np(int);   /* hidden by _POSIX_C_SOURCE; CLOCK_MONOTONIC counts whole microseconds */
#endif
static uint64_t now_ns(void) {
#if defined(__APPLE__)
    return clock_gettime_nsec_np(8 /* CLOCK_UPTIME_RAW */);
#endif
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/* ============================================================================
 * Host syscalls (flat regions), as in tests/simd_batch_conformance.c.
 * ============================================================================ */

#define HASH_SOL_MEMCPY     0x717cc4a3U
#define HASH_SOL_MEMMOVE    0x434371f8U
#define HASH_SOL_MEMSET     0x3770fb22U
#define HASH_SOL_MEMCMP     0x5fdcde31U
#define HASH_SOL_LOG        0x207559bdU
#define HASH_SOL_LOG_64     0x5c2a3178U
#define HASH_SOL_LOG_PUBKEY 0x7ef088caU
#define HASH_SOL_LOG_CU     0x52ba5096U
#define HASH_SOL_GET_CLOCK  0xd56b5fe9U
#define HASH_SOL_ALLOC_FREE 0x83f00e8fU
#define HASH_SOL_INVOKE_C   0xa22b9c85U
#define HASH_SOL_INVOKE_RUST 0xd7449092U

typedef struct HostEnv {
    uint64_t heap_bump;
    uint64_t log_calls;
} HostEnv;

static uint8_t *translate(TrjittNativeCtx *c, uint64_t va, uint64_t len, int wr) {
    if (va >= MM_INPUT && c->input_ptr) {
        uint64_t off = va - MM_INPUT, lim = wr ? c->input_wlen : c->input_len;
        if (off <= lim && len <= lim - off) return (wr ? c->input_wptr : c->input_ptr) + off;
        return NULL;
    }
    if (va >= MM_HEAP && c->heap_ptr) {
        uint64_t off = va - MM_HEAP, lim = wr ? c->heap_wlen : c->heap_len;
        if (off <= lim && len <= lim - off) return (wr ? c->heap_wptr : c->heap_ptr) + off;
        return NULL;
    }
    if (va >= MM_STACK && c->stack_ptr) {
        uint64_t off = va - MM_STACK, lim = wr ? c->stack_wlen : c->stack_len;
        if (off <= lim && len <= lim - off) return (wr ? c->stack_wptr : c->stack_ptr) + off;
        return NULL;
    }
    if (!wr && c->rodata_ptr && va >= c->rodata_vaddr) {
        uint64_t off = va - c->rodata_vaddr;
        if (off <= c->rodata_len && len <= c->rodata_len - off) return c->rodata_ptr + off;
    }
    if (c->ext_regions_ptr) {
        for (uint64_t i = 0; i < c->ext_regions_count; i++) {
            const TrjittExtRegion *r = &c->ext_regions_ptr[i];
            if (va >= r->vm_addr) {
                uint64_t off = va - r->vm_addr;
                if (off <= r->len && len <= r->len - off) {
                    if (wr && (r->flags & TRJITT_EXT_REGION_WRITABLE) == 0U) return NULL;
                    return r->host_ptr + off;
                }
            }
        }
    }
    return NULL;
}

/* As the runtime does (`consume_checked`): a call without the units for it takes those that are left and fails as a call. */
static int charge(TrjittNativeCtx *c, uint64_t cost) {
    if (c->cu < (int64_t)cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 0; }
    c->cu -= (int64_t)cost;
    return 1;
}

/* The clock this host serves, as account data. */
static void clock_image(uint8_t out[40]) {
    memset(out, 0, 40U);
    wr_u64(out + 0, 482653434ULL);   /* slot */
    wr_u64(out + 16, 695ULL);        /* epoch */
    wr_u64(out + 32, 1766000000ULL); /* unix_timestamp */
}

static const uint8_t CLOCK_ID[32] = {
    0x06, 0xa7, 0xd5, 0x17, 0x18, 0xc7, 0x74, 0xc9, 0x28, 0x56, 0x63, 0x98, 0x69, 0x1d, 0x5e, 0xb6,
    0x8b, 0x5e, 0xb8, 0xa3, 0x9b, 0x4b, 0x6d, 0x5c, 0x73, 0x55, 0x5b, 0x21, 0x00, 0x00, 0x00, 0x00
};

static int64_t host_syscall_cb(TrjittNativeCtx *c) {
    HostEnv *env = (HostEnv *)c->user_data;
    switch (c->syscall_id) {
        case HASH_SOL_MEMCPY:
        case HASH_SOL_MEMMOVE: {
            uint64_t dst = c->regs[1], src = c->regs[2], n = c->regs[3];
            if (!charge(c, n / 250U > 10U ? n / 250U : 10U)) return 1;
            if (n > 0U) {
                uint8_t *dp = translate(c, dst, n, 1);
                const uint8_t *sp = translate(c, src, n, 0);
                if (!dp || !sp) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
                memmove(dp, sp, (size_t)n);
            }
            break;
        }
        case HASH_SOL_MEMSET: {
            uint64_t dst = c->regs[1], val = c->regs[2], n = c->regs[3];
            if (!charge(c, n / 250U > 10U ? n / 250U : 10U)) return 1;
            if (n > 0U) {
                uint8_t *dp = translate(c, dst, n, 1);
                if (!dp) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
                memset(dp, (int)(val & 0xFFU), (size_t)n);
            }
            break;
        }
        case HASH_SOL_MEMCMP: {
            uint64_t s1 = c->regs[1], s2 = c->regs[2], n = c->regs[3], res_va = c->regs[4];
            if (!charge(c, n / 250U > 10U ? n / 250U : 10U)) return 1;
            uint8_t *rp = translate(c, res_va, 4U, 1);
            if (!rp) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
            int32_t diff = 0;
            if (n > 0U) {
                const uint8_t *p1 = translate(c, s1, n, 0);
                const uint8_t *p2 = translate(c, s2, n, 0);
                if (!p1 || !p2) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
                for (uint64_t k = 0; k < n; k++) {
                    if (p1[k] != p2[k]) { diff = (int32_t)p1[k] - (int32_t)p2[k]; break; }
                }
            }
            memcpy(rp, &diff, 4);
            break;
        }
        case HASH_SOL_GET_CLOCK: {
            if (!charge(c, 140U)) return 1;
            uint8_t *dst = translate(c, c->regs[1], 40U, 1);
            if (!dst) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
            clock_image(dst);
            break;
        }
        case HASH_SOL_ALLOC_FREE: {
            uint64_t sz = c->regs[1], free_va = c->regs[2];
            if (free_va != 0U) { c->regs[0] = 0U; return 0; }
            uint64_t aligned = (env->heap_bump + 7U) & ~7ULL;
            if (aligned > c->heap_wlen || sz > c->heap_wlen - aligned) {
                c->regs[0] = 0U;
            } else {
                c->regs[0] = MM_HEAP + aligned;
                env->heap_bump = aligned + sz;
            }
            trjitt_host_regions_unchanged(c);
            return 0;
        }
        case HASH_SOL_LOG: {
            uint64_t len = c->regs[2];
            if (!charge(c, len > 100U ? len : 100U)) return 1;
            env->log_calls++;
            break;
        }
        case HASH_SOL_LOG_64:
        case HASH_SOL_LOG_PUBKEY:
        case HASH_SOL_LOG_CU: {
            if (!charge(c, 100U)) return 1;
            env->log_calls++;
            break;
        }
        default:
            c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
            return 1;
    }
    c->regs[0] = 0U;
    trjitt_host_regions_unchanged(c);
    return 0;
}

/* ============================================================================
 * Solana ABIv1 serialized input for SPL Token / Token-2022 `TransferChecked`
 * (layout of tests/simd_batch_conformance.c, with per-call balances).
 * ============================================================================ */

typedef struct InputLayout {
    size_t len;
    size_t src_data_off;
    size_t dst_data_off;
    size_t ix_data_off;
} InputLayout;

static InputLayout build_transfer_checked_input(uint8_t *buf, int token_2022, int fee_ext, uint64_t amount,
                                                uint64_t src_balance, uint64_t dst_balance,
                                                uint8_t decimals) {
    /* Accounts: [0] source token account, [1] mint, [2] destination token account,
     * [3] authority (signer); then instruction data (tag 12, u64 amount, u8 decimals) and the
     * program id. */
    static const uint8_t SPL_TOKEN_ID[32] = {
        6,  221, 246, 225, 215, 101, 161, 147, 217, 203, 225,
        70, 206, 235, 121, 172, 28,  180, 133, 237, 95,  91,
        55, 145, 58,  140, 245, 133, 126, 255, 0,   169
    };
    static const uint8_t SPL_TOKEN_2022_ID[32] = {
        6,   221, 246, 225, 238, 117, 143, 222, 24,  66,  93,
        188, 228, 108, 205, 218, 182, 26,  252, 77,  131, 185,
        13,  39,  254, 189, 249, 40,  216, 161, 139, 252
    };
    uint8_t prog_id[32], mint_pk[32], src_pk[32], dst_pk[32], auth_pk[32], sys_pk[32];
    memcpy(prog_id, token_2022 ? SPL_TOKEN_2022_ID : SPL_TOKEN_ID, 32);
    memset(mint_pk, 0x33, 32);
    memset(src_pk,  0x44, 32);
    memset(dst_pk,  0x55, 32);
    memset(auth_pk, 0x66, 32);
    memset(sys_pk,  0x00, 32);

    /* Mint: 82 B, or 278 B with a TransferFeeConfig extension (1.00%, capped at 5000). */
    uint8_t mint_data[512];
    memset(mint_data, 0, sizeof(mint_data));
    size_t mint_len = 82U;
    wr_u32(mint_data + 0, 1U);                 /* COption::Some mint_authority */
    memcpy(mint_data + 4, auth_pk, 32);
    wr_u64(mint_data + 36, 1000000000000ULL);  /* supply */
    mint_data[44] = decimals;
    mint_data[45] = 1U;                        /* is_initialized */
    if (fee_ext) {
        mint_data[165] = 1U;                   /* AccountType::Mint */
        wr_u16(mint_data + 166, 1U);           /* ExtensionType::TransferFeeConfig */
        wr_u16(mint_data + 168, 108U);
        memcpy(mint_data + 170, auth_pk, 32);  /* transfer_fee_config_authority */
        memcpy(mint_data + 202, auth_pk, 32);  /* withdraw_withheld_authority */
        wr_u64(mint_data + 234, 0ULL);         /* withheld_amount */
        wr_u64(mint_data + 242, 0ULL);         /* older_transfer_fee { epoch, max_fee, bps } */
        wr_u64(mint_data + 250, 5000ULL);
        wr_u16(mint_data + 258, 100U);
        wr_u64(mint_data + 260, 0ULL);         /* newer_transfer_fee { epoch, max_fee, bps } */
        wr_u64(mint_data + 268, 5000ULL);
        wr_u16(mint_data + 276, 100U);
        mint_len = 278U;
    }

    /* Token accounts: 165 B, or 182 B with ImmutableOwner and TransferFeeAmount. */
    uint8_t src_data[256], dst_data[256];
    memset(src_data, 0, sizeof(src_data));
    memset(dst_data, 0, sizeof(dst_data));
    size_t tok_len = 165U;
    memcpy(src_data + 0,  mint_pk, 32);
    memcpy(src_data + 32, auth_pk, 32);
    wr_u64(src_data + 64, src_balance);
    src_data[108] = 1U;                        /* AccountState::Initialized */
    memcpy(dst_data + 0,  mint_pk, 32);
    memcpy(dst_data + 32, auth_pk, 32);
    wr_u64(dst_data + 64, dst_balance);
    dst_data[108] = 1U;
    if (fee_ext) {
        src_data[165] = 2U;                    /* AccountType::Account */
        wr_u16(src_data + 166, 7U);            /* ImmutableOwner */
        wr_u16(src_data + 168, 0U);
        wr_u16(src_data + 170, 2U);            /* TransferFeeAmount */
        wr_u16(src_data + 172, 8U);
        wr_u64(src_data + 174, 0ULL);
        dst_data[165] = 2U;
        wr_u16(dst_data + 166, 7U);
        wr_u16(dst_data + 168, 0U);
        wr_u16(dst_data + 170, 2U);
        wr_u16(dst_data + 172, 8U);
        wr_u64(dst_data + 174, 0ULL);
        tok_len = 182U;
    }

    InputLayout lay = {0};
    size_t pos = 0;
    wr_u64(buf + pos, 4ULL); pos += 8;

    const uint8_t *pks[4]     = { src_pk,  mint_pk, dst_pk,  auth_pk };
    const uint8_t *owners[4]  = { prog_id, prog_id, prog_id, sys_pk  };
    const uint8_t *datas[4]   = { src_data, mint_data, dst_data, NULL };
    const size_t   dlens[4]   = { tok_len,  mint_len,  tok_len,  0U   };
    const uint8_t  signers[4] = { 0, 0, 0, 1 };
    const uint8_t  writs[4]   = { 1, 0, 1, 0 };

    for (int a = 0; a < 4; a++) {
        buf[pos + 0] = 0xFFU;                  /* NON_DUP_MARKER */
        buf[pos + 1] = signers[a];
        buf[pos + 2] = writs[a];
        buf[pos + 3] = 0U;                     /* executable */
        wr_u32(buf + pos + 4, 0U);
        pos += 8;
        memcpy(buf + pos, pks[a], 32);    pos += 32;
        memcpy(buf + pos, owners[a], 32); pos += 32;
        wr_u64(buf + pos, 10000000ULL);   pos += 8;   /* lamports */
        wr_u64(buf + pos, dlens[a]);      pos += 8;   /* data_len */
        if (a == 0) lay.src_data_off = pos;
        if (a == 2) lay.dst_data_off = pos;
        if (dlens[a] > 0) memcpy(buf + pos, datas[a], dlens[a]);
        size_t aligned = (dlens[a] + 7U) & ~(size_t)7U;
        if (aligned > dlens[a]) memset(buf + pos + dlens[a], 0, aligned - dlens[a]);
        pos += aligned;
        memset(buf + pos, 0, 10240U); pos += 10240U;  /* MAX_PERMITTED_DATA_INCREASE */
        wr_u64(buf + pos, UINT64_MAX); pos += 8;      /* rent_epoch */
    }

    wr_u64(buf + pos, 10ULL); pos += 8;
    lay.ix_data_off = pos;
    buf[pos + 0] = 12U;                        /* TransferChecked */
    wr_u64(buf + pos + 1, amount);
    buf[pos + 9] = decimals;
    pos += 10;
    memcpy(buf + pos, prog_id, 32); pos += 32;
    lay.len = pos;
    return lay;
}

/* Offset of the instruction data, found by walking the serialized accounts. */
static size_t ix_data_offset(const uint8_t *in, size_t len) {
    if (len < 8U) return SIZE_MAX;
    uint64_t n_accounts = rd_u64(in);
    size_t off = 8;
    for (uint64_t a = 0; a < n_accounts; a++) {
        if (off >= len) return SIZE_MAX;
        if (in[off] == 0xFFU) {
            if (len - off < 88U) return SIZE_MAX;
            uint64_t data_len = rd_u64(in + off + 80);
            if (data_len > len) return SIZE_MAX;
            off += 88U + (size_t)data_len + 10240U;
            off = (off + 7U) & ~(size_t)7U;
            off += 8U;                         /* rent_epoch */
        } else {
            off += 8U;                         /* duplicate marker */
        }
    }
    return (off <= len && len - off >= 8U) ? off + 8U : SIZE_MAX;
}

/* ============================================================================
 * Execution fixture and outcomes
 * ============================================================================ */

typedef struct Fixture {
    LoadedProgram prog;
    size_t   input_len;
    uint8_t *zero_stack;    /* pristine images */
    uint8_t *zero_heap;
    uint8_t *input;         /* working buffers every run executes on */
    uint8_t *stack;
    uint8_t *heap;
    HostEnv  env;
} Fixture;

/* Reset the working buffers to a call's initial state and fill its context. */
static void prepare(Fixture *fx, const uint8_t *initial_input, int64_t cu, TrjittNativeCtx *ctx) {
    memcpy(fx->input, initial_input, fx->input_len);
    memcpy(fx->stack, fx->zero_stack, STACK_CAP);
    memcpy(fx->heap, fx->zero_heap, HEAP_CAP);
    memset(&fx->env, 0, sizeof(fx->env));
    memset(ctx, 0, sizeof(*ctx));
    ctx->regs[1]  = MM_INPUT;
    ctx->regs[10] = MM_STACK + ((fx->prog.sbpf_ver == 1U || fx->prog.sbpf_ver == 2U) ? STACK_CAP : 4096U);
    ctx->cu = cu;
    ctx->rodata_ptr   = fx->prog.rodata;
    ctx->rodata_len   = fx->prog.rodata_len;
    ctx->rodata_vaddr = fx->prog.rodata_vaddr;
    ctx->stack_ptr = fx->stack; ctx->stack_len = STACK_CAP;
    ctx->stack_wptr = fx->stack; ctx->stack_wlen = STACK_CAP;
    ctx->heap_ptr = fx->heap; ctx->heap_len = HEAP_CAP;
    ctx->heap_wptr = fx->heap; ctx->heap_wlen = HEAP_CAP;
    ctx->input_ptr = fx->input; ctx->input_len = fx->input_len;
    ctx->input_wptr = fx->input; ctx->input_wlen = fx->input_len;
    ctx->syscall_trampoline = host_syscall_cb;
    ctx->user_data = &fx->env;
}

typedef struct Outcome {
    int64_t  rc;
    uint32_t exit_code;
    int64_t  cu;
    uint64_t r0;
    uint64_t halt_pc;
    uint8_t *input;
    uint8_t *stack;
    uint8_t *heap;
} Outcome;

static void outcome_alloc(Outcome *o, size_t input_len) {
    memset(o, 0, sizeof(*o));
    o->input = (uint8_t *)xmalloc(input_len);
    o->stack = (uint8_t *)xmalloc(STACK_CAP);
    o->heap  = (uint8_t *)xmalloc(HEAP_CAP);
}

static void outcome_free(Outcome *o) {
    free(o->input);
    free(o->stack);
    free(o->heap);
    memset(o, 0, sizeof(*o));
}

static void capture(Outcome *o, int64_t rc, const TrjittNativeCtx *c, const Fixture *fx) {
    o->rc        = rc;
    o->exit_code = c->exit_code;
    o->cu        = c->cu;
    o->r0        = c->regs[0];
    o->halt_pc   = c->halt_pc;
    memcpy(o->input, fx->input, fx->input_len);
    memcpy(o->stack, fx->stack, STACK_CAP);
    memcpy(o->heap, fx->heap, HEAP_CAP);
}

static void run_host(Fixture *fx, const TrjittHostProgram *prog, const uint8_t *initial_input,
                     int64_t cu, Outcome *o) {
    TrjittNativeCtx ctx;
    prepare(fx, initial_input, cu, &ctx);
    int64_t rc = trjitt_host_exec(prog, &ctx);
    capture(o, rc, &ctx, fx);
}

static void run_elf_handle(Fixture *fx, const LeanSvmCompiledProgram *prog,
                           const uint8_t *initial_input, int64_t cu, Outcome *o) {
    TrjittNativeCtx ctx;
    prepare(fx, initial_input, cu, &ctx);
    int64_t rc = trjitt_host_exec_program(prog, &ctx);
    capture(o, rc, &ctx, fx);
}

/* ============================================================================
 * Recording calls (the format is that of Trjitt/SlotSpecEnvelope.lean)
 * ============================================================================ */

typedef struct Bytes { uint8_t *p; size_t len, cap; } Bytes;
static void put_bytes(Bytes *b, const void *src, size_t n) {
    if (b->len + n > b->cap) {
        b->cap = 2U * (b->len + n) + 4096U;
        b->p = (uint8_t *)realloc(b->p, b->cap);
        if (!b->p) { fprintf(stderr, "out of memory\n"); exit(2); }
    }
    if (n) memcpy(b->p + b->len, src, n);
    b->len += n;
}
static void put_u64(Bytes *b, uint64_t v) { put_bytes(b, &v, 8U); }
static void put_blob(Bytes *b, const void *src, uint64_t n) { put_u64(b, n); put_bytes(b, src, (size_t)n); }

typedef struct Recorder { Fixture *fx; Bytes events; uint64_t n_events; } Recorder;

/* `host_syscall_cb`, noting arguments, units, r0 and what it wrote. */
static int64_t recorder_cb(TrjittNativeCtx *c) {
    Recorder *rec = (Recorder *)c->user_data;
    uint64_t args[5], before = (uint64_t)c->cu, at = 0, n = 0;
    memcpy(args, &c->regs[1], sizeof(args));
    c->user_data = &rec->fx->env;
    const int64_t rc = host_syscall_cb(c);
    c->user_data = rec;
    switch (c->syscall_id) {
        case HASH_SOL_MEMCPY: case HASH_SOL_MEMMOVE: case HASH_SOL_MEMSET: at = args[0]; n = args[2]; break;
        case HASH_SOL_MEMCMP: at = args[3]; n = 4U; break;
        case HASH_SOL_GET_CLOCK: at = args[0]; n = 40U; break;
        default: break;
    }
    if (rc != 0) n = 0U;
    put_u64(&rec->events, c->syscall_id);
    put_bytes(&rec->events, args, sizeof(args));
    put_u64(&rec->events, before); put_u64(&rec->events, (uint64_t)c->cu);
    put_u64(&rec->events, c->regs[0]); put_u64(&rec->events, rc != 0);
    put_u64(&rec->events, n != 0U);
    if (n) { put_u64(&rec->events, at); put_blob(&rec->events, translate(c, at, n, 0), n); }
    rec->n_events++;
    return rc;
}

enum { AS_RECORDED, ARGUMENT_CHANGED, EVENT_ADDED, LOG_CHANGED };
static void run_recorded_bytes(const LoadedProgram *lp, const char *name, const uint8_t *file, uint64_t len, uint32_t extra_flags, int tamper);

/* The calls of an envelope as a recording, replayed: with each set of flags as it is, and falsified. */
static void record_and_replay(Fixture *fx, const TrjittHostProgram *generic, const char *label,
                              uint8_t *const *inputs, uint32_t n_calls, const uint8_t *mask) {
    Bytes b = {0};
    TrjittNativeCtx ctx;
    uint8_t clock[40];
    clock_image(clock);
    prepare(fx, inputs[0], CU_LIMIT, &ctx);
    put_bytes(&b, "SENV0001", 8U);
    put_bytes(&b, ctx.regs, sizeof(ctx.regs));
    put_u64(&b, STACK_CAP); put_u64(&b, HEAP_CAP);
    put_blob(&b, mask, fx->input_len);
    put_blob(&b, mask, fx->input_len);       /* an invocation may change what a call may; there are none */
    put_u64(&b, 1U); put_blob(&b, CLOCK_ID, 32U); put_blob(&b, clock, sizeof(clock));
    put_u64(&b, n_calls);
    for (uint32_t i = 0; i < n_calls; i++) {
        Recorder rec = { .fx = fx };
        prepare(fx, inputs[i], CU_LIMIT, &ctx);
        ctx.syscall_trampoline = recorder_cb;
        ctx.user_data = &rec;
        const int64_t rc = trjitt_host_exec(generic, &ctx);
        if (rc != 0 || rec.n_events == 0U) fail("%s: recording call %u: rc=%" PRId64 ", %" PRIu64 " system calls", label, i, rc, rec.n_events);
        put_blob(&b, inputs[i], fx->input_len); put_blob(&b, fx->input, fx->input_len);
        put_u64(&b, CU_LIMIT); put_u64(&b, (uint64_t)ctx.cu); put_u64(&b, ctx.regs[0]); put_u64(&b, (uint64_t)rc);
        put_u64(&b, rec.n_events); put_bytes(&b, rec.events.p, rec.events.len);
        free(rec.events.p);
    }
    run_recorded_bytes(&fx->prog, label, b.p, b.len, 0U, AS_RECORDED);
    run_recorded_bytes(&fx->prog, label, b.p, b.len, TRJITT_SLOT_SPEC_SKIP_SYSCALLS, AS_RECORDED);
    run_recorded_bytes(&fx->prog, label, b.p, b.len, TRJITT_SLOT_SPEC_SKIP_SYSCALLS | TRJITT_SLOT_SPEC_PHASES, AS_RECORDED);
    static const char *const WHAT[] = { "", "a changed argument", "a system call nobody makes", "another skipped message" };
    for (int t = ARGUMENT_CHANGED; t <= LOG_CHANGED; t++) {
        const int before = g_failures;
        g_quiet = 1;
        run_recorded_bytes(&fx->prog, label, b.p, b.len, t == LOG_CHANGED ? TRJITT_SLOT_SPEC_SKIP_SYSCALLS : 0U, t);
        g_quiet = 0;
        const int noticed = g_failures > before;
        g_failures = before;
        if (!noticed) fail("%s: a recording with %s passes", label, WHAT[t]);
        else printf("%s: a recording with %s is refused\n", label, WHAT[t]);
    }
    free(b.p);
}

/* ============================================================================
 * Snapshot resume (`trjitt_host_specialize_resume`)
 * ============================================================================ */

#define N_RESUME 3

typedef struct ResumeVariant {
    const char *name;
    uint32_t flags;
    TrjittSlotResumeInfo info;
    TrjittHostProgram *prog;
    uint64_t code_len;
    uint8_t *stack_snap;        /* as returned: `stack_len` and `heap_len` bytes */
    uint8_t *heap_snap;
    /* How a matching call enters `prog`: from the snapshot when `info.ok`, otherwise as the
     * unspecialized program is entered. */
    uint64_t regs[11];
    const uint8_t *stack_src;
    const uint8_t *heap_src;
    int64_t skipped;
    Outcome call0;              /* call 0 at the full budget */
    double best_ns;
} ResumeVariant;

/* Run a call the way a host does: a budget below `skipped` runs the generic program; any other
 * enters the resume program with the snapshot registers, stack and heap and the budget less
 * `skipped`. Returns 1 when the generic program ran. */
static int run_resume(Fixture *fx, const TrjittHostProgram *generic, const ResumeVariant *v,
                      const uint8_t *initial_input, int64_t cu, Outcome *o) {
    TrjittNativeCtx ctx;
    prepare(fx, initial_input, cu, &ctx);
    if (cu < v->skipped) {
        int64_t rc = trjitt_host_exec(generic, &ctx);
        capture(o, rc, &ctx, fx);
        return 1;
    }
    memcpy(ctx.regs, v->regs, sizeof(ctx.regs));
    memcpy(fx->stack, v->stack_src, STACK_CAP);
    memcpy(fx->heap, v->heap_src, HEAP_CAP);
    ctx.cu = cu - v->skipped;
    int64_t rc = trjitt_host_exec(v->prog, &ctx);
    capture(o, rc, &ctx, fx);
    return 0;
}

static size_t count_diff(const uint8_t *a, const uint8_t *b, size_t len) {
    size_t n = 0;
    for (size_t i = 0; i < len; i++) n += a[i] != b[i];
    return n;
}

enum {
    D_RC = 1, D_EXIT = 2, D_CU = 4, D_R0 = 8, D_HALT = 16, D_INPUT = 32, D_STACK = 64, D_HEAP = 128,
    D_ALL = 255
};

static unsigned diff_outcomes(const Outcome *a, const Outcome *b, size_t input_len) {
    unsigned d = 0;
    if (a->rc != b->rc) d |= D_RC;
    if (a->exit_code != b->exit_code) d |= D_EXIT;
    if (a->cu != b->cu) d |= D_CU;
    if (a->r0 != b->r0) d |= D_R0;
    if (a->halt_pc != b->halt_pc) d |= D_HALT;
    if (memcmp(a->input, b->input, input_len) != 0) d |= D_INPUT;
    if (memcmp(a->stack, b->stack, STACK_CAP) != 0) d |= D_STACK;
    if (memcmp(a->heap, b->heap, HEAP_CAP) != 0) d |= D_HEAP;
    return d;
}

/* Test the slot and resume APIs' memory promise (input, stack and heap) before rollback.
 * specializeProg_sound and specializeResume_sound use OutcomeObsEq (r0 on success).
 * Native Reads excludes OOC pc, and image_x64_ends only gives memory on success.
 * Non-OOC error memory is an ABI check here. OOC requires only rc, exit and CU. */
static unsigned required_bits(const Outcome *ref, unsigned bits) {
    if (ref->exit_code == TRJITT_HOST_EXIT_OOC) return bits & (unsigned)(D_RC | D_EXIT | D_CU);
    return ref->exit_code == TRJITT_HOST_EXIT_OK ? bits : (bits & ~(unsigned)D_R0);
}

static void describe_buffer_diff(const char *name, const uint8_t *a, const uint8_t *b, size_t len) {
    size_t first = len, count = 0;
    for (size_t i = 0; i < len; i++) {
        if (a[i] != b[i]) { if (first == len) first = i; count++; }
    }
    if (count > 0) {
        printf("           %s: %zu byte(s) differ, first at offset %zu (0x%02x vs 0x%02x)\n",
               name, count, first, a[first], b[first]);
    }
}

static void describe_diff(const char *a_name, const Outcome *a, const char *b_name, const Outcome *b,
                          size_t input_len) {
    printf("           %-13s rc=%" PRId64 " exit=%u cu=%" PRId64 " r0=0x%" PRIx64 " halt_pc=%" PRIu64 "\n",
           a_name, a->rc, a->exit_code, a->cu, a->r0, a->halt_pc);
    printf("           %-13s rc=%" PRId64 " exit=%u cu=%" PRId64 " r0=0x%" PRIx64 " halt_pc=%" PRIu64 "\n",
           b_name, b->rc, b->exit_code, b->cu, b->r0, b->halt_pc);
    describe_buffer_diff("input", a->input, b->input, input_len);
    describe_buffer_diff("stack", a->stack, b->stack, STACK_CAP);
    describe_buffer_diff("heap", a->heap, b->heap, HEAP_CAP);
}

/* ============================================================================
 * Timing: restore exactly the bytes a run of call 0 changes, then execute.
 * ============================================================================ */

#define MAX_SPANS 64
#define SPAN_GAP  256U

typedef struct Spans {
    size_t n;
    size_t off[MAX_SPANS];
    size_t len[MAX_SPANS];
} Spans;

/* Cover every byte where one of `others` differs from `pristine`. */
static void spans_build(Spans *sp, const uint8_t *pristine, const uint8_t *const *others,
                        size_t n_others, size_t len) {
    sp->n = 0;
    for (size_t i = 0; i < len; i++) {
        int differs = 0;
        for (size_t k = 0; k < n_others; k++) differs |= others[k][i] != pristine[i];
        if (!differs) continue;
        if (sp->n > 0 && i - (sp->off[sp->n - 1] + sp->len[sp->n - 1]) < SPAN_GAP) {
            sp->len[sp->n - 1] = i + 1U - sp->off[sp->n - 1];
        } else if (sp->n == MAX_SPANS) {
            sp->len[0] = i + 1U - sp->off[0];
            sp->n = 1;
        } else {
            sp->off[sp->n] = i;
            sp->len[sp->n] = 1;
            sp->n++;
        }
    }
}

static size_t spans_bytes(const Spans *sp) {
    size_t total = 0;
    for (size_t i = 0; i < sp->n; i++) total += sp->len[i];
    return total;
}

static inline void spans_restore(const Spans *sp, uint8_t *dst, const uint8_t *src) {
    for (size_t i = 0; i < sp->n; i++) memcpy(dst + sp->off[i], src + sp->off[i], sp->len[i]);
}

typedef struct RestorePlan {
    Spans input;
    Spans stack;
    Spans heap;
} RestorePlan;

static void sort_u64(uint64_t *v, size_t n) {
    for (size_t i = 1; i < n; i++) {
        uint64_t key = v[i];
        size_t j = i;
        while (j > 0 && v[j - 1] > key) { v[j] = v[j - 1]; j--; }
        v[j] = key;
    }
}

/* One timed program: the initial stack and heap its calls start from (the pristine images, or
 * the snapshot for a resume program), its entry context, and the outcome every call must have.
 * Every program restores the same spans, so the restore cost is the same for all of them. */
typedef struct TimedCase {
    const char *name;
    const TrjittHostProgram *prog;      /* NULL: restore and context setup alone */
    const uint8_t *stack_src;
    const uint8_t *heap_src;
    TrjittNativeCtx ctx;
    const Outcome *expect;
    uint64_t t[TIMING_ROUNDS];
    double best_ns;
    double med_ns;
} TimedCase;

static uint64_t timed_round(const TimedCase *c, Fixture *fx, const RestorePlan *plan,
                            const uint8_t *initial_input, uint32_t iters, uint64_t *unexpected) {
    volatile int64_t sink = 0;
    uint64_t t0 = now_ns();
    for (uint32_t i = 0; i < iters; i++) {
        spans_restore(&plan->input, fx->input, initial_input);
        spans_restore(&plan->stack, fx->stack, c->stack_src);
        spans_restore(&plan->heap, fx->heap, c->heap_src);
        fx->env.heap_bump = 0;
        fx->env.log_calls = 0;
        TrjittNativeCtx ctx = c->ctx;
        if (c->prog != NULL) {
            int64_t rc = trjitt_host_exec(c->prog, &ctx);
            if (rc != c->expect->rc || ctx.cu != c->expect->cu) (*unexpected)++;
        }
        sink += ctx.cu;
    }
    uint64_t dt = now_ns() - t0;
    (void)sink;
    return dt;
}

/* After a round: the working buffers hold the expected final state, and the restore plan
 * brings them back to the program's initial state exactly. */
static int round_state_ok(const TimedCase *c, Fixture *fx, const RestorePlan *plan,
                          const uint8_t *initial_input) {
    int ok = memcmp(fx->input, c->expect->input, fx->input_len) == 0 &&
             memcmp(fx->stack, c->expect->stack, STACK_CAP) == 0 &&
             memcmp(fx->heap, c->expect->heap, HEAP_CAP) == 0;
    spans_restore(&plan->input, fx->input, initial_input);
    spans_restore(&plan->stack, fx->stack, c->stack_src);
    spans_restore(&plan->heap, fx->heap, c->heap_src);
    return ok && memcmp(fx->input, initial_input, fx->input_len) == 0 &&
           memcmp(fx->stack, c->stack_src, STACK_CAP) == 0 &&
           memcmp(fx->heap, c->heap_src, HEAP_CAP) == 0;
}

/* ============================================================================
 * One envelope
 * ============================================================================ */

static const uint64_t AMOUNTS[N_CALLS] = {
    100ULL, 12345ULL, 50000ULL, 199999ULL, 250000ULL, 500000ULL, 777777ULL, 2500000ULL
};
static const uint64_t SRC_BALANCES[N_CALLS] = {
    1000000000ULL, 31337000ULL, 2500000000000ULL, 199999ULL,
    1000000ULL, 500001ULL, 987654321ULL, 2500000ULL
};
static const uint64_t DST_BALANCES[N_CALLS] = {
    500000ULL, 0ULL, 7ULL, 4242ULL, 18000000000000000ULL, 1ULL, 500000ULL, 123456789ULL
};

typedef struct BudgetStats {
    int64_t tested, mismatched, fallback;
    int64_t ooc, other_errors;
    int64_t diagnostic_only, mixed;
    int64_t ooc_pc, ooc_input, ooc_stack, ooc_heap, ooc_r0, other_error_r0;
} BudgetStats;

static void check_budget(BudgetStats *s, const char *name, int64_t budget,
                         const Outcome *ref, const Outcome *got, size_t input_len) {
    unsigned diff = diff_outcomes(ref, got, input_len);
    unsigned required = diff & required_bits(ref, D_ALL);
    unsigned diagnostic = diff & ~required;
    s->tested++;
    if (ref->exit_code == TRJITT_HOST_EXIT_OOC) {
        s->ooc++;
        s->ooc_pc    += (diagnostic & D_HALT) != 0;
        s->ooc_input += (diagnostic & D_INPUT) != 0;
        s->ooc_stack += (diagnostic & D_STACK) != 0;
        s->ooc_heap  += (diagnostic & D_HEAP) != 0;
        s->ooc_r0    += (diagnostic & D_R0) != 0;
    } else if (ref->exit_code != TRJITT_HOST_EXIT_OK) {
        s->other_errors++;
        s->other_error_r0 += (diagnostic & D_R0) != 0;
    }
    if (!required) {
        s->diagnostic_only += diagnostic != 0;
        return;
    }
    s->mixed += diagnostic != 0;
    if (++s->mismatched <= 5) {
        fail("%s: budget %" PRId64 " differs (required 0x%02x, diagnostic 0x%02x)",
             name, budget, required, diagnostic);
        describe_diff("generic", ref, name, got, input_len);
    } else {
        g_failures++;
    }
}

static void report_budgets(const BudgetStats *s, const ResumeVariant *r, int64_t last) {
    printf("  budgets: %s: %" PRId64 " budgets in [0, %" PRId64 "], ",
           r ? r->name : "specialized", s->tested, last);
    if (r) {
        printf("%" PRId64 " fallback (budget < skipped_steps = %" PRId64 "), %" PRId64 " %s, ",
               s->fallback, r->skipped, s->tested - s->fallback, r->info.ok ? "resumed" : "unspecialized");
    }
    printf("%" PRId64 " mismatched (reference: %" PRId64 " OK, %" PRId64 " OOC, %" PRId64 " other errors)\n",
           s->mismatched, s->tested - s->ooc - s->other_errors, s->ooc, s->other_errors);
    if (s->diagnostic_only || s->mixed) {
        printf("    diagnostic differences: %" PRId64 " budgets without a mismatch, %" PRId64 " with one"
               " (OOC: halt pc=%" PRId64 " input=%" PRId64 " stack=%" PRId64 " heap=%" PRId64
               " r0=%" PRId64 ", other errors: r0=%" PRId64 ")\n",
               s->diagnostic_only, s->mixed, s->ooc_pc, s->ooc_input, s->ooc_stack, s->ooc_heap,
               s->ooc_r0, s->other_error_r0);
    }
}

/* Every budget of a short run; for a long one the ends, the end of the prefix and every 7th. */
static int budget_selected(int64_t budget, int64_t used, int64_t prefix_steps) {
    return used <= 8192 || budget <= 64 || budget % 7 == 0 || budget + 3 >= used ||
           llabs(budget - prefix_steps) <= 2;
}

/* `token_2022` selects the program id the accounts are owned by; `fee_ext` gives the mint a
 * TransferFeeConfig extension and the token accounts their TransferFeeAmount records. Without
 * it the mint is the 82-byte base mint and the token accounts are the 165-byte base accounts
 * for either program. */
static void run_envelope(const char *label, const char *elf_path, int token_2022, int fee_ext) {
    int failures_before = g_failures;
    printf("== %s ==\n", label);

    uint64_t elf_len = 0;
    uint8_t *elf = read_entire_file(elf_path, &elf_len);
    if (!elf) {
        fail("cannot read %s (run from the repository root)", elf_path);
        printf("%s: FAIL\n\n", label);
        return;
    }

    Fixture fx;
    memset(&fx, 0, sizeof(fx));
    const char *load_err = load_program(elf, elf_len, &fx.prog);
    if (load_err != NULL) {
        fail("loading %s: %s", elf_path, load_err);
        free(elf);
        printf("%s: FAIL\n\n", label);
        return;
    }
    const LoadedProgram *lp = &fx.prog;

    LeanSvmElfInfo info_elf;
    memset(&info_elf, 0, sizeof(info_elf));
    int64_t parse_rc = lean_svm_jit_parse_elf(elf, elf_len, &info_elf);
    if (parse_rc != 0) {
        fail("lean_svm_jit_parse_elf rc=%" PRId64, parse_rc);
    } else if (info_elf.sbpf_version != lp->sbpf_ver || info_elf.text_off != lp->text_file_off ||
               info_elf.text_len != lp->text_len || info_elf.rodata_off != lp->rodata_file_off ||
               info_elf.rodata_len != lp->rodata_len || info_elf.entry_pc != lp->entry_pc ||
               info_elf.text_vaddr != lp->text_vaddr || info_elf.rodata_vaddr != lp->rodata_vaddr) {
        fail("loader metadata disagrees with lean_svm_jit_parse_elf: version %u/%" PRIu64
             " text_off %" PRIu64 "/%" PRIu64 " text_len %" PRIu64 "/%" PRIu64
             " rodata_off %" PRIu64 "/%" PRIu64 " rodata_len %" PRIu64 "/%" PRIu64
             " entry_pc %" PRIu64 "/%" PRIu64 " text_vaddr 0x%" PRIx64 "/0x%" PRIx64
             " rodata_vaddr 0x%" PRIx64 "/0x%" PRIx64,
             lp->sbpf_ver, info_elf.sbpf_version, lp->text_file_off, info_elf.text_off,
             lp->text_len, info_elf.text_len, lp->rodata_file_off, info_elf.rodata_off,
             lp->rodata_len, info_elf.rodata_len, lp->entry_pc, info_elf.entry_pc,
             lp->text_vaddr, info_elf.text_vaddr, lp->rodata_vaddr, info_elf.rodata_vaddr);
    }
    printf("  image: sBPF v%u, %" PRIu64 " slots, entry pc %" PRIu64 ", text vaddr 0x%" PRIx64
           ", read-only image %" PRIu64 " B at 0x%" PRIx64 ", %" PRIu64 " relocations\n",
           lp->sbpf_ver, lp->text_len / 8U, lp->entry_pc, lp->text_vaddr, lp->rodata_len,
           lp->rodata_vaddr, lp->relocs_applied);

    /* 1. N calls of one envelope. */
    uint8_t *inputs[N_CALLS];
    InputLayout lay = {0};
    int shape_ok = 1;
    for (int i = 0; i < N_CALLS; i++) {
        inputs[i] = (uint8_t *)xcalloc(INPUT_CAP);
        InputLayout li = build_transfer_checked_input(inputs[i], token_2022, fee_ext, AMOUNTS[i],
                                                      SRC_BALANCES[i], DST_BALANCES[i], 6U);
        if (i == 0) lay = li;
        else if (li.len != lay.len || li.ix_data_off != lay.ix_data_off) shape_ok = 0;
    }
    if (!shape_ok) fail("calls of one envelope differ in shape");
    fx.input_len  = lay.len;
    fx.zero_stack = (uint8_t *)xcalloc(STACK_CAP);
    fx.zero_heap  = (uint8_t *)xcalloc(HEAP_CAP);
    fx.input      = (uint8_t *)xmalloc(INPUT_CAP);
    fx.stack      = (uint8_t *)xmalloc(STACK_CAP);
    fx.heap       = (uint8_t *)xmalloc(HEAP_CAP);

    Outcome gen[N_CALLS], spec[N_CALLS], tmp_a, tmp_b;
    for (int i = 0; i < N_CALLS; i++) {
        outcome_alloc(&gen[i], lay.len);
        outcome_alloc(&spec[i], lay.len);
    }
    outcome_alloc(&tmp_a, lay.len);
    outcome_alloc(&tmp_b, lay.len);

    TrjittHostProgram *generic = NULL, *specialized = NULL;
    LeanSvmCompiledProgram *elf_handle = NULL;
    uint8_t *mask = (uint8_t *)xcalloc(lay.len);
    TrjittSlotSpecInfo info;
    memset(&info, 0, sizeof(info));
    uint64_t generic_code_len = 0, specialized_code_len = 0;
    size_t frozen = 0;
    double best_gen_ns = 0.0, best_spec_ns = 0.0;

    /* The callback above gives `sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_`,
     * `sol_log_`, `sol_log_64_` and `sol_log_compute_units_` their standard effect on registers
     * and memory whenever it continues (snapshot copy, low-byte fill, first-difference `i32`
     * through `r4`, `r0 = 0`, no other register touched), so the flag is truthful for this host
     * and both settings are exercised. */
    ResumeVariant rv[N_RESUME];
    memset(rv, 0, sizeof(rv));
    rv[0].name = "resume";
    rv[0].flags = 0U;
    rv[1].name = "resume+stdmem";
    rv[1].flags = TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS;
    rv[2].name = "slot";
    rv[2].flags = TRJITT_SLOT_SPEC_STD_SYSCALLS;
    for (int v = 0; v < N_RESUME; v++) {
        rv[v].stack_snap = (uint8_t *)xcalloc(STACK_CAP);
        rv[v].heap_snap  = (uint8_t *)xcalloc(HEAP_CAP);
        outcome_alloc(&rv[v].call0, lay.len);
    }

    /* 2. Generic program on every call. */
    const TrjittHostConfig cfg = {
        .text_vaddr = lp->text_vaddr,
        .max_call_depth = 64U,
        .stack_frame_size = 4096U,
        .enable_stack_frame_gaps = 0U,
        .flags = 0U,
    };
    int64_t rc = trjitt_host_compile_with_config(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                                 &cfg, &generic);
    if (rc != 0 || generic == NULL) {
        fail("trjitt_host_compile_with_config rc=%" PRId64, rc);
        goto cleanup;
    }
    generic_code_len = trjitt_host_code_len(generic);

    rc = lean_svm_jit_compile_program_with_mode(elf, elf_len, LEAN_SVM_MODE_QUICK, &elf_handle);
    if (rc != 0 || elf_handle == NULL) {
        fail("lean_svm_jit_compile_program_with_mode rc=%" PRId64, rc);
        elf_handle = NULL;
    }

    for (int i = 0; i < N_CALLS; i++) {
        run_host(&fx, generic, inputs[i], CU_LIMIT, &gen[i]);
        const Outcome *g = &gen[i];
        if (g->rc != 0 || g->exit_code != TRJITT_HOST_EXIT_OK || g->r0 != 0U) {
            fail("generic call %d did not succeed: rc=%" PRId64 " exit=%u r0=0x%" PRIx64
                 " halt_pc=%" PRIu64 " cu=%" PRId64,
                 i, g->rc, g->exit_code, g->r0, g->halt_pc, g->cu);
        } else {
            uint64_t fee = 0;
            if (fee_ext) {
                fee = (AMOUNTS[i] * 100ULL + 9999ULL) / 10000ULL;
                if (fee > 5000ULL) fee = 5000ULL;
            }
            uint64_t new_src = rd_u64(g->input + lay.src_data_off + 64);
            uint64_t new_dst = rd_u64(g->input + lay.dst_data_off + 64);
            uint64_t withheld = fee_ext ? rd_u64(g->input + lay.dst_data_off + 174) : 0;
            if (new_src != SRC_BALANCES[i] - AMOUNTS[i] ||
                new_dst != DST_BALANCES[i] + AMOUNTS[i] - fee || withheld != fee) {
                fail("generic call %d token accounting: source %" PRIu64 " (want %" PRIu64
                     "), destination %" PRIu64 " (want %" PRIu64 "), withheld %" PRIu64
                     " (want %" PRIu64 ")",
                     i, new_src, SRC_BALANCES[i] - AMOUNTS[i], new_dst,
                     DST_BALANCES[i] + AMOUNTS[i] - fee, withheld, fee);
            }
        }
        if (elf_handle != NULL) {
            run_elf_handle(&fx, elf_handle, inputs[i], CU_LIMIT, &tmp_a);
            unsigned d = diff_outcomes(g, &tmp_a, lay.len) & required_bits(g, D_ALL);
            if (d != 0) {
                fail("generic call %d differs from the ELF-path handle (mask 0x%02x)", i, d);
                describe_diff("raw text", g, "ELF handle", &tmp_a, lay.len);
            }
        }
    }
    int64_t used = CU_LIMIT - gen[0].cu;
    printf("  generic: %d calls, call 0 uses %" PRId64 " CU, native code %" PRIu64 " B\n",
           N_CALLS, used, generic_code_len);

    /* 3. Unknown bytes: differ between calls, or changed by a call. */
    size_t varies = 0, written_only = 0;
    for (size_t b = 0; b < lay.len; b++) {
        int differs = 0, written = 0;
        for (int i = 0; i < N_CALLS; i++) {
            if (inputs[i][b] != inputs[0][b]) differs = 1;
            if (inputs[i][b] != gen[i].input[b]) written = 1;
        }
        mask[b] = (uint8_t)(differs || written);
        if (differs) varies++;
        else if (written) written_only++;
    }
    frozen = lay.len - varies - written_only;
    printf("  mask: %zu of %zu input bytes frozen; %zu unknown (%zu vary between calls, %zu more are written)\n",
           frozen, lay.len, varies + written_only, varies, written_only);
    printf("  unknown runs:");
    {
        int shown = 0;
        for (size_t b = 0; b < lay.len; ) {
            if (!mask[b]) { b++; continue; }
            size_t e = b;
            while (e < lay.len && mask[e]) e++;
            if (shown < 12) printf(" [%zu,%zu)", b, e);
            else if (shown == 12) printf(" ...");
            shown++;
            b = e;
        }
        printf("\n");
    }

    /* 4. Specialize with call 0 as the template. */
    {
        TrjittNativeCtx tmpl;
        TrjittHostProgram *refused = NULL;
        TrjittSlotSpecInfo refused_info;

        prepare(&fx, inputs[0], CU_LIMIT, &tmpl);
        TrjittHostConfig bad_cfg = cfg;
        bad_cfg.flags = TRJITT_HOST_FLAG_QUICK;
        rc = trjitt_host_specialize_for_slot(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                             &bad_cfg, &tmpl, mask, SLOT_SPEC_MAX_PREFIX_STEPS,
                                             &refused_info, &refused);
        if (rc != -1 || refused != NULL) {
            fail("cfg with flags != 0 must be refused with -1, got rc=%" PRId64, rc);
            if (refused != NULL) trjitt_host_free(refused);
            refused = NULL;
        }
        TrjittNativeCtx ext_tmpl = tmpl;
        TrjittExtRegion region = { .vm_addr = MM_INPUT, .len = lay.len, .host_ptr = fx.input,
                                   .flags = TRJITT_EXT_REGION_WRITABLE, .region_index = 0 };
        ext_tmpl.ext_regions_ptr = &region;
        ext_tmpl.ext_regions_count = 1;
        rc = trjitt_host_specialize_for_slot(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                             &cfg, &ext_tmpl, mask, SLOT_SPEC_MAX_PREFIX_STEPS,
                                             &refused_info, &refused);
        if (rc != -1 || refused != NULL) {
            fail("template with external regions must be refused with -1, got rc=%" PRId64, rc);
            if (refused != NULL) trjitt_host_free(refused);
            refused = NULL;
        }
        rc = trjitt_host_specialize_for_slot(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                             &cfg, &tmpl, NULL, SLOT_SPEC_MAX_PREFIX_STEPS,
                                             &refused_info, &refused);
        if (rc != -1 || refused != NULL) {
            fail("NULL mask with a non-empty input must be refused with -1, got rc=%" PRId64, rc);
            if (refused != NULL) trjitt_host_free(refused);
        }

        prepare(&fx, inputs[0], CU_LIMIT, &tmpl);
        uint64_t t0 = now_ns();
        rc = trjitt_host_specialize_for_slot(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                             &cfg, &tmpl, mask, SLOT_SPEC_MAX_PREFIX_STEPS,
                                             &info, &specialized);
        double spec_ms = (double)(now_ns() - t0) / 1e6;
        if (rc != 0 || specialized == NULL) {
            fail("trjitt_host_specialize_for_slot rc=%" PRId64, rc);
            goto cleanup;
        }
        specialized_code_len = trjitt_host_code_len(specialized);
        printf("  specialize: rc=0 certified=%u prefix_steps=%u kept_slots=%u path_slots=%u total_slots=%u"
               " (max_prefix_steps=%u, %.1f ms)\n",
               info.certified, info.prefix_steps, info.kept_slots, info.path_slots, info.total_slots,
               (unsigned)SLOT_SPEC_MAX_PREFIX_STEPS, spec_ms);
        printf("  native code: generic %" PRIu64 " B, specialized %" PRIu64 " B\n",
               generic_code_len, specialized_code_len);
        if (info.certified == 0U) {
            /* The native path uses a residual only when it keeps no indirect call. SPL Token
             * must specialize; Token-2022 keeps one today and returns the unspecialized
             * program, on which every parity check below still has to hold. */
            if (!token_2022) {
                fail("NOT CERTIFIED: the returned program is the unspecialized one");
            } else {
                printf("  note: not specialized (residual keeps an indirect call); "
                       "the returned program is the unspecialized one\n");
            }
        }
        if (info.total_slots != lp->text_len / 8U || info.kept_slots > info.total_slots ||
            info.path_slots > info.total_slots) {
            fail("implausible TrjittSlotSpecInfo (program has %" PRIu64 " slots)", lp->text_len / 8U);
        }
    }

    /* 4b. Snapshot resume with the same template and mask, under both flag settings. */
    for (int v = 0; v < N_RESUME; v++) {
        ResumeVariant *r = &rv[v];
        const TrjittSlotResumeInfo *ri = &r->info;
        TrjittNativeCtx tmpl;
        prepare(&fx, inputs[0], CU_LIMIT, &tmpl);
        uint64_t t0 = now_ns();
        TrjittSlotFacts facts;
        memset(&facts, 0, sizeof(facts));
        if (v < 2) {
            rc = trjitt_host_specialize_resume(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                               &cfg, &tmpl, mask, SLOT_SPEC_MAX_PREFIX_STEPS, r->flags,
                                               &r->info, r->stack_snap, r->heap_snap, &r->prog);
        } else {
            uint8_t clock[40];
            clock_image(clock);
            TrjittSlotSysvar sv = { .data = clock, .data_len = sizeof(clock) };
            memcpy(sv.id, CLOCK_ID, 32);
            const TrjittSlotSpecConfig sc = {
                .struct_size = sizeof(sc), .flags = r->flags, .sysvars = &sv, .n_sysvars = 1U };
            rc = trjitt_host_specialize_slot(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver,
                                             &cfg, &tmpl, mask, &sc, &r->info, &facts,
                                             r->stack_snap, r->heap_snap, &r->prog);
        }
        double resume_ms = (double)(now_ns() - t0) / 1e6;
        if (rc != 0 || r->prog == NULL) {
            fail("trjitt_host_specialize_resume (%s, flags=0x%x) rc=%" PRId64, r->name, r->flags, rc);
            if (r->prog != NULL) trjitt_host_free(r->prog);
            r->prog = NULL;
            continue;
        }
        r->code_len = trjitt_host_code_len(r->prog);
        printf("  %s: rc=0 ok=%u skipped_steps=%u resume_pc=%u residual_prefix_steps=%u kept_slots=%u"
               " total_slots=%u cpi_free=%u syscall_free=%u (flags=0x%x, %.1f ms)\n",
               r->name, ri->ok, ri->skipped_steps, ri->resume_pc, ri->residual_prefix_steps,
               ri->kept_slots, ri->total_slots, ri->cpi_free, ri->syscall_free, r->flags, resume_ms);
        if (v == 2) {
            printf("  slot: callees_known=%u n_callees=%u syscalls_known=%u n_syscalls=%u kept_indirect_calls=%u\n",
                   facts.callees_known, facts.n_callees, facts.syscalls_known, facts.n_syscalls,
                   facts.kept_indirect_calls);
            if (ri->ok != 1U || ri->cpi_free != 1U || facts.callees_known != 1U || facts.n_callees != 0U ||
                facts.kept_indirect_calls != 0U) {
                fail("trjitt_host_specialize_slot: this envelope makes no invocation and must specialize");
            }
        }
        printf("  %s: regs", r->name);
        for (int k = 0; k < 11; k++) printf(" r%d=0x%" PRIx64, k, ri->regs[k]);
        printf("\n");
        printf("  %s: native code %" PRIu64 " B (generic %" PRIu64 " B); snapshot differs from the template in"
               " %zu stack and %zu heap byte(s)\n",
               r->name, r->code_len, generic_code_len,
               count_diff(r->stack_snap, fx.zero_stack, STACK_CAP),
               count_diff(r->heap_snap, fx.zero_heap, HEAP_CAP));
        if (ri->ok != 0U) {
            memcpy(r->regs, ri->regs, sizeof(r->regs));
            r->stack_src = r->stack_snap;
            r->heap_src  = r->heap_snap;
            r->skipped   = (int64_t)ri->skipped_steps;
        } else {
            memcpy(r->regs, tmpl.regs, sizeof(r->regs));
            r->stack_src = fx.zero_stack;
            r->heap_src  = fx.zero_heap;
            r->skipped   = 0;
            printf("  %s: note: ok=0, the returned program is the unspecialized one; "
                   "the checks below enter it as such\n", r->name);
        }
        if (ri->total_slots != lp->text_len / 8U || ri->kept_slots > ri->total_slots ||
            (ri->ok != 0U && (ri->resume_pc >= ri->total_slots || (int64_t)ri->skipped_steps > used))) {
            fail("implausible TrjittSlotResumeInfo (%s; program has %" PRIu64 " slots, call 0 uses %" PRId64 " CU)",
                 r->name, lp->text_len / 8U, used);
        }
    }
    printf("  leaf facts (informational):");
    for (int v = 0; v < N_RESUME; v++) {
        if (rv[v].prog == NULL) continue;
        printf(" %s cpi_free=%u syscall_free=%u;", rv[v].name, rv[v].info.cpi_free, rv[v].info.syscall_free);
    }
    printf("\n");
    if (token_2022 && !fee_ext && rv[0].prog != NULL && rv[1].prog != NULL) {
        /* With no extension every path of the template prefix reaches the program's exit once
         * the memory syscalls are stepped through; without the flag the prefix stops at the
         * first syscall. Reported, not required. */
        int as_expected = rv[0].info.ok == 0U && rv[1].info.ok == 1U && rv[1].info.cpi_free == 1U;
        printf("  expectation (informational): %s ok=%u (expected 0); %s ok=%u cpi_free=%u (expected 1, 1): %s\n",
               rv[0].name, rv[0].info.ok, rv[1].name, rv[1].info.ok, rv[1].info.cpi_free,
               as_expected ? "as expected" : "NOT as expected");
    }

    if (token_2022) record_and_replay(&fx, generic, label, inputs, N_CALLS, mask);   /* SPL Token makes no system call */

    /* 5. Specialized program on every call. */
    {
        int same = 0;
        for (int i = 0; i < N_CALLS; i++) {
            run_host(&fx, specialized, inputs[i], CU_LIMIT, &spec[i]);
            unsigned d = diff_outcomes(&gen[i], &spec[i], lay.len) & required_bits(&gen[i], D_ALL);
            if (d != 0) {
                fail("specialized call %d differs from generic (mask 0x%02x)", i, d);
                describe_diff("generic", &gen[i], "specialized", &spec[i], lay.len);
            } else {
                same++;
            }
        }
        printf("  parity: specialized: %d of %d calls identical (exit code, CU, r0, halt pc, input, stack, heap)\n",
               same, N_CALLS);
    }
    for (int v = 0; v < N_RESUME; v++) {
        ResumeVariant *r = &rv[v];
        if (r->prog == NULL) continue;
        int same = 0;
        for (int i = 0; i < N_CALLS; i++) {
            Outcome *o = (i == 0) ? &r->call0 : &tmp_b;
            (void)run_resume(&fx, generic, r, inputs[i], CU_LIMIT, o);
            unsigned d = diff_outcomes(&gen[i], o, lay.len) & required_bits(&gen[i], D_ALL);
            if (d != 0) {
                fail("%s call %d differs from generic (mask 0x%02x)", r->name, i, d);
                describe_diff("generic", &gen[i], r->name, o, lay.len);
            } else {
                same++;
            }
        }
        printf("  parity: %s: %d of %d calls identical, %s\n", r->name, same, N_CALLS,
               r->info.ok != 0U ? "entered from the snapshot" : "entered as the unspecialized program");
    }

    /* 6. Compute-unit boundaries on call 0. */
    {
        BudgetStats spec_stats = {0}, resume_stats[N_RESUME] = {0};
        for (int64_t budget = 0; budget <= used + 1; budget++) {
            int selected = budget_selected(budget, used, (int64_t)info.prefix_steps);
            for (int v = 0; v < N_RESUME; v++) {
                int64_t residual_end = rv[v].skipped + (int64_t)rv[v].info.residual_prefix_steps;
                if (llabs(budget - rv[v].skipped) <= 2 || llabs(budget - residual_end) <= 2) selected = 1;
            }
            if (!selected) continue;
            run_host(&fx, generic, inputs[0], budget, &tmp_a);
            run_host(&fx, specialized, inputs[0], budget, &tmp_b);
            check_budget(&spec_stats, "specialized", budget, &tmp_a, &tmp_b, lay.len);
            for (int v = 0; v < N_RESUME; v++) {
                const ResumeVariant *r = &rv[v];
                if (r->prog == NULL) continue;
                resume_stats[v].fallback += run_resume(&fx, generic, r, inputs[0], budget, &tmp_b);
                check_budget(&resume_stats[v], r->name, budget, &tmp_a, &tmp_b, lay.len);
            }
        }
        printf("  budgets: require rc, exit and CU, plus halt pc, input, stack and heap unless OOC,"
               " and r0 on success\n");
        report_budgets(&spec_stats, NULL, used + 1);
        for (int v = 0; v < N_RESUME; v++) {
            if (rv[v].prog != NULL) report_budgets(&resume_stats[v], &rv[v], used + 1);
        }
    }

    /* 7. Control: a context outside the environment (informational). */
    {
        size_t probe = ix_data_offset(inputs[0], lay.len);
        if (probe != lay.ix_data_off) {
            fail("instruction data found at offset %zu by walking the accounts, built at %zu",
                 probe, lay.ix_data_off);
        } else if (mask[probe] != 0U) {
            printf("  control: instruction-data byte %zu is not frozen; skipped\n", probe);
        } else {
            uint8_t *bad = (uint8_t *)xmalloc(lay.len);
            memcpy(bad, inputs[0], lay.len);
            bad[probe] ^= 0x40U;
            run_host(&fx, generic, bad, CU_LIMIT, &tmp_a);
            run_host(&fx, specialized, bad, CU_LIMIT, &tmp_b);
            unsigned d = diff_outcomes(&tmp_a, &tmp_b, lay.len) & required_bits(&tmp_a, D_ALL);
            printf("  control: frozen byte %zu (discriminator) flipped 0x%02x -> 0x%02x: programs %s"
                   " (generic exit=%u r0=0x%" PRIx64 " cu=%" PRId64 "; specialized exit=%u r0=0x%" PRIx64
                   " cu=%" PRId64 ")\n",
                   probe, inputs[0][probe], bad[probe],
                   d != 0 ? "DIFFER (the byte was specialized on)" : "AGREE (the byte was not specialized on)",
                   tmp_a.exit_code, tmp_a.r0, tmp_a.cu, tmp_b.exit_code, tmp_b.r0, tmp_b.cu);
            free(bad);
        }
    }

    /* 8. Timing on call 0: generic, specialized and each resume program, interleaved. */
    {
        TimedCase cases[2 + N_RESUME], base;
        const ResumeVariant *case_rv[2 + N_RESUME] = {0};
        size_t n_cases = 0;
        TrjittNativeCtx pristine_ctx;
        prepare(&fx, inputs[0], CU_LIMIT, &pristine_ctx);

        memset(cases, 0, sizeof(cases));
        cases[n_cases++] = (TimedCase){ .name = "generic", .prog = generic, .stack_src = fx.zero_stack,
                                        .heap_src = fx.zero_heap, .ctx = pristine_ctx, .expect = &gen[0] };
        cases[n_cases++] = (TimedCase){ .name = "specialized", .prog = specialized, .stack_src = fx.zero_stack,
                                        .heap_src = fx.zero_heap, .ctx = pristine_ctx, .expect = &spec[0] };
        for (int v = 0; v < N_RESUME; v++) {
            const ResumeVariant *r = &rv[v];
            if (r->prog == NULL || r->skipped > CU_LIMIT) continue;
            TimedCase *c = &cases[n_cases];
            *c = (TimedCase){ .name = r->name, .prog = r->prog, .stack_src = r->stack_src,
                              .heap_src = r->heap_src, .ctx = pristine_ctx, .expect = &r->call0 };
            memcpy(c->ctx.regs, r->regs, sizeof(c->ctx.regs));
            c->ctx.cu = CU_LIMIT - r->skipped;
            case_rv[n_cases++] = r;
        }
        base = (TimedCase){ .name = "restore", .prog = NULL, .stack_src = fx.zero_stack,
                            .heap_src = fx.zero_heap, .ctx = pristine_ctx, .expect = &gen[0] };

        /* One restore plan for every program: each byte any of them finds or leaves different
         * from the pristine images, so a resume program's snapshot bytes are restored too. */
        RestorePlan plan;
        const uint8_t *in_bufs[2 + N_RESUME], *st_bufs[2 * (2 + N_RESUME)], *hp_bufs[2 * (2 + N_RESUME)];
        size_t n_in = 0, n_st = 0, n_hp = 0;
        for (size_t k = 0; k < n_cases; k++) {
            in_bufs[n_in++] = cases[k].expect->input;
            st_bufs[n_st++] = cases[k].expect->stack;
            st_bufs[n_st++] = cases[k].stack_src;
            hp_bufs[n_hp++] = cases[k].expect->heap;
            hp_bufs[n_hp++] = cases[k].heap_src;
        }
        spans_build(&plan.input, inputs[0], in_bufs, n_in, lay.len);
        spans_build(&plan.stack, fx.zero_stack, st_bufs, n_st, STACK_CAP);
        spans_build(&plan.heap, fx.zero_heap, hp_bufs, n_hp, HEAP_CAP);
        size_t restore_bytes = spans_bytes(&plan.input) + spans_bytes(&plan.stack) + spans_bytes(&plan.heap);

        const uint32_t iters = SLOT_SPEC_TIMING_ITERS;
        uint64_t unexpected = 0, best_base = UINT64_MAX;
        int state_ok = 1;

        for (size_t k = 0; k < n_cases; k++) {
            (void)timed_round(&cases[k], &fx, &plan, inputs[0], 256U, &unexpected);
            state_ok &= round_state_ok(&cases[k], &fx, &plan, inputs[0]);
        }
        for (int round = 0; round < TIMING_ROUNDS; round++) {
            for (size_t j = 0; j < n_cases; j++) {
                TimedCase *c = &cases[((size_t)round + j) % n_cases];
                c->t[round] = timed_round(c, &fx, &plan, inputs[0], iters, &unexpected);
                state_ok &= round_state_ok(c, &fx, &plan, inputs[0]);
            }
            uint64_t dt = timed_round(&base, &fx, &plan, inputs[0], iters, &unexpected);
            if (dt < best_base) best_base = dt;
        }
        if (unexpected != 0) fail("%" PRIu64 " timed execution(s) returned an unexpected rc or CU", unexpected);
        if (!state_ok) fail("timed executions did not start from, or end in, the reference state");

        /* Rounds of one program that disagree mean the machine was busy, and then the best of
         * each program is not a comparison of the programs. */
        int noisy = 0;
        for (size_t k = 0; k < n_cases; k++) {
            sort_u64(cases[k].t, TIMING_ROUNDS);
            cases[k].best_ns = (double)cases[k].t[0] / (double)iters;
            cases[k].med_ns  = (double)cases[k].t[TIMING_ROUNDS / 2] / (double)iters;
            if (cases[k].med_ns > 1.2 * cases[k].best_ns) noisy = 1;
            if (case_rv[k] != NULL) rv[case_rv[k] - rv].best_ns = cases[k].best_ns;
        }
        best_gen_ns  = cases[0].best_ns;
        best_spec_ns = cases[1].best_ns;
        double base_ns = (double)best_base / (double)iters;
        printf("  timing: best of %d x %u, %zu programs interleaved; %zu B restored per call,"
               " restore alone %.1f ns/call\n",
               TIMING_ROUNDS, (unsigned)iters, n_cases, restore_bytes, base_ns);
        for (size_t k = 0; k < n_cases; k++) {
            const TimedCase *c = &cases[k];
            printf("  timing: %-13s %8.1f ns/call, %.3f of generic (%.3fx)", c->name, c->best_ns,
                   c->best_ns / best_gen_ns, best_gen_ns / c->best_ns);
            if (best_gen_ns > base_ns && c->best_ns > base_ns) {
                printf("; net of restore %8.1f, %.3f of generic (%.3fx)", c->best_ns - base_ns,
                       (c->best_ns - base_ns) / (best_gen_ns - base_ns),
                       (best_gen_ns - base_ns) / (c->best_ns - base_ns));
            }
            printf("; median round %8.1f\n", c->med_ns);
        }
        if (noisy) {
            printf("  timing: ** NOISY: a program's rounds differ by more than 20%%, rerun on a quiet machine **\n");
        }
    }

cleanup:
    /* 9. Summary. */
    if (g_failures == failures_before) {
        printf("%s: PASS (certified=%u, prefix %u steps, %zu/%zu input bytes frozen, native %" PRIu64
               " -> %" PRIu64 " B, %.1f -> %.1f ns/call",
               label, info.certified, info.prefix_steps, frozen, lay.len, generic_code_len,
               specialized_code_len, best_gen_ns, best_spec_ns);
        for (int v = 0; v < N_RESUME; v++) {
            printf("; %s ok=%u skips %u CU, %" PRIu64 " B, %.1f ns/call", rv[v].name, rv[v].info.ok,
                   rv[v].info.skipped_steps, rv[v].code_len, rv[v].best_ns);
        }
        printf(")\n\n");
    } else {
        printf("%s: FAIL (%d failed check(s))\n\n", label, g_failures - failures_before);
    }

    for (int v = 0; v < N_RESUME; v++) {
        if (rv[v].prog != NULL) trjitt_host_free(rv[v].prog);
        free(rv[v].stack_snap);
        free(rv[v].heap_snap);
        outcome_free(&rv[v].call0);
    }
    if (specialized != NULL) trjitt_host_free(specialized);
    if (generic != NULL) trjitt_host_free(generic);
    if (elf_handle != NULL) lean_svm_jit_free_program(elf_handle);
    free(mask);
    outcome_free(&tmp_a);
    outcome_free(&tmp_b);
    for (int i = 0; i < N_CALLS; i++) {
        outcome_free(&gen[i]);
        outcome_free(&spec[i]);
        free(inputs[i]);
    }
    free(fx.zero_stack);
    free(fx.zero_heap);
    free(fx.input);
    free(fx.stack);
    free(fx.heap);
    free_program(&fx.prog);
    free(elf);
}

/* ============================================================================
 * Recorded calls
 * ============================================================================ */

typedef struct RecEvent {
    uint32_t hash;
    uint64_t args[5];              /* r1..r5 */
    uint64_t cost, r0, failed, n_edits;
    uint64_t read;                 /* of the bytes the host reads for it, in the generic run */
    const uint8_t *edits;          /* n_edits x (address, length, bytes) */
    int64_t seen;                  /* units left at the call when the generic program made it with the recorded budget */
} RecEvent;

typedef struct RecCall {
    const uint8_t *input, *final;
    int64_t cu, left;
    uint64_t r0, status, n_events;
    RecEvent *events;
} RecCall;

typedef struct RecEnv {
    RecCall *call;
    int64_t short_by;              /* recorded budget less the budget of this run */
    int phases;                    /* the program may leave calls out: find the event by the units left */
    int note;                      /* fill in `seen` */
    int bailed;                    /* the program gave up */
    int invoked;                   /* another program has been invoked */
    int unpaid;                    /* a call without the units for it ended the run */
    uint32_t made;                 /* system calls made */
    uint64_t next;                 /* event the next system call must be */
    int diverged;                  /* a call came out of order */
    uint32_t args_wrong;           /* calls with other arguments, or on other bytes, than recorded */
    uint32_t left_wrong;           /* calls left out that may not be */
    uint32_t log_calls;            /* gather the messages of the `sol_log_` among so many first calls in `log` */
    Bytes *log;
} RecEnv;

typedef struct RecBufs {
    uint8_t *input, *stack, *heap;
    size_t input_len, stack_len, heap_len;
} RecBufs;

static uint64_t take_u64(const uint8_t **p) { uint64_t v = rd_u64(*p); *p += 8; return v; }
static const uint8_t *take_blob(const uint8_t **p, uint64_t *n) {
    *n = take_u64(p);
    const uint8_t *b = *p;
    *p += *n;
    return b;
}

/* How many of r1..r5 a system call reads. All five where it is not listed. */
static unsigned arity(uint32_t hash) {
    static const struct { const char *name; unsigned n; } known[] = {
        { "sol_log_compute_units_", 0 }, { "sol_get_stack_height", 0 }, { "sol_remaining_compute_units", 0 },
        { "sol_log_pubkey", 1 }, { "sol_get_clock_sysvar", 1 }, { "sol_get_rent_sysvar", 1 }, { "sol_get_epoch_schedule_sysvar", 1 },
        { "sol_get_last_restart_slot", 1 }, { "sol_log_", 2 }, { "sol_log_data", 2 }, { "sol_set_return_data", 2 }, { "sol_alloc_free_", 2 },
        { "sol_memcpy_", 3 }, { "sol_memmove_", 3 }, { "sol_memset_", 3 }, { "sol_sha256", 3 }, { "sol_keccak256", 3 }, { "sol_blake3", 3 },
        { "sol_get_return_data", 3 }, { "sol_memcmp_", 4 }, { "sol_get_sysvar", 4 }, { "sol_create_program_address", 4 },
    };
    enum { N = sizeof(known) / sizeof(known[0]) };
    static uint32_t hashes[N];
    if (!hashes[0]) for (unsigned i = 0; i < N; i++) hashes[i] = murmur3_32((const uint8_t *)known[i].name, strlen(known[i].name));
    for (unsigned i = 0; i < N; i++) if (hashes[i] == hash) return known[i].n;
    return 5U;
}

/* System calls a residual may leave out (TRJITT_SLOT_SPEC_SKIP_SYSCALLS); `sol_log_` in front of the snapshot only. */
static int may_leave_out(uint32_t hash, int behind_snapshot) {
    static const char *const names[] = {
        "sol_log_", "sol_memcpy_", "sol_memmove_", "sol_memset_", "sol_memcmp_", "sol_get_clock_sysvar", "sol_get_rent_sysvar",
        "sol_get_epoch_schedule_sysvar", "sol_get_last_restart_slot", "sol_create_program_address", "sol_try_find_program_address",
    };
    for (size_t i = behind_snapshot ? 1U : 0U; i < sizeof(names) / sizeof(names[0]); i++) {
        if (murmur3_32((const uint8_t *)names[i], strlen(names[i])) == hash) return 1;
    }
    return 0;
}

static uint64_t mix(uint64_t h, const uint8_t *p, size_t n) {
    for (; n >= 8; p += 8, n -= 8) { h = (h ^ rd_u64(p)) * 0x9E3779B97F4A7C15ULL; h ^= h >> 29; }
    for (; n > 0; p++, n--) h = (h ^ *p) * 0x100000001B3ULL;
    return h;
}

/* A digest of the plain memory a copy, a comparison or a log reads. */
static uint64_t read_digest(TrjittNativeCtx *c) {
    const uint64_t *a = &c->regs[1];
    uint64_t at[2] = { 0U, 0U }, n = 0U, h = 1U;
    switch (c->syscall_id) {
        case HASH_SOL_MEMCPY: case HASH_SOL_MEMMOVE: at[0] = a[1]; n = a[2]; break;
        case HASH_SOL_MEMCMP: at[0] = a[0]; at[1] = a[1]; n = a[2]; break;
        case HASH_SOL_LOG: at[0] = a[0]; n = a[1]; break;
        case HASH_SOL_LOG_PUBKEY: at[0] = a[0]; n = 32U; break;
        default: return 0U;
    }
    for (int i = 0; i < 2 && at[i] && n; i++) {
        const uint8_t *p = translate(c, at[i], n, 0);
        h = p ? mix(h, p, (size_t)n) : h * 31U + 7U;
    }
    return h;
}

static int64_t recorded_cb(TrjittNativeCtx *c) {
    RecEnv *env = (RecEnv *)c->user_data;
    if (c->syscall_id == TRJITT_SYSCALL_BAIL) { env->bailed = 1 + env->invoked; c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 1; }
    env->made++;
    if (c->syscall_id == HASH_SOL_INVOKE_C || c->syscall_id == HASH_SOL_INVOKE_RUST) env->invoked = 1;
    if (env->phases) {
        while (env->next < env->call->n_events && (env->call->events[env->next].hash != c->syscall_id ||
                                                   env->call->events[env->next].seen != c->cu + env->short_by)) {
            env->left_wrong += (uint32_t)!may_leave_out(env->call->events[env->next++].hash, 1);
        }
    }
    if (env->next >= env->call->n_events || env->call->events[env->next].hash != c->syscall_id) {
        env->diverged = 1;
        c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
        return 1;
    }
    RecEvent *e = &env->call->events[env->next++];
    for (unsigned i = 0, n = arity(e->hash), wrong = 0; i < n && !wrong; i++) env->args_wrong += wrong = c->regs[1 + i] != e->args[i];
    if (env->note) { e->seen = c->cu; e->read = read_digest(c); }
    else if (e->read != read_digest(c)) env->args_wrong++;
    if (env->log && env->next <= env->log_calls && e->hash == HASH_SOL_LOG) {
        const uint8_t *m = translate(c, c->regs[1], c->regs[2], 0);
        const uint32_t n = m ? (uint32_t)c->regs[2] : 0U;
        put_bytes(env->log, &n, 4U);
        put_bytes(env->log, m, n);
    }
    if (!charge(c, e->cost)) { env->unpaid = 1; return 1; }
    const uint8_t *p = e->edits;
    for (uint64_t i = 0; i < e->n_edits; i++) {
        uint64_t va = take_u64(&p), n;
        const uint8_t *b = take_blob(&p, &n);
        uint8_t *d = translate(c, va, n, 1);
        if (!d) { env->diverged = 1; c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
        memcpy(d, b, (size_t)n);
    }
    if (e->failed) { c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT; return 1; }
    c->regs[0] = e->r0;
    trjitt_host_regions_unchanged(c);
    return 0;
}

typedef struct RecOut { int64_t rc, cu; uint32_t exit_code; uint64_t r0, halt_pc; uint64_t mem; int diverged; uint64_t ns; int bailed, unpaid; uint32_t made, args_wrong, left_wrong; uint64_t unmade; } RecOut;   /* ns and what follows are not compared */

/* Run call `k` from its own input: at the entry, or from a snapshot, behind its first `first` system calls. With the
 * recorded budget a generic run is noted, for the others to be compared with; the messages among its first `log_calls` system calls
 * go to `log`. A control has another input than the recording. */
typedef enum { REC_GENERIC, REC_RESIDUAL, REC_PHASED, REC_CONTROL } RecKind;
static RecOut run_recorded_call(const LoadedProgram *lp, const TrjittHostProgram *prog, RecCall *k,
                                const uint8_t *input, const uint64_t regs[11], const uint8_t *stack,
                                const uint8_t *heap, int64_t cu, int64_t budget, uint32_t first, RecKind kind, RecBufs *w,
                                uint32_t log_calls, Bytes *log) {
    TrjittNativeCtx ctx;
    RecEnv env = { .call = k, .next = first, .short_by = k->cu - budget, .phases = kind == REC_PHASED, .note = kind == REC_GENERIC && budget == k->cu, .log_calls = log_calls, .log = log };
    memset(&ctx, 0, sizeof(ctx));
    memcpy(w->input, input, w->input_len);
    if (stack) memcpy(w->stack, stack, w->stack_len); else memset(w->stack, 0, w->stack_len);
    if (heap) memcpy(w->heap, heap, w->heap_len); else memset(w->heap, 0, w->heap_len);
    memcpy(ctx.regs, regs, sizeof(ctx.regs));
    ctx.cu = cu;
    ctx.rodata_ptr = lp->rodata; ctx.rodata_len = lp->rodata_len; ctx.rodata_vaddr = lp->rodata_vaddr;
    ctx.stack_ptr = ctx.stack_wptr = w->stack; ctx.stack_len = ctx.stack_wlen = w->stack_len;
    ctx.heap_ptr = ctx.heap_wptr = w->heap; ctx.heap_len = ctx.heap_wlen = w->heap_len;
    ctx.input_ptr = ctx.input_wptr = w->input; ctx.input_len = ctx.input_wlen = w->input_len;
    ctx.syscall_trampoline = recorded_cb;
    ctx.user_data = &env;
    RecOut o;
    memset(&o, 0, sizeof(o));
    const uint64_t t0 = now_ns();
    o.rc = trjitt_host_exec(prog, &ctx);
    o.ns = now_ns() - t0;
    o.cu = ctx.cu; o.exit_code = ctx.exit_code; o.halt_pc = ctx.halt_pc;
    o.r0 = ctx.exit_code == TRJITT_HOST_EXIT_OK ? ctx.regs[0] : 0U;
    o.mem = mix(mix(mix(1, w->input, w->input_len), w->stack, w->stack_len), w->heap, w->heap_len);
    o.diverged = env.diverged; o.bailed = env.bailed; o.unpaid = env.unpaid; o.made = env.made;
    o.args_wrong = env.args_wrong; o.left_wrong = env.left_wrong;
    /* Behind the last system call: with all its units a run that did not give up has nothing left that had to be made. */
    if (budget == k->cu && !env.bailed && !env.diverged) {
        for (uint64_t i = env.next; i < k->n_events; i++) o.unmade += (uint64_t)!(kind == REC_PHASED && may_leave_out(k->events[i].hash, 1));
    }
    return o;
}

static int same_out(const RecOut *a, const RecOut *b) {
    return a->rc == b->rc && a->cu == b->cu && a->exit_code == b->exit_code && a->diverged == b->diverged &&
           (a->exit_code == TRJITT_HOST_EXIT_OOC || (a->r0 == b->r0 && a->halt_pc == b->halt_pc && a->mem == b->mem));
}

/* Out of units: at an instruction, or inside a system call, which fails with none left. */
static int broke(const RecOut *o) { return o->exit_code == TRJITT_HOST_EXIT_OOC || (o->unpaid && o->exit_code == TRJITT_HOST_EXIT_SYSCALL_ABORT && o->cu == 0); }

/* What a residual with phases has to reproduce: running out of units as such, but not where, everything else but the pc. A call it
 * gives up on is run by the unspecialized program, provided that it has invoked nothing. */
static int same_phased(const RecOut *g, const RecOut *r) {
    if (r->bailed) return r->bailed == 1;
    if (broke(g) || broke(r)) return broke(g) && broke(r);
    return g->rc == r->rc && g->cu == r->cu && g->exit_code == r->exit_code && g->r0 == r->r0 && g->mem == r->mem && g->diverged == r->diverged;
}

/* The system calls were those of the recording. */
static int same_calls(const RecOut *o) { return !o->args_wrong && !o->left_wrong && !o->unmade; }

static uint32_t g_prefix_runs, g_phased_runs;     /* residuals behind a snapshot, and with phases, that ran to the end of the call */

static void run_recorded(const LoadedProgram *lp, const char *path, uint32_t extra_flags) {
    uint64_t len = 0;
    uint8_t *file = read_entire_file(path, &len);
    if (!file || len < 8U || memcmp(file, "SENV0001", 8) != 0) fail("%s: not an envelope file", path);
    else run_recorded_bytes(lp, strrchr(path, '/') ? strrchr(path, '/') + 1 : path, file, len, extra_flags, AS_RECORDED);
    free(file);
}

static void run_recorded_bytes(const LoadedProgram *lp, const char *name, const uint8_t *file, uint64_t len, uint32_t extra_flags, int tamper) {
    int failures_before = g_failures;
    const int phases = (extra_flags & TRJITT_SLOT_SPEC_PHASES) != 0U;
    uint32_t bails = 0;
    const uint8_t *p = file + 8;
    uint64_t regs[11], n;
    for (int i = 0; i < 11; i++) regs[i] = take_u64(&p);
    RecBufs w = { .stack_len = (size_t)take_u64(&p) };
    w.heap_len = (size_t)take_u64(&p);
    const uint8_t *mask = take_blob(&p, &n);
    w.input_len = (size_t)n;
    const uint8_t *cpi_mask = take_blob(&p, &n);
    uint32_t n_sv = (uint32_t)take_u64(&p);
    TrjittSlotSysvar *sv = (TrjittSlotSysvar *)xcalloc((n_sv + 1U) * sizeof(*sv));
    for (uint32_t i = 0; i < n_sv; i++) {
        memcpy(sv[i].id, take_blob(&p, &n), 32);
        sv[i].data = take_blob(&p, &sv[i].data_len);
    }
    uint32_t n_calls = (uint32_t)take_u64(&p);
    RecCall *calls = (RecCall *)xcalloc(n_calls * sizeof(*calls));
    for (uint32_t i = 0; i < n_calls; i++) {
        RecCall *k = &calls[i];
        k->input = take_blob(&p, &n);
        k->final = take_blob(&p, &n);
        k->cu = (int64_t)take_u64(&p); k->left = (int64_t)take_u64(&p);
        k->r0 = take_u64(&p); k->status = take_u64(&p); k->n_events = take_u64(&p);
        k->events = (RecEvent *)xcalloc((size_t)(k->n_events + 2U) * sizeof(*k->events));
        for (uint64_t e = 0; e < k->n_events; e++) {
            RecEvent *v = &k->events[e];
            v->hash = (uint32_t)take_u64(&p);
            for (int a = 0; a < 5; a++) v->args[a] = take_u64(&p);
            uint64_t before = take_u64(&p);
            v->cost = before - take_u64(&p);
            v->r0 = take_u64(&p); v->failed = take_u64(&p); v->n_edits = take_u64(&p);
            v->edits = p;
            for (uint64_t d = 0; d < v->n_edits; d++) { p += 8; (void)take_blob(&p, &n); }
        }
        if (k->n_events && tamper == ARGUMENT_CHANGED && arity(k->events[k->n_events - 1U].hash)) k->events[k->n_events - 1U].args[0] ^= 1U;
        if (k->n_events && tamper == EVENT_ADDED) { k->events[k->n_events] = k->events[k->n_events - 1U]; k->events[k->n_events++].n_edits = 0U; }
    }
    if (p != file + len) fail("%s: %" PRIu64 " bytes behind the last call", name, (uint64_t)(file + len - p));
    w.input = (uint8_t *)xmalloc(w.input_len); w.stack = (uint8_t *)xmalloc(w.stack_len);
    w.heap = (uint8_t *)xmalloc(w.heap_len);
    uint8_t *ss = (uint8_t *)xcalloc(w.stack_len), *hs = (uint8_t *)xcalloc(w.heap_len);

    const TrjittHostConfig cfg = { .text_vaddr = lp->text_vaddr, .max_call_depth = 64U, .stack_frame_size = 4096U };
    TrjittHostProgram *generic = NULL, *residual = NULL;
    int64_t rc = trjitt_host_compile_with_config(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver, &cfg, &generic);
    TrjittSlotResumeInfo info;
    TrjittSlotFacts facts;
    memset(&info, 0, sizeof(info));
    memset(&facts, 0, sizeof(facts));
    double ms = 0.0;
    if (rc == 0) {
        TrjittNativeCtx t;
        memset(&t, 0, sizeof(t));
        memcpy(t.regs, regs, sizeof(t.regs));
        memcpy(w.input, calls[0].input, w.input_len);
        memset(w.stack, 0, w.stack_len); memset(w.heap, 0, w.heap_len);
        t.rodata_ptr = lp->rodata; t.rodata_len = lp->rodata_len; t.rodata_vaddr = lp->rodata_vaddr;
        t.stack_ptr = w.stack; t.stack_len = t.stack_wlen = w.stack_len;
        t.heap_ptr = w.heap; t.heap_len = t.heap_wlen = w.heap_len;
        t.input_ptr = w.input; t.input_len = t.input_wlen = w.input_len;
        const TrjittSlotSpecConfig sc = {
            .struct_size = sizeof(sc), .flags = TRJITT_SLOT_SPEC_STD_SYSCALLS | TRJITT_SLOT_SPEC_CALLS_LAND | extra_flags,
            .sysvars = sv, .n_sysvars = n_sv, .cpi_write_mask = cpi_mask };
        uint64_t t0 = now_ns();
        rc = trjitt_host_specialize_slot(lp->text, lp->text_len, lp->entry_pc, lp->sbpf_ver, &cfg, &t, mask,
                                         &sc, &info, &facts, ss, hs, &residual);
        ms = (double)(now_ns() - t0) / 1e6;
    }
    const uint32_t sc_flags = TRJITT_SLOT_SPEC_STD_SYSCALLS | TRJITT_SLOT_SPEC_CALLS_LAND | extra_flags;
    const RecKind kind = phases ? REC_PHASED : REC_RESIDUAL;
    if (rc != 0) {
        fail("%s: compile or specialize rc=%" PRId64, name, rc);
    } else {
        const uint64_t *er = info.ok ? info.regs : regs;
        const uint8_t *es = info.ok ? ss : NULL, *eh = info.ok ? hs : NULL;
        int64_t skip = info.ok ? (int64_t)info.skipped_steps : 0, least = info.ok ? (int64_t)facts.min_units : 0;
        const uint32_t first = facts.n_skipped_syscalls;
        if (least < skip) fail("%s: min_units %" PRId64 " below skipped_steps", name, least);
        uint32_t replayed = 0, same = 0, ended = 0, logs = 0;
        if (tamper == LOG_CHANGED && facts.skipped_log_len > 4U) facts.skipped_log[facts.skipped_log_len - 1U] ^= 1U;
        for (uint32_t i = 0; i < n_calls; i++) {
            RecCall *k = &calls[i];
            Bytes log = {0};
            RecOut g = run_recorded_call(lp, generic, k, k->input, regs, NULL, NULL, k->cu, k->cu, 0U, REC_GENERIC, &w, first, &log);
            uint32_t skipped_wrong = first > k->n_events;
            for (uint64_t e = 0; e < first && e < k->n_events; e++) skipped_wrong += (uint32_t)!may_leave_out(k->events[e].hash, 0);
            logs += log.len == facts.skipped_log_len && (!log.len || memcmp(log.p, facts.skipped_log, log.len) == 0) && !skipped_wrong;
            free(log.p);
            replayed += !g.diverged && same_calls(&g) && g.cu == k->left && (g.exit_code == TRJITT_HOST_EXIT_OK) == (k->status == 0U) &&
                        (k->status != 0U || (g.r0 == k->r0 && memcmp(w.input, k->final, w.input_len) == 0));
            RecOut r = run_recorded_call(lp, residual, k, k->input, er, es, eh, k->cu - skip, k->cu, first, kind, &w, 0U, NULL);
            bails += (uint32_t)(r.bailed != 0);
            ended += (uint32_t)(!r.bailed && r.exit_code == TRJITT_HOST_EXIT_OK);
            same += (uint32_t)((phases ? same_phased(&g, &r) : same_out(&g, &r)) && (r.bailed || same_calls(&r)));
        }
        if (replayed != n_calls) fail("%s: generic program reproduces %u of %u recorded calls", name, replayed, n_calls);
        if (logs != n_calls) fail("%s: on %u of %u calls the system calls in front of the snapshot are those left out, with their messages", name, logs, n_calls);
        if (info.ok && ended && !tamper) { if (phases) g_phased_runs += ended; else g_prefix_runs += ended; }
        if (same != n_calls) fail("%s: residual agrees with the generic program on %u of %u calls", name, same, n_calls);
        int64_t used = calls[0].cu - calls[0].left, step = used / 1500 + 1;
        uint32_t budgets = 0, budgets_ok = 0, other_error = 0;   /* out of units on both sides, one of them inside a system call */
        for (int64_t b = least; b <= used + 1; b = (b < used - 2 && b + step > used - 2) ? used - 2 : (b >= used - 2 ? b + 1 : b + step)) {
            RecOut g = run_recorded_call(lp, generic, &calls[0], calls[0].input, regs, NULL, NULL, b, b, 0U, REC_GENERIC, &w, 0U, NULL);
            RecOut r = run_recorded_call(lp, residual, &calls[0], calls[0].input, er, es, eh, b - skip, b, first, kind, &w, 0U, NULL);
            const int ok = (phases ? same_phased(&g, &r) : same_out(&g, &r)) && same_calls(&g) && (r.bailed || same_calls(&r));
            if (!ok && budgets == budgets_ok) {
                fprintf(stderr, "  %s: first difference at budget %" PRId64 ": exit %u/%u cu %" PRId64 "/%" PRId64 " pc %" PRIu64 "/%" PRIu64 " r0 %" PRIu64 "/%" PRIu64 " memory %s\n",
                        name, b, g.exit_code, r.exit_code, g.cu, r.cu, g.halt_pc, r.halt_pc, g.r0, r.r0, g.mem == r.mem ? "same" : "differs");
            }
            budgets++;
            budgets_ok += (uint32_t)ok;
            other_error += (uint32_t)(!r.bailed && broke(&g) && g.exit_code != r.exit_code);
        }
        if (budgets_ok != budgets) fail("%s: %u of %u budgets agree", name, budgets_ok, budgets);
        if (other_error) printf("  %s: at %u of %u budgets the residual runs out of units with another error than the program\n", name, other_error, budgets);
        /* Control: a call outside the envelope (first instruction byte changed). */
        size_t ix = ix_data_offset(calls[0].input, w.input_len);
        int control = -1;
        if (info.ok && ix < w.input_len && !mask[ix]) {
            uint8_t *bad = (uint8_t *)xmalloc(w.input_len);
            memcpy(bad, calls[0].input, w.input_len);
            bad[ix] ^= 0x40U;
            RecOut g = run_recorded_call(lp, generic, &calls[0], bad, regs, NULL, NULL, calls[0].cu, calls[0].cu, 0U, REC_CONTROL, &w, 0U, NULL);
            RecOut r = run_recorded_call(lp, residual, &calls[0], bad, er, es, eh, calls[0].cu - skip, calls[0].cu, first, kind, &w, 0U, NULL);
            control = phases ? !same_phased(&g, &r) || r.bailed : !same_out(&g, &r);
            free(bad);
        }
        /* Time inside the program, system calls answered from the recording: best of 400, the two in turn. */
        uint64_t best_g = UINT64_MAX, best_r = UINT64_MAX;
        uint32_t made_g = 0, made_r = 0;
        for (int i = 0; i < (tamper ? 0 : 400); i++) {
            RecOut g = run_recorded_call(lp, generic, &calls[0], calls[0].input, regs, NULL, NULL, calls[0].cu, calls[0].cu, 0U, REC_GENERIC, &w, 0U, NULL);
            RecOut r = run_recorded_call(lp, residual, &calls[0], calls[0].input, er, es, eh, calls[0].cu - skip, calls[0].cu, first, kind, &w, 0U, NULL);
            if (g.ns < best_g) best_g = g.ns;
            made_g = g.made; made_r = r.made;
            if (r.ns < best_r) best_r = r.ns;
        }
        /* What of the snapshot a host has to copy over zeroed buffers: 64-byte lines that are not zero. */
        uint32_t lines = 0;
        for (size_t i = 0; es && i < w.stack_len; i += 64U) for (size_t j = i; j < i + 64U && j < w.stack_len; j++) if (es[j]) { lines++; break; }
        for (size_t i = 0; eh && i < w.heap_len; i += 64U) for (size_t j = i; j < i + 64U && j < w.heap_len; j++) if (eh[j]) { lines++; break; }
        if (!tamper) printf("%s: flags=0x%x ok=%u calls=%u replayed=%u same=%u budgets=%u/%u control=%s cu=%" PRId64 " skipped=%u"
               " kept=%u of %u cpi_free=%u callees_known=%u n_callees=%u n_syscalls=%u kept_callx=%u"
               " code=%" PRIu64 "->%" PRIu64 " ms=%.0f min_units=%u skipped_syscalls=%u skipped_log=%u snapshot_lines=%u bails=%u made=%u->%u ns=%" PRIu64 "->%" PRIu64 "\n",
               name, (unsigned)sc_flags, info.ok, n_calls, replayed, same, budgets_ok, budgets,
               control < 0 ? "-" : control ? "differs" : "agrees", used, info.skipped_steps, info.kept_slots,
               info.total_slots, info.cpi_free, facts.callees_known, facts.n_callees, facts.n_syscalls,
               facts.kept_indirect_calls, trjitt_host_code_len(generic), trjitt_host_code_len(residual), ms, facts.min_units,
               facts.n_skipped_syscalls, facts.skipped_log_len, lines, bails, made_g, made_r, best_g, best_r);
    }
    if (g_failures != failures_before && !g_quiet) printf("%s: FAIL\n", name);
    trjitt_host_free(generic);
    trjitt_host_free(residual);
    for (uint32_t i = 0; i < n_calls; i++) free(calls[i].events);
    free(calls); free(sv); free(ss); free(hs); free(w.input); free(w.stack); free(w.heap);
}

/* Recordings prove something only when residuals get through them. */
static void check_recorded_runs(void) {
    printf("recorded calls ended behind a snapshot: %u; with phases: %u\n", g_prefix_runs, g_phased_runs);
    if (!g_prefix_runs || !g_phased_runs) fail("no residual of one kind ran a recorded call to its end");
}

/* All masked bytes have the same value in the template. Each pair trades places, so the
 * provenance changes even though neither the bytes nor the mask do. Snapshot both sources
 * before either store, on both sides of the inline staging limit. The final internal call
 * uses a registry key, and the prefix must still run after the slot handle is dropped. */
static void check_staged_swaps(unsigned pairs) {
    uint8_t text[(4 * 17 + 4) * 8] = {0}, data[17 * 16] = {0}, mask[sizeof(data)];
    const uint32_t key = 0x11223344U;
    const uint32_t functions[] = { key, 4U * pairs + 2U };
    const uint32_t syscalls[] = { HASH_SOL_LOG };
    const size_t len = pairs * 16U;
    memset(mask, 1, len);
    for (unsigned i = 0; i < pairs; i++) {
        uint8_t *p = text + 32U * i;
        uint16_t lo = (uint16_t)(16U * i), hi = lo + 8U;
        p[0]  = 0x79; p[1]  = 0x12; wr_u16(p + 2,  lo);  /* r2 = [r1+lo] */
        p[8]  = 0x79; p[9]  = 0x13; wr_u16(p + 10, hi);  /* r3 = [r1+hi] */
        p[16] = 0x7b; p[17] = 0x31; wr_u16(p + 18, lo);  /* [r1+lo] = r3 */
        p[24] = 0x7b; p[25] = 0x21; wr_u16(p + 26, hi);  /* [r1+hi] = r2 */
    }
    uint8_t *tail = text + 32U * pairs;
    tail[0] = 0x85; wr_u32(tail + 4, key);
    tail[8] = 0x95;
    tail[16] = 0xb7; wr_u32(tail + 20, 23U); /* return 23 */
    tail[24] = 0x95;

    TrjittSlotProg *sp = NULL;
    TrjittFastPrefix *fp = NULL;
    TrjittFastPrefixInfo info;
    TrjittNativeCtx ctx = {0};
    ctx.regs[1] = MM_INPUT;
    ctx.regs[10] = MM_STACK + 4096U;
    ctx.stack_ptr = ctx.stack_wptr = xcalloc(STACK_CAP);
    ctx.stack_len = ctx.stack_wlen = STACK_CAP;
    ctx.input_ptr = ctx.input_wptr = data;
    ctx.input_len = ctx.input_wlen = len;
    ctx.cu = CU_LIMIT;
    trjitt_host_guess_regions(&ctx);
    int64_t rc = trjitt_slot_prog_prepare_with_registries(text, (4U * pairs + 4U) * 8U,
        0, 0, NULL, syscalls, 1, functions, 1, &sp);
    if (!rc) rc = trjitt_slot_prog_fast_prefix(sp, &ctx, mask, NULL, NULL, &info, &fp);
    trjitt_slot_prog_free(sp);
    if (rc || !info.ok || info.resume_pc != 4U * pairs + 1U || info.n_mem_patches != 2U * pairs) {
        fail("plan %zu-byte masked swap, rc=%" PRId64, len, rc);
    } else {
        for (unsigned i = 0; i < len; i++) data[i] = (uint8_t)i;
        rc = trjitt_fast_prefix_exec(fp, &ctx);
        if (rc || ctx.exit_code || ctx.regs[0] != 23U || ctx.cu != CU_LIMIT - (4 * pairs + 4))
            fail("execute %zu-byte masked swap, rc=%" PRId64, len, rc);
        for (unsigned i = 0; i < len; i++) {
            if (data[i] != (uint8_t)(i ^ 8U)) { fail("masked swap at byte %u of %zu", i, len); break; }
        }
    }
    trjitt_fast_prefix_free(fp);
    free(ctx.stack_ptr);
}

int main(int argc, char **argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    if (argc > 3 && strcmp(argv[1], "--recorded") == 0) {
        uint64_t elf_len = 0;
        uint8_t *elf = read_entire_file(argv[2], &elf_len);
        LoadedProgram lp;
        const char *err = elf ? load_program(elf, elf_len, &lp) : "cannot read the file";
        if (err != NULL) fail("loading %s: %s", argv[2], err);
        else {
            for (int i = 3; i < argc; i++) {
                run_recorded(&lp, argv[i], 0U);
                run_recorded(&lp, argv[i], TRJITT_SLOT_SPEC_SKIP_SYSCALLS);
                run_recorded(&lp, argv[i], TRJITT_SLOT_SPEC_SKIP_SYSCALLS | TRJITT_SLOT_SPEC_PHASES);
            }
            check_recorded_runs();
            free_program(&lp);
        }
        free(elf);
        printf("slot_spec_conformance --recorded: %s\n", g_failures == 0 ? "PASS" : "FAIL");
        return g_failures == 0 ? 0 : 1;
    }

    if (trjitt_host_ctx_size() != sizeof(TrjittNativeCtx)) {
        fail("trjitt_host_ctx_size() = %" PRIu64 ", header says %zu",
             trjitt_host_ctx_size(), sizeof(TrjittNativeCtx));
    }
    if (murmur3_32((const uint8_t *)"sol_memcpy_", 11) != HASH_SOL_MEMCPY ||
        murmur3_32((const uint8_t *)"sol_log_", 8) != HASH_SOL_LOG) {
        fail("Murmur3-32 self-check");
    }

    check_staged_swaps(16);
    check_staged_swaps(17);
    run_envelope("spl_token.so/TransferChecked", "corpus/mainnet/spl_token.so", 0, 0);
    run_envelope("spl_token_2022.so/TransferChecked+TransferFeeConfig",
                 "corpus/mainnet/spl_token_2022.so", 1, 1);
    run_envelope("spl_token_2022.so/TransferChecked (plain mint)",
                 "corpus/mainnet/spl_token_2022.so", 1, 0);

    check_recorded_runs();

    /* Direct-mapped `ext_regions` conformance: `spl_token.so/TransferChecked` with flat `input`
     * completely empty (`input_len = 0`), accounts mapped as 8 non-contiguous subregions separated
     * by 10,240-byte unmapped growth gaps, and headers / mint / authority / ix tail read-only. */
    {
        printf("\n=== spl_token.so/TransferChecked (direct-mapped extRegions, unmapped 10KiB gaps) ===\n");
        uint64_t elf_len = 0;
        uint8_t *elf = read_entire_file("corpus/mainnet/spl_token.so", &elf_len);
        LoadedProgram lp;
        const char *err = elf ? load_program(elf, elf_len, &lp) : "cannot read corpus/mainnet/spl_token.so";
        if (err != NULL) {
            fail("direct-mapped spl_token.so load: %s", err);
        } else {
            uint8_t *tmpl_buf = (uint8_t *)xcalloc(INPUT_CAP);
            uint8_t *work_buf = (uint8_t *)xcalloc(INPUT_CAP);
            uint8_t *gen_buf  = (uint8_t *)xcalloc(INPUT_CAP);
            uint8_t *mask_buf = (uint8_t *)xcalloc(INPUT_CAP);
            uint8_t *stk      = (uint8_t *)xcalloc(STACK_CAP);
            uint8_t *hp       = (uint8_t *)xcalloc(HEAP_CAP);
            uint8_t *ss       = (uint8_t *)xcalloc(STACK_CAP);
            uint8_t *hs       = (uint8_t *)xcalloc(HEAP_CAP);
            InputLayout lay = build_transfer_checked_input(tmpl_buf, 0, 0, 2500ULL, 100000ULL, 50000ULL, 6U);
            /* Mark per-call balances (src+64, dst+64) and transfer amount (ix+1). */
            memset(mask_buf + lay.src_data_off + 64U, 1, 8U);
            memset(mask_buf + lay.dst_data_off + 64U, 1, 8U);
            memset(mask_buf + lay.ix_data_off  + 1U,  1, 8U);

            const size_t offs[8] = {
                0U,                 /* num_accounts (8) + src_hdr (88) */
                96U,                /* src_data (165), gap [261, 10504) unmapped */
                10504U,             /* src_rent (8) + mint_hdr (88) */
                10600U,             /* mint_data (82, RO), gap [10682, 20928) unmapped */
                20928U,             /* mint_rent (8) + dst_hdr (88) */
                21024U,             /* dst_data (165), gap [21189, 31432) unmapped */
                31432U,             /* dst_rent (8) + auth_hdr (88), gap [31528, 41768) unmapped */
                41768U              /* auth_rent (8) + ix_len (8) + ix_data (10) + prog_id (32) */
            };
            const size_t lens[8] = { 96U, 165U, 96U, 82U, 96U, 165U, 96U, lay.len - 41768U };
            const uint32_t flgs[8] = {
                0U, TRJITT_EXT_REGION_WRITABLE, 0U, 0U,
                0U, TRJITT_EXT_REGION_WRITABLE, 0U, 0U
            };
            TrjittExtRegion exts[8];
            const uint8_t *ext_masks[8];
            for (int r = 0; r < 8; r++) {
                exts[r] = (TrjittExtRegion){
                    .vm_addr = MM_INPUT + offs[r],
                    .len = lens[r],
                    .host_ptr = work_buf + offs[r],
                    .flags = flgs[r],
                    .region_index = (uint32_t)r
                };
                ext_masks[r] = mask_buf + offs[r];
            }
            const TrjittHostConfig cfg = {
                .text_vaddr = lp.text_vaddr,
                .max_call_depth = 64U,
                .stack_frame_size = 4096U,
            };
            TrjittHostProgram *generic = NULL, *specialized = NULL;
            int64_t rc = trjitt_host_compile_with_config(lp.text, lp.text_len, lp.entry_pc, lp.sbpf_ver,
                                                         &cfg, &generic);
            if (rc != 0 || generic == NULL) {
                fail("direct-mapped generic compile rc=%" PRId64, rc);
            } else {
                memcpy(work_buf, tmpl_buf, lay.len);
                HostEnv env = {0};
                TrjittNativeCtx tctx;
                memset(&tctx, 0, sizeof(tctx));
                tctx.regs[1]  = MM_INPUT;
                tctx.regs[10] = MM_STACK + ((lp.sbpf_ver == 1U || lp.sbpf_ver == 2U) ? STACK_CAP : 4096U);
                tctx.cu = 200000;
                tctx.rodata_ptr = lp.rodata; tctx.rodata_len = lp.rodata_len; tctx.rodata_vaddr = lp.rodata_vaddr;
                tctx.stack_ptr = tctx.stack_wptr = stk; tctx.stack_len = tctx.stack_wlen = STACK_CAP;
                tctx.heap_ptr  = tctx.heap_wptr  = hp;  tctx.heap_len  = tctx.heap_wlen  = HEAP_CAP;
                tctx.ext_regions_ptr = exts;
                tctx.ext_regions_count = 8U;
                tctx.syscall_trampoline = host_syscall_cb;
                tctx.user_data = &env;
                trjitt_host_guess_regions(&tctx);

                const TrjittSlotSpecConfig sc = {
                    .struct_size = sizeof(sc),
                    .flags = TRJITT_SLOT_SPEC_STD_SYSCALLS,
                    .max_prefix_steps = 50000U,
                    .max_forks = 1024U,
                };
                TrjittSlotResumeInfo rinfo;
                TrjittSlotFacts rfacts;
                rc = trjitt_host_specialize_slot_ext(lp.text, lp.text_len, lp.entry_pc, lp.sbpf_ver,
                                                     &cfg, &tctx, NULL, ext_masks, &sc,
                                                     &rinfo, &rfacts, ss, hs, &specialized);
                if (rc != 0 || specialized == NULL || rinfo.ok == 0U || rinfo.skipped_steps == 0U ||
                    rinfo.kept_slots >= rinfo.total_slots) {
                    fail("trjitt_host_specialize_slot_ext rc=%" PRId64 " ok=%u skipped=%u kept=%u/%u",
                         rc, rinfo.ok, rinfo.skipped_steps, rinfo.kept_slots, rinfo.total_slots);
                } else {
                    printf("  extRegions specialize: ok=%u skipped_steps=%u resume_pc=%u prefix_steps=%u kept=%u/%u code=%" PRIu64 "->%" PRIu64 " B\n",
                           rinfo.ok, rinfo.skipped_steps, rinfo.resume_pc, rinfo.residual_prefix_steps,
                           rinfo.kept_slots, rinfo.total_slots,
                           trjitt_host_code_len(generic), trjitt_host_code_len(specialized));
                    const uint64_t amts[4] = { 2500ULL, 0ULL, 99999ULL, 42ULL };
                    const uint64_t srcs[4] = { 100000ULL, 777ULL, 100000ULL, 50ULL };
                    const uint64_t dsts[4] = { 50000ULL, 888ULL, 1ULL, 10ULL };
                    for (int c = 0; c < 4; c++) {
                        build_transfer_checked_input(gen_buf, 0, 0, amts[c], srcs[c], dsts[c], 6U);
                        /* Generic run on direct-mapped extRegions */
                        memcpy(work_buf, gen_buf, lay.len);
                        memset(stk, 0, STACK_CAP); memset(hp, 0, HEAP_CAP); memset(&env, 0, sizeof(env));
                        TrjittNativeCtx cg = tctx;
                        cg.cu = 50000;
                        int64_t grc = trjitt_host_exec(generic, &cg);
                        uint64_t g_src = rd_u64(work_buf + lay.src_data_off + 64U);
                        uint64_t g_dst = rd_u64(work_buf + lay.dst_data_off + 64U);

                        /* Specialized resume run on direct-mapped extRegions */
                        memcpy(work_buf, gen_buf, lay.len);
                        memcpy(stk, ss, STACK_CAP); memcpy(hp, hs, HEAP_CAP); memset(&env, 0, sizeof(env));
                        TrjittNativeCtx cs = tctx;
                        memcpy(cs.regs, rinfo.regs, sizeof(cs.regs));
                        cs.cu = 50000 - (int64_t)rinfo.skipped_steps;
                        int64_t src2 = trjitt_host_exec(specialized, &cs);
                        uint64_t s_src = rd_u64(work_buf + lay.src_data_off + 64U);
                        uint64_t s_dst = rd_u64(work_buf + lay.dst_data_off + 64U);

                        if (grc != 0 || src2 != 0 || cg.exit_code != TRJITT_HOST_EXIT_OK ||
                            cs.exit_code != cg.exit_code || cs.cu != cg.cu || cs.regs[0] != cg.regs[0] ||
                            g_src != srcs[c] - amts[c] || g_dst != dsts[c] + amts[c] ||
                            s_src != g_src || s_dst != g_dst) {
                            fail("direct-mapped call %d mismatch: exit %u/%u cu %" PRId64 "/%" PRId64
                                 " r0 %" PRIu64 "/%" PRIu64 " balances (%" PRIu64 ",%" PRIu64 ") vs (%" PRIu64 ",%" PRIu64 ")",
                                 c, cg.exit_code, cs.exit_code, cg.cu, cs.cu, cg.regs[0], cs.regs[0],
                                 g_src, g_dst, s_src, s_dst);
                        }
                    }
                    /* OOC budget parity at pre-resume and post-resume boundaries */
                    int64_t used = 50000 - 0;
                    {
                        memcpy(work_buf, tmpl_buf, lay.len);
                        memset(stk, 0, STACK_CAP); memset(hp, 0, HEAP_CAP); memset(&env, 0, sizeof(env));
                        TrjittNativeCtx cg = tctx; cg.cu = 50000;
                        (void)trjitt_host_exec(generic, &cg);
                        used = 50000 - cg.cu;
                    }
                    for (int64_t b = (int64_t)rinfo.skipped_steps; b <= used + 2; b += 17) {
                        memcpy(work_buf, tmpl_buf, lay.len);
                        memset(stk, 0, STACK_CAP); memset(hp, 0, HEAP_CAP); memset(&env, 0, sizeof(env));
                        TrjittNativeCtx cg = tctx; cg.cu = b;
                        (void)trjitt_host_exec(generic, &cg);

                        memcpy(work_buf, tmpl_buf, lay.len);
                        memcpy(stk, ss, STACK_CAP); memcpy(hp, hs, HEAP_CAP); memset(&env, 0, sizeof(env));
                        TrjittNativeCtx cs = tctx;
                        memcpy(cs.regs, rinfo.regs, sizeof(cs.regs));
                        cs.cu = b - (int64_t)rinfo.skipped_steps;
                        (void)trjitt_host_exec(specialized, &cs);

                        if (cs.exit_code != cg.exit_code || cs.cu != cg.cu ||
                            (cg.exit_code == TRJITT_HOST_EXIT_OK && cs.regs[0] != cg.regs[0])) {
                            fail("direct-mapped budget %" PRId64 " mismatch: exit %u/%u cu %" PRId64 "/%" PRId64,
                                 b, cg.exit_code, cs.exit_code, cg.cu, cs.cu);
                            break;
                        }
                    }
                }
            }
            if (specialized) trjitt_host_free(specialized);
            if (generic) trjitt_host_free(generic);
            free(hs); free(ss); free(hp); free(stk);
            free(mask_buf); free(gen_buf); free(work_buf); free(tmpl_buf);
            free_program(&lp);
        }
        free(elf);
    }

    /* 7. Sub-millisecond pool- & user-general sparse prefix specializer (`TrjittSlotProg` /
     *    `TrjittFastPrefix`) over direct-mapped `extRegions` on BOTH `spl_token.so` AND
     *    `callx`-heavy `spl_token_2022.so` (`TransferFeeConfig`, ZERO `CALLS_LAND` flag!),
     *    varying trader signer/account pubkeys (`--any-user`), balances, amounts, AND mint
     *    `supply` reserves across calls while skipping nested calls and syscalls. */
    for (int t22 = 0; t22 < 2; t22++) {
        const char *path = t22 ? "corpus/mainnet/spl_token_2022.so" : "corpus/mainnet/spl_token.so";
        uint64_t elf_len = 0;
        uint8_t *elf = read_entire_file(path, &elf_len);
        LoadedProgram lp;
        const char *err = elf ? load_program(elf, elf_len, &lp) : "cannot read corpus ELF";
        if (err != NULL) {
            fail("fast_prefix %s load: %s", path, err);
            free(elf);
            continue;
        }
        uint8_t *tmpl_buf = (uint8_t *)xcalloc(INPUT_CAP);
        uint8_t *work_buf = (uint8_t *)xcalloc(INPUT_CAP);
        uint8_t *gen_buf  = (uint8_t *)xcalloc(INPUT_CAP);
        uint8_t *mask_buf = (uint8_t *)xcalloc(INPUT_CAP);
        uint8_t *stk      = (uint8_t *)xcalloc(STACK_CAP);
        uint8_t *hp       = (uint8_t *)xcalloc(HEAP_CAP);

        int fee_ext = t22;
        size_t tok_len  = fee_ext ? 182U : 165U;
        size_t mint_len = fee_ext ? 278U : 82U;
        size_t al_tok   = (tok_len  + 7U) & ~(size_t)7U;
        size_t al_mint  = (mint_len + 7U) & ~(size_t)7U;

        InputLayout lay = build_transfer_checked_input(
            tmpl_buf, t22, fee_ext, 2500ULL, 100000ULL, 50000ULL, 6U);

        size_t r0 = 0U;
        size_t r1 = 96U;
        size_t r2 = r1 + al_tok + 10240U;
        size_t r3 = r2 + 96U;
        size_t r4 = r3 + al_mint + 10240U;
        size_t r5 = r4 + 96U;
        size_t r6 = r5 + al_tok + 10240U;
        size_t r7 = r6 + 96U + 10240U;

        /* Mark `--any-user` pubkeys, owners, lamports, balances, withheld fees, amount, AND mint supply! */
        memset(mask_buf + r0 + 16U, 1, 32U);              /* src pubkey */
        memset(mask_buf + r0 + 80U, 1, 8U);               /* src lamports */
        memset(mask_buf + r1 + 32U, 1, 32U);              /* src token owner (= auth_pk) */
        memset(mask_buf + r1 + 64U, 1, 8U);               /* src balance */
        if (fee_ext) memset(mask_buf + r1 + 174U, 1, 8U); /* src withheld_amount */
        memset(mask_buf + r3 + 36U, 1, 8U);               /* mint supply (mutating reserve!) */
        memset(mask_buf + r4 + 16U, 1, 32U);              /* dst pubkey */
        memset(mask_buf + r4 + 80U, 1, 8U);               /* dst lamports */
        memset(mask_buf + r5 + 32U, 1, 32U);              /* dst token owner */
        memset(mask_buf + r5 + 64U, 1, 8U);               /* dst balance */
        if (fee_ext) memset(mask_buf + r5 + 174U, 1, 8U); /* dst withheld_amount */
        memset(mask_buf + r6 + 16U, 1, 32U);              /* authority signer pubkey */
        memset(mask_buf + r6 + 80U, 1, 8U);               /* authority lamports */
        memset(mask_buf + lay.ix_data_off + 1U, 1, 8U);   /* transfer amount */

        const size_t offs[8] = { r0, r1, r2, r3, r4, r5, r6, r7 };
        const size_t lens[8] = { 96U, tok_len, 96U, mint_len, 96U, tok_len, 96U, lay.len - r7 };
        /* ABIv1 metadata headers (r0, r2, r4, r6, r7) are writable in direct mapping
         * (for in-header `borrow_state` / `original_data_len`), while mint data (r3) is read-only. */
        const uint32_t flgs[8] = {
            TRJITT_EXT_REGION_WRITABLE, TRJITT_EXT_REGION_WRITABLE,
            TRJITT_EXT_REGION_WRITABLE, 0U,
            TRJITT_EXT_REGION_WRITABLE, TRJITT_EXT_REGION_WRITABLE,
            TRJITT_EXT_REGION_WRITABLE, TRJITT_EXT_REGION_WRITABLE
        };
        TrjittExtRegion exts[8];
        const uint8_t *ext_masks[8];
        for (int r = 0; r < 8; r++) {
            exts[r] = (TrjittExtRegion){
                .vm_addr = MM_INPUT + offs[r],
                .len = lens[r],
                .host_ptr = work_buf + offs[r],
                .flags = flgs[r],
                .region_index = (uint32_t)r,
            };
            ext_masks[r] = mask_buf + offs[r];
        }

        const TrjittHostConfig cfg = {
            .text_vaddr = lp.text_vaddr,
            .max_call_depth = 64U,
            .stack_frame_size = 4096U,
        };
        TrjittHostProgram *generic = NULL;
        TrjittSlotProg    *sprog   = NULL;
        TrjittFastPrefix  *fp      = NULL;

        int64_t rc = trjitt_host_compile_with_config(lp.text, lp.text_len, lp.entry_pc, lp.sbpf_ver,
                                                     &cfg, &generic);
        uint64_t tp0 = now_ns();
        int64_t prc = trjitt_slot_prog_prepare(lp.text, lp.text_len, lp.entry_pc, lp.sbpf_ver,
                                               &cfg, &sprog);
        double prep_ms = (double)(now_ns() - tp0) / 1e6;

        if (rc != 0 || generic == NULL || prc != 0 || sprog == NULL) {
            fail("fast_prefix %s compile/prepare rc=%" PRId64 "/%" PRId64, path, rc, prc);
        } else {
            memcpy(work_buf, tmpl_buf, lay.len);
            memset(stk, 0, STACK_CAP);
            memset(hp, 0, HEAP_CAP);
            HostEnv env = {0};
            TrjittNativeCtx tctx;
            memset(&tctx, 0, sizeof(tctx));
            tctx.regs[1]  = MM_INPUT;
            tctx.regs[10] = MM_STACK + ((lp.sbpf_ver == 1U || lp.sbpf_ver == 2U) ? STACK_CAP : 4096U);
            tctx.cu = 200000;
            tctx.rodata_ptr = lp.rodata; tctx.rodata_len = lp.rodata_len; tctx.rodata_vaddr = lp.rodata_vaddr;
            tctx.stack_ptr = tctx.stack_wptr = stk; tctx.stack_len = tctx.stack_wlen = STACK_CAP;
            tctx.heap_ptr  = tctx.heap_wptr  = hp;  tctx.heap_len  = tctx.heap_wlen  = HEAP_CAP;
            tctx.ext_regions_ptr = exts;
            tctx.ext_regions_count = 8U;
            tctx.syscall_trampoline = host_syscall_cb;
            tctx.user_data = &env;
            trjitt_host_guess_regions(&tctx);

            uint8_t clock[40];
            clock_image(clock);
            TrjittSlotSysvar sv = { .data = clock, .data_len = sizeof(clock) };
            memcpy(sv.id, CLOCK_ID, 32);
            /* Note: ZERO TRJITT_SLOT_SPEC_CALLS_LAND flag even on callx-heavy spl_token_2022.so! */
            const TrjittSlotSpecConfig sc = {
                .struct_size = sizeof(sc),
                .flags = TRJITT_SLOT_SPEC_STD_SYSCALLS | TRJITT_SLOT_SPEC_SKIP_SYSCALLS,
                .max_prefix_steps = 50000U,
                .sysvars = &sv,
                .n_sysvars = 1U,
            };
            TrjittFastPrefixInfo finfo;
            uint64_t tf0 = now_ns();
            int64_t frc = trjitt_slot_prog_fast_prefix(sprog, &tctx, NULL, ext_masks, &sc, &finfo, &fp);
            double fast_us = (double)(now_ns() - tf0) / 1e3;

            if (frc != 0 || fp == NULL || finfo.ok != 1U || finfo.skipped_steps == 0U ||
                finfo.cu_cost < (uint64_t)finfo.skipped_steps) {
                fail("trjitt_slot_prog_fast_prefix (%s) rc=%" PRId64 " ok=%u skipped=%u cu=%" PRIu64,
                     path, frc, finfo.ok, finfo.skipped_steps, finfo.cu_cost);
            } else {
                printf("=== fast_prefix extRegions (%s, fee_ext=%d, --any-user + mutating supply) ===\n",
                       path, fee_ext);
                printf("  prepare_once=%.2f ms  fast_prefix=%.1f us  ok=%u skipped_steps=%u resume_pc=%u"
                       " cu_cost=%" PRIu64 " skipped_syscalls=%u reg_patches=%u mem_patches=%u patch_bytes=%u B\n",
                       prep_ms, fast_us, finfo.ok, finfo.skipped_steps, finfo.resume_pc,
                       finfo.cu_cost, finfo.n_skipped_syscalls, finfo.n_reg_patches,
                       finfo.n_mem_patches, finfo.patch_bytes);

                const uint64_t amts[5] = { 2500ULL, 0ULL, 99999ULL, 4200ULL, 150000ULL }; /* call 4: insufficient funds error parity! */
                const uint64_t srcs[5] = { 100000ULL, 777ULL, 100000ULL, 50000ULL, 10000ULL };
                const uint64_t dsts[5] = { 50000ULL, 888ULL, 1ULL, 1000ULL, 2000ULL };
                for (int c = 0; c < 5; c++) {
                    build_transfer_checked_input(gen_buf, t22, fee_ext, amts[c], srcs[c], dsts[c], 6U);
                    /* Vary trader pubkeys, owners, lamports, AND mint supply on every call! */
                    uint8_t user_auth[32], user_src[32], user_dst[32], dst_owner[32];
                    for (int b = 0; b < 32; b++) {
                        user_auth[b] = (uint8_t)(0xA0U + 13U * c + b);
                        user_src[b]  = (uint8_t)(0x30U + 17U * c + b);
                        user_dst[b]  = (uint8_t)(0x60U + 19U * c + b);
                        dst_owner[b] = (uint8_t)(0x90U + 23U * c + b);
                    }
                    memcpy(gen_buf + r0 + 16U, user_src, 32U);
                    wr_u64(gen_buf + r0 + 80U, 2039280ULL + (uint64_t)c * 1000ULL);
                    memcpy(gen_buf + r1 + 32U, user_auth, 32U);
                    wr_u64(gen_buf + r3 + 36U, 9000000000ULL + (uint64_t)c * 777777ULL); /* mutating mint supply! */
                    memcpy(gen_buf + r4 + 16U, user_dst, 32U);
                    wr_u64(gen_buf + r4 + 80U, 2039280ULL + (uint64_t)c * 2000ULL);
                    memcpy(gen_buf + r5 + 32U, dst_owner, 32U);
                    if (fee_ext) {
                        wr_u64(gen_buf + r1 + 174U, (uint64_t)c * 11ULL);
                        wr_u64(gen_buf + r5 + 174U, (uint64_t)c * 29ULL);
                    }
                    memcpy(gen_buf + r6 + 16U, user_auth, 32U);
                    wr_u64(gen_buf + r6 + 80U, 50000000ULL + (uint64_t)c * 3333ULL);

                    /* Generic run */
                    memcpy(work_buf, gen_buf, lay.len);
                    memset(stk, 0, STACK_CAP); memset(hp, 0, HEAP_CAP); memset(&env, 0, sizeof(env));
                    TrjittNativeCtx cg = tctx;
                    cg.cu = 100000;
                    int64_t grc = trjitt_host_exec(generic, &cg);
                    uint8_t *snap_g = (uint8_t *)xmalloc(lay.len);
                    memcpy(snap_g, work_buf, lay.len);

                    /* FastPrefix run (zero stack_snapshot copy — starts from clean zeroed stack/heap!) */
                    memcpy(work_buf, gen_buf, lay.len);
                    memset(stk, 0, STACK_CAP); memset(hp, 0, HEAP_CAP); memset(&env, 0, sizeof(env));
                    TrjittNativeCtx cs = tctx;
                    cs.cu = 100000;
                    int64_t src2 = trjitt_fast_prefix_exec(fp, &cs);

                    if (grc != 0 || src2 != 0 || cs.exit_code != cg.exit_code ||
                        cs.cu != cg.cu || cs.regs[0] != cg.regs[0] ||
                        memcmp(work_buf, snap_g, lay.len) != 0) {
                        fail("fast_prefix (%s) call %d mismatch: exit %u/%u cu %" PRId64 "/%" PRId64
                             " r0 %" PRIu64 "/%" PRIu64 " memcmp=%d",
                             path, c, cg.exit_code, cs.exit_code, cg.cu, cs.cu,
                             cg.regs[0], cs.regs[0], memcmp(work_buf, snap_g, lay.len));
                    }
                    free(snap_g);
                }

                /* OOC budget sweep from 0 (below cu_cost!) through cu_cost up to used + 2 */
                int64_t used = 0;
                {
                    memcpy(work_buf, tmpl_buf, lay.len);
                    memset(stk, 0, STACK_CAP); memset(hp, 0, HEAP_CAP); memset(&env, 0, sizeof(env));
                    TrjittNativeCtx cg = tctx; cg.cu = 100000;
                    (void)trjitt_host_exec(generic, &cg);
                    used = 100000 - cg.cu;
                }
                int64_t step = used > 500 ? used / 40 : 13;
                for (int64_t b = 0; b <= used + 2; b += step) {
                    memcpy(work_buf, tmpl_buf, lay.len);
                    memset(stk, 0, STACK_CAP); memset(hp, 0, HEAP_CAP); memset(&env, 0, sizeof(env));
                    TrjittNativeCtx cg = tctx; cg.cu = b;
                    (void)trjitt_host_exec(generic, &cg);

                    memcpy(work_buf, tmpl_buf, lay.len);
                    memset(stk, 0, STACK_CAP); memset(hp, 0, HEAP_CAP); memset(&env, 0, sizeof(env));
                    TrjittNativeCtx cs = tctx; cs.cu = b;
                    (void)trjitt_fast_prefix_exec(fp, &cs);

                    if (cs.exit_code != cg.exit_code || cs.cu != cg.cu ||
                        (cg.exit_code == TRJITT_HOST_EXIT_OK && cs.regs[0] != cg.regs[0])) {
                        fail("fast_prefix (%s) budget %" PRId64 " mismatch: exit %u/%u cu %" PRId64 "/%" PRId64,
                             path, b, cg.exit_code, cs.exit_code, cg.cu, cs.cu);
                        break;
                    }
                }
                /* Exact boundary budgets around cu_cost */
                for (int64_t d = -2; d <= 2; d++) {
                    int64_t b = (int64_t)finfo.cu_cost + d;
                    if (b < 0) continue;
                    memcpy(work_buf, tmpl_buf, lay.len);
                    memset(stk, 0, STACK_CAP); memset(hp, 0, HEAP_CAP); memset(&env, 0, sizeof(env));
                    TrjittNativeCtx cg = tctx; cg.cu = b;
                    (void)trjitt_host_exec(generic, &cg);

                    memcpy(work_buf, tmpl_buf, lay.len);
                    memset(stk, 0, STACK_CAP); memset(hp, 0, HEAP_CAP); memset(&env, 0, sizeof(env));
                    TrjittNativeCtx cs = tctx; cs.cu = b;
                    (void)trjitt_fast_prefix_exec(fp, &cs);

                    if (cs.exit_code != cg.exit_code || cs.cu != cg.cu) {
                        fail("fast_prefix (%s) boundary budget %" PRId64 " mismatch: exit %u/%u cu %" PRId64 "/%" PRId64,
                             path, b, cg.exit_code, cs.exit_code, cg.cu, cs.cu);
                    }
                }
            }
        }
        trjitt_fast_prefix_free(fp);
        trjitt_slot_prog_free(sprog);
        if (generic) trjitt_host_free(generic);
        free(hp); free(stk);
        free(mask_buf); free(gen_buf); free(work_buf); free(tmpl_buf);
        free_program(&lp);
        free(elf);
    }

    printf("slot_spec_conformance: %s\n", g_failures == 0 ? "PASS" : "FAIL");
    return g_failures == 0 ? 0 : 1;
}
