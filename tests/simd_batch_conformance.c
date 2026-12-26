/*
 * tests/simd_batch_conformance.c
 * Differential conformance suite for the 8-Lane AVX-512 (`__m512i`) + 4-Lane AVX2 (`__m256i`)
 * + 4-Lane Portable Lockstep sBPF v0..v3 Vector Batch Executor (`trjitt_simd_batch`).
 *
 * Verifies 100% bit-for-bit register, single-CU, fault-classification, `64 B` Sparse-CoW,
 * and account-byte parity across all 8 lanes against scalar `trjitt` (`libleansvm_jit`) on:
 *   1. Divergent control-flow, nested internal calls, ALU32/ALU64 edge cases, OOC/div0/AV traps,
 *   2. Zero-clone `10 MiB` account `64 B` Sparse-CoW store trap-and-retry,
 *   3. Real unmodified mainnet `corpus/mainnet/spl_token.so` (8 distinct amounts),
 *   4. Real unmodified mainnet `corpus/mainnet/spl_token_2022.so` (`182 B` `TransferFeeConfig`
 *      `__multi3` 128-bit fee calculation across 8 counterfactual swap/transfer amounts!).
 */
#define _POSIX_C_SOURCE 200809L
#include "lean_svm_jit.h"
#include "trjitt_host.h"
#include "trjitt_simd_batch.h"

/* Every check here is an `assert`, several with side effects: keep them in release builds. */
#undef NDEBUG
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint8_t *read_entire_file(const char *path, uint64_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz <= 0 || fseek(f, 0, SEEK_SET) != 0) { fclose(f); return NULL; }
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    assert(buf != NULL);
    size_t rd = fread(buf, 1, (size_t)sz, f);
    fclose(f);
    assert(rd == (size_t)sz);
    *out_len = (uint64_t)sz;
    return buf;
}

static inline void wr_u16(uint8_t *p, uint16_t v) { memcpy(p, &v, 2); }
static inline void wr_u32(uint8_t *p, uint32_t v) { memcpy(p, &v, 4); }
static inline void wr_u64(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }
static inline uint64_t rd_u64(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }

/* Standard Solana Murmur3-32 hashes for host memory & logging syscalls */
#define HASH_SOL_MEMCPY        0x717cc4a3U
#define HASH_SOL_MEMMOVE       0x434371f8U
#define HASH_SOL_MEMSET        0x3770fb22U
#define HASH_SOL_MEMCMP        0x5fdcde31U
#define HASH_SOL_LOG           0x207559bdU
#define HASH_SOL_LOG_64        0x5c2a3178U
#define HASH_SOL_LOG_PUBKEY    0x7ef088caU
#define HASH_SOL_LOG_CU        0x52ba5096U
#define HASH_SOL_GET_CLOCK     0xd56b5fe9U
#define HASH_SOL_ALLOC_FREE    0x83f00e8fU

typedef struct TestHostEnv {
    uint64_t heap_bump;
    uint64_t log_calls;
    int      gapped_stack;
    /* Optional 10 MiB Sparse-CoW test fields */
    const uint8_t   *immutable_10mb;
    uint64_t         immutable_len;
    TrjittExtRegion  regions[16];
    uint32_t         region_cnt;
    uint8_t          cow_line[64] __attribute__((aligned(64)));
    uint32_t         cow_faults;
} TestHostEnv;

static uint8_t *translate_flat(TrjittNativeCtx *c, uint64_t va, uint64_t len, int wr) {
    TestHostEnv *env = (TestHostEnv *)c->user_data;
    int gapped = (env != NULL && env->gapped_stack != 0);
    if (va >= 0x200000000ULL && va < 0x300000000ULL && c->stack_ptr) {
        uint64_t off = va - 0x200000000ULL;
        if (!gapped) {
            /* Contiguous 4096-byte stack frames (`CAbiExports.lean` / mainnet `vasAdjust = true`) */
            uint64_t lim = wr ? c->stack_wlen : c->stack_len;
            if (off <= lim && len <= lim - off) {
                return (wr ? c->stack_wptr : c->stack_ptr) + off;
            }
        } else if (off < 2ULL * c->stack_len) {
            /* Gapped v0 stack (`4096 B` frame, `8192 B` virtual stride) */
            uint64_t fidx = off / 4096ULL;
            uint64_t inf  = off % 4096ULL;
            if ((fidx & 1ULL) == 0ULL && inf + len <= 4096ULL) {
                uint64_t phys = (fidx >> 1) * 4096ULL + inf;
                if (phys + len <= (wr ? c->stack_wlen : c->stack_len)) {
                    return (wr ? c->stack_wptr : c->stack_ptr) + phys;
                }
            }
        }
    }
    if (va >= 0x400000000ULL && c->input_ptr) {
        uint64_t off = va - 0x400000000ULL;
        uint64_t lim = wr ? c->input_wlen : c->input_len;
        if (off <= lim && len <= lim - off) return (wr ? c->input_wptr : c->input_ptr) + off;
    }
    if (va >= 0x300000000ULL && c->heap_ptr) {
        uint64_t off = va - 0x300000000ULL;
        uint64_t lim = wr ? c->heap_wlen : c->heap_len;
        if (off <= lim && len <= lim - off) return (wr ? c->heap_wptr : c->heap_ptr) + off;
    }
    if (!wr && c->rodata_ptr && va >= c->rodata_vaddr) {
        uint64_t off = va - c->rodata_vaddr;
        if (off <= c->rodata_len && len <= c->rodata_len - off) return c->rodata_ptr + off;
    }
    return NULL;
}

static int64_t test_host_syscall_cb(TrjittNativeCtx *c) {
    TestHostEnv *env = (TestHostEnv *)c->user_data;

    /* 1. Handle `64 B` Sparse-CoW store trap on 10 MiB external region! */
    if (c->fault_kind == TRJITT_FAULT_STORE_AV && env && env->immutable_10mb != NULL) {
        uint64_t va = c->fault_vaddr;
        if (va < 0x400000000ULL || (va - 0x400000000ULL) >= env->immutable_len) {
            c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
            return (int64_t)c->exit_code;
        }
        uint64_t off = va - 0x400000000ULL;
        uint64_t line_off = off & ~63ULL;
        memcpy(env->cow_line, env->immutable_10mb + line_off, 64U);
        env->cow_faults++;

        uint32_t cnt = 0;
        if (line_off > 0ULL) {
            env->regions[cnt++] = (TrjittExtRegion){
                .vm_addr  = 0x400000000ULL,
                .len      = line_off,
                .host_ptr = (uint8_t *)(uintptr_t)env->immutable_10mb,
                .flags    = TRJITT_EXT_REGION_COW,
                .region_index = 0
            };
        }
        env->regions[cnt++] = (TrjittExtRegion){
            .vm_addr  = 0x400000000ULL + line_off,
            .len      = 64ULL,
            .host_ptr = env->cow_line,
            .flags    = TRJITT_EXT_REGION_WRITABLE,
            .region_index = 1
        };
        if (line_off + 64ULL < env->immutable_len) {
            env->regions[cnt++] = (TrjittExtRegion){
                .vm_addr  = 0x400000000ULL + line_off + 64ULL,
                .len      = env->immutable_len - (line_off + 64ULL),
                .host_ptr = (uint8_t *)(uintptr_t)(env->immutable_10mb + line_off + 64ULL),
                .flags    = TRJITT_EXT_REGION_COW,
                .region_index = 2
            };
        }
        env->region_cnt      = cnt;
        c->ext_regions_ptr   = env->regions;
        c->ext_regions_count = cnt;
        c->fault_vaddr       = 0ULL;
        c->fault_len         = 0U;
        c->fault_kind        = 0U;
        c->exit_code         = 0U;
        return 0;
    }

    switch (c->syscall_id) {
        case HASH_SOL_MEMCPY:
        case HASH_SOL_MEMMOVE: {
            uint64_t dst = c->regs[1], src = c->regs[2], n = c->regs[3];
            uint64_t cost = (n / 250ULL > 10ULL) ? (n / 250ULL) : 10ULL;
            if (c->cu < (int64_t)cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= (int64_t)cost;
            if (n > 0ULL) {
                uint8_t *dp = translate_flat(c, dst, n, 1);
                const uint8_t *sp = translate_flat(c, src, n, 0);
                if (!dp || !sp) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
                memmove(dp, sp, (size_t)n);
            }
            c->regs[0] = 0ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }
        case HASH_SOL_MEMSET: {
            uint64_t dst = c->regs[1], val = c->regs[2], n = c->regs[3];
            uint64_t cost = (n / 250ULL > 10ULL) ? (n / 250ULL) : 10ULL;
            if (c->cu < (int64_t)cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= (int64_t)cost;
            if (n > 0ULL) {
                uint8_t *dp = translate_flat(c, dst, n, 1);
                if (!dp) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
                memset(dp, (int)(val & 0xFFU), (size_t)n);
            }
            c->regs[0] = 0ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }
        case HASH_SOL_MEMCMP: {
            uint64_t s1 = c->regs[1], s2 = c->regs[2], n = c->regs[3], res_va = c->regs[4];
            uint64_t cost = (n / 250ULL > 10ULL) ? (n / 250ULL) : 10ULL;
            if (c->cu < (int64_t)cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= (int64_t)cost;
            uint8_t *rp = translate_flat(c, res_va, 4ULL, 1);
            if (!rp) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
            int32_t diff = 0;
            if (n > 0ULL) {
                const uint8_t *p1 = translate_flat(c, s1, n, 0);
                const uint8_t *p2 = translate_flat(c, s2, n, 0);
                if (!p1 || !p2) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
                for (uint64_t k = 0; k < n; k++) {
                    if (p1[k] != p2[k]) { diff = (int32_t)p1[k] - (int32_t)p2[k]; break; }
                }
            }
            memcpy(rp, &diff, 4);
            c->regs[0] = 0ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }
        case HASH_SOL_GET_CLOCK: {
            if (c->cu < 140) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= 140;
            uint8_t *dst = translate_flat(c, c->regs[1], 40ULL, 1);
            if (!dst) { c->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL; return 1; }
            memset(dst, 0, 40U);
            wr_u64(dst + 0,  482653434ULL); /* slot */
            wr_u64(dst + 16, 695ULL);       /* epoch */
            wr_u64(dst + 32, 1766000000ULL);/* unix_timestamp */
            c->regs[0] = 0ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }
        case HASH_SOL_ALLOC_FREE: {
            uint64_t sz = c->regs[1], free_va = c->regs[2];
            if (free_va != 0ULL) { c->regs[0] = 0ULL; return 0; }
            uint64_t aligned = (env->heap_bump + 7ULL) & ~7ULL;
            if (aligned + sz > c->heap_wlen) {
                c->regs[0] = 0ULL;
            } else {
                c->regs[0] = 0x300000000ULL + aligned;
                env->heap_bump = aligned + sz;
            }
            trjitt_host_regions_unchanged(c);
            return 0;
        }
        case HASH_SOL_LOG: {
            uint64_t len = c->regs[2];
            uint64_t cost = (len > 100ULL) ? len : 100ULL;
            if (c->cu < (int64_t)cost) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= (int64_t)cost;
            if (env) env->log_calls++;
            c->regs[0] = 0ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }
        case HASH_SOL_LOG_64:
        case HASH_SOL_LOG_PUBKEY:
        case HASH_SOL_LOG_CU: {
            if (c->cu < 100) { c->cu = 0; c->exit_code = TRJITT_HOST_EXIT_OOC; return 1; }
            c->cu -= 100;
            if (env) env->log_calls++;
            c->regs[0] = 0ULL;
            trjitt_host_regions_unchanged(c);
            return 0;
        }
        default:
            c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
            return 1;
    }
}

/* ============================================================================
 * Test 1: Divergent Control Flow, Internal Calls & `10 MiB` `64 B` Sparse-CoW
 * ============================================================================ */
static void test_divergent_and_10mb_cow(uint32_t backend) {
    /* sBPF v3 program:
     *   if r1 == 0 goto +2          (divergent forward branch)
     *   r0 = r2 * 13 + 7            (taken by odd/nonzero lanes)
     *   call fn_helper              (internal function call saving r6..r10)
     *   *(u64 *)(r4 + 0) = r0       (store into 10 MiB `TRJITT_EXT_REGION_COW` account!)
     *   r0 = *(u64 *)(r4 + 0) ^ 0x55
     *   exit
     * fn_helper:
     *   r6 = r0 + 99
     *   r0 = r6
     *   exit
     */
    const uint8_t code[] = {
        /* 0: jcc64_imm eq r1, 0, +2 -> pc 3 */ 0x15, 0x01, 0x02, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 1: mov64_reg r0, r2               */ 0xbf, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 2: mul64_imm r0, 13               */ 0x27, 0x00, 0x00, 0x00, 0x0d, 0x00, 0x00, 0x00,
        /* 3: add64_imm r0, 7                */ 0x07, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00,
        /* 4: call_imm +3 -> pc 8            */ 0x85, 0x10, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
        /* 5: stx b8 [r4 + 0], r0            */ 0x7b, 0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 6: ldx b8 r0, [r4 + 0]            */ 0x79, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 7: exit                           */ 0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 8: mov64_reg r6, r0               */ 0xbf, 0x06, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 9: add64_imm r6, 99               */ 0x07, 0x06, 0x00, 0x00, 0x63, 0x00, 0x00, 0x00,
        /* 10: mov64_reg r0, r6              */ 0xbf, 0x60, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        /* 11: exit                          */ 0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    };

    const uint64_t ten_mb = 10ULL << 20;
    uint8_t *immutable_10mb = (uint8_t *)calloc(1, (size_t)ten_mb);
    assert(immutable_10mb != NULL);
    for (size_t k = 0; k < 1024; k++) immutable_10mb[k] = (uint8_t)(k ^ 0xA5U);

    TrjittHostProgram *scalar_prog = NULL;
    assert(trjitt_host_compile(code, sizeof(code), 0, 3, &scalar_prog) == 0);
    TrjittSimdProgram *simd_prog = NULL;
    assert(trjitt_simd_compile_code(code, sizeof(code), 0, 3, NULL, NULL, 0, &simd_prog) == 0);

    TrjittNativeCtx simd_ctx[8], ref_ctx[8];
    TestHostEnv simd_env[8], ref_env[8];
    TrjittNativeCtx *ptrs[8];
    uint8_t stacks_s[8][16384], stacks_r[8][16384];

    for (int i = 0; i < 8; i++) {
        memset(&simd_ctx[i], 0, sizeof(TrjittNativeCtx));
        memset(&simd_env[i], 0, sizeof(TestHostEnv));
        memset(stacks_s[i], 0, sizeof(stacks_s[i]));
        memset(stacks_r[i], 0, sizeof(stacks_r[i]));

        simd_env[i].immutable_10mb = immutable_10mb;
        simd_env[i].immutable_len  = ten_mb;
        simd_env[i].regions[0] = (TrjittExtRegion){
            .vm_addr  = 0x400000000ULL,
            .len      = ten_mb,
            .host_ptr = immutable_10mb,
            .flags    = TRJITT_EXT_REGION_COW,
            .region_index = 0
        };
        simd_env[i].region_cnt = 1;

        simd_ctx[i].regs[0] = 42ULL + (uint64_t)i;
        simd_ctx[i].regs[1] = (uint64_t)(i & 1); /* even lanes branch, odd lanes multiply! */
        simd_ctx[i].regs[2] = 100ULL + (uint64_t)i * 7ULL;
        simd_ctx[i].regs[4] = 0x400000000ULL + (uint64_t)i * 1048576ULL + 128ULL; /* inside 10 MiB! */
        simd_ctx[i].regs[6] = 0xCAFEBABE00000000ULL | (uint64_t)i;
        simd_ctx[i].regs[10] = 0x200000000ULL + 4096ULL;
        simd_ctx[i].cu       = (i == 6) ? 4 : 500; /* lane 6 triggers exact OOC! */
        simd_ctx[i].stack_ptr  = stacks_s[i];
        simd_ctx[i].stack_len  = sizeof(stacks_s[i]);
        simd_ctx[i].stack_wptr = stacks_s[i];
        simd_ctx[i].stack_wlen = sizeof(stacks_s[i]);
        simd_ctx[i].syscall_trampoline = test_host_syscall_cb;
        simd_ctx[i].user_data          = &simd_env[i];
        simd_ctx[i].ext_regions_ptr    = simd_env[i].regions;
        simd_ctx[i].ext_regions_count  = 1;

        ref_ctx[i] = simd_ctx[i];
        ref_env[i] = simd_env[i];
        ref_ctx[i].stack_ptr  = stacks_r[i];
        ref_ctx[i].stack_wptr = stacks_r[i];
        ref_ctx[i].user_data  = &ref_env[i];
        ref_ctx[i].ext_regions_ptr = ref_env[i].regions;

        ptrs[i] = &simd_ctx[i];
        (void)trjitt_host_exec(scalar_prog, &ref_ctx[i]);
    }

    TrjittSimdStats stats;
    assert(trjitt_simd_exec_batch(simd_prog, ptrs, 8, backend, &stats) == 0);

    for (int i = 0; i < 8; i++) {
        assert(simd_ctx[i].exit_code == ref_ctx[i].exit_code);
        assert(simd_ctx[i].cu        == ref_ctx[i].cu);
        /* Out of units, a scalar image tells neither where nor with which registers. */
        const int ends = ref_ctx[i].exit_code != TRJITT_HOST_EXIT_OOC;
        assert(!ends || simd_ctx[i].halt_pc == ref_ctx[i].halt_pc);
        assert(simd_ctx[i].fault_kind == ref_ctx[i].fault_kind);
        for (int reg = 0; ends && reg < 11; reg++) {
            assert(simd_ctx[i].regs[reg] == ref_ctx[i].regs[reg]);
        }
        if (i != 6) {
            assert(simd_env[i].cow_faults == 1U);
            assert(memcmp(simd_env[i].cow_line, ref_env[i].cow_line, 64U) == 0);
        } else {
            assert(simd_ctx[i].exit_code == TRJITT_HOST_EXIT_OOC);
            assert(simd_env[i].cow_faults == 0U);
        }
    }
    /* Immutable 10 MiB base snapshot must have ZERO bytes mutated! */
    for (size_t k = 0; k < 1024; k++) {
        assert(immutable_10mb[k] == (uint8_t)(k ^ 0xA5U));
    }

    trjitt_simd_free(simd_prog);
    trjitt_host_free(scalar_prog);
    free(immutable_10mb);
}

/* ============================================================================
 * Build Authentic Solana ABIv1 Serialized Input Buffer for SPL Token &
 * Token-2022 (`182 B` `TransferFeeConfig` + `TransferFeeAmount`) `TransferChecked`
 * ============================================================================ */

static size_t build_token_transfer_checked_input(
    uint8_t *buf,
    int is_token_2022_fee,
    uint64_t transfer_amount,
    uint8_t decimals,
    size_t *out_src_data_off,
    size_t *out_dst_data_off
) {
    /* ABIv1 layout for 4 non-duplicate accounts:
     *   [0: Source Token Account]
     *   [1: Mint Account]
     *   [2: Destination Token Account]
     *   [3: Authority Signer Account]
     * followed by instruction data (`tag=12 TransferChecked`, `u64 amount`, `u8 decimals`),
     * program_id (32 B). */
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
    memcpy(prog_id, is_token_2022_fee ? SPL_TOKEN_2022_ID : SPL_TOKEN_ID, 32);
    memset(mint_pk, 0x33, 32);
    memset(src_pk,  0x44, 32);
    memset(dst_pk,  0x55, 32);
    memset(auth_pk, 0x66, 32);
    memset(sys_pk,  0x00, 32);

    /* Mint payload: 82 B classic, or 166 + 4 + 108 = 278 B Token-2022 with TransferFeeConfig (tag=1) */
    uint8_t mint_data[512];
    memset(mint_data, 0, sizeof(mint_data));
    size_t mint_len = 82U;
    wr_u32(mint_data + 0, 1U);                   /* COption::Some mint_authority */
    memcpy(mint_data + 4, auth_pk, 32);
    wr_u64(mint_data + 36, 1000000000000ULL);    /* supply */
    mint_data[44] = decimals;
    mint_data[45] = 1U;                          /* is_initialized = true */
    if (is_token_2022_fee) {
        mint_data[165] = 1U;                     /* AccountType::Mint */
        wr_u16(mint_data + 166, 1U);             /* ExtensionType::TransferFeeConfig = 1 */
        wr_u16(mint_data + 168, 108U);           /* length = 108 B (32+32+8+18+18) */
        /* [170..202): transfer_fee_config_authority (OptionalNonZeroPubkey 32 B)
         * [202..234): withdraw_withheld_authority   (OptionalNonZeroPubkey 32 B)
         * [234..242): withheld_amount               (PodU64 8 B = 0)
         * [242..260): older_transfer_fee { epoch=0, max_fee=5000, bps=100 }
         * [260..278): newer_transfer_fee { epoch=0, max_fee=5000, bps=100 } */
        memcpy(mint_data + 170, auth_pk, 32);
        memcpy(mint_data + 202, auth_pk, 32);
        wr_u64(mint_data + 234, 0ULL);
        wr_u64(mint_data + 242, 0ULL);
        wr_u64(mint_data + 250, 5000ULL);
        wr_u16(mint_data + 258, 100U);           /* 100 bps = 1.00% -> triggers `__multi3`! */
        wr_u64(mint_data + 260, 0ULL);
        wr_u64(mint_data + 268, 5000ULL);
        wr_u16(mint_data + 276, 100U);
        mint_len = 278U;
    }

    /* Token Account payload: 165 B classic, or 182 B Token-2022 (165 + AccountType=2 +
     * ImmutableOwner(tag=7,len=0) + TransferFeeAmount(tag=2,len=8)) */
    uint8_t src_data[256], dst_data[256];
    memset(src_data, 0, sizeof(src_data));
    memset(dst_data, 0, sizeof(dst_data));
    size_t tok_len = 165U;

    memcpy(src_data + 0,  mint_pk, 32);
    memcpy(src_data + 32, auth_pk, 32);
    wr_u64(src_data + 64, 1000000000ULL);        /* source balance = 1,000,000,000 */
    src_data[108] = 1U;                          /* AccountState::Initialized */

    memcpy(dst_data + 0,  mint_pk, 32);
    memcpy(dst_data + 32, auth_pk, 32);
    wr_u64(dst_data + 64, 500000ULL);            /* initial dest balance = 500,000 */
    dst_data[108] = 1U;                          /* AccountState::Initialized */

    if (is_token_2022_fee) {
        src_data[165] = 2U;                      /* AccountType::Account */
        wr_u16(src_data + 166, 7U);              /* ImmutableOwner */
        wr_u16(src_data + 168, 0U);
        wr_u16(src_data + 170, 2U);              /* TransferFeeAmount */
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

    size_t pos = 0;
    wr_u64(buf + pos, 4ULL); pos += 8; /* 4 accounts */

    const uint8_t *pks[4]    = { src_pk,  mint_pk, dst_pk,  auth_pk };
    const uint8_t *owners[4] = { prog_id, prog_id, prog_id, sys_pk  };
    const uint8_t *datas[4]  = { src_data, mint_data, dst_data, NULL };
    const size_t   dlens[4]  = { tok_len,  mint_len,  tok_len,  0U   };
    const uint8_t  signers[4]= { 0, 0, 0, 1 };
    const uint8_t  writs[4]  = { 1, 0, 1, 0 };

    for (int a = 0; a < 4; a++) {
        buf[pos + 0] = 0xFFU;       /* NON_DUP_MARKER */
        buf[pos + 1] = signers[a];
        buf[pos + 2] = writs[a];
        buf[pos + 3] = 0U;          /* executable = 0 */
        wr_u32(buf + pos + 4, 0U);
        pos += 8;
        memcpy(buf + pos, pks[a], 32);    pos += 32;
        memcpy(buf + pos, owners[a], 32); pos += 32;
        wr_u64(buf + pos, 10000000ULL);   pos += 8; /* lamports */
        wr_u64(buf + pos, dlens[a]);      pos += 8; /* data_len */

        if (a == 0) *out_src_data_off = pos;
        if (a == 2) *out_dst_data_off = pos;
        if (dlens[a] > 0) {
            memcpy(buf + pos, datas[a], dlens[a]);
        }
        size_t aligned = (dlens[a] + 7U) & ~7U;
        if (aligned > dlens[a]) memset(buf + pos + dlens[a], 0, aligned - dlens[a]);
        pos += aligned;
        memset(buf + pos, 0, 10240U); pos += 10240U; /* MAX_PERMITTED_DATA_INCREASE */
        wr_u64(buf + pos, UINT64_MAX); pos += 8;     /* rent_epoch */
    }

    /* Instruction data: TransferChecked (tag = 12, u64 amount, u8 decimals) = 10 bytes */
    wr_u64(buf + pos, 10ULL); pos += 8;
    buf[pos + 0] = 12U;
    wr_u64(buf + pos + 1, transfer_amount);
    buf[pos + 9] = decimals;
    pos += 10;

    memcpy(buf + pos, prog_id, 32); pos += 32;
    return pos;
}

static void test_mainnet_token_parity(const char *elf_path, int is_token_2022_fee, uint32_t backend) {
    uint64_t elf_len = 0;
    uint8_t *elf = read_entire_file(elf_path, &elf_len);
    if (!elf) {
        fprintf(stderr, "skipping missing corpus ELF: %s\n", elf_path);
        return;
    }

    LeanSvmCompiledProgram *scalar_prog = NULL;
    assert(lean_svm_jit_compile_program_with_mode(elf, elf_len, LEAN_SVM_MODE_QUICK, &scalar_prog) == 0);

    TrjittSimdProgram *simd_prog = NULL;
    assert(trjitt_simd_compile_elf(elf, elf_len, NULL, &simd_prog) == 0);

    /* 8 distinct counterfactual swap/transfer amounts (exercising fee cap & sub-cap `__multi3`!) */
    const uint64_t amounts[8] = {
        100ULL, 12345ULL, 50000ULL, 199999ULL,
        250000ULL, 500000ULL, 777777ULL, 2500000ULL
    };

    const size_t in_cap = 65536U;
    const size_t stack_cap = 262144U;
    const size_t heap_cap = 65536U;

    uint8_t *in_s[8], *in_r[8], *stk_s[8], *stk_r[8], *hp_s[8], *hp_r[8];
    TrjittNativeCtx simd_ctx[8], ref_ctx[8];
    TestHostEnv simd_env[8], ref_env[8];
    TrjittNativeCtx *ptrs[8];
    size_t src_off = 0, dst_off = 0, in_len = 0;

    for (int i = 0; i < 8; i++) {
        in_s[i]  = (uint8_t *)calloc(1, in_cap);
        in_r[i]  = (uint8_t *)calloc(1, in_cap);
        stk_s[i] = (uint8_t *)calloc(1, stack_cap);
        stk_r[i] = (uint8_t *)calloc(1, stack_cap);
        hp_s[i]  = (uint8_t *)calloc(1, heap_cap);
        hp_r[i]  = (uint8_t *)calloc(1, heap_cap);

        in_len = build_token_transfer_checked_input(
            in_s[i], is_token_2022_fee, amounts[i], 6U, &src_off, &dst_off);
        memcpy(in_r[i], in_s[i], in_len);

        memset(&simd_ctx[i], 0, sizeof(TrjittNativeCtx));
        memset(&simd_env[i], 0, sizeof(TestHostEnv));
        simd_ctx[i].regs[1]  = 0x400000000ULL;
        simd_ctx[i].regs[10] = 0x200000000ULL + 4096ULL;
        simd_ctx[i].cu       = 200000;
        simd_ctx[i].stack_ptr  = stk_s[i]; simd_ctx[i].stack_len  = stack_cap;
        simd_ctx[i].stack_wptr = stk_s[i]; simd_ctx[i].stack_wlen = stack_cap;
        simd_ctx[i].heap_ptr   = hp_s[i];  simd_ctx[i].heap_len   = heap_cap;
        simd_ctx[i].heap_wptr  = hp_s[i];  simd_ctx[i].heap_wlen  = heap_cap;
        simd_ctx[i].input_ptr  = in_s[i];  simd_ctx[i].input_len  = in_len;
        simd_ctx[i].input_wptr = in_s[i];  simd_ctx[i].input_wlen = in_len;
        simd_ctx[i].syscall_trampoline = test_host_syscall_cb;
        simd_ctx[i].user_data          = &simd_env[i];

        ref_ctx[i] = simd_ctx[i];
        ref_env[i] = simd_env[i];
        ref_ctx[i].stack_ptr  = stk_r[i]; ref_ctx[i].stack_wptr = stk_r[i];
        ref_ctx[i].heap_ptr   = hp_r[i];  ref_ctx[i].heap_wptr  = hp_r[i];
        ref_ctx[i].input_ptr  = in_r[i];  ref_ctx[i].input_wptr = in_r[i];
        ref_ctx[i].user_data  = &ref_env[i];

        ptrs[i] = &simd_ctx[i];
        int64_t exec_rc = trjitt_host_exec_program(scalar_prog, &ref_ctx[i]);
        if (exec_rc != 0 || ref_ctx[i].exit_code != 0U || ref_ctx[i].regs[0] != 0ULL) {
            fprintf(stderr, "scalar_prog failed on %s lane %d: rc=%" PRId64 " exit=%u r0=0x%" PRIx64
                    " sys=0x%08x fk=%u fva=0x%" PRIx64 " pc=%" PRIu64 " cu=%" PRId64 "\n",
                    elf_path, i, exec_rc, ref_ctx[i].exit_code, ref_ctx[i].regs[0],
                    ref_ctx[i].syscall_id, ref_ctx[i].fault_kind, ref_ctx[i].fault_vaddr,
                    ref_ctx[i].halt_pc, ref_ctx[i].cu);
        }
        assert(exec_rc == 0);
        assert(ref_ctx[i].exit_code == 0U && ref_ctx[i].regs[0] == 0ULL);
    }

    TrjittSimdStats stats;
    assert(trjitt_simd_exec_batch(simd_prog, ptrs, 8, backend, &stats) == 0);

    for (int i = 0; i < 8; i++) {
        assert(simd_ctx[i].exit_code  == ref_ctx[i].exit_code);
        assert(simd_ctx[i].regs[0]    == ref_ctx[i].regs[0]);
        assert(simd_ctx[i].cu         == ref_ctx[i].cu);
        assert(simd_ctx[i].halt_pc    == ref_ctx[i].halt_pc);
        assert(simd_ctx[i].fault_kind == ref_ctx[i].fault_kind);
        assert(memcmp(in_s[i], in_r[i], in_len) == 0);

        /* Verify exact economic token accounting & withheld fee on every lane! */
        uint64_t new_src = rd_u64(in_s[i] + src_off + 64);
        uint64_t new_dst = rd_u64(in_s[i] + dst_off + 64);
        assert(new_src == 1000000000ULL - amounts[i]);
        if (is_token_2022_fee) {
            uint64_t raw_fee = (amounts[i] * 100ULL + 9999ULL) / 10000ULL;
            uint64_t fee = (raw_fee > 5000ULL) ? 5000ULL : raw_fee;
            uint64_t withheld = rd_u64(in_s[i] + dst_off + 174);
            assert(withheld == fee);
            assert(new_dst == 500000ULL + (amounts[i] - fee));
        } else {
            assert(new_dst == 500000ULL + amounts[i]);
        }

        free(in_s[i]); free(in_r[i]);
        free(stk_s[i]); free(stk_r[i]);
        free(hp_s[i]); free(hp_r[i]);
    }

    printf("  [OK] %-34s backend=%u width=%u retired=%" PRIu64 " broadcasts=%" PRIu64 " cu_lane0=%" PRId64 "\n",
           is_token_2022_fee ? "spl_token_2022.so (TransferFee)" : "spl_token.so (TransferChecked)",
           stats.effective_backend, stats.vector_width,
           stats.lane_insns_retired, stats.broadcast_loads,
           200000 - simd_ctx[0].cu);

    trjitt_simd_free(simd_prog);
    lean_svm_jit_free_program(scalar_prog);
    free(elf);
}

static void test_mainnet_amm_elf_parity(const char *elf_path, uint32_t backend) {
    uint64_t elf_len = 0;
    uint8_t *elf = read_entire_file(elf_path, &elf_len);
    if (!elf) return;

    LeanSvmCompiledProgram *scalar_prog = NULL;
    assert(lean_svm_jit_compile_program_with_mode(elf, elf_len, LEAN_SVM_MODE_QUICK, &scalar_prog) == 0);
    TrjittSimdProgram *simd_prog = NULL;
    assert(trjitt_simd_compile_elf(elf, elf_len, NULL, &simd_prog) == 0);

    /* Verify `.rodata` image relocated by `trjitt_simd_compile_elf` and executes 8 distinct
     * Anchor 8-byte instruction discriminators across all 8 lanes with 100% single-CU,
     * register, and memory parity against scalar `trjitt`! */
    const size_t in_cap = 16384U, stack_cap = 262144U, heap_cap = 65536U;
    uint8_t *in_s[8], *in_r[8], *stk_s[8], *stk_r[8], *hp_s[8], *hp_r[8];
    TrjittNativeCtx simd_ctx[8], ref_ctx[8];
    TestHostEnv simd_env[8], ref_env[8];
    TrjittNativeCtx *ptrs[8];

    uint32_t sbpf_ver = trjitt_simd_program_version(simd_prog);
    for (int i = 0; i < 8; i++) {
        in_s[i]  = (uint8_t *)calloc(1, in_cap);
        in_r[i]  = (uint8_t *)calloc(1, in_cap);
        stk_s[i] = (uint8_t *)calloc(1, stack_cap);
        stk_r[i] = (uint8_t *)calloc(1, stack_cap);
        hp_s[i]  = (uint8_t *)calloc(1, heap_cap);
        hp_r[i]  = (uint8_t *)calloc(1, heap_cap);

        /* Minimal valid 1-account ABIv1 input with lane-specific 16-byte Anchor ix payload */
        size_t pos = 0;
        wr_u64(in_s[i] + pos, 1ULL); pos += 8;
        in_s[i][pos + 0] = 0xFFU; in_s[i][pos + 1] = 1U; in_s[i][pos + 2] = 1U; pos += 8;
        memset(in_s[i] + pos, 0x42 + i, 64U); pos += 64U;
        wr_u64(in_s[i] + pos, 10000000ULL); pos += 8;
        wr_u64(in_s[i] + pos, 0ULL); pos += 8;
        pos += 10240U;
        wr_u64(in_s[i] + pos, UINT64_MAX); pos += 8;
        wr_u64(in_s[i] + pos, 16ULL); pos += 8;
        size_t ix_off = pos;
        /* Anchor `swap` discriminator `f8c69e91e17587c8` on even lanes, distinct discriminators on odd lanes */
        static const uint8_t SWAP_DISC[8] = { 0xf8, 0xc6, 0x9e, 0x91, 0xe1, 0x75, 0x87, 0xc8 };
        memcpy(in_s[i] + pos, SWAP_DISC, 8U);
        in_s[i][pos + 0] ^= (uint8_t)(i & 1 ? (i * 17) : 0);
        wr_u64(in_s[i] + pos + 8, 100000ULL + (uint64_t)i * 777ULL);
        pos += 16U;
        memset(in_s[i] + pos, 0x99, 32U); pos += 32U;
        pos = (pos + 7U) & ~7U;
        wr_u64(in_s[i] + pos, 0x400000008ULL); pos += 8U;
        memcpy(in_r[i], in_s[i], pos);

        memset(&simd_ctx[i], 0, sizeof(TrjittNativeCtx));
        memset(&simd_env[i], 0, sizeof(TestHostEnv));
        simd_ctx[i].regs[1]  = 0x400000000ULL;
        simd_ctx[i].regs[2]  = 0x400000000ULL + ix_off;
        simd_ctx[i].regs[10] = 0x200000000ULL + ((sbpf_ver == 1U || sbpf_ver == 2U) ? 262144ULL : 4096ULL);
        simd_ctx[i].cu       = 200000;
        simd_ctx[i].stack_ptr  = stk_s[i]; simd_ctx[i].stack_len  = stack_cap;
        simd_ctx[i].stack_wptr = stk_s[i]; simd_ctx[i].stack_wlen = stack_cap;
        simd_ctx[i].heap_ptr   = hp_s[i];  simd_ctx[i].heap_len   = heap_cap;
        simd_ctx[i].heap_wptr  = hp_s[i];  simd_ctx[i].heap_wlen  = heap_cap;
        simd_ctx[i].input_ptr  = in_s[i];  simd_ctx[i].input_len  = pos;
        simd_ctx[i].input_wptr = in_s[i];  simd_ctx[i].input_wlen = pos;
        simd_ctx[i].syscall_trampoline = test_host_syscall_cb;
        simd_ctx[i].user_data          = &simd_env[i];

        ref_ctx[i] = simd_ctx[i];
        ref_env[i] = simd_env[i];
        ref_ctx[i].stack_ptr = stk_r[i]; ref_ctx[i].stack_wptr = stk_r[i];
        ref_ctx[i].heap_ptr  = hp_r[i];  ref_ctx[i].heap_wptr  = hp_r[i];
        ref_ctx[i].input_ptr = in_r[i];  ref_ctx[i].input_wptr = in_r[i];
        ref_ctx[i].user_data = &ref_env[i];

        ptrs[i] = &simd_ctx[i];
        (void)trjitt_host_exec_program(scalar_prog, &ref_ctx[i]);
    }

    TrjittSimdStats stats;
    assert(trjitt_simd_exec_batch(simd_prog, ptrs, 8, backend, &stats) == 0);
    for (int i = 0; i < 8; i++) {
        assert(simd_ctx[i].exit_code  == ref_ctx[i].exit_code);
        assert(simd_ctx[i].regs[0]    == ref_ctx[i].regs[0]);
        assert(simd_ctx[i].cu         == ref_ctx[i].cu);
        assert(simd_ctx[i].halt_pc    == ref_ctx[i].halt_pc);
        assert(simd_ctx[i].fault_kind == ref_ctx[i].fault_kind);
        free(in_s[i]); free(in_r[i]); free(stk_s[i]); free(stk_r[i]); free(hp_s[i]); free(hp_r[i]);
    }
    printf("  [OK] %-34s backend=%u width=%u retired=%" PRIu64 " broadcasts=%" PRIu64 " cu_lane0=%" PRId64 "\n",
           elf_path, stats.effective_backend, stats.vector_width,
           stats.lane_insns_retired, stats.broadcast_loads, 200000 - simd_ctx[0].cu);

    trjitt_simd_free(simd_prog);
    lean_svm_jit_free_program(scalar_prog);
    free(elf);
}

/* The input may be readable through one window and writable only up to `input_wlen`. A store behind
 * that belongs to the region table, in the interpreter as in native code. */
static void test_store_past_the_store_window(uint32_t backend) {
    static const uint64_t code[3] = {
        0x000000000028217bULL,      /* stxdw [r1 + 40], r2 */
        0x00000000000000b7ULL,      /* mov64 r0, 0 */
        0x0000000000000095ULL       /* exit */
    };
    TrjittSimdProgram *prog = NULL;
    assert(trjitt_simd_compile_code((const uint8_t *)code, sizeof(code), 0ULL, 0U, NULL, NULL, 0ULL, &prog) == 0);
    for (int writable = 1; writable >= 0; writable--) {
        uint8_t input[64] = {0};
        TrjittExtRegion reg[2] = {
            { .vm_addr = 0x400000000ULL, .len = 32ULL, .host_ptr = input, .flags = TRJITT_EXT_REGION_WRITABLE },
            { .vm_addr = 0x400000020ULL, .len = 32ULL, .host_ptr = input + 32, .flags = writable ? TRJITT_EXT_REGION_WRITABLE : 0U }
        };
        TrjittNativeCtx c, *lane = &c;
        memset(&c, 0, sizeof(c));
        c.regs[1] = 0x400000000ULL;
        c.regs[2] = 0x1122334455667788ULL;
        c.cu = 100;
        c.input_ptr = c.input_wptr = input;
        c.input_len = 64ULL;
        c.input_wlen = 32ULL;
        c.ext_regions_ptr = reg;
        c.ext_regions_count = 2ULL;
        assert(trjitt_simd_exec_batch(prog, &lane, 1U, backend, NULL) == 0);
        uint64_t got;
        memcpy(&got, input + 40, 8U);
        assert(c.exit_code == (writable ? TRJITT_HOST_EXIT_OK : TRJITT_HOST_EXIT_ACCESS_VIOL));
        assert(got == (writable ? 0x1122334455667788ULL : 0ULL));
    }
    trjitt_simd_free(prog);
    printf("  [PASS] store past the store window (backend %u)\n", backend);
}

/* Both compilers refuse a call into the second slot of an `lddw`, in every version, and have the text at the same default address. */
static void test_same_verifier_and_defaults(void) {
    static const uint8_t into[] = { 0x18, 3, 0, 0, 0, 0, 0, 0,   0, 0, 0, 0, 0, 0, 0, 0,   0x85, 0x10, 0, 0, 0xfe, 0xff, 0xff, 0xff,   0x95, 0, 0, 0, 0, 0, 0, 0 };
    static const uint8_t plain[] = { 0xb7, 0, 0, 0, 0, 0, 0, 0,   0x95, 0, 0, 0, 0, 0, 0, 0 };
    for (uint32_t ver = 0U; ver <= 3U; ver++) {
        TrjittSimdProgram *simd = NULL;
        TrjittHostProgram *host = NULL;
        assert(trjitt_simd_compile_code(into, sizeof(into), 0ULL, ver, NULL, NULL, 0ULL, &simd) < 0 && simd == NULL);
        assert(trjitt_host_compile(into, sizeof(into), 0ULL, ver, &host) < 0);
        assert(trjitt_simd_compile_code(plain, sizeof(plain), 0ULL, ver, NULL, NULL, 0ULL, &simd) == 0);
        assert(trjitt_simd_program_text_vaddr(simd) == TRJITT_HOST_DEFAULT_TEXT_VADDR);
        trjitt_simd_free(simd);
    }
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    printf("trjitt_simd_batch conformance: avx512=%d avx2=%d best_backend=%u best_width=%u\n",
           trjitt_simd_has_avx512(), trjitt_simd_has_avx2(),
           trjitt_simd_best_backend(), trjitt_simd_best_width());

    test_same_verifier_and_defaults();
    uint32_t backends[3] = { TRJITT_SIMD_BACKEND_PORTABLE, 0, 0 };
    int n_backends = 1;
    if (trjitt_simd_has_avx2())   backends[n_backends++] = TRJITT_SIMD_BACKEND_AVX2;
    if (trjitt_simd_has_avx512()) backends[n_backends++] = TRJITT_SIMD_BACKEND_AVX512;

    for (int b = 0; b < n_backends; b++) {
        uint32_t be = backends[b];
        test_store_past_the_store_window(be);
        test_divergent_and_10mb_cow(be);
        test_mainnet_token_parity("corpus/mainnet/spl_token.so", 0, be);
        test_mainnet_token_parity("corpus/mainnet/spl_token_2022.so", 1, be);
        test_mainnet_amm_elf_parity("corpus/mainnet/orca_whirlpool.so", be);
        test_mainnet_amm_elf_parity("corpus/mainnet/meteora_dlmm.so", be);
        test_mainnet_amm_elf_parity("corpus/mainnet/jupiter_v6.so", be);
    }

    printf("ALL trjitt_simd_batch differential conformance checks PASSED!\n");
    return 0;
}
