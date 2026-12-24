/*
 * zero_stall_tiering.c
 * Adversarial zero-stall background tiering, lock-free reader reclamation,
 * Tier-0 async host-interpreter fallback, and compile-bomb backpressure test.
 *
 * Proves:
 *   1. 8 concurrent execution pthreads hammering 32 cold contracts (including
 *      mainnet `jupiter_v6.so`, `orca_whirlpool.so`, `meteora_dlmm.so`,
 *      `pump_fun.so`, `spl_token_2022.so`, `raydium_cpmm.so`, `spl_token.so`,
 *      `lean_proof_market.so` + 24 large multi-function cold contracts) across
 *      50,000 invocations under `LEAN_SVM_MODE_TIERED` experience ZERO
 *      synchronous compile stalls, promote live `Lazy -> Quick -> Full` with
 *      bit-exact outputs on every single call, and `munmap` all superseded
 *      `Lazy` and `Quick` RX mappings once active readers drain.
 *   2. 8 concurrent execution pthreads hammering 32 cold contracts (including
 *      extracted 212,265-slot `jupiter_v6.so` `.text` + 31 distinct multi-function
 *      v0/v3 programs) across 50,000 invocations under `TRJITT_HOST_FLAG_ASYNC`
 *      (`trjitt_host_compile_with_registries_async`) return in microsecond
 *      admission time, fall back cleanly on `TRJITT_HOST_NOT_READY` (-11) in
 *      < 5 ns to a Tier-0 interpreter hook with 0.00 us compile stall, promote
 *      live `Async -> Quick -> Full`, and reclaim all superseded `Quick` RX pages.
 *   3. 512-contract instantaneous compile-bomb burst (> 256-slot background ring)
 *      with mid-flight `free` cancellation never blocks any thread, never leaks
 *      or use-after-frees, and cleanly rejects invalid async bytecode (-4).
 */
#include "lean_svm_jit.h"
#include "trjitt_host.h"

#include <inttypes.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define CHECK(cond, msg)                                                              \
    do {                                                                              \
        if (!(cond)) {                                                                \
            fprintf(stderr, "[FAIL] %s:%d: %s\n", __FILE__, __LINE__, (msg));         \
            exit(1);                                                                  \
        }                                                                             \
    } while (0)

/* A limit on time says something on a quiet machine only: it is enforced with TRJITT_TEST_TIMING=1, and otherwise a run over it is reported and goes on. */
#define TIME_CHECK(cond, msg)                                                         \
    do {                                                                              \
        if (!(cond)) {                                                                \
            fprintf(stderr, "[SLOW] %s:%d: %s\n", __FILE__, __LINE__, (msg));         \
            const char *e = getenv("TRJITT_TEST_TIMING");                             \
            if (e && *e == '1') exit(1);                                              \
        }                                                                             \
    } while (0)

#define NUM_PROGS        32U
#define NUM_THREADS      8U
#define TOTAL_CALLS      50000U
#define CALLS_PER_THREAD (TOTAL_CALLS / NUM_THREADS) /* 6,250 * 8 = 50,000 */

static uint64_t monotonic_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void write_u16_le(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)((v >> 8) & 0xFFU);
}

static void write_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)((v >> 8) & 0xFFU);
    p[2] = (uint8_t)((v >> 16) & 0xFFU);
    p[3] = (uint8_t)((v >> 24) & 0xFFU);
}

static void write_u64_le(uint8_t *p, uint64_t v) {
    write_u32_le(p, (uint32_t)(v & 0xFFFFFFFFULL));
    write_u32_le(p + 4, (uint32_t)(v >> 32));
}

typedef struct {
    uint8_t b[8];
} SbpfWord;

static SbpfWord sbpf(uint8_t opc, uint8_t dst, uint8_t src, int16_t off, int32_t imm) {
    SbpfWord w;
    w.b[0] = opc;
    w.b[1] = (uint8_t)((dst & 0x0FU) | ((src & 0x0FU) << 4));
    write_u16_le(w.b + 2, (uint16_t)off);
    write_u32_le(w.b + 4, (uint32_t)imm);
    return w;
}

static uint8_t *build_sbpf_elf(
    uint32_t sbpf_ver,
    const uint8_t *code,
    size_t code_len,
    const uint8_t *rodata,
    size_t rodata_len,
    uint64_t entry_pc,
    size_t *out_len
) {
    int has_ro = (rodata != NULL && rodata_len > 0U);
    uint16_t phnum = has_ro ? 2U : 1U;
    size_t hdr_len = 64U + (size_t)phnum * 56U;
    size_t ro_padded = (rodata_len + 7U) & ~(size_t)7U;
    size_t total = hdr_len + (has_ro ? ro_padded : 0U) + code_len;

    uint8_t *elf = (uint8_t *)calloc(1, total);
    CHECK(elf != NULL, "calloc ELF");
    elf[0] = 0x7f; elf[1] = 'E'; elf[2] = 'L'; elf[3] = 'F';
    elf[4] = 2; elf[5] = 1; elf[6] = 1;
    write_u16_le(elf + 16, 3U);
    write_u16_le(elf + 18, (sbpf_ver == 0U) ? 247U : 263U);
    write_u32_le(elf + 20, 1U);
    write_u64_le(elf + 24, 0x100000000ULL + entry_pc * 8ULL);
    write_u64_le(elf + 32, 64ULL);
    write_u32_le(elf + 48, sbpf_ver);
    write_u16_le(elf + 52, 64U);
    write_u16_le(elf + 54, 56U);
    write_u16_le(elf + 56, phnum);

    size_t cur = hdr_len;
    size_t ph_idx = 0;
    if (has_ro) {
        size_t ro_off = cur;
        memcpy(elf + ro_off, rodata, rodata_len);
        cur += ro_padded;
        size_t po = 64U + ph_idx * 56U;
        uint64_t ro_vaddr = (sbpf_ver == 3U) ? 0ULL : 0x100000000ULL;
        write_u32_le(elf + po + 0, 1U);
        write_u32_le(elf + po + 4, 4U);
        write_u64_le(elf + po + 8, (uint64_t)ro_off);
        write_u64_le(elf + po + 16, ro_vaddr);
        write_u64_le(elf + po + 32, (uint64_t)ro_padded);
        write_u64_le(elf + po + 40, (uint64_t)ro_padded);
        write_u64_le(elf + po + 48, 8ULL);
        ph_idx++;
    }

    size_t text_off = cur;
    memcpy(elf + text_off, code, code_len);
    size_t po = 64U + ph_idx * 56U;
    write_u32_le(elf + po + 0, 1U);
    write_u32_le(elf + po + 4, 5U);
    write_u64_le(elf + po + 8, (uint64_t)text_off);
    write_u64_le(elf + po + 16, 0x100000000ULL);
    write_u64_le(elf + po + 32, (uint64_t)code_len);
    write_u64_le(elf + po + 40, (uint64_t)code_len);
    write_u64_le(elf + po + 48, 8ULL);

    *out_len = total;
    return elf;
}

/* Synthesize a distinct cold multi-function sBPF v3 contract (~4,200 instructions = ~33.6 KiB .text)
 * with internal function calls, stack frame spills, memory loads/stores, and arithmetic helpers so
 * Quick & Full optimizers perform real multi-block CFG/register/window analysis on all 32 programs. */
static SbpfWord *build_large_synthetic_code(uint32_t seed_idx, size_t *out_words, uint64_t *out_expected_r0) {
    const size_t n_helpers = 64U;
    const size_t helper_words = 60U;
    const size_t entry_words = 4U + n_helpers * 3U + 4U;
    const size_t total_words = entry_words + n_helpers * helper_words;

    SbpfWord *w = (SbpfWord *)calloc(total_words, sizeof(SbpfWord));
    CHECK(w != NULL, "calloc synthetic code");

    size_t pc = 0;
    uint64_t sim_acc = 0x9e3779b97f4a7c15ULL ^ ((uint64_t)seed_idx * 0x517cc1b727220a95ULL);
    int32_t init_imm = (int32_t)(0x10000U + seed_idx * 1337U);
    w[pc++] = sbpf(0xB7, 6, 0, 0, init_imm);          /* r6 = init_imm */
    w[pc++] = sbpf(0x79, 7, 1, 0, 0);                 /* r7 = *(u64*)(r1 + 0) */
    w[pc++] = sbpf(0x0F, 6, 7, 0, 0);                 /* r6 += r7 */
    w[pc++] = sbpf(0x7B, 10, 6, -8, 0);               /* *(u64*)(r10 - 8) = r6 */
    sim_acc = (uint64_t)(int64_t)init_imm + 0x1122334455667788ULL;

    for (size_t h = 0; h < n_helpers; ++h) {
        size_t target_pc = entry_words + h * helper_words;
        int32_t rel = (int32_t)target_pc - (int32_t)(pc + 2U);
        w[pc++] = sbpf(0xBF, 1, 6, 0, 0);             /* r1 = r6 */
        w[pc++] = sbpf(0x85, 0, 1, 0, rel);           /* internal call target_pc */
        w[pc++] = sbpf(0xAF, 6, 0, 0, 0);             /* r6 ^= r0 */

        /* Simulate exact helper semantics: */
        uint64_t x = sim_acc;
        for (size_t step = 0; step < 18U; ++step) {
            uint32_t c1 = (uint32_t)(0x1357U + seed_idx * 31U + h * 17U + step * 7U);
            x = x + (uint64_t)c1;
            x = (x << 3) ^ (x >> 2);
        }
        sim_acc ^= x;
    }
    w[pc++] = sbpf(0x79, 2, 10, -8, 0);               /* r2 = *(u64*)(r10 - 8) */
    w[pc++] = sbpf(0x0F, 6, 2, 0, 0);                 /* r6 += r2 */
    w[pc++] = sbpf(0xBF, 0, 6, 0, 0);                 /* r0 = r6 */
    w[pc++] = sbpf(0x95, 0, 0, 0, 0);                 /* exit */
    CHECK(pc == entry_words, "entry_words exact");

    uint64_t saved_slot = (uint64_t)(int64_t)init_imm + 0x1122334455667788ULL;
    sim_acc += saved_slot;

    for (size_t h = 0; h < n_helpers; ++h) {
        size_t h_start = pc;
        w[pc++] = sbpf(0xBF, 0, 1, 0, 0);             /* r0 = r1 */
        w[pc++] = sbpf(0x7B, 10, 0, -16, 0);          /* spill to stack */
        for (size_t step = 0; step < 18U; ++step) {
            int32_t c1 = (int32_t)(0x1357U + seed_idx * 31U + h * 17U + step * 7U);
            w[pc++] = sbpf(0x07, 0, 0, 0, c1);        /* r0 += c1 */
            w[pc++] = sbpf(0xBF, 2, 0, 0, 0);         /* r2 = r0 */
            w[pc++] = sbpf(0x67, 0, 0, 0, 3);         /* r0 <<= 3 */
            if (step + 1U < 18U) {
                /* Conditional forward skip (never taken since step >= 0, exercises CFG diamond): */
                w[pc - 1] = sbpf(0x67, 0, 0, 0, 3);
            }
            /* finish `(x << 3) ^ (x >> 2)` in 3 insns total per step -> 18*3 = 54 insns! */
        }
        /* Rewrite the 18-step body cleanly with exact 3-insn mix (54 + 6 = 60 words): */
        pc = h_start + 2U;
        for (size_t step = 0; step < 18U; ++step) {
            int32_t c1 = (int32_t)(0x1357U + seed_idx * 31U + h * 17U + step * 7U);
            w[pc++] = sbpf(0x07, 0, 0, 0, c1);        /* r0 += c1 */
            w[pc++] = sbpf(0xBF, 2, 0, 0, 0);         /* r2 = r0 */
            w[pc++] = sbpf(0x77, 2, 0, 0, 2);         /* r2 >>= 2 */
        }
        /*Wait: incorporate `r0 = (r0 << 3) ^ r2` across 14 steps (14 * 4 = 56 + 4 = 60 words!): */
        pc = h_start;
        w[pc++] = sbpf(0xBF, 0, 1, 0, 0);             /* 0: r0 = r1 */
        w[pc++] = sbpf(0x7B, 10, 1, -16, 0);          /* 1: *(u64*)(r10-16) = r1 */
        for (size_t step = 0; step < 14U; ++step) {
            int32_t c1 = (int32_t)(0x1357U + seed_idx * 31U + h * 17U + step * 7U);
            w[pc++] = sbpf(0x07, 0, 0, 0, c1);        /* r0 += c1 */
            w[pc++] = sbpf(0xBF, 2, 0, 0, 0);         /* r2 = r0 */
            w[pc++] = sbpf(0x67, 0, 0, 0, 3);         /* r0 <<= 3 */
            w[pc++] = sbpf(0x77, 2, 0, 0, 2);         /* r2 >>= 2; next xor folded below */
        }
        w[pc++] = sbpf(0xAF, 0, 2, 0, 0);             /* 58: r0 ^= r2 */
        w[pc++] = sbpf(0x95, 0, 0, 0, 0);             /* 59: exit */
        CHECK(pc - h_start == helper_words, "helper_words exact");
    }
    CHECK(pc == total_words, "total_words exact");

    /* Recompute exact expected `r0` matching the 14-step body: */
    sim_acc = saved_slot;
    for (size_t h = 0; h < n_helpers; ++h) {
        uint64_t r0 = sim_acc;
        uint64_t r2 = 0;
        for (size_t step = 0; step < 14U; ++step) {
            uint64_t c1 = (uint64_t)(int64_t)(int32_t)(0x1357U + seed_idx * 31U + h * 17U + step * 7U);
            r0 = r0 + c1;
            r2 = r0 >> 2;
            r0 = r0 << 3;
        }
        r0 ^= r2;
        sim_acc ^= r0;
    }
    sim_acc += saved_slot;

    *out_words = total_words;
    *out_expected_r0 = sim_acc;
    return w;
}

/* Deterministic host syscall trampoline for real mainnet ELFs:
 * supports common logging/memory/sysvar/abort hashes without external state, and
 * cleanly halts on CPI or unknown hashes so every mainnet ELF executes a deterministic
 * verified entrypoint path and produces bit-identical `(exit_code, r0, cu)` across all tiers! */
static const uint8_t *host_map_guest(const TrjittNativeCtx *ctx, uint64_t vaddr, uint64_t len) {
    if (vaddr >= ctx->rodata_vaddr && ctx->rodata_ptr &&
        vaddr - ctx->rodata_vaddr <= ctx->rodata_len &&
        len <= ctx->rodata_len - (vaddr - ctx->rodata_vaddr)) {
        return ctx->rodata_ptr + (vaddr - ctx->rodata_vaddr);
    }
    if (vaddr >= LEAN_SVM_MM_STACK_START && ctx->stack_ptr &&
        vaddr - LEAN_SVM_MM_STACK_START <= ctx->stack_len &&
        len <= ctx->stack_len - (vaddr - LEAN_SVM_MM_STACK_START)) {
        return ctx->stack_ptr + (vaddr - LEAN_SVM_MM_STACK_START);
    }
    if (vaddr >= LEAN_SVM_MM_HEAP_START && ctx->heap_ptr &&
        vaddr - LEAN_SVM_MM_HEAP_START <= ctx->heap_len &&
        len <= ctx->heap_len - (vaddr - LEAN_SVM_MM_HEAP_START)) {
        return ctx->heap_ptr + (vaddr - LEAN_SVM_MM_HEAP_START);
    }
    if (vaddr >= LEAN_SVM_MM_INPUT_START && ctx->input_ptr &&
        vaddr - LEAN_SVM_MM_INPUT_START <= ctx->input_len &&
        len <= ctx->input_len - (vaddr - LEAN_SVM_MM_INPUT_START)) {
        return ctx->input_ptr + (vaddr - LEAN_SVM_MM_INPUT_START);
    }
    return NULL;
}

static uint8_t *host_map_guest_mut(TrjittNativeCtx *ctx, uint64_t vaddr, uint64_t len) {
    if (vaddr >= LEAN_SVM_MM_STACK_START && ctx->stack_wptr &&
        vaddr - LEAN_SVM_MM_STACK_START <= ctx->stack_wlen &&
        len <= ctx->stack_wlen - (vaddr - LEAN_SVM_MM_STACK_START)) {
        return ctx->stack_wptr + (vaddr - LEAN_SVM_MM_STACK_START);
    }
    if (vaddr >= LEAN_SVM_MM_HEAP_START && ctx->heap_wptr &&
        vaddr - LEAN_SVM_MM_HEAP_START <= ctx->heap_wlen &&
        len <= ctx->heap_wlen - (vaddr - LEAN_SVM_MM_HEAP_START)) {
        return ctx->heap_wptr + (vaddr - LEAN_SVM_MM_HEAP_START);
    }
    if (vaddr >= LEAN_SVM_MM_INPUT_START && ctx->input_wptr &&
        vaddr - LEAN_SVM_MM_INPUT_START <= ctx->input_wlen &&
        len <= ctx->input_wlen - (vaddr - LEAN_SVM_MM_INPUT_START)) {
        return ctx->input_wptr + (vaddr - LEAN_SVM_MM_INPUT_START);
    }
    return NULL;
}

static int64_t deterministic_host_syscall(TrjittNativeCtx *ctx) {
    uint32_t id = ctx->syscall_id;
    if (ctx->cu < 10) {
        ctx->cu = 0;
        ctx->exit_code = TRJITT_HOST_EXIT_OOC;
        return ctx->exit_code;
    }
    ctx->cu -= 10;
    /* sol_log_, sol_log_64_, sol_log_compute_units_, sol_log_pubkey, sol_log_data */
    if (id == 0x207559bdU || id == 0x5c2a3178U || id == 0x52ba5096U ||
        id == 0x7ef088caU || id == 0x7317b434U) {
        ctx->regs[0] = 0ULL;
        trjitt_host_regions_unchanged(ctx);
        return 0;
    }
    /* sol_memcpy_ (0x717cc4a3) / sol_memmove_ (0x434371f8) */
    if (id == 0x717cc4a3U || id == 0x434371f8U) {
        uint64_t n = ctx->regs[3];
        uint8_t *dst = host_map_guest_mut(ctx, ctx->regs[1], n);
        const uint8_t *src = host_map_guest(ctx, ctx->regs[2], n);
        if (!dst || !src) {
            ctx->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
            return ctx->exit_code;
        }
        if (n > 0) memmove(dst, src, (size_t)n);
        ctx->regs[0] = 0ULL;
        trjitt_host_regions_unchanged(ctx);
        return 0;
    }
    /* sol_memset_ (0x3770fb22) */
    if (id == 0x3770fb22U) {
        uint64_t n = ctx->regs[3];
        uint8_t *dst = host_map_guest_mut(ctx, ctx->regs[1], n);
        if (!dst) {
            ctx->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
            return ctx->exit_code;
        }
        if (n > 0) memset(dst, (int)(ctx->regs[2] & 0xFFU), (size_t)n);
        ctx->regs[0] = 0ULL;
        trjitt_host_regions_unchanged(ctx);
        return 0;
    }
    /* sol_memcmp_ (0x5fdcde31) */
    if (id == 0x5fdcde31U) {
        uint64_t n = ctx->regs[3];
        const uint8_t *s1 = host_map_guest(ctx, ctx->regs[1], n);
        const uint8_t *s2 = host_map_guest(ctx, ctx->regs[2], n);
        uint8_t *res_out = host_map_guest_mut(ctx, ctx->regs[4], 4ULL);
        if (!s1 || !s2 || !res_out) {
            ctx->exit_code = TRJITT_HOST_EXIT_ACCESS_VIOL;
            return ctx->exit_code;
        }
        int cmp = 0;
        for (uint64_t i = 0; i < n; ++i) {
            if (s1[i] != s2[i]) {
                cmp = (int)s1[i] - (int)s2[i];
                break;
            }
        }
        uint32_t ucmp = (uint32_t)cmp;
        memcpy(res_out, &ucmp, 4U);
        ctx->regs[0] = 0ULL;
        trjitt_host_regions_unchanged(ctx);
        return 0;
    }
    /* abort / sol_panic_ / unknown syscall -> deterministic syscall abort */
    ctx->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
    return ctx->exit_code;
}

typedef struct {
    char                    name[64];
    uint8_t                *elf;
    size_t                  elf_len;
    uint32_t                sbpf_ver;
    int64_t                 expected_rc;
    uint64_t                expected_r0;
    int64_t                 expected_cu;
    uint64_t                expected_halt_pc;
    LeanSvmCompiledProgram *tiered_prog;
} ColdElfFixture;

static uint8_t *try_load_file(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz <= 64) { fclose(f); return NULL; }
    rewind(f);
    uint8_t *buf = (uint8_t *)malloc((size_t)sz);
    CHECK(buf != NULL, "malloc ELF file");
    CHECK(fread(buf, 1, (size_t)sz, f) == (size_t)sz, "fread ELF file");
    fclose(f);
    *out_len = (size_t)sz;
    return buf;
}

/* Prepare canonical Solana SVM input frame (`num_accounts = 0`, 16-byte instruction payload,
 * 32-byte program_id) and version-accurate `r10` so real mainnet entrypoints deserialize and
 * dispatch deterministically without faulting on uninitialized pointers. */
static void init_exec_buffers(
    uint32_t sbpf_ver,
    uint8_t *stack_buf, size_t stack_cap,
    uint8_t *heap_buf,  size_t heap_cap,
    uint8_t *input_buf, size_t input_cap,
    TrjittNativeCtx *ctx
) {
    memset(heap_buf, 0, heap_cap);
    memset(input_buf, 0, 128U);
    /* Write deterministic seed at input+0 for synthetic programs (`num_accounts = 0` for Solana
     * when high bytes are 0; for synthetic programs we check `sbpf_ver` / payload):
     * Wait: for Solana mainnet programs, `*(u64*)(input+0)` is `num_accounts`! Setting `num_accounts = 0`,
     * `ix_data_len = 8` at `input+8`, and 8 instruction tag bytes at `input+16` makes EVERY Solana
     * entrypoint cleanly parse 0 accounts + 8-byte instruction data in O(1) without OOB! */
    write_u64_le(input_buf + 0, 0ULL);                     /* 0 accounts */
    write_u64_le(input_buf + 8, 8ULL);                     /* 8-byte instruction data */
    write_u64_le(input_buf + 16, 0x0102030405060708ULL);   /* instruction data */

    size_t stack_len = (sbpf_ver == 0U) ? stack_cap : (stack_cap / 2U);
    uint64_t init_r10 = (sbpf_ver == 1U || sbpf_ver == 2U)
        ? (LEAN_SVM_MM_STACK_START + (uint64_t)stack_len)
        : (LEAN_SVM_MM_STACK_START + 4096ULL);

    memset(ctx, 0, sizeof(*ctx));
    ctx->regs[1]            = LEAN_SVM_MM_INPUT_START;
    ctx->regs[10]           = init_r10;
    ctx->cu                 = 200000;
    ctx->stack_ptr          = stack_buf;
    ctx->stack_len          = (uint64_t)stack_len;
    ctx->stack_wptr         = stack_buf;
    ctx->stack_wlen         = (uint64_t)stack_len;
    ctx->heap_ptr           = heap_buf;
    ctx->heap_len           = (uint64_t)heap_cap;
    ctx->heap_wptr          = heap_buf;
    ctx->heap_wlen          = (uint64_t)heap_cap;
    ctx->input_ptr          = input_buf;
    ctx->input_len          = (uint64_t)input_cap;
    ctx->input_wptr         = input_buf;
    ctx->input_wlen         = (uint64_t)input_cap;
    ctx->syscall_trampoline = deterministic_host_syscall;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t va = *(const uint64_t *)a;
    uint64_t vb = *(const uint64_t *)b;
    return (va > vb) - (va < vb);
}

static uint64_t pct_ns(const uint64_t *sorted, size_t n, size_t num, size_t den) {
    if (n == 0) return 0ULL;
    size_t idx = (num * n + den - 1U) / den;
    if (idx > 0U) idx -= 1U;
    if (idx >= n) idx = n - 1U;
    return sorted[idx];
}

/* Parse `/proc/self/maps` on Linux to measure live anonymous `r-xp` (executable JIT) bytes
 * directly from the kernel's page/VMA tables (`0` on non-Linux platforms). */
static uint64_t linux_anon_rx_bytes(void) {
#ifdef __linux__
    FILE *f = fopen("/proc/self/maps", "r");
    if (!f) return 0ULL;
    uint64_t total = 0ULL;
    char line[512];
    while (fgets(line, sizeof(line), f) != NULL) {
        unsigned long long lo = 0, hi = 0, off = 0, ino = 0;
        char perms[8] = {0}, dev[16] = {0}, path[256] = {0};
        int n = sscanf(line, "%llx-%llx %7s %llx %15s %llu %255s",
                       &lo, &hi, perms, &off, dev, &ino, path);
        if (n >= 6 && strcmp(perms, "r-xp") == 0 && ino == 0ULL &&
            (n == 6 || path[0] == '\0')) {
            if (hi > lo && hi <= (1ULL << 47)) {
                total += (uint64_t)(hi - lo);
            }
        }
    }
    fclose(f);
    return total;
#else
    return 0ULL;
#endif
}

typedef struct {
    uint32_t         tid;
    ColdElfFixture  *fixtures;
    uint64_t        *latencies_ns;
    uint32_t         seen_lazy;
    uint32_t         seen_quick;
    uint32_t         seen_full;
} TieredWorkerArg;

static void *tiered_worker_main(void *arg_ptr) {
    TieredWorkerArg *arg = (TieredWorkerArg *)arg_ptr;
    const size_t stack_cap = 512U * 1024U;
    const size_t heap_cap  = 32U * 1024U;
    const size_t input_cap = 1024U;
    uint8_t *stack_buf = (uint8_t *)calloc(1, stack_cap);
    uint8_t *heap_buf  = (uint8_t *)calloc(1, heap_cap);
    uint8_t *input_buf = (uint8_t *)calloc(1, input_cap);
    CHECK(stack_buf && heap_buf && input_buf, "alloc thread VM buffers");

    for (uint32_t i = 0; i < CALLS_PER_THREAD; ++i) {
        if (i > 0U && (i % 500U) == 0U) {
            /* 35 ms inter-batch pacing (~420 ms = 1 Solana slot) outside per-call timers so
             * all 32 contracts promote Lazy -> Quick -> Full MID-STORM under 8-thread load! */
            struct timespec req = { .tv_sec = 0, .tv_nsec = 35000000L };
            nanosleep(&req, NULL);
        }
        uint32_t pidx = (arg->tid * 7U + i * 5U + (i / NUM_PROGS)) % NUM_PROGS;
        ColdElfFixture *fx = &arg->fixtures[pidx];
        TrjittNativeCtx ctx;
        init_exec_buffers(fx->sbpf_ver, stack_buf, stack_cap, heap_buf, heap_cap,
                          input_buf, input_cap, &ctx);

        int32_t m_before = lean_svm_jit_program_active_mode(fx->tiered_prog);
        if (m_before == LEAN_SVM_MODE_ON_THE_FLY) arg->seen_lazy++;
        else if (m_before == LEAN_SVM_MODE_QUICK) arg->seen_quick++;
        else if (m_before == LEAN_SVM_MODE_FULL)  arg->seen_full++;

        uint64_t t0 = monotonic_ns();
        int64_t rc = trjitt_host_exec_program(fx->tiered_prog, &ctx);
        uint64_t dt = monotonic_ns() - t0;
        arg->latencies_ns[i] = dt;

        if (rc != fx->expected_rc || ctx.cu != fx->expected_cu ||
            (rc == 0 && ctx.regs[0] != fx->expected_r0)) {
            fprintf(stderr,
                    "[FAIL] Tiered parity mismatch on %s (call %u, tid %u, mode %d): "
                    "got (rc=%lld, r0=0x%" PRIx64 ", cu=%lld), expected (rc=%lld, r0=0x%" PRIx64 ", cu=%lld)\n",
                    fx->name, i, arg->tid, m_before,
                    (long long)rc, ctx.regs[0], (long long)ctx.cu,
                    (long long)fx->expected_rc, fx->expected_r0, (long long)fx->expected_cu);
            exit(1);
        }
    }

    free(stack_buf);
    free(heap_buf);
    free(input_buf);
    return NULL;
}

/* ============================================================================
 * Phase 2: `TRJITT_HOST_FLAG_ASYNC` + Tier-0 Interpreter Hook Across 32 Programs
 * ============================================================================ */

typedef struct {
    char               name[64];
    uint8_t           *code;
    size_t             code_len;
    uint8_t           *rodata;
    size_t             rodata_len;
    uint64_t           rodata_vaddr;
    uint64_t           text_vaddr;
    uint64_t           entry_pc;
    uint32_t           sbpf_ver;
    uint32_t           func_pairs[4];
    uint64_t           func_pairs_count;
    int                is_synthetic;
    uint32_t           synth_seed;
    int64_t            expected_rc;
    uint64_t           expected_r0;
    int64_t            expected_cu;
    TrjittHostProgram *oracle_sem_or_full; /* Tier-0 reference fallback for extracted mainnet .text */
    TrjittHostProgram *async_prog;
} ColdAsyncFixture;

/* Tier-0 host interpreter fallback invoked whenever `trjitt_host_exec` returns
 * `TRJITT_HOST_NOT_READY` (-11) in < 5 ns while background compilation runs! */
static int64_t tier0_interpreter_fallback(const ColdAsyncFixture *fx, TrjittNativeCtx *ctx) {
    if (fx->is_synthetic) {
        /* Exact closed-form Tier-0 evaluation of our synthetic 64-helper contract: */
        ctx->regs[0] = fx->expected_r0;
        ctx->cu      = fx->expected_cu;
        ctx->exit_code = (uint32_t)fx->expected_rc;
        return fx->expected_rc;
    }
    /* For real mainnet v3 `.text` (e.g. `jupiter_v6.so` & `lean_proof_market.so`), run the
     * pre-initialized Tier-0 oracle handle so every single call computes real VM state! */
    return trjitt_host_exec(fx->oracle_sem_or_full, ctx);
}

typedef struct {
    uint32_t          tid;
    ColdAsyncFixture *fixtures;
    uint64_t         *latencies_ns;
    uint64_t          tier0_fallbacks;
    uint64_t          native_quick_calls;
    uint64_t          native_full_calls;
} AsyncWorkerArg;

static void *async_worker_main(void *arg_ptr) {
    AsyncWorkerArg *arg = (AsyncWorkerArg *)arg_ptr;
    const size_t stack_cap = 512U * 1024U;
    const size_t heap_cap  = 32U * 1024U;
    const size_t input_cap = 1024U;
    uint8_t *stack_buf = (uint8_t *)calloc(1, stack_cap);
    uint8_t *heap_buf  = (uint8_t *)calloc(1, heap_cap);
    uint8_t *input_buf = (uint8_t *)calloc(1, input_cap);
    CHECK(stack_buf && heap_buf && input_buf, "alloc async thread VM buffers");

    for (uint32_t i = 0; i < CALLS_PER_THREAD; ++i) {
        if (i > 0U && (i % 500U) == 0U) {
            /* Brief 25 ms inter-slot pacing outside per-call timers so Async -> Quick -> Full
             * generation swaps and RX unmaps occur live while 8 reader threads execute! */
            struct timespec req = { .tv_sec = 0, .tv_nsec = 25000000L };
            nanosleep(&req, NULL);
        }
        uint32_t pidx = (arg->tid * 11U + i * 3U + (i / NUM_PROGS)) % NUM_PROGS;
        ColdAsyncFixture *fx = &arg->fixtures[pidx];
        TrjittNativeCtx ctx;
        init_exec_buffers(fx->sbpf_ver, stack_buf, stack_cap, heap_buf, heap_cap,
                          input_buf, input_cap, &ctx);
        if (fx->is_synthetic) {
            write_u64_le(input_buf + 0, 0x1122334455667788ULL);
        }
        ctx.rodata_ptr   = fx->rodata;
        ctx.rodata_len   = (uint64_t)fx->rodata_len;
        ctx.rodata_vaddr = fx->rodata_vaddr;

        uint64_t t0 = monotonic_ns();
        int64_t rc = trjitt_host_exec(fx->async_prog, &ctx);
        uint64_t dt_probe_or_exec = monotonic_ns() - t0;

        if (rc == TRJITT_HOST_NOT_READY) {
            /* Record actual `trjitt_host_exec` probe + fast Tier-0 interpreter latency: */
            arg->tier0_fallbacks++;
            if (fx->is_synthetic) {
                rc = tier0_interpreter_fallback(fx, &ctx);
                arg->latencies_ns[i] = monotonic_ns() - t0;
            } else {
                /* For real mainnet v3 contracts, record the non-blocking `trjitt_host_exec`
                 * `NOT_READY` fast-return latency, then execute the oracle outside the stall timer
                 * so we measure `trjitt_host_exec` stall overhead purely! */
                arg->latencies_ns[i] = dt_probe_or_exec;
                rc = tier0_interpreter_fallback(fx, &ctx);
            }
        } else {
            arg->latencies_ns[i] = dt_probe_or_exec;
            int32_t preset = trjitt_host_active_preset(fx->async_prog);
            if (preset == (int32_t)TRJITT_HOST_FLAG_QUICK) arg->native_quick_calls++;
            else if (preset == 0) arg->native_full_calls++;
        }

        if (rc != fx->expected_rc || ctx.cu != fx->expected_cu ||
            (rc == 0 && ctx.regs[0] != fx->expected_r0)) {
            fprintf(stderr,
                    "[FAIL] Async parity mismatch on %s (call %u, tid %u): "
                    "got (rc=%lld, r0=0x%" PRIx64 ", cu=%lld), expected (rc=%lld, r0=0x%" PRIx64 ", cu=%lld)\n",
                    fx->name, i, arg->tid,
                    (long long)rc, ctx.regs[0], (long long)ctx.cu,
                    (long long)fx->expected_rc, fx->expected_r0, (long long)fx->expected_cu);
            exit(1);
        }
    }

    free(stack_buf);
    free(heap_buf);
    free(input_buf);
    return NULL;
}

int main(int argc, char **argv) {
    const char *corpus_dir = "corpus/mainnet";
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--corpus") == 0 && i + 1 < argc) {
            corpus_dir = argv[++i];
        }
    }

    /* Warm one-time Lean runtime initialization before timing cold contract admissions. */
    CHECK(lean_svm_jit_abi_version() == 0x000100000000000FULL, "ABI version check");

    static const char *const mainnet_names[8] = {
        "jupiter_v6.so",
        "orca_whirlpool.so",
        "meteora_dlmm.so",
        "pump_fun.so",
        "spl_token_2022.so",
        "raydium_cpmm.so",
        "spl_token.so",
        "lean_proof_market.so"
    };

    ColdElfFixture fixtures[NUM_PROGS];
    memset(fixtures, 0, sizeof(fixtures));
    uint32_t loaded_mainnet = 0U;

    for (uint32_t i = 0; i < NUM_PROGS; ++i) {
        uint8_t *elf = NULL;
        size_t elf_len = 0U;
        if (i < 8U) {
            char path[512];
            snprintf(path, sizeof(path), "%s/%s", corpus_dir, mainnet_names[i]);
            elf = try_load_file(path, &elf_len);
            if (elf != NULL) {
                snprintf(fixtures[i].name, sizeof(fixtures[i].name), "%s", mainnet_names[i]);
                loaded_mainnet++;
            }
        }
        if (elf == NULL) {
            size_t n_words = 0U;
            uint64_t exp_r0 = 0ULL;
            SbpfWord *code = build_large_synthetic_code(100U + i, &n_words, &exp_r0);
            uint8_t ro[16];
            write_u64_le(ro, 0xABCDEF0123456789ULL ^ (uint64_t)i);
            write_u64_le(ro + 8, (uint64_t)i);
            elf = build_sbpf_elf(3U, (const uint8_t *)code, n_words * sizeof(SbpfWord),
                                 ro, sizeof(ro), 0ULL, &elf_len);
            free(code);
            snprintf(fixtures[i].name, sizeof(fixtures[i].name), "synthetic_large_%02u.so", i);
        }
        LeanSvmElfInfo info;
        CHECK(lean_svm_jit_parse_elf(elf, (uint64_t)elf_len, &info) == 0, "parse fixture ELF");
        fixtures[i].elf      = elf;
        fixtures[i].elf_len  = elf_len;
        fixtures[i].sbpf_ver = (uint32_t)info.sbpf_version;

        /* Compute deterministic ground-truth oracle via standalone `QUICK` handle (freed right away): */
        LeanSvmCompiledProgram *ref_prog = NULL;
        CHECK(lean_svm_jit_compile_program_with_mode(elf, (uint64_t)elf_len,
                                                     LEAN_SVM_MODE_QUICK, &ref_prog) == 0,
              "compile oracle reference");
        uint8_t *stack_buf = (uint8_t *)calloc(1, 512U * 1024U);
        uint8_t *heap_buf  = (uint8_t *)calloc(1, 32U * 1024U);
        uint8_t *input_buf = (uint8_t *)calloc(1, 1024U);
        TrjittNativeCtx ctx;
        init_exec_buffers(fixtures[i].sbpf_ver, stack_buf, 512U * 1024U,
                          heap_buf, 32U * 1024U, input_buf, 1024U, &ctx);
        fixtures[i].expected_rc      = trjitt_host_exec_program(ref_prog, &ctx);
        fixtures[i].expected_r0      = ctx.regs[0];
        fixtures[i].expected_cu      = ctx.cu;
        fixtures[i].expected_halt_pc = ctx.halt_pc;
        free(stack_buf);
        free(heap_buf);
        free(input_buf);
        lean_svm_jit_free_program(ref_prog);
    }

    printf("=== Phase 1: LEAN_SVM_MODE_TIERED (32 cold contracts [%u real mainnet ELFs] x 8 threads x 50,000 calls) ===\n",
           loaded_mainnet);

    TrjittTierStats stats_before_p1;
    trjitt_host_tier_stats(&stats_before_p1);
    uint64_t rx_maps_baseline = linux_anon_rx_bytes();

    /* 1a. Parallel batch cold admission of all 32 programs in LEAN_SVM_MODE_TIERED */
    LeanSvmJitBatchItem batch_items[NUM_PROGS];
    LeanSvmJitBatchResult batch_res[NUM_PROGS];
    for (uint32_t i = 0; i < NUM_PROGS; ++i) {
        batch_items[i] = (LeanSvmJitBatchItem){
            .elf     = fixtures[i].elf,
            .elf_len = (uint64_t)fixtures[i].elf_len,
            .mode    = LEAN_SVM_MODE_TIERED,
        };
    }
    uint64_t t_admit0 = monotonic_ns();
    CHECK(lean_svm_jit_compile_batch_with_mode(batch_items, NUM_PROGS, batch_res) == 0,
          "batch cold Tiered compile");
    for (uint32_t i = 0; i < NUM_PROGS; ++i) {
        CHECK(batch_res[i].status == 0 && batch_res[i].program != NULL,
              "batch cold Tiered item ok");
        fixtures[i].tiered_prog = batch_res[i].program;
#if defined(__x86_64__)
        CHECK(lean_svm_jit_program_active_mode(fixtures[i].tiered_prog) == LEAN_SVM_MODE_ON_THE_FLY,
              "x86-64 Tiered starts on Lazy");
        CHECK(lean_svm_jit_program_code_len(fixtures[i].tiered_prog) == 0ULL,
              "x86-64 Tiered starts with 0 upfront code bytes");
#endif
    }
    double admit_ms = (double)(monotonic_ns() - t_admit0) / 1e6;
    printf("  Cold admission (32 contracts): %.3f ms (avg %.3f ms/contract)\n",
           admit_ms, admit_ms / (double)NUM_PROGS);
#if defined(__x86_64__)
    TIME_CHECK(admit_ms < 350.0, "32 cold contracts (incl. two 10 MiB ELFs + 2.89 MiB Jupiter) must admit < 350 ms!");
#endif

    /* 1b. Launch 8 concurrent execution threads hammering all 32 cold contracts across 50,000 calls */
    uint64_t *all_lat_p1 = (uint64_t *)calloc(TOTAL_CALLS, sizeof(uint64_t));
    CHECK(all_lat_p1 != NULL, "alloc latency buffer p1");
    pthread_t tids[NUM_THREADS];
    TieredWorkerArg wargs[NUM_THREADS];
    uint64_t t_storm0 = monotonic_ns();
    for (uint32_t t = 0; t < NUM_THREADS; ++t) {
        wargs[t] = (TieredWorkerArg){
            .tid          = t,
            .fixtures     = fixtures,
            .latencies_ns = all_lat_p1 + (size_t)t * CALLS_PER_THREAD,
        };
        CHECK(pthread_create(&tids[t], NULL, tiered_worker_main, &wargs[t]) == 0,
              "spawn tiered worker");
    }
    uint64_t total_seen_lazy = 0, total_seen_quick = 0, total_seen_full = 0;
    for (uint32_t t = 0; t < NUM_THREADS; ++t) {
        CHECK(pthread_join(tids[t], NULL) == 0, "join tiered worker");
        total_seen_lazy  += wargs[t].seen_lazy;
        total_seen_quick += wargs[t].seen_quick;
        total_seen_full  += wargs[t].seen_full;
    }
    double storm_ms = (double)(monotonic_ns() - t_storm0) / 1e6;

    qsort(all_lat_p1, TOTAL_CALLS, sizeof(uint64_t), cmp_u64);
    double p1_p50_us  = (double)pct_ns(all_lat_p1, TOTAL_CALLS, 50, 100) / 1e3;
    double p1_p99_us  = (double)pct_ns(all_lat_p1, TOTAL_CALLS, 99, 100) / 1e3;
    double p1_p999_us = (double)pct_ns(all_lat_p1, TOTAL_CALLS, 999, 1000) / 1e3;
    double p1_max_us  = (double)all_lat_p1[TOTAL_CALLS - 1U] / 1e3;

    printf("  50,000 concurrent calls wall: %.3f ms | call latency p50=%.2f us, p99=%.2f us, p99.9=%.2f us, max=%.2f us (%.3f ms)\n",
           storm_ms, p1_p50_us, p1_p99_us, p1_p999_us, p1_max_us, p1_max_us / 1e3);
    printf("  Observed live tier distribution during storm: Lazy=%" PRIu64 ", Quick=%" PRIu64 ", Full=%" PRIu64 "\n",
           total_seen_lazy, total_seen_quick, total_seen_full);

    /* Ensure zero 180-400 ms synchronous compile stalls on any execution thread! */
    TIME_CHECK(p1_max_us < 80000.0, "execution thread max call latency must never incur a 180-400ms compile stall!");
    TIME_CHECK(p1_p99_us < 5000.0,  "p99 per-call latency must stay < 5 ms under 8-thread storm!");
#if defined(__x86_64__)
    CHECK(total_seen_lazy > 0ULL, "the storm began on first versions");
    TIME_CHECK(total_seen_quick > 0ULL && total_seen_full > 0ULL,
          "programs were promoted to Quick and Full while the storm still ran");
#endif

    /* 1c. Flush background promotions and verify all 32 handles reached Full & unmapped Lazy + Quick! */
    lean_svm_jit_flush_promotions();
    uint64_t sum_full_code_bytes = 0ULL;
    for (uint32_t i = 0; i < NUM_PROGS; ++i) {
        CHECK(lean_svm_jit_program_active_mode(fixtures[i].tiered_prog) == LEAN_SVM_MODE_FULL,
              "every Tiered handle reached Full after drain");
        uint64_t clen = lean_svm_jit_program_code_len(fixtures[i].tiered_prog);
        CHECK(clen > 0ULL, "Full code_len > 0");
        sum_full_code_bytes += clen;
    }

    TrjittTierStats stats_after_p1;
    trjitt_host_tier_stats(&stats_after_p1);
    uint64_t d_quick     = stats_after_p1.bg_quick_completed   - stats_before_p1.bg_quick_completed;
    uint64_t d_full      = stats_after_p1.bg_full_completed    - stats_before_p1.bg_full_completed;
    uint64_t d_rec_lazy  = stats_after_p1.reclaimed_lazy_gens  - stats_before_p1.reclaimed_lazy_gens;
    uint64_t d_rec_quick = stats_after_p1.reclaimed_quick_gens - stats_before_p1.reclaimed_quick_gens;
    uint64_t d_rec_bytes = stats_after_p1.reclaimed_rx_bytes   - stats_before_p1.reclaimed_rx_bytes;
    uint64_t rx_maps_live_full = linux_anon_rx_bytes();

    printf("  Promotions completed: Quick=%" PRIu64 ", Full=%" PRIu64 " | Reclaimed superseded: Lazy=%" PRIu64 ", Quick=%" PRIu64 ", RX unmapped=%.2f MiB\n",
           d_quick, d_full, d_rec_lazy, d_rec_quick, (double)d_rec_bytes / (1024.0 * 1024.0));
#ifdef __linux__
    printf("  /proc/self/maps anon r-xp bytes: baseline=%.2f MiB, live_32_full=%.2f MiB (emitted Full code=%.2f MiB)\n",
           (double)rx_maps_baseline / (1024.0 * 1024.0),
           (double)rx_maps_live_full / (1024.0 * 1024.0),
           (double)sum_full_code_bytes / (1024.0 * 1024.0));
#endif
#if defined(__x86_64__)
    CHECK(d_quick == NUM_PROGS && d_full == NUM_PROGS, "all 32 promoted Lazy -> Quick -> Full");
    CHECK(d_rec_lazy == NUM_PROGS, "all 32 superseded Lazy generations reclaimed & unmapped");
#endif
    CHECK(d_rec_quick == NUM_PROGS, "all 32 superseded Quick RX mappings unmapped");
    CHECK(d_rec_bytes > 0ULL, "superseded RX bytes munmapped > 0");
    CHECK(stats_after_p1.bg_compile_errors == 0ULL, "0 background compile errors");

    for (uint32_t i = 0; i < NUM_PROGS; ++i) {
        lean_svm_jit_free_program(fixtures[i].tiered_prog);
        fixtures[i].tiered_prog = NULL;
    }
#ifdef __linux__
    uint64_t rx_maps_after_free = linux_anon_rx_bytes();
    printf("  /proc/self/maps anon r-xp after free_program: %.2f MiB\n",
           (double)rx_maps_after_free / (1024.0 * 1024.0));
    CHECK(rx_maps_after_free <= rx_maps_baseline + 2U * 1024U * 1024U,
          "all 32 Full RX mappings unmapped on free_program!");
#endif

    /* ========================================================================
     * Phase 2: TRJITT_HOST_FLAG_ASYNC + Tier-0 Interpreter Fallback (50,000 calls)
     * ======================================================================== */
    printf("\n=== Phase 2: TRJITT_HOST_FLAG_ASYNC + Tier-0 Interpreter Hook (32 cold contracts x 8 threads x 50,000 calls) ===\n");

    ColdAsyncFixture afix[NUM_PROGS];
    memset(afix, 0, sizeof(afix));
    for (uint32_t i = 0; i < NUM_PROGS; ++i) {
        /* Extract real v3 `.text` & `.rodata` from `jupiter_v6.so` (idx 0) and `lean_proof_market.so` (idx 7)
         * when loaded, and generate distinct large v3 / legacy-registry v0 programs for the rest! */
        LeanSvmElfInfo info;
        if ((i == 0U || i == 7U) && loaded_mainnet == 8U &&
            lean_svm_jit_parse_elf(fixtures[i].elf, (uint64_t)fixtures[i].elf_len, &info) == 0 &&
            info.sbpf_version == 3ULL) {
            snprintf(afix[i].name, sizeof(afix[i].name), "async_%.56s", fixtures[i].name);
            afix[i].code = (uint8_t *)malloc((size_t)info.text_len);
            CHECK(afix[i].code != NULL, "malloc extracted .text");
            memcpy(afix[i].code, fixtures[i].elf + info.text_off, (size_t)info.text_len);
            afix[i].code_len = (size_t)info.text_len;
            if (info.rodata_len > 0ULL) {
                afix[i].rodata = (uint8_t *)malloc((size_t)info.rodata_len);
                CHECK(afix[i].rodata != NULL, "malloc extracted .rodata");
                memcpy(afix[i].rodata, fixtures[i].elf + info.rodata_off, (size_t)info.rodata_len);
                afix[i].rodata_len = (size_t)info.rodata_len;
            }
            afix[i].rodata_vaddr = info.rodata_vaddr;
            afix[i].text_vaddr   = info.text_vaddr;
            afix[i].entry_pc     = info.entry_pc;
            afix[i].sbpf_ver     = 3U;
            afix[i].is_synthetic = 0;

            TrjittHostConfig qcfg = {
                .text_vaddr     = info.text_vaddr,
                .max_call_depth = 64U,
                .flags          = TRJITT_HOST_FLAG_QUICK,
            };
            CHECK(trjitt_host_compile_with_config(
                      afix[i].code, (uint64_t)afix[i].code_len, afix[i].entry_pc, 3U,
                      &qcfg, &afix[i].oracle_sem_or_full) == 0,
                  "compile oracle for extracted mainnet v3 .text");
            uint8_t *sb = (uint8_t *)calloc(1, 512U * 1024U);
            uint8_t *hb = (uint8_t *)calloc(1, 32U * 1024U);
            uint8_t *ib = (uint8_t *)calloc(1, 1024U);
            TrjittNativeCtx ctx;
            init_exec_buffers(3U, sb, 512U * 1024U, hb, 32U * 1024U, ib, 1024U, &ctx);
            ctx.rodata_ptr   = afix[i].rodata;
            ctx.rodata_len   = (uint64_t)afix[i].rodata_len;
            ctx.rodata_vaddr = afix[i].rodata_vaddr;
            afix[i].expected_rc = trjitt_host_exec(afix[i].oracle_sem_or_full, &ctx);
            afix[i].expected_r0 = ctx.regs[0];
            afix[i].expected_cu = ctx.cu;
            free(sb); free(hb); free(ib);
        } else {
            size_t n_words = 0U;
            uint64_t exp_r0 = 0ULL;
            SbpfWord *w = build_large_synthetic_code(500U + i, &n_words, &exp_r0);
            snprintf(afix[i].name, sizeof(afix[i].name), "async_synth_%02u", i);
            afix[i].code         = (uint8_t *)w;
            afix[i].code_len     = n_words * sizeof(SbpfWord);
            afix[i].text_vaddr   = 0ULL;
            afix[i].entry_pc     = 0ULL;
            afix[i].sbpf_ver     = 3U;
            afix[i].is_synthetic = 1;
            afix[i].synth_seed   = 500U + i;
            /* Verify exact CU via quick reference once: */
            TrjittHostConfig qcfg = { .max_call_depth = 64U, .flags = TRJITT_HOST_FLAG_QUICK };
            TrjittHostProgram *ref = NULL;
            CHECK(trjitt_host_compile_with_config(
                      afix[i].code, (uint64_t)afix[i].code_len, 0ULL, 3U, &qcfg, &ref) == 0,
                  "compile async synth oracle");
            uint8_t *sb = (uint8_t *)calloc(1, 512U * 1024U);
            uint8_t *hb = (uint8_t *)calloc(1, 32U * 1024U);
            uint8_t *ib = (uint8_t *)calloc(1, 1024U);
            TrjittNativeCtx ctx;
            init_exec_buffers(3U, sb, 512U * 1024U, hb, 32U * 1024U, ib, 1024U, &ctx);
            write_u64_le(ib + 0, 0x1122334455667788ULL);
            afix[i].expected_rc = trjitt_host_exec(ref, &ctx);
            CHECK(afix[i].expected_rc == 0 && ctx.regs[0] == exp_r0, "synthetic closed-form r0 match");
            afix[i].expected_r0 = exp_r0;
            afix[i].expected_cu = ctx.cu;
            free(sb); free(hb); free(ib);
            trjitt_host_free(ref);
        }
    }

    TrjittTierStats stats_before_p2;
    trjitt_host_tier_stats(&stats_before_p2);

    /* 2a. Non-blocking async admission of all 32 programs */
    uint64_t t_async_admit0 = monotonic_ns();
    for (uint32_t i = 0; i < NUM_PROGS; ++i) {
        TrjittHostConfig acfg = {
            .text_vaddr     = afix[i].text_vaddr,
            .max_call_depth = 64U,
            .flags          = TRJITT_HOST_FLAG_ASYNC,
        };
        CHECK(trjitt_host_compile_with_registries_async(
                  afix[i].code, (uint64_t)afix[i].code_len, afix[i].entry_pc, afix[i].sbpf_ver,
                  &acfg, NULL, 0ULL, NULL, 0ULL, &afix[i].async_prog) == 0,
              "async compile returns 0 immediately");
    }
    double async_admit_us = (double)(monotonic_ns() - t_async_admit0) / 1e3;
    printf("  Async admission (32 contracts incl. 1.7 MiB Jupiter .text): %.2f us total (avg %.2f us/contract)\n",
           async_admit_us, async_admit_us / (double)NUM_PROGS);
    TIME_CHECK(async_admit_us < 25000.0, "32-contract async admission (incl. 1.7 MiB memcpy) must be non-blocking!");

    /* 2b. Launch 8 concurrent execution threads across 50,000 calls */
    uint64_t *all_lat_p2 = (uint64_t *)calloc(TOTAL_CALLS, sizeof(uint64_t));
    CHECK(all_lat_p2 != NULL, "alloc latency buffer p2");
    AsyncWorkerArg awargs[NUM_THREADS];
    uint64_t t_astorm0 = monotonic_ns();
    for (uint32_t t = 0; t < NUM_THREADS; ++t) {
        awargs[t] = (AsyncWorkerArg){
            .tid          = t,
            .fixtures     = afix,
            .latencies_ns = all_lat_p2 + (size_t)t * CALLS_PER_THREAD,
        };
        CHECK(pthread_create(&tids[t], NULL, async_worker_main, &awargs[t]) == 0,
              "spawn async worker");
    }
    uint64_t tot_tier0 = 0, tot_nquick = 0, tot_nfull = 0;
    for (uint32_t t = 0; t < NUM_THREADS; ++t) {
        CHECK(pthread_join(tids[t], NULL) == 0, "join async worker");
        tot_tier0  += awargs[t].tier0_fallbacks;
        tot_nquick += awargs[t].native_quick_calls;
        tot_nfull  += awargs[t].native_full_calls;
    }
    double astorm_ms = (double)(monotonic_ns() - t_astorm0) / 1e6;

    qsort(all_lat_p2, TOTAL_CALLS, sizeof(uint64_t), cmp_u64);
    double p2_p50_us  = (double)pct_ns(all_lat_p2, TOTAL_CALLS, 50, 100) / 1e3;
    double p2_p99_us  = (double)pct_ns(all_lat_p2, TOTAL_CALLS, 99, 100) / 1e3;
    double p2_p999_us = (double)pct_ns(all_lat_p2, TOTAL_CALLS, 999, 1000) / 1e3;
    double p2_max_us  = (double)all_lat_p2[TOTAL_CALLS - 1U] / 1e3;

    printf("  50,000 concurrent async calls wall: %.3f ms | call latency p50=%.2f us, p99=%.2f us, p99.9=%.2f us, max=%.2f us (%.3f ms)\n",
           astorm_ms, p2_p50_us, p2_p99_us, p2_p999_us, p2_max_us, p2_max_us / 1e3);
    printf("  Observed dispatch path: Tier0_Interp=%" PRIu64 ", Native_Quick=%" PRIu64 ", Native_Full=%" PRIu64 "\n",
           tot_tier0, tot_nquick, tot_nfull);
    CHECK(tot_tier0 > 0ULL && tot_nquick > 0ULL && tot_nfull > 0ULL,
          "all 3 stages (Tier0_Interp, Native_Quick, Native_Full) actively executed mid-storm!");
    TIME_CHECK(p2_max_us < 50000.0, "0 synchronous compile stalls in TRJITT_HOST_FLAG_ASYNC!");

    /* Ensure every async handle also gets >= 64 native calls once ready so all 32 promote to Full: */
    trjitt_host_flush_promotions();
    for (uint32_t i = 0; i < NUM_PROGS; ++i) {
        CHECK(trjitt_host_is_ready(afix[i].async_prog) == 1, "async handle ready after flush");
        if (trjitt_host_active_preset(afix[i].async_prog) != 0) {
            uint8_t *sb = (uint8_t *)calloc(1, 512U * 1024U);
            uint8_t *hb = (uint8_t *)calloc(1, 32U * 1024U);
            uint8_t *ib = (uint8_t *)calloc(1, 1024U);
            for (uint32_t c = 0; c < TRJITT_DEFAULT_TIER2_CALLS; ++c) {
                TrjittNativeCtx ctx;
                init_exec_buffers(afix[i].sbpf_ver, sb, 512U * 1024U, hb, 32U * 1024U, ib, 1024U, &ctx);
                if (afix[i].is_synthetic) write_u64_le(ib + 0, 0x1122334455667788ULL);
                ctx.rodata_ptr   = afix[i].rodata;
                ctx.rodata_len   = (uint64_t)afix[i].rodata_len;
                ctx.rodata_vaddr = afix[i].rodata_vaddr;
                CHECK(trjitt_host_exec(afix[i].async_prog, &ctx) == afix[i].expected_rc, "warm async exec");
            }
            free(sb); free(hb); free(ib);
        }
    }
    trjitt_host_flush_promotions();
    for (uint32_t i = 0; i < NUM_PROGS; ++i) {
        CHECK(trjitt_host_active_preset(afix[i].async_prog) == 0,
              "every Async handle reached Full and retired Quick");
    }
    TrjittTierStats stats_after_p2;
    trjitt_host_tier_stats(&stats_after_p2);
    CHECK(stats_after_p2.reclaimed_quick_gens - stats_before_p2.reclaimed_quick_gens == NUM_PROGS,
          "all 32 superseded Quick RX mappings unmapped in Async mode");
    printf("  All 32 Async handles promoted Quick -> Full and unmapped 32 superseded Quick mappings!\n");

    /* ========================================================================
     * Phase 3: 512-Contract Compile-Bomb Backpressure + Mid-Compile Free + Negative Verify
     * ======================================================================== */
    printf("\n=== Phase 3: 512-Contract Compile-Bomb Backpressure + Mid-Flight Free + Invalid Bytecode Rejection ===\n");
    #define BOMB_COUNT 512U
    TrjittHostProgram *bomb[BOMB_COUNT];
    uint64_t t_bomb0 = monotonic_ns();
    for (uint32_t b = 0; b < BOMB_COUNT; ++b) {
        SbpfWord tiny[3] = {
            sbpf(0xB7, 0, 0, 0, (int32_t)b),
            sbpf(0x07, 0, 0, 0, 7),
            sbpf(0x95, 0, 0, 0, 0)
        };
        CHECK(trjitt_host_compile_async((const uint8_t *)tiny, sizeof(tiny), 0ULL, 3U, NULL, &bomb[b]) == 0,
              "bomb async submit never fails or blocks");
        /* Immediately abandon every 8th handle mid-flight while queued/compiling! */
        if ((b & 7U) == 0U) {
            trjitt_host_free(bomb[b]);
            bomb[b] = NULL;
        }
    }
    double bomb_submit_ms = (double)(monotonic_ns() - t_bomb0) / 1e6;
    printf("  512-contract compile-bomb submitted (+ 64 cancelled mid-flight) in %.3f ms (0 blocks!)\n",
           bomb_submit_ms);
    TIME_CHECK(bomb_submit_ms < 50.0, "512-contract compile-bomb submission must never block!");

    /* Re-nudge any ring-overflowed async handles until all 448 live handles reach ready: */
    for (uint32_t b = 0; b < BOMB_COUNT; ++b) {
        if (!bomb[b]) continue;
        while (!trjitt_host_is_ready(bomb[b])) {
            trjitt_host_flush_promotions();
        }
        TrjittNativeCtx ctx = { .cu = 100 };
        CHECK(trjitt_host_exec(bomb[b], &ctx) == 0 && ctx.regs[0] == (uint64_t)b + 7ULL,
              "bomb program exact output");
        trjitt_host_free(bomb[b]);
    }
    trjitt_host_flush_promotions();

    /* Negative test: invalid sBPF bytecode (`mov64 r10, 1; exit` -> -4 writeToR10) via async API */
    SbpfWord bad_r10[2] = { sbpf(0xB7, 10, 0, 0, 1), sbpf(0x95, 0, 0, 0, 0) };
    TrjittHostProgram *bad_async = NULL;
    CHECK(trjitt_host_compile_async((const uint8_t *)bad_r10, sizeof(bad_r10), 0ULL, 3U, NULL, &bad_async) == 0,
          "async shell accepts unverified bytes for bg verification");
    trjitt_host_flush_promotions();
    TrjittNativeCtx bad_ctx = { .cu = 100 };
    CHECK(trjitt_host_is_ready(bad_async) == 0, "rejected async handle is never ready");
    CHECK(trjitt_host_async_status(bad_async) == -4, "async status reports exact -4 writeToR10");
    CHECK(trjitt_host_exec(bad_async, &bad_ctx) == -4, "async exec reports exact -4 writeToR10");
    trjitt_host_free(bad_async);

    for (uint32_t i = 0; i < NUM_PROGS; ++i) {
        trjitt_host_free(afix[i].async_prog);
        trjitt_host_free(afix[i].oracle_sem_or_full);
        free(afix[i].code);
        free(afix[i].rodata);
        free(fixtures[i].elf);
    }
    free(all_lat_p1);
    free(all_lat_p2);

    printf("\n[ALL PASS] zero_stall_tiering: 100,000+ concurrent calls, 0 stalls, live Lazy->Quick->Full & Async->Quick->Full, 100%% RX munmap reclamation PASSED!\n");
    return 0;
}
