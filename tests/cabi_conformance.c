/*
 * cabi_conformance.c
 * End-to-end conformance and warm-arena latency test covering all 10
 * `include/lean_svm_jit.h` C ABI entrypoints (both linked and via `dlopen`).
 */
#include "lean_svm_jit.h"
#include "trjitt_host.h"

#include <dlfcn.h>
#include <inttypes.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

/* Verify exact ABI struct sizes and offsets at compile time */
_Static_assert(sizeof(LeanSvmJitContext) == 0xCC0, "LeanSvmJitContext must be 0xCC0 bytes");
_Static_assert(sizeof(LeanSvmElfInfo) == 0x40, "LeanSvmElfInfo must be 0x40 bytes");
_Static_assert(offsetof(LeanSvmJitContext, cu_remaining) == 0x58, "cu_remaining offset");
_Static_assert(offsetof(LeanSvmJitContext, exit_code) == 0x60, "exit_code offset");
_Static_assert(offsetof(LeanSvmJitContext, syscall_id) == 0x64, "syscall_id offset");
_Static_assert(offsetof(LeanSvmJitContext, next_pc) == 0x68, "next_pc offset");
_Static_assert(offsetof(LeanSvmJitContext, rodata_ptr) == 0x78, "rodata_ptr offset");
_Static_assert(offsetof(LeanSvmJitContext, syscall_trampoline) == 0xB8, "syscall_trampoline offset");
_Static_assert(offsetof(LeanSvmJitContext, call_frames) == 0xC0, "call_frames offset");

#define CHECK(cond, msg)                                                              \
    do {                                                                              \
        if (!(cond)) {                                                                \
            fprintf(stderr, "[FAIL] %s:%d: %s\n", __FILE__, __LINE__, (msg));         \
            exit(1);                                                                  \
        }                                                                             \
    } while (0)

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
    int has_ro = (rodata != NULL && rodata_len > 0);
    uint16_t phnum = has_ro ? 2U : 1U;
    size_t hdr_len = 64U + (size_t)phnum * 56U;
    size_t ro_padded = (rodata_len + 7U) & ~(size_t)7U;
    size_t total = hdr_len + (has_ro ? ro_padded : 0U) + code_len;

    uint8_t *elf = (uint8_t *)calloc(1, total);
    CHECK(elf != NULL, "calloc ELF buffer");

    elf[0] = 0x7f; elf[1] = 'E'; elf[2] = 'L'; elf[3] = 'F';
    elf[4] = 2; /* ELFCLASS64 */
    elf[5] = 1; /* ELFDATA2LSB */
    elf[6] = 1; /* EV_CURRENT */
    write_u16_le(elf + 16, 3U); /* ET_DYN */
    write_u16_le(elf + 18, (sbpf_ver == 0U) ? 247U : 263U); /* EM_BPF / EM_SBPF */
    write_u32_le(elf + 20, 1U);
    write_u64_le(elf + 24, 0x100000000ULL + entry_pc * 8ULL);
    write_u64_le(elf + 32, 64ULL); /* e_phoff */
    write_u32_le(elf + 48, sbpf_ver); /* e_flags */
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
        write_u32_le(elf + po + 0, 1U); /* PT_LOAD */
        write_u32_le(elf + po + 4, 4U); /* PF_R */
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
    write_u32_le(elf + po + 0, 1U); /* PT_LOAD */
    write_u32_le(elf + po + 4, 5U); /* PF_R | PF_X */
    write_u64_le(elf + po + 8, (uint64_t)text_off);
    write_u64_le(elf + po + 16, 0x100000000ULL);
    write_u64_le(elf + po + 32, (uint64_t)code_len);
    write_u64_le(elf + po + 40, (uint64_t)code_len);
    write_u64_le(elf + po + 48, 8ULL);

    *out_len = total;
    return elf;
}

/* Custom user syscall callback verifying `ctx->syscall_trampoline` override */
static uint32_t g_custom_syscall_seen_id = 0;
static int64_t custom_syscall_cb(LeanSvmJitContext *ctx) {
    g_custom_syscall_seen_id = ctx->syscall_id;
    if (ctx->syscall_id == 0x12345678U) {
        if (ctx->cu_remaining < 50ULL) {
            ctx->exit_code = LEAN_SVM_EXIT_OOC;
            return LEAN_SVM_EXIT_OOC;
        }
        ctx->cu_remaining -= 50ULL;
        ctx->regs[0] = ctx->regs[1] * 3ULL + ctx->regs[2] + 7ULL;
        ctx->exit_code = LEAN_SVM_EXIT_OK;
        return 0;
    }
    ctx->exit_code = LEAN_SVM_EXIT_SYSCALL;
    return LEAN_SVM_EXIT_SYSCALL;
}

static void test_abi_version_parse_and_verify(void) {
    /* 1. lean_svm_jit_abi_version */
    uint64_t ver = lean_svm_jit_abi_version();
    CHECK(ver == 0x000100000000000FULL, "ABI version must be 0x000100000000000F");
    printf("[cabi 1/10] lean_svm_jit_abi_version = 0x%016" PRIx64 " PASS\n", ver);

    /* 2. lean_svm_jit_parse_elf */
    SbpfWord simple[2] = {
        sbpf(0xB7, 0, 0, 0, 42),
        sbpf(0x95, 0, 0, 0, 0)
    };
    const uint8_t ro_bytes[8] = {'T', 'R', 'J', 'I', 'T', 'T', '!', '!'};
    size_t elf_len = 0;
    uint8_t *elf = build_sbpf_elf(3U, (const uint8_t *)simple, sizeof(simple),
                                  ro_bytes, sizeof(ro_bytes), 0ULL, &elf_len);
    LeanSvmElfInfo info;
    int64_t prc = lean_svm_jit_parse_elf(elf, (uint64_t)elf_len, &info);
    CHECK(prc == 0, "parse_elf valid v3 ELF failed");
    CHECK(info.sbpf_version == 3ULL, "info.sbpf_version == 3");
    CHECK(info.text_len == sizeof(simple), "info.text_len");
    CHECK(info.rodata_len == 8ULL, "info.rodata_len");
    CHECK(info.entry_pc == 0ULL, "info.entry_pc");
    CHECK(info.text_vaddr == 0x100000000ULL, "info.text_vaddr");
    CHECK(info.rodata_vaddr == 0ULL, "info.rodata_vaddr");
    CHECK(lean_svm_jit_parse_elf(elf, 16ULL, &info) == -1, "parse_elf short buffer must return -1");
    elf[0] = 0x00;
    CHECK(lean_svm_jit_parse_elf(elf, (uint64_t)elf_len, &info) < 0, "parse_elf bad magic must fail");
    free(elf);
    printf("[cabi 2/10] lean_svm_jit_parse_elf PASS\n");

    /* 3. lean_svm_jit_verify_sbpf */
    CHECK(lean_svm_jit_verify_sbpf((const uint8_t *)simple, sizeof(simple), 3U) == 0,
          "verify_sbpf valid v3");
    CHECK(lean_svm_jit_verify_sbpf((const uint8_t *)simple, sizeof(simple), 0U) == 0,
          "verify_sbpf valid v0");

    SbpfWord bad_r10[2] = {
        sbpf(0xB7, 10, 0, 0, 1),
        sbpf(0x95, 0, 0, 0, 0)
    };
    CHECK(lean_svm_jit_verify_sbpf((const uint8_t *)bad_r10, sizeof(bad_r10), 3U) < 0,
          "verify_sbpf must reject r10 write");

    SbpfWord bad_jmp[1] = { sbpf(0x05, 0, 0, 50, 0) };
    CHECK(lean_svm_jit_verify_sbpf((const uint8_t *)bad_jmp, sizeof(bad_jmp), 3U) < 0,
          "verify_sbpf must reject OOB jump");

    SbpfWord unknown[1] = { sbpf(0x9D, 0, 0, 0, 0) };
    for (uint32_t version = 0; version <= 3; ++version) {
        CHECK(lean_svm_jit_verify_sbpf((const uint8_t *)unknown, sizeof(unknown), version) < 0,
              "verify_sbpf must reject 0x9d");
    }
    printf("[cabi 3/10] lean_svm_jit_verify_sbpf PASS\n");

    /* 4. lean_svm_jit_compile_block */
    uint8_t code_buf[16384];
    int64_t nbytes = lean_svm_jit_compile_block((const uint8_t *)simple, sizeof(simple),
                                                0ULL, 3U, code_buf, sizeof(code_buf));
    CHECK(nbytes > 0 && nbytes <= (int64_t)sizeof(code_buf), "compile_block emitted valid bytes");
    int64_t small_rc = lean_svm_jit_compile_block((const uint8_t *)simple, sizeof(simple),
                                                  0ULL, 3U, code_buf, 4ULL);
    CHECK(small_rc == -2, "compile_block undersized buffer must return -2");
    int64_t bad_pc_rc = lean_svm_jit_compile_block((const uint8_t *)simple, sizeof(simple),
                                                   99ULL, 3U, code_buf, sizeof(code_buf));
    CHECK(bad_pc_rc == -1, "compile_block OOB start_pc must return -1");
    int64_t r10_rc = lean_svm_jit_compile_block((const uint8_t *)bad_r10, sizeof(bad_r10),
                                                0ULL, 3U, code_buf, sizeof(code_buf));
    CHECK(r10_rc == -4, "compile_block must propagate real verifier error (-4 writeToR10)");
    int64_t jmp_rc = lean_svm_jit_compile_block((const uint8_t *)bad_jmp, sizeof(bad_jmp),
                                                0ULL, 3U, code_buf, sizeof(code_buf));
    CHECK(jmp_rc == -6, "compile_block must propagate real verifier error (-6 jumpOutOfBounds)");
    printf("[cabi 4/10] lean_svm_jit_compile_block (%lld native bytes, exact error codes) PASS\n", (long long)nbytes);
}

static void test_exec_native_callreg_and_syscalls(void) {
    /* 5a. Sum 1..100 = 5050 via `lean_svm_jit_exec_native` */
    SbpfWord sum100[6] = {
        sbpf(0xB7, 0, 0, 0, 0),    /* r0 = 0 */
        sbpf(0xB7, 1, 0, 0, 100),  /* r1 = 100 */
        sbpf(0x0F, 0, 1, 0, 0),    /* loop: r0 += r1 */
        sbpf(0x17, 1, 0, 0, 1),    /* r1 -= 1 */
        sbpf(0x55, 1, 0, -3, 0),   /* jne r1, 0, loop */
        sbpf(0x95, 0, 0, 0, 0)     /* exit */
    };
    LeanSvmJitContext ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.cu_remaining = 10000ULL;
    int64_t rc = lean_svm_jit_exec_native((const uint8_t *)sum100, sizeof(sum100),
                                          3U, LEAN_SVM_MODE_EAGER, &ctx);
    CHECK(rc == LEAN_SVM_EXIT_OK, "sum100 exit ok");
    CHECK(ctx.regs[0] == 5050ULL, "sum100 r0 == 5050");
    /* 2 setup + 100*3 loop + 1 exit = 303 CU */
    CHECK(ctx.cu_remaining == 10000ULL - 303ULL, "sum100 exact CU");

    /* 5b. Indirect `callReg` (`CALLX`, 0x8d) valid dispatch + interior-PC target + callee-saved r6..r9!
     * Layout (v3, callx uses dst):
     *   0..1: lddw r2, 0x100000058 (pc=11 = helper entry)
     *   2:    mov64 r6, 0x1234     (callee-saved sentinel)
     *   3:    mov64 r1, 10         (arg)
     *   4:    callx r2             (pc=11 -> returns 25)
     *   5:    add64 r6, r0         (r6 = 0x1234 + 25 = 0x124D, verifying r6 survived clobber!)
     *   6:    mov64 r1, 100        (arg)
     *   7:    add64 r2, 8          (r2 = 0x100000060 -> interior pc=12!)
     *   8:    callx r2             (pc=12 -> returns 115)
     *   9:    add64 r0, r6         (115 + 0x124D = 0x12C0 = 4800)
     *   10:   exit
     *   11:   mov64 r6, 0x7777     (helper entry: clobbers r6!)
     *   12:   mov64 r0, r1         (interior pc=12: r0 = r1)
     *   13:   add64 r0, 15         (r0 += 15)
     *   14:   exit                 (returns to caller!)
     */
    SbpfWord callx_v3[15] = {
        sbpf(0x18, 2, 0, 0, 11 * 8),       /* 0..1: r2 = 0x58 (v3 text_vaddr=0, pc=11) */
        sbpf(0x00, 0, 0, 0, 0),
        sbpf(0xB7, 6, 0, 0, 0x1234),       /* 2: r6 = 0x1234 */
        sbpf(0xB7, 1, 0, 0, 10),           /* 3: r1 = 10 */
        sbpf(0x8D, 2, 0, 0, 0),            /* 4: callx r2 (pc=11) -> r0 = 25 */
        sbpf(0x0F, 6, 0, 0, 0),            /* 5: r6 = 0x1234 + 25 = 0x124D */
        sbpf(0xB7, 1, 0, 0, 100),          /* 6: r1 = 100 */
        sbpf(0x07, 2, 0, 0, 8),            /* 7: r2 = 0x1_0000_0060 (interior pc=12!) */
        sbpf(0x8D, 2, 0, 0, 0),            /* 8: callx r2 (pc=12) -> r0 = 115 */
        sbpf(0x0F, 0, 6, 0, 0),            /* 9: r0 = 115 + 0x124D = 0x12C0 = 4800 */
        sbpf(0x95, 0, 0, 0, 0),            /* 10: exit */
        sbpf(0xB7, 6, 0, 0, 0x7777),       /* 11: helper entry (clobbers r6!) */
        sbpf(0xBF, 0, 1, 0, 0),            /* 12: interior pc=12: r0 = r1 */
        sbpf(0x07, 0, 0, 0, 15),           /* 13: r0 += 15 */
        sbpf(0x95, 0, 0, 0, 0)             /* 14: return */
    };
    memset(&ctx, 0, sizeof(ctx));
    ctx.cu_remaining = 5000ULL;
    ctx.regs[10] = LEAN_SVM_MM_STACK_START + 4096ULL;
    rc = lean_svm_jit_exec_native((const uint8_t *)callx_v3, sizeof(callx_v3),
                                  3U, LEAN_SVM_MODE_ON_THE_FLY, &ctx);
    CHECK(rc == LEAN_SVM_EXIT_OK, "callx_v3 valid + interior PC exit ok");
    CHECK(ctx.regs[0] == (0x1234ULL + 25ULL + 115ULL), "callx_v3 r0 == 4800");
    CHECK(ctx.regs[10] == LEAN_SVM_MM_STACK_START + 4096ULL, "callx_v3 r10 restored");

    /* 5b-v0: Indirect `callReg` in sBPF v0 (`imm` encodes reg, stack frame gap +8192 restored) */
    SbpfWord callx_v0[7] = {
        sbpf(0x18, 3, 0, 0, 5 * 8),        /* 0..1: r3 = 0x1_0000_0028 (pc=5) */
        sbpf(0x00, 0, 0, 0, 1),
        sbpf(0xB7, 1, 0, 0, 21),           /* 2: r1 = 21 */
        sbpf(0x8D, 0, 0, 0, 3),            /* 3: v0 callx imm=3 -> pc=5 */
        sbpf(0x95, 0, 0, 0, 0),            /* 4: exit */
        sbpf(0x0F, 0, 1, 0, 0),            /* 5: r0 += r1 */
        sbpf(0x95, 0, 0, 0, 0)             /* 6: return */
    };
    memset(&ctx, 0, sizeof(ctx));
    ctx.cu_remaining = 1000ULL;
    ctx.regs[0] = 21ULL;
    ctx.regs[10] = LEAN_SVM_MM_STACK_START + 4096ULL;
    rc = lean_svm_jit_exec_native((const uint8_t *)callx_v0, sizeof(callx_v0),
                                  0U, LEAN_SVM_MODE_EAGER, &ctx);
    CHECK(rc == LEAN_SVM_EXIT_OK, "callx_v0 exit ok");
    CHECK(ctx.regs[0] == 42ULL, "callx_v0 r0 == 42");
    CHECK(ctx.regs[10] == LEAN_SVM_MM_STACK_START + 4096ULL, "callx_v0 r10 restored");

    /* 5c. Invalid `callReg` targets: unaligned & LDDW-mid slot must trap cleanly! */
    SbpfWord callx_lddw_mid[4] = {
        sbpf(0x18, 2, 0, 0, 1 * 8),        /* 0..1: r2 = 0x08 (v3 text_vaddr=0, pc=1 = LDDW slot 2!) */
        sbpf(0x00, 0, 0, 0, 0),
        sbpf(0x8D, 2, 0, 0, 0),            /* 2: callx r2 -> invalidCallTarget! */
        sbpf(0x95, 0, 0, 0, 0)             /* 3: exit */
    };
    memset(&ctx, 0, sizeof(ctx));
    ctx.cu_remaining = 1000ULL;
    rc = lean_svm_jit_exec_native((const uint8_t *)callx_lddw_mid, sizeof(callx_lddw_mid),
                                  3U, LEAN_SVM_MODE_EAGER, &ctx);
    CHECK(rc == LEAN_SVM_EXIT_INVALID_OP, "callx to LDDW slot 2 must trap INVALID_OP");

    /* 5d. Built-in Solana syscalls (`sol_memset_` + `sol_memcpy_`) with trampoline == 0 */
    uint8_t heap_buf[64];
    memset(heap_buf, 0, sizeof(heap_buf));
    SbpfWord sys_builtin[10] = {
        /* sol_memset_(dst=heap+0, val=0xAB, len=8) -> hash 0x3770fb22 */
        sbpf(0x18, 1, 0, 0, 0),
        sbpf(0x00, 0, 0, 0, 3),            /* r1 = 0x3_0000_0000 */
        sbpf(0xB7, 2, 0, 0, 0xAB),         /* r2 = 0xAB */
        sbpf(0xB7, 3, 0, 0, 8),            /* r3 = 8 */
        sbpf(0x85, 0, 0, 0, (int32_t)0x3770fb22U), /* call sol_memset_ */
        /* sol_memcpy_(dst=heap+16, src=heap+0, len=8) -> hash 0x717cc4a3 */
        sbpf(0x07, 1, 0, 0, 16),           /* r1 = heap+16 */
        sbpf(0x18, 2, 0, 0, 0),
        sbpf(0x00, 0, 0, 0, 3),            /* r2 = heap+0 */
        sbpf(0x85, 0, 0, 0, (int32_t)0x717cc4a3U), /* call sol_memcpy_ */
        sbpf(0x95, 0, 0, 0, 0)
    };
    memset(&ctx, 0, sizeof(ctx));
    ctx.cu_remaining = 5000ULL;
    ctx.heap_ptr = (uint64_t)(uintptr_t)heap_buf;
    ctx.heap_len = sizeof(heap_buf);
    rc = lean_svm_jit_exec_native((const uint8_t *)sys_builtin, sizeof(sys_builtin),
                                  3U, LEAN_SVM_MODE_EAGER, &ctx);
    CHECK(rc == LEAN_SVM_EXIT_OK, "built-in sol_memset_ + sol_memcpy_ exit ok");
    for (int i = 0; i < 8; i++) {
        CHECK(heap_buf[i] == 0xABU && heap_buf[16 + i] == 0xABU, "sol_memset/memcpy bytes");
    }

    /* 5e. Custom host `ctx->syscall_trampoline` override */
    SbpfWord sys_custom[4] = {
        sbpf(0xB7, 1, 0, 0, 14),
        sbpf(0xB7, 2, 0, 0, 5),
        sbpf(0x85, 0, 0, 0, (int32_t)0x12345678U),
        sbpf(0x95, 0, 0, 0, 0)
    };
    memset(&ctx, 0, sizeof(ctx));
    ctx.cu_remaining = 1000ULL;
    ctx.syscall_trampoline = (uint64_t)(uintptr_t)custom_syscall_cb;
    g_custom_syscall_seen_id = 0;
    rc = lean_svm_jit_exec_native((const uint8_t *)sys_custom, sizeof(sys_custom),
                                  3U, LEAN_SVM_MODE_EAGER, &ctx);
    CHECK(rc == LEAN_SVM_EXIT_OK, "custom syscall_trampoline exit ok");
    CHECK(g_custom_syscall_seen_id == 0x12345678U, "custom syscall_id propagated");
    CHECK(ctx.regs[0] == (14ULL * 3ULL + 5ULL + 7ULL), "custom syscall r0 == 54");
    CHECK(ctx.cu_remaining == 1000ULL - 4ULL - 50ULL, "custom syscall exact CU");

    printf("[cabi 5/10] lean_svm_jit_exec_native (sum100 + callReg + built-in & custom syscalls) PASS\n");
}

static void test_run_elf_and_litesvm(void) {
    /* 6. lean_svm_jit_run_elf with .rodata read (v3 rodata @ 0x0) */
    uint8_t ro_data[8];
    write_u64_le(ro_data, 0xCAFEBABE12345678ULL);
    SbpfWord read_ro[3] = {
        sbpf(0xB7, 2, 0, 0, 0),            /* r2 = 0 (v3 rodata start) */
        sbpf(0x79, 0, 2, 0, 0),            /* r0 = *(u64*)[r2+0] */
        sbpf(0x95, 0, 0, 0, 0)
    };
    size_t ro_elf_len = 0;
    uint8_t *ro_elf = build_sbpf_elf(3U, (const uint8_t *)read_ro, sizeof(read_ro),
                                     ro_data, sizeof(ro_data), 0ULL, &ro_elf_len);
    LeanSvmJitContext ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.cu_remaining = 1000ULL;
    int64_t rc = lean_svm_jit_run_elf(ro_elf, (uint64_t)ro_elf_len, LEAN_SVM_MODE_EAGER, &ctx);
    CHECK(rc == LEAN_SVM_EXIT_OK, "run_elf v3 rodata read ok");
    CHECK(ctx.regs[0] == 0xCAFEBABE12345678ULL, "run_elf v3 rodata exact value");

    /* 6b. Pre-compiled program handle API: zero-hash, lock-free O(1) execution */
    LeanSvmCompiledProgram *cprog = NULL;
    CHECK(lean_svm_jit_compile_program(ro_elf, (uint64_t)ro_elf_len, &cprog) == 0 && cprog != NULL,
          "compile_program v3 ELF ok");
    memset(&ctx, 0, sizeof(ctx));
    ctx.cu_remaining = 1000ULL;
    rc = lean_svm_jit_exec_program(cprog, &ctx);
    CHECK(rc == LEAN_SVM_EXIT_OK, "exec_program v3 rodata read ok");
    CHECK(ctx.regs[0] == 0xCAFEBABE12345678ULL, "exec_program v3 rodata exact value");
    lean_svm_jit_free_program(cprog);
    lean_svm_jit_free_program(NULL);
    free(ro_elf);
    printf("[cabi 6/10] lean_svm_jit_run_elf + compiled program handle PASS\n");

    /* 7..10. litesvm_new / litesvm_context / litesvm_execute_elf / litesvm_free */
    LiteSvmInstance *vm = litesvm_new();
    CHECK(vm != NULL, "litesvm_new non-NULL");
    LeanSvmJitContext *vm_ctx = litesvm_context(vm);
    CHECK(vm_ctx == (LeanSvmJitContext *)vm, "litesvm_context identity == vm");
    CHECK(vm_ctx->stack_len == 0x40000ULL && vm_ctx->heap_len == 0x8000ULL && vm_ctx->input_len == 0x10000ULL,
          "litesvm default 64-frame guest regions");
    printf("[cabi 7-8/10] litesvm_new + litesvm_context PASS\n");

    /* 7b. Verify 64-frame stack capacity: call depth 32 (> 16!) touching [r10 - 8] */
    SbpfWord depth32_ok[12] = {
        sbpf(0xB7, 1, 0, 0, 32),   /* 0: r1 = 32 */
        sbpf(0x85, 0, 1, 0, 1),    /* 1: call pc=3 */
        sbpf(0x95, 0, 0, 0, 0),    /* 2: exit */
        sbpf(0x25, 1, 0, 2, 0),    /* 3: jgt r1, 0, +2 -> pc=6 */
        sbpf(0xB7, 0, 0, 0, 0),    /* 4: mov r0, 0 */
        sbpf(0x95, 0, 0, 0, 0),    /* 5: exit */
        sbpf(0x7B, 10, 1, -8, 0),  /* 6: *(u64*)(r10 - 8) = r1 */
        sbpf(0x17, 1, 0, 0, 1),    /* 7: r1 -= 1 */
        sbpf(0x85, 0, 1, 0, -6),   /* 8: call pc=3 */
        sbpf(0x79, 2, 10, -8, 0),  /* 9: r2 = *(u64*)(r10 - 8) */
        sbpf(0x0F, 0, 2, 0, 0),    /* 10: r0 += r2 */
        sbpf(0x95, 0, 0, 0, 0)     /* 11: return */
    };
    size_t d32_len = 0;
    uint8_t *d32_elf = build_sbpf_elf(3U, (const uint8_t *)depth32_ok, sizeof(depth32_ok),
                                      NULL, 0, 0ULL, &d32_len);
    uint64_t d32_r0 = 0;
    rc = litesvm_execute_elf(vm, d32_elf, (uint64_t)d32_len, 200000ULL, &d32_r0);
    CHECK(rc == LEAN_SVM_EXIT_OK && d32_r0 == 528ULL, "litesvm depth-32 stack frames sum(1..32)=528");
    free(d32_elf);

    /* 7c. Verify v1 dynamic stack frame > 4096B (`add64 r10, -8192`) does not underflow */
    SbpfWord v1_bigframe[6] = {
        sbpf(0x07, 10, 0, 0, -8192), /* r10 -= 8192 (64-byte aligned, > 4 KiB frame!) */
        sbpf(0xB7, 1, 0, 0, 777),    /* r1 = 777 */
        sbpf(0x7B, 10, 1, 0, 0),     /* *(u64*)(r10 + 0) = 777 */
        sbpf(0x79, 0, 10, 0, 0),     /* r0 = *(u64*)(r10 + 0) */
        sbpf(0x07, 10, 0, 0, 8192),  /* r10 += 8192 */
        sbpf(0x95, 0, 0, 0, 0)       /* exit */
    };
    size_t v1_len = 0;
    uint8_t *v1_elf = build_sbpf_elf(1U, (const uint8_t *)v1_bigframe, sizeof(v1_bigframe),
                                     NULL, 0, 0ULL, &v1_len);
    uint64_t v1_r0 = 0;
    rc = litesvm_execute_elf(vm, v1_elf, (uint64_t)v1_len, 200000ULL, &v1_r0);
    CHECK(rc == LEAN_SVM_EXIT_OK && v1_r0 == 777ULL, "litesvm v1 8 KiB dynamic stack frame ok");
    free(v1_elf);

    /* Recursive factorial(10) = 3,628,800 via internal CALL */
    SbpfWord fact_code[11] = {
        sbpf(0xB7, 1, 0, 0, 10),
        sbpf(0x85, 0, 1, 0, 1),   /* call pc=3 */
        sbpf(0x95, 0, 0, 0, 0),   /* exit */
        sbpf(0x25, 1, 0, 2, 1),   /* jgt r1, 1, +2 -> pc=6 */
        sbpf(0xB7, 0, 0, 0, 1),   /* mov r0, 1 */
        sbpf(0x95, 0, 0, 0, 0),   /* exit */
        sbpf(0xBF, 6, 1, 0, 0),   /* mov r6, r1 */
        sbpf(0x17, 1, 0, 0, 1),   /* sub r1, 1 */
        sbpf(0x85, 0, 1, 0, -6),  /* call pc=3 */
        sbpf(0x2F, 0, 6, 0, 0),   /* mul r0, r6 */
        sbpf(0x95, 0, 0, 0, 0)    /* exit */
    };
    size_t fact_len = 0;
    uint8_t *fact_elf = build_sbpf_elf(3U, (const uint8_t *)fact_code, sizeof(fact_code),
                                       NULL, 0, 0ULL, &fact_len);
    uint64_t r0 = 0;
    rc = litesvm_execute_elf(vm, fact_elf, (uint64_t)fact_len, 200000ULL, &r0);
    CHECK(rc == LEAN_SVM_EXIT_OK, "litesvm factorial(10) exit ok");
    CHECK(r0 == 3628800ULL, "litesvm factorial(10) == 3628800");

    /* Adversarial trap matrix through litesvm_execute_elf (0 hardware signals!) */
    const uint8_t dummy_ro[8] = {'R', 'O', 'D', 'A', 'T', 'A', '!', '!'};

    /* Trap 1: div64 by zero (v3) */
    SbpfWord t_div0[4] = {
        sbpf(0xB7, 0, 0, 0, 42),
        sbpf(0xB7, 1, 0, 0, 0),
        sbpf(0x3F, 0, 1, 0, 0),
        sbpf(0x95, 0, 0, 0, 0)
    };
    /* Trap 2: sdiv64 INT64_MIN / -1 (v2 PQR: mov32+hor64 + 0xde) */
    SbpfWord t_sdiv_ovf[5] = {
        sbpf(0xB4, 0, 0, 0, 0),
        sbpf(0xF7, 0, 0, 0, (int32_t)0x80000000U), /* hor64 r0, 0x80000000 -> INT64_MIN */
        sbpf(0xB7, 1, 0, 0, -1),
        sbpf(0xDE, 0, 1, 0, 0),                    /* v2 PQR sdiv64 r0, r1 */
        sbpf(0x95, 0, 0, 0, 0)
    };
    /* Trap 3: OOB read at 0x500000000 */
    SbpfWord t_oob[4] = {
        sbpf(0x18, 1, 0, 0, 0),
        sbpf(0x00, 0, 0, 0, 5),
        sbpf(0x79, 0, 1, 0, 0),
        sbpf(0x95, 0, 0, 0, 0)
    };
    /* Trap 4: rodata write rejected (v3 rodata @ 0) */
    SbpfWord t_ro_wr[3] = {
        sbpf(0xB7, 1, 0, 0, 0),
        sbpf(0x7A, 1, 0, 0, 99),
        sbpf(0x95, 0, 0, 0, 0)
    };
    /* Trap 5: infinite loop OOC */
    SbpfWord t_ooc[1] = { sbpf(0x05, 0, 0, -1, 0) };
    /* Trap 6: infinite recursion CALL_DEPTH */
    SbpfWord t_depth[2] = { sbpf(0x85, 0, 1, 0, -1), sbpf(0x95, 0, 0, 0, 0) };

    struct {
        const char *name;
        uint32_t ver;
        const SbpfWord *code;
        size_t bytes;
        int64_t expected;
    } traps[6] = {
        {"div64_by_zero",        3U, t_div0,     sizeof(t_div0),     LEAN_SVM_EXIT_DIV_ZERO},
        {"sdiv64_int64min_neg1", 2U, t_sdiv_ovf, sizeof(t_sdiv_ovf), LEAN_SVM_EXIT_DIV_ZERO},
        {"oob_read",             3U, t_oob,      sizeof(t_oob),      LEAN_SVM_EXIT_MEM_VIOLATION},
        {"rodata_write_rejected", 3U, t_ro_wr,    sizeof(t_ro_wr),    LEAN_SVM_EXIT_MEM_VIOLATION},
        {"infinite_loop_ooc",    3U, t_ooc,      sizeof(t_ooc),      LEAN_SVM_EXIT_OOC},
        {"infinite_call_depth",  3U, t_depth,    sizeof(t_depth),    LEAN_SVM_EXIT_CALL_DEPTH}
    };
    for (int i = 0; i < 6; i++) {
        size_t tlen = 0;
        uint8_t *telf = build_sbpf_elf(traps[i].ver, (const uint8_t *)traps[i].code, traps[i].bytes,
                                       dummy_ro, sizeof(dummy_ro), 0ULL, &tlen);
        int64_t trc = litesvm_execute_elf(vm, telf, (uint64_t)tlen, 500ULL, &r0);
        if (trc != traps[i].expected) {
            fprintf(stderr, "[FAIL] trap %s: got %lld, expected %lld\n",
                    traps[i].name, (long long)trc, (long long)traps[i].expected);
            exit(1);
        }
        free(telf);
    }

    /* Warm persistent W^X arena benchmark: 20,000 repeated `litesvm_execute_elf` calls */
    const int N_ITERS = 20000;
    uint64_t t0 = monotonic_ns();
    for (int i = 0; i < N_ITERS; i++) {
        rc = litesvm_execute_elf(vm, fact_elf, (uint64_t)fact_len, 200000ULL, &r0);
        CHECK(rc == 0 && r0 == 3628800ULL, "warm loop factorial(10)");
    }
    uint64_t dt_ns = monotonic_ns() - t0;
    double ns_per_call = (double)dt_ns / (double)N_ITERS;
    printf("[cabi 9/10] litesvm_execute_elf (factorial(10)=3628800, 6/6 traps, warm %.1f ns/call over %d calls) PASS\n",
           ns_per_call, N_ITERS);
    CHECK(ns_per_call < 1000.0 || !getenv("TRJITT_TEST_TIMING"), "warm litesvm_execute_elf must run at sub-microsecond (< 1000 ns) speed!");

    free(fact_elf);
    CHECK(litesvm_free(vm) == 0, "litesvm_free(vm) == 0");
    CHECK(litesvm_free(NULL) == 0, "litesvm_free(NULL) == 0");
    printf("[cabi 10/10] litesvm_free PASS\n");
}

static void test_dlopen_shared_lib(const char *so_path) {
    void *h = dlopen(so_path, RTLD_NOW);
    if (!h) {
        fprintf(stderr, "[FAIL] dlopen(%s) failed: %s\n", so_path, dlerror());
        exit(1);
    }
    const char *syms[10] = {
        "lean_svm_jit_abi_version",
        "lean_svm_jit_parse_elf",
        "lean_svm_jit_verify_sbpf",
        "lean_svm_jit_compile_block",
        "lean_svm_jit_exec_native",
        "lean_svm_jit_run_elf",
        "litesvm_new",
        "litesvm_free",
        "litesvm_context",
        "litesvm_execute_elf"
    };
    for (int i = 0; i < 10; i++) {
        void *p = dlsym(h, syms[i]);
        if (!p) {
            fprintf(stderr, "[FAIL] dlsym(%s) missing in %s: %s\n", syms[i], so_path, dlerror());
            exit(1);
        }
    }
    uint64_t (*fn_ver)(void) = (uint64_t (*)(void))dlsym(h, "lean_svm_jit_abi_version");
    CHECK(fn_ver() == 0x000100000000000FULL, "dlopen abi_version match");
    printf("[dlopen] Verified all 10 exported symbols via dlopen(%s) PASS\n", so_path);
    dlclose(h);
}

typedef struct {
    uint64_t replacement;
    int reject_store;
    int abort;
} WindowTest;

static int64_t window_callback(TrjittNativeCtx *ctx) {
    WindowTest *state = ctx->user_data;
    CHECK(ctx->fault_kind == TRJITT_FAULT_NONE, "ordinary syscall clears prior hint");
    if (ctx->syscall_id == 1) {
        trjitt_host_regions_unchanged(ctx);
        return 0;
    }
    CHECK(ctx->syscall_id == 2, "second syscall");
    if (state->abort) {
        ctx->regs[0] = 57;
        ctx->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
        return ctx->exit_code;
    }
    /* Legacy success callback. Repoint both views and optionally revoke writes. */
    ctx->input_ptr = ctx->input_wptr = (uint8_t *)&state->replacement;
    ctx->input_wlen = state->reject_store ? 0 : sizeof(uint64_t);
    return 0;
}

/* Keep native code on the return stack while displacing its cache entry.
 * The invocation owns a reference even after the cache drops its own. */
static int64_t churn_cache_cb(LeanSvmJitContext *outer) {
    for (int i = 0; i < 4096; ++i) {
        SbpfWord inner[] = {sbpf(0xb7, 0, 0, 0, i), sbpf(0x95, 0, 0, 0, 0)};
        LeanSvmJitContext ctx = {.cu_remaining = 5};
        int64_t rc = lean_svm_jit_exec_native((const uint8_t *)inner, sizeof(inner),
                                              3, LEAN_SVM_MODE_EAGER, &ctx);
        CHECK(rc == 0 && ctx.regs[0] == (uint64_t)i, "cache rollover returned wrong program");
    }
    outer->regs[0] = 41;
    return 0;
}

static void test_reentrant_cache_rollover(void) {
    SbpfWord code[] = {sbpf(0x85, 0, 0, 0, 1), sbpf(0x07, 0, 0, 0, 1), sbpf(0x95, 0, 0, 0, 0)};
    LeanSvmJitContext ctx = {.cu_remaining = 5, .syscall_trampoline = (uintptr_t)churn_cache_cb};
    int64_t rc = lean_svm_jit_exec_native((const uint8_t *)code, sizeof(code),
                                          3, LEAN_SVM_MODE_EAGER, &ctx);
    CHECK(rc == 0 && ctx.regs[0] == 42, "resume active code after cache rollover");
}

static void test_syscall_windows(void) {
    SbpfWord code[] = {
        sbpf(0x85, 0, 0, 0, 1), sbpf(0x85, 0, 0, 0, 2),
        sbpf(0x79, 0, 6, 0, 0), sbpf(0x07, 0, 0, 0, 1),
        sbpf(0x7b, 6, 0, 0, 0), sbpf(0x95, 0, 0, 0, 0)
    };
    TrjittHostProgram *prog = NULL;
    CHECK(trjitt_host_compile((const uint8_t *)code, sizeof(code), 0, 3, &prog) == 0,
          "compile syscall window test");
    for (int mode = 0; mode < 3; ++mode) {
        uint64_t original = 17;
        WindowTest state = {40, mode == 1, mode == 2};
        TrjittNativeCtx ctx = {.cu = 100, .syscall_trampoline = window_callback, .user_data = &state,
            .input_ptr = (uint8_t *)&original, .input_len = sizeof(original),
            .input_wptr = (uint8_t *)&original, .input_wlen = sizeof(original)};
        ctx.regs[6] = LEAN_SVM_MM_INPUT_START;
        int64_t rc = trjitt_host_exec(prog, &ctx);
        CHECK(original == 17, "no stale store");
        if (state.abort) {
            CHECK(rc == TRJITT_HOST_EXIT_SYSCALL_ABORT && ctx.halt_pc == 1 && ctx.regs[0] == 57,
                  "abort restores registers and reports syscall PC");
        } else if (state.reject_store) {
            CHECK(rc == TRJITT_HOST_EXIT_ACCESS_VIOL && state.replacement == 40 &&
                  ctx.fault_kind == TRJITT_FAULT_STORE_AV, "revoked write after syscall");
        } else {
            CHECK(rc == 0 && ctx.regs[0] == 41 && state.replacement == 41 &&
                  ctx.fault_kind == TRJITT_FAULT_NONE, "refresh legacy read and write views");
        }
    }
    trjitt_host_free(prog);
}

static void test_host_entry(void) {
    const uint8_t code[] = {0xb7, 0, 0, 0, 42, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0};
    TrjittHostProgram *p = NULL;
    CHECK(trjitt_host_fn_ptr(NULL) == NULL, "empty handle");
    CHECK(trjitt_host_compile(code, sizeof(code), 0, 0, &p) == 0, "compile host entry");
    trjitt_fn_t entry = trjitt_host_fn_ptr(p);
    const char *preset = getenv("TRJITT_OPT_PRESET");
    int tiered = preset && (!strcmp(preset, "tiered") || !strcmp(preset, "auto"));
    int lazy = preset && (!strcmp(preset, "lazy") || !strcmp(preset, "on-the-fly") ||
                          !strcmp(preset, "on_the_fly") || !strcmp(preset, "otf"));
    int compact = preset && !strcmp(preset, "compact");
    int quick = preset && !strcmp(preset, "quick");
#if defined(__x86_64__)
    int checked_only = tiered || lazy || compact;
    int32_t expected_preset = (tiered || lazy) ? (int32_t)TRJITT_HOST_FLAG_LAZY
                            : compact          ? (int32_t)TRJITT_HOST_FLAG_COMPACT
                            : quick            ? (int32_t)TRJITT_HOST_FLAG_QUICK
                                               : 0;
#else
    (void)lazy;
    (void)compact;
    int checked_only = tiered;
    int32_t expected_preset = (tiered || quick) ? (int32_t)TRJITT_HOST_FLAG_QUICK : 0;
#endif
    CHECK((entry == NULL) == checked_only, "tiered/lazy entry requires checked dispatcher");
    CHECK(trjitt_host_active_preset(p) == expected_preset,
          "environment selects initial preset");
    TrjittNativeCtx a = {.cu = 100}, b = a;
    if (entry) entry(&a);
    else CHECK(trjitt_host_exec(p, &a) == 0, "tiered invocation");
    CHECK(trjitt_host_exec(p, &b) == 0, "checked invocation");
    CHECK(a.regs[0] == 42 && a.cu == 98 && a.exit_code == 0 &&
          memcmp(&a, &b, sizeof(a)) == 0, "direct and checked results");
    b.input_ptr = (uint8_t *)((uintptr_t)(1ULL << 47) - 1);
    b.input_len = 1;
    CHECK(trjitt_host_exec(p, &b) == -10, "checked invocation rejects high endpoint");
    trjitt_host_free(p);
    TrjittHostConfig config = {.flags = TRJITT_HOST_FLAG_EXEC_SEMANTICS};
    CHECK(trjitt_host_compile_with_config(code, sizeof(code), 0, 0, &config, &p) == 0,
          "prepare semantics");
    CHECK(trjitt_host_fn_ptr(p) == NULL, "no native entry for semantics");
    trjitt_host_free(p);
    /* An internal call in text whose calls are resolved, for every version: the semantics and every compiler take it as it stands. */
    const SbpfWord calls[] = { sbpf(0xb7, 0, 0, 0, 1), sbpf(0x85, 0, 1, 0, 1), sbpf(0x95, 0, 0, 0, 0), sbpf(0x07, 0, 0, 0, 41), sbpf(0x95, 0, 0, 0, 0) };
    static uint8_t frames[64 * 8192];
    static const uint32_t modes[] = {0, TRJITT_HOST_FLAG_EXEC_SEMANTICS, TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_LAZY, TRJITT_HOST_FLAG_COMPACT, TRJITT_HOST_FLAG_TIERED};
    for (uint32_t ver = 0; ver <= 3; ++ver) for (size_t m = 0; m < sizeof(modes) / sizeof(*modes); ++m) {
        TrjittHostConfig c = {.max_call_depth = 64, .flags = modes[m]};
        CHECK(trjitt_host_compile_with_config((const uint8_t *)calls, sizeof(calls), 0, ver, &c, &p) == 0, "compile an internal call");
        /* a tiered handle goes on until its background compiles have replaced the first version */
        const int runs = modes[m] == TRJITT_HOST_FLAG_TIERED ? 5000 : 1; int promoted = 0;
        for (int i = 0; i < runs && promoted < 64; ++i) {
            TrjittNativeCtx x = {.cu = 100, .stack_ptr = frames, .stack_wptr = frames, .stack_len = sizeof(frames), .stack_wlen = sizeof(frames)};
            x.regs[10] = UINT64_C(0x200001000);
            CHECK(trjitt_host_exec(p, &x) == 0 && x.exit_code == 0 && x.regs[0] == 42 && x.cu == 95, "an internal call, in every mode and in every version of a tiered handle");
            if (modes[m] == TRJITT_HOST_FLAG_TIERED) { if (trjitt_host_active_preset(p) == 0) promoted++; else if (i > 64) nanosleep(&(struct timespec){.tv_nsec = 1000000}, NULL); }
        }
        CHECK(modes[m] != TRJITT_HOST_FLAG_TIERED || promoted, "a tiered handle reaches its last version");
        trjitt_host_free(p);
    }
}

static void *run_tiered_host(void *arg) {
    TrjittHostProgram *program = arg;
    for (int i = 0; i < 64; ++i) {
        TrjittNativeCtx ctx = {.cu = 100};
        CHECK(trjitt_host_exec(program, &ctx) == 0, "tiered internal call");
        CHECK(ctx.regs[0] == 42 && ctx.halt_pc == 2 && ctx.cu == 96, "call result, return and meter");
    }
    return NULL;
}

static void *run_lazy(void *arg) {
    for (unsigned i = 0; i < 32; ++i) {
        TrjittNativeCtx ctx = {.cu = 100};
        CHECK(trjitt_host_exec_program(arg, &ctx) == 0 && ctx.regs[0] == 42 &&
              ctx.halt_pc == 3 && ctx.cu == 92, "shared lazy caller and callee");
    }
    return NULL;
}

static void test_dispatch(uint32_t mode) {
    SbpfWord code[] = {
        sbpf(0x15, 1, 0, 3, 1), sbpf(0x85, 0, 1, 0, 4),
        sbpf(0x85, 0, 1, 0, 3), sbpf(0x95, 0, 0, 0, 0),
        sbpf(0x85, 0, 1, 0, 3), sbpf(0x95, 0, 0, 0, 0),
        sbpf(0x07, 0, 0, 0, 21), sbpf(0x95, 0, 0, 0, 0),
        sbpf(0x85, 0, 1, 0, -1), sbpf(0x95, 0, 0, 0, 0)
    };
    size_t size;
    uint8_t *elf = build_sbpf_elf(3, (uint8_t *)code, sizeof(code), NULL, 0, 0, &size);
    LeanSvmCompiledProgram *p = NULL;
    CHECK(!lean_svm_jit_compile_program_with_mode(elf, size, mode, &p),
          "lazy verify");
    free(elf);
#if defined(__x86_64__)
    CHECK((lean_svm_jit_program_code_len(p) == 0) == (mode == LEAN_SVM_MODE_ON_THE_FLY),
          "lazy and compact have distinct load policies");
#endif
    pthread_t threads[4];
    for (unsigned i = 0; i < 4; ++i)
        CHECK(!pthread_create(threads + i, NULL, run_lazy, p), "lazy first execution");
    for (unsigned i = 0; i < 4; ++i) pthread_join(threads[i], NULL);
    uint64_t active = lean_svm_jit_program_code_len(p);
    CHECK(active > 0, "lazy bytes after first invocation");
    run_lazy(p);
    CHECK(active == lean_svm_jit_program_code_len(p), "no recompilation");
    TrjittNativeCtx deep = {.cu = 100, .regs = {0, 1}};
    CHECK(trjitt_host_exec_program(p, &deep) == TRJITT_HOST_EXIT_CALL_DEPTH &&
          deep.halt_pc == 8 && deep.cu == 35, "recursive lazy depth trap");
#if defined(__x86_64__)
    CHECK((lean_svm_jit_program_code_len(p) > active) == (mode == LEAN_SVM_MODE_ON_THE_FLY),
          "only lazy compiles the untaken callee on demand");
#endif
    for (unsigned i = 0; i <= 8; ++i) {
        TrjittNativeCtx ctx = {.cu = i};
        CHECK(trjitt_host_exec_program(p, &ctx) == (i < 8 ? TRJITT_HOST_EXIT_OOC : 0) &&
              ctx.cu == 0, "lazy CU boundary");
    }
    lean_svm_jit_free_program(p);
    code[8] = sbpf(0xff, 0, 0, 0, 0);
    elf = build_sbpf_elf(3, (uint8_t *)code, sizeof(code), NULL, 0, 0, &size);
    CHECK(lean_svm_jit_compile_program_with_mode(elf, size, mode, &p) < 0
          && !p, "verify uncalled code at load");
    free(elf);
}

/* Cover group boundaries, a delta beyond the one-byte encoding and
 * a call into the middle of a block. The target in r2 uses v3 ELF VAs. */
static void test_dispatch_boundaries(void) {
    SbpfWord code[520];
    for (unsigned i = 0; i < 520; ++i) code[i] = sbpf(0x07, 0, 0, 0, 1);
    code[0] = sbpf(0x8d, 2, 0, 0, 0);
    code[1] = code[63] = code[114] = code[255] = code[256] = code[519] =
        sbpf(0x95, 0, 0, 0, 0);
    size_t n;
    uint8_t *elf = build_sbpf_elf(3, (uint8_t *)code, sizeof(code), NULL, 0, 0, &n);
    LeanSvmJitBatchItem jobs[] = {
        {elf, n, LEAN_SVM_MODE_QUICK}, {elf, n, LEAN_SVM_MODE_ON_THE_FLY},
        {elf, n, LEAN_SVM_MODE_COMPACT}, {elf, n, LEAN_SVM_MODE_FULL},
        {elf, n, LEAN_SVM_MODE_COMPACT}, {elf, n, LEAN_SVM_MODE_ON_THE_FLY},
        {elf, n, LEAN_SVM_MODE_COMPACT}, {elf, n, LEAN_SVM_MODE_ON_THE_FLY}
    };
    LeanSvmJitBatchResult results[8];
    CHECK(!lean_svm_jit_compile_batch_with_mode(jobs, 8, results), "mixed dispatch batch");
    free(elf);
    const unsigned targets[] = {2, 63, 64, 115, 255, 256, 257, 511, 512, 519, 520};
    for (unsigned i = 0; i < 8; ++i) {
        CHECK(!results[i].status, "dispatch batch item");
        for (size_t j = 0; j < sizeof(targets)/sizeof(*targets); ++j) {
            unsigned pc = targets[j];
            TrjittNativeCtx ctx = {.cu = 1024, .regs = {0, 0, 0x100000000ULL + pc * 8 + 3}};
            int64_t rc = trjitt_host_exec_program(results[i].program, &ctx);
            if (pc == 520) {
                CHECK(rc == TRJITT_HOST_EXIT_INVALID_CALL && ctx.halt_pc == 0, "out of range callx");
            } else {
                unsigned end = pc;
                while (code[end].b[0] != 0x95) ++end;
                CHECK(!rc && ctx.regs[0] == end - pc && ctx.halt_pc == 1 &&
                      ctx.cu == 1021 - (int64_t)(end - pc), "dispatch boundary");
            }
        }
        lean_svm_jit_free_program(results[i].program);
    }
}

static void test_presets(void) {
    /* Nonzero entry, dead blocks before and after the caller, legacy keyed call. */
    SbpfWord text[] = {
        sbpf(0x95, 0, 0, 0, 0), sbpf(0x85, 0, 0, 0, 777),
        sbpf(0x95, 0, 0, 0, 0), sbpf(0x95, 0, 0, 0, 0),
        sbpf(0xb7, 0, 0, 0, 42), sbpf(0x95, 0, 0, 0, 0)
    };
    uint32_t pairs[] = {777, 4};
    TrjittHostConfig cfg = {.max_call_depth = 64, .flags = TRJITT_HOST_FLAG_TIERED};
    TrjittHostProgram *p = NULL;
    TrjittHostConfig forced = {.flags = TRJITT_HOST_FLAG_QUICK};
    CHECK(!trjitt_host_compile_with_config((uint8_t *)text, sizeof(text), 4, 0, &forced, &p),
          "explicit quick host flag");
    CHECK(trjitt_host_fn_ptr(p) && trjitt_host_active_preset(p) == TRJITT_HOST_FLAG_QUICK,
          "quick handle provides stable native entry");
    trjitt_host_free(p);
    forced.flags |= TRJITT_HOST_FLAG_TIERED;
    CHECK(trjitt_host_compile_with_config((uint8_t *)text, sizeof(text), 4, 0, &forced, &p) == -1 &&
          p == NULL, "refuse conflicting flags");
    for (unsigned m = 0; m < 2; ++m) {
        uint32_t hflag = m ? TRJITT_HOST_FLAG_COMPACT : TRJITT_HOST_FLAG_LAZY;
        TrjittHostConfig lcfg = {.max_call_depth = 64, .flags = hflag};
        CHECK(trjitt_host_compile_with_registries((uint8_t *)text, sizeof(text), 1, 0,
              &lcfg, NULL, 0, pairs, 1, &p) == 0, "compile lazy/compact host registry");
#if defined(__x86_64__)
        CHECK(trjitt_host_active_preset(p) == (int32_t)hflag, "host active preset lazy/compact");
        CHECK((trjitt_host_code_len(p) == 0) == (hflag == TRJITT_HOST_FLAG_LAZY),
              "host lazy=0 / compact>0 initial code_len");
#endif
        TrjittNativeCtx hctx = {.cu = 100};
        CHECK(trjitt_host_exec(p, &hctx) == 0 && hctx.regs[0] == 42, "exec lazy/compact host registry");
        CHECK(trjitt_host_code_len(p) > 0, "active bytes > 0 after host lazy/compact exec");
        trjitt_host_free(p);
    }
    CHECK(trjitt_host_compile_with_registries((uint8_t *)text, sizeof(text), 1, 0,
          &cfg, NULL, 0, pairs, 1, &p) == 0, "compile tiered registry");
    /* Tier-0 Async Host-Interpreter API smoke check before clobbering `text`/`pairs`: */
    TrjittHostProgram *ap = NULL;
    CHECK(trjitt_host_compile_with_registries_async((uint8_t *)text, sizeof(text), 1, 0,
          NULL, NULL, 0, pairs, 1, &ap) == 0 && ap != NULL, "compile async registry");
    memset(text, 0xff, sizeof(text));
    pairs[1] = 0;
    CHECK(!trjitt_host_fn_ptr(p) && trjitt_host_is_ready(p) == 1, "checked dispatch & ready");
#if defined(__x86_64__)
    CHECK(trjitt_host_active_preset(p) == TRJITT_HOST_FLAG_LAZY && trjitt_host_code_len(p) == 0,
          "x86-64 tiered starts on zero-lift Lazy");
#else
    CHECK(trjitt_host_active_preset(p) == TRJITT_HOST_FLAG_QUICK && trjitt_host_code_len(p) > 0,
          "ARM64 tiered starts on Quick");
#endif
    /* Call #1 (< TRJITT_DEFAULT_TIER1_CALLS == 2): executes Stage 0 without promoting. */
    {
        TrjittNativeCtx ctx = {.cu = 100};
        CHECK(trjitt_host_exec(p, &ctx) == 0 && ctx.regs[0] == 42, "stage 0 execution");
#if defined(__x86_64__)
        CHECK(trjitt_host_active_preset(p) == TRJITT_HOST_FLAG_LAZY, "no promotion on call 1");
#endif
    }
    /* Call #2 triggers non-blocking background Lazy -> Quick promotion. */
    {
        TrjittNativeCtx ctx = {.cu = 100};
        CHECK(trjitt_host_exec(p, &ctx) == 0 && ctx.regs[0] == 42, "call 2 triggers bg Quick");
    }
    trjitt_host_flush_promotions();
    CHECK(trjitt_host_active_preset(p) == TRJITT_HOST_FLAG_QUICK, "bg Quick published");
    const uint8_t *ptr = trjitt_host_code_ptr(p);
    uint64_t len = trjitt_host_code_len(p);
    CHECK(ptr && len && !trjitt_host_fn_ptr(p), "immutable Quick slice and checked dispatch");

    /* Async handle must also have published Quick during flush, and promote to Full at 64 calls: */
    CHECK(trjitt_host_is_ready(ap) == 1 && trjitt_host_async_status(ap) == 0 &&
          trjitt_host_active_preset(ap) == TRJITT_HOST_FLAG_QUICK, "async Quick published");
    for (unsigned i = 0; i < TRJITT_DEFAULT_TIER2_CALLS; ++i) {
        TrjittNativeCtx actx = {.cu = 100};
        CHECK(trjitt_host_exec(ap, &actx) == 0 && actx.regs[0] == 42, "async Quick exec");
    }
    trjitt_host_flush_promotions();
    CHECK(trjitt_host_active_preset(ap) == 0, "async Full published");
    trjitt_host_free(ap);

    pthread_t workers[4];
    for (int i = 0; i < 4; ++i)
        CHECK(!pthread_create(&workers[i], NULL, run_tiered_host, p), "start concurrent execution");
    for (int i = 0; i < 4; ++i) CHECK(!pthread_join(workers[i], NULL), "finish concurrent execution");
    trjitt_host_flush_promotions();
    CHECK(trjitt_host_active_preset(p) == 0, "full code published after concurrent calls");
    CHECK(trjitt_host_code_ptr(p) == ptr && trjitt_host_code_len(p) == len, "stable borrowed slice");
    trjitt_host_free(p);

    uint8_t ro[8];
    write_u64_le(ro, 0x1020304050607080ULL);
    SbpfWord load[] = {
        sbpf(0xb7, 0, 0, 0, 1), sbpf(0xb7, 0, 0, 0, 2),
        sbpf(0xb7, 2, 0, 0, 0), sbpf(0x79, 0, 2, 0, 0), sbpf(0x95, 0, 0, 0, 0)
    };
    size_t size;
    uint8_t *elf = build_sbpf_elf(3, (uint8_t *)load, sizeof(load), ro, sizeof(ro), 0, &size);
    LeanSvmCompiledProgram *quick, *full, *tier;
    CHECK(!lean_svm_jit_compile_program_with_mode(elf, size, LEAN_SVM_MODE_QUICK, &quick), "quick ELF");
    CHECK(!lean_svm_jit_compile_program_with_mode(elf, size, LEAN_SVM_MODE_FULL, &full), "full ELF");
    CHECK(!lean_svm_jit_compile_program_with_mode(elf, size, LEAN_SVM_MODE_TIERED, &tier), "tiered ELF");
#if defined(__x86_64__)
    CHECK(lean_svm_jit_program_active_mode(tier) == LEAN_SVM_MODE_ON_THE_FLY &&
          lean_svm_jit_program_code_len(tier) == 0, "tiered ELF starts on Lazy on x86-64");
#else
    CHECK(lean_svm_jit_program_active_mode(tier) == LEAN_SVM_MODE_QUICK, "tiered ELF starts Quick on ARM64");
#endif
    LeanSvmJitBatchItem jobs[] = {
        {elf, size, LEAN_SVM_MODE_QUICK}, {NULL, size, 0}, {elf, size, LEAN_SVM_MODE_FULL},
        {elf, size, 99}, {elf, size, LEAN_SVM_MODE_TIERED}, {ro, sizeof(ro), 0},
        {elf + 1, size - 1, LEAN_SVM_MODE_QUICK}
    };
    LeanSvmJitBatchResult results[7];
    CHECK(!lean_svm_jit_compile_batch_with_mode(NULL, 0, NULL), "empty batch");
    CHECK(lean_svm_jit_compile_batch_with_mode(jobs, 1, NULL) < 0, "missing batch results");
    CHECK(!lean_svm_jit_compile_batch_with_mode(jobs, 7, results), "mixed batch");
    for (unsigned i = 0; i < 7; ++i) {
        if (i == 0 || i == 2) {
            CHECK(!results[i].status && results[i].program, "valid eager batch item");
            uint64_t a, b;
            const uint8_t *ref = lean_svm_jit_program_code(i == 2 ? full : quick, &a);
            const uint8_t *got = lean_svm_jit_program_code(results[i].program, &b);
            CHECK(ref && got && a && a == b && !memcmp(ref, got, a), "ordered batch bytes");
        } else if (i == 4) {
            CHECK(!results[i].status && results[i].program, "valid tiered batch item");
#if defined(__x86_64__)
            CHECK(lean_svm_jit_program_active_mode(results[i].program) == LEAN_SVM_MODE_ON_THE_FLY,
                  "batch tiered starts Lazy on x86-64");
#else
            CHECK(lean_svm_jit_program_active_mode(results[i].program) == LEAN_SVM_MODE_QUICK,
                  "batch tiered starts Quick on ARM64");
#endif
        } else {
            CHECK(results[i].status < 0 && !results[i].program, "isolated batch error");
        }
    }
    /* Both transient APIs keep heat on the cached image. */
    for (unsigned i = 0; i <= LEAN_SVM_TIER2_DEFAULT_CALLS; ++i) {
        LeanSvmJitContext ctx = {.cu_remaining = 100};
        CHECK(!lean_svm_jit_run_elf(elf, size, LEAN_SVM_MODE_TIERED, &ctx) &&
              ctx.regs[0] == 0x1020304050607080ULL, "cached tiered ELF");
        ctx = (LeanSvmJitContext){.cu_remaining = 100, .rodata_ptr = (uintptr_t)ro, .rodata_len = 8};
        CHECK(!lean_svm_jit_exec_native((uint8_t *)load, sizeof(load), 3, LEAN_SVM_MODE_TIERED, &ctx)
              && ctx.regs[0] == 0x1020304050607080ULL, "cached tiered raw image");
    }
    lean_svm_jit_flush_promotions();
    free(elf);
    uint64_t borrowed_len = 0;
    const uint8_t *borrowed = NULL;
    for (unsigned i = 1; i <= LEAN_SVM_TIER2_DEFAULT_CALLS; ++i) {
        if (i & 1) {
            LeanSvmJitContext ctx = {.cu_remaining = 100};
            CHECK(!lean_svm_jit_exec_program(tier, &ctx) && ctx.cu_remaining == 95 &&
                  ctx.regs[0] == 0x1020304050607080ULL, "tiered ELF guest ABI");
        } else {
            TrjittNativeCtx ctx = {.cu = 100, .rodata_ptr = ro, .rodata_len = 8, .rodata_vaddr = 17};
            CHECK(!trjitt_host_exec_program(tier, &ctx) && ctx.cu == 95 &&
                  ctx.regs[0] == 0x1020304050607080ULL, "tiered ELF host ABI");
            CHECK(ctx.rodata_ptr == ro && ctx.rodata_len == 8 && ctx.rodata_vaddr == 17,
                  "caller rodata view restored");
        }
        if (i == LEAN_SVM_TIER1_DEFAULT_CALLS) {
            lean_svm_jit_flush_promotions();
            CHECK(lean_svm_jit_program_active_mode(tier) == LEAN_SVM_MODE_QUICK &&
                  lean_svm_jit_program_code_len(tier) == lean_svm_jit_program_code_len(quick),
                  "bg promotion Lazy -> Quick across guest+host ABIs");
            borrowed = lean_svm_jit_program_code(tier, &borrowed_len);
            CHECK(borrowed && borrowed_len == lean_svm_jit_program_code_len(quick), "borrow Quick");
        }
    }
    lean_svm_jit_flush_promotions();
    CHECK(lean_svm_jit_program_active_mode(tier) == LEAN_SVM_MODE_FULL &&
          lean_svm_jit_program_code_len(tier) == lean_svm_jit_program_code_len(full),
          "bg promotion Quick -> Full across guest+host ABIs");
    for (unsigned i = 0; i < LEAN_SVM_TIER2_DEFAULT_CALLS; ++i) {
        LeanSvmJitContext ctx = {.cu_remaining = 100};
        CHECK(!lean_svm_jit_exec_program(results[4].program, &ctx) && ctx.cu_remaining == 95 &&
              ctx.regs[0] == 0x1020304050607080ULL, "promote after freeing batch input");
    }
    lean_svm_jit_flush_promotions();
    CHECK(lean_svm_jit_program_active_mode(results[4].program) == LEAN_SVM_MODE_FULL &&
          lean_svm_jit_program_code_len(results[4].program) ==
          lean_svm_jit_program_code_len(full), "batch promotion to Full");
    for (unsigned i = 0; i < 7; ++i) lean_svm_jit_free_program(results[i].program);
    CHECK(borrowed && !memcmp(borrowed, lean_svm_jit_program_code(quick, NULL), borrowed_len),
          "borrowed Quick bytes survive promotion to Full");
    lean_svm_jit_free_program(quick);
    lean_svm_jit_free_program(full);
    lean_svm_jit_free_program(tier);
    puts("[presets] zero-stall bg promotion, async Tier-0 API, registry lifetime and ELF cross-ABI heat PASS");
}

/* ---- Frame-relative accesses never leave the guest stack ----
 *
 * The stack sits between two inaccessible mappings, so an access that native code should have
 * refused raises SIGSEGV instead of silently reaching host memory. Every program runs under each
 * compilation mode and must halt exactly as the formal semantics does. */
#define FB_STACK 0x40000ULL
#define FB_GUARD 0x100000ULL
#define FB_BASE  LEAN_SVM_MM_STACK_START

static uint8_t *g_fb_stack;
static sigjmp_buf g_fb_jmp;
static volatile sig_atomic_t g_fb_armed;

static void fb_on_segv(int sig, siginfo_t *si, void *uc) {
    (void)uc;
    if (g_fb_armed) {
        g_fb_armed = 0;
        fprintf(stderr, "[frame bounds] host access at stack%+lld\n",
                (long long)((intptr_t)si->si_addr - (intptr_t)g_fb_stack));
        siglongjmp(g_fb_jmp, 1);
    }
    signal(sig, SIG_DFL);
    raise(sig);
}

typedef struct {
    const char *name;
    uint32_t flags;
} FbMode;

static const FbMode g_fb_modes[] = {
    {"full", 0U}, {"quick", TRJITT_HOST_FLAG_QUICK}, {"tiered", TRJITT_HOST_FLAG_TIERED},
#if defined(__x86_64__)
    {"lazy", TRJITT_HOST_FLAG_LAZY}, {"compact", TRJITT_HOST_FLAG_COMPACT},
#endif
};

static void fb_ctx(TrjittNativeCtx *c, uint64_t r10, uint64_t stack_len) {
    memset(c, 0, sizeof(*c));
    c->regs[10] = r10;
    c->cu = 5000;
    c->stack_ptr = c->stack_wptr = g_fb_stack;
    c->stack_len = c->stack_wlen = stack_len;
    memset(g_fb_stack, 0, FB_STACK);
}

static int fb_same_halt(const TrjittNativeCtx *a, const TrjittNativeCtx *b) {
    return a->exit_code == b->exit_code && a->halt_pc == b->halt_pc && a->cu == b->cu &&
           a->fault_kind == b->fault_kind && a->fault_vaddr == b->fault_vaddr &&
           a->fault_len == b->fault_len && (a->exit_code != 0U || a->regs[0] == b->regs[0]);
}

/* Every callee below is at pc 2: v3 names it by displacement, v0..v2 by a registered key. */
#define FB_KEY 0x1111
static SbpfWord fb_call(uint32_t ver, int32_t rel) {
    return sbpf(0x85, 0, 1, 0, ver == 3U ? rel : FB_KEY);
}

static const uint32_t g_fb_funcs[2] = {FB_KEY, 2U};

static TrjittHostProgram *fb_compile(const char *name, const SbpfWord *code, size_t bytes, uint32_t ver,
                                     const TrjittHostConfig *cfg) {
    TrjittHostProgram *p = NULL;
    CHECK(trjitt_host_compile_with_registries((const uint8_t *)code, bytes, 0, ver, cfg, NULL, 0,
                                              g_fb_funcs, 1, &p) == 0, name);
    return p;
}

/* Run `code` everywhere against the semantics; returns the number of modes that disagree. */
static int fb_differential(const char *name, const SbpfWord *code, size_t bytes, uint32_t ver,
                           uint64_t r10, uint32_t want_exit, uint64_t want_pc) {
    static uint8_t want_stack[FB_STACK];
    TrjittNativeCtx want, got;
    TrjittHostConfig cfg = {.text_vaddr = ver == 3U ? 0ULL : 0x100000000ULL, .max_call_depth = 64U,
                            .flags = TRJITT_HOST_FLAG_EXEC_SEMANTICS};
    int bad = 0;
    TrjittHostProgram *p = fb_compile(name, code, bytes, ver, &cfg);
    fb_ctx(&want, r10, FB_STACK);
    (void)trjitt_host_exec(p, &want);
    if (want.exit_code != want_exit || want.halt_pc != want_pc) {
        fprintf(stderr, "[frame bounds] %s v%u: semantics exit %u pc %" PRIu64 ", expected %u at %" PRIu64 "\n",
                name, ver, want.exit_code, want.halt_pc, want_exit, want_pc);
        bad++;
    }
    trjitt_host_free(p);
    memcpy(want_stack, g_fb_stack, FB_STACK);
    for (size_t m = 0; m < sizeof(g_fb_modes) / sizeof(g_fb_modes[0]); m++) {
        cfg.flags = g_fb_modes[m].flags;
        p = fb_compile(name, code, bytes, ver, &cfg);
        /* Tiered: before, across and after both promotions. */
        for (volatile int run = 0; run < (cfg.flags == TRJITT_HOST_FLAG_TIERED ? 70 : 1); run++) {
            fb_ctx(&got, r10, FB_STACK);
            g_fb_armed = 1;
            int escaped = sigsetjmp(g_fb_jmp, 1);
            if (!escaped) (void)trjitt_host_exec(p, &got);
            g_fb_armed = 0;
            if (escaped || !fb_same_halt(&got, &want) || memcmp(g_fb_stack, want_stack, FB_STACK) != 0) {
                fprintf(stderr, "[frame bounds] %s v%u %s run %d: %s exit %u pc %" PRIu64 " fault %" PRIx64
                        ", semantics exit %u pc %" PRIu64 " fault %" PRIx64 "\n", name, ver,
                        g_fb_modes[m].name, run, escaped ? "SIGSEGV" : "halted", got.exit_code, got.halt_pc,
                        got.fault_vaddr, want.exit_code, want.halt_pc, want.fault_vaddr);
                bad++;
                break;
            }
            if ((run & 31) == 1) lean_svm_jit_flush_promotions();
        }
        trjitt_host_free(p);
    }
#if defined(__x86_64__)
    if (__builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512bw") &&
        __builtin_cpu_supports("avx512vl") && __builtin_cpu_supports("avx512dq")) {
        TrjittSimd8Program *s8 = NULL;
        TrjittNativeCtx lane[8], *lanes[8];
        cfg.flags = 0U;
        CHECK(trjitt_host_compile_simd8((const uint8_t *)code, bytes, 0, ver, &cfg, NULL, 0,
                                       g_fb_funcs, 1, &s8) == 0, name);
        /* All lanes hold the same state; each has its own stack, lane 0 the guarded one. */
        uint8_t *other = (uint8_t *)calloc(7, FB_STACK);
        CHECK(other != NULL, name);
        for (int i = 0; i < 8; i++) {
            fb_ctx(&lane[i], r10, FB_STACK);
            if (i) lane[i].stack_ptr = lane[i].stack_wptr = other + (size_t)(i - 1) * FB_STACK;
            lanes[i] = &lane[i];
        }
        g_fb_armed = 1;
        int escaped = sigsetjmp(g_fb_jmp, 1);
        int64_t rc = escaped ? 0 : trjitt_host_exec_simd8(s8, lanes, 8, NULL);
        g_fb_armed = 0;
        for (int i = 0; i < 8 && !bad; i++) {
            if (escaped || rc != 0 || !fb_same_halt(&lane[i], &want) ||
                memcmp(lane[i].stack_ptr, want_stack, FB_STACK) != 0) {
                fprintf(stderr, "[frame bounds] %s v%u simd8 lane %d: exit %u pc %" PRIu64 "\n",
                        name, ver, i, lane[i].exit_code, lane[i].halt_pc);
                bad++;
            }
        }
        free(other);
        trjitt_host_free_simd8(s8);
    }
#endif
    return bad;
}

static int fb_expect_refused(const char *name, const SbpfWord *code, size_t bytes, uint32_t ver,
                             uint32_t depth, uint64_t r10, uint64_t len, uint64_t wlen, int refused) {
    volatile int bad = 0;
    for (size_t m = 0; m < sizeof(g_fb_modes) / sizeof(g_fb_modes[0]); m++) {
        TrjittNativeCtx c;
        TrjittHostConfig cfg = {.text_vaddr = ver == 3U ? 0ULL : 0x100000000ULL, .max_call_depth = depth,
                                .flags = g_fb_modes[m].flags};
        TrjittHostProgram *p = fb_compile(name, code, bytes, ver, &cfg);
        fb_ctx(&c, r10, len);
        c.stack_wlen = wlen;
        g_fb_armed = 1;
        int escaped = sigsetjmp(g_fb_jmp, 1);
        int64_t rc = escaped ? 0 : trjitt_host_exec(p, &c);
        g_fb_armed = 0;
        if (escaped || (rc == -10) != (refused != 0)) {
            fprintf(stderr, "[frame bounds] %s v%u %s: %s rc %" PRId64 ", expected %s\n", name, ver,
                    g_fb_modes[m].name, escaped ? "SIGSEGV" : "returned", rc, refused ? "refusal" : "a run");
            bad++;
        }
        trjitt_host_free(p);
    }
    return bad;
}

static void test_frame_bounds(void) {
    uint8_t *map = (uint8_t *)mmap(NULL, 2 * FB_GUARD + FB_STACK, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    CHECK(map != MAP_FAILED, "map guarded stack");
    g_fb_stack = map + FB_GUARD;
    CHECK(mprotect(g_fb_stack, FB_STACK, PROT_READ | PROT_WRITE) == 0, "open guarded stack");
    struct sigaction sa, old_segv, old_bus;
    memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = fb_on_segv;
    sa.sa_flags = SA_SIGINFO | SA_NODEFER;
    sigaction(SIGSEGV, &sa, &old_segv);
    sigaction(SIGBUS, &sa, &old_bus);

    /* v1 and v2 move r10 themselves. Each loop passes the end of the stack after a few rounds:
     *   mov r1, n; L: add r10, d; access [r10 + off]; add r10, d2; add r1, -1; jne r1, 0, L; exit */
    static const struct { uint8_t opc, dst, src; const char *what; } acc[3] = {
        {0x7B, 10, 1, "store"}, {0x79, 0, 10, "load"}, {0x7A, 10, 0, "store imm"}};
    int bad = 0;
    for (uint32_t ver = 1U; ver <= 2U; ver++) {
        for (int a = 0; a < 3; a++) {
            /* v2 moved the 8-byte memory opcodes. */
            uint8_t opc = acc[a].opc;
            if (ver == 2U) opc = a == 0 ? 0x9F : a == 1 ? 0x9C : 0x97;
            const SbpfWord down[6] = {
                sbpf(0xB7, 1, 0, 0, 3), sbpf(0x07, 10, 0, 0, -4096),
                sbpf(opc, acc[a].dst, acc[a].src, 0, 0x5A), sbpf(0x07, 1, 0, 0, -1),
                sbpf(0x55, 1, 0, -4, 0), sbpf(0x95, 0, 0, 0, 0)};
            bad += fb_differential(acc[a].what, down, sizeof(down), ver, FB_BASE + 4096, 3U, 2U);
            const SbpfWord up[7] = {
                sbpf(0xB7, 1, 0, 0, 3), sbpf(0x07, 10, 0, 0, -4096),
                sbpf(opc, acc[a].dst, acc[a].src, 0, 0x5A), sbpf(0x07, 10, 0, 0, 8192),
                sbpf(0x07, 1, 0, 0, -1), sbpf(0x55, 1, 0, -5, 0), sbpf(0x95, 0, 0, 0, 0)};
            bad += fb_differential(acc[a].what, up, sizeof(up), ver, FB_BASE + FB_STACK, 3U, 2U);
            const SbpfWord plus[6] = {
                sbpf(0xB7, 1, 0, 0, 3), sbpf(0x07, 10, 0, 0, 4096),
                sbpf(opc, acc[a].dst, acc[a].src, -8, 0x5A), sbpf(0x07, 1, 0, 0, -1),
                sbpf(0x55, 1, 0, -4, 0), sbpf(0x95, 0, 0, 0, 0)};
            bad += fb_differential(acc[a].what, plus, sizeof(plus), ver, FB_BASE + FB_STACK - 4096, 3U, 2U);
        }
        /* Recursion instead of a loop: each callee opens a 16 KiB frame. */
        const uint8_t st = ver == 2U ? 0x9F : 0x7B;
        const SbpfWord rec[6] = {
            fb_call(ver, 1), sbpf(0x95, 0, 0, 0, 0), sbpf(0x07, 10, 0, 0, -16384),
            sbpf(st, 10, 1, 0, 0), fb_call(ver, -3), sbpf(0x95, 0, 0, 0, 0)};
        bad += fb_differential("recursion", rec, sizeof(rec), ver, FB_BASE + FB_STACK, 3U, 3U);
        /* An ordinary frame still works. */
        const SbpfWord fine[6] = {
            sbpf(0x07, 10, 0, 0, -8192), sbpf(0xB7, 1, 0, 0, 777), sbpf(st, 10, 1, 8, 0),
            sbpf(ver == 2U ? 0x9C : 0x79, 0, 10, 8, 0), sbpf(0x07, 10, 0, 0, 8192), sbpf(0x95, 0, 0, 0, 0)};
        bad += fb_differential("8 KiB frame", fine, sizeof(fine), ver, FB_BASE + FB_STACK, 0U, 5U);
    }

    /* v0 and v3: 4 KiB per call down to the depth limit, storing at both ends of each frame. */
    const SbpfWord leaf[3] = {
        sbpf(0x7B, 10, 1, -4096, 0), sbpf(0x79, 0, 10, -8, 0), sbpf(0x95, 0, 0, 0, 0)};
    const SbpfWord plain[2] = {sbpf(0xB7, 0, 0, 0, 7), sbpf(0x95, 0, 0, 0, 0)};
    static const uint32_t fixed[2] = {0U, 3U};
    for (int v = 0; v < 2; v++) {
        uint32_t ver = fixed[v];
        const uint64_t top = FB_BASE + 4096;
        const SbpfWord deep[7] = {
            fb_call(ver, 1), sbpf(0x95, 0, 0, 0, 0), sbpf(0x7B, 10, 1, -8, 0), sbpf(0x7B, 10, 1, -4096, 0),
            sbpf(0x79, 2, 10, -8, 0), fb_call(ver, -4), sbpf(0x95, 0, 0, 0, 0)};
        bad += fb_differential("64 frames", deep, sizeof(deep), ver, top, 4U, 5U);
        /* A stack that cannot hold every frame, or an r10 outside it, is refused before entry. */
        bad += fb_expect_refused("short stack", deep, sizeof(deep), ver, 64U, top, 0x10000, 0x10000, 1);
        bad += fb_expect_refused("one byte short", deep, sizeof(deep), ver, 64U, top, FB_STACK - 1, FB_STACK - 1, 1);
        bad += fb_expect_refused("short store view", deep, sizeof(deep), ver, 64U, top, FB_STACK, 0x10000, 0);
        bad += fb_expect_refused("matching depth", deep, sizeof(deep), ver, 16U, top, 0x10000, 0x10000, 0);
        bad += fb_expect_refused("high r10", deep, sizeof(deep), ver, 64U, top + 4096, FB_STACK, FB_STACK, 1);
        bad += fb_expect_refused("leaf", leaf, sizeof(leaf), ver, 64U, top, 4096, 4096, 0);
        bad += fb_expect_refused("leaf, low r10", leaf, sizeof(leaf), ver, 64U, top - 64, 4096, 4096, 1);
        bad += fb_expect_refused("leaf, no r10", leaf, sizeof(leaf), ver, 64U, 0, 4096, 4096, 1);
        bad += fb_expect_refused("no frame access", plain, sizeof(plain), ver, 64U, 0, 0, 0, 0);
    }
    sigaction(SIGSEGV, &old_segv, NULL);
    sigaction(SIGBUS, &old_bus, NULL);
    munmap(map, 2 * FB_GUARD + FB_STACK);
    CHECK(bad == 0, "frame-relative accesses stay inside the guest stack");
    puts("[frame bounds] v0..v3 frame accesses match the semantics between guard pages PASS");
}

/* ---- Memory syscalls answered from the region table ----
 * Two touching writable entries, one pending copy-on-write, one read-only. The callback stands
 * for the host: it counts what reaches it, resolves a pending copy, and fails everything else. */
enum { RM_CPY = 0x717cc4a3, RM_MOVE = 0x434371f8, RM_SET = 0x3770fb22, RM_CMP = 0x5fdcde31, RM_LEN = 1024 };
#define RM_A   (LEAN_SVM_MM_INPUT_START + 0x1000)
#define RM_B   (RM_A + RM_LEN)
#define RM_COW (LEAN_SVM_MM_INPUT_START + 0x4000)
#define RM_RO  (LEAN_SVM_MM_INPUT_START + 0x8000)
#define RM_OUT (LEAN_SVM_MM_INPUT_START + 16)

typedef struct {
    TrjittHostCtx h;
    TrjittExtRegion table[4];
    uint32_t calls;
    uint8_t input[64], a[RM_LEN], b[RM_LEN], cow[RM_LEN], copy[RM_LEN], ro[RM_LEN];
} RegionMem;

static int64_t region_mem_host(TrjittNativeCtx *c) {
    RegionMem *m = trjitt_host_ctx_data(c);
    m->calls++;
    uint64_t dst = c->regs[1], n = c->regs[3], cost = n / 250 > 10 ? n / 250 : 10;
    if ((c->syscall_id == RM_CPY || c->syscall_id == RM_SET) && c->cu >= (int64_t)cost &&
        dst >= RM_COW && dst - RM_COW <= RM_LEN - n) {
        memcpy(m->copy, m->cow, RM_LEN);
        m->table[2].host_ptr = m->copy;
        m->table[2].flags = TRJITT_EXT_REGION_WRITABLE;
        if (c->syscall_id == RM_SET) memset(m->copy + (dst - RM_COW), (int)(c->regs[2] & 0xFF), n);
        else memcpy(m->copy + (dst - RM_COW), m->a + (c->regs[2] - RM_A), n);
        c->cu -= (int64_t)cost;
        c->regs[0] = 0;
        return 0;
    }
    c->exit_code = TRJITT_HOST_EXIT_SYSCALL_ABORT;
    return c->exit_code;
}

/* Runs one call; `want_calls` is how often the callback must be asked. */
static int64_t region_mem_call(RegionMem *m, uint32_t mode, uint32_t id, const uint64_t arg[4],
                               int64_t cu, uint32_t max_len, uint32_t want_calls, const char *what) {
    SbpfWord code[] = {
        sbpf(0x85, 0, 0, 0, (int32_t)id),
        sbpf(0x7b, 6, 0, 24, 0),                              /* keep the call's r0 */
        sbpf(0x61, 0, 6, 16, 0), sbpf(0x67, 0, 0, 0, 32), sbpf(0xc7, 0, 0, 0, 32), /* sign-extend *r4 */
        sbpf(0x95, 0, 0, 0, 0)
    };
    TrjittHostProgram *p = NULL;
    TrjittHostConfig cfg = {.max_call_depth = 64, .flags = mode};
    CHECK(trjitt_host_compile_with_config((const uint8_t *)code, sizeof(code), 0, 3, &cfg, &p) == 0, what);
    memset(m, 0, sizeof(*m));
    for (int i = 0; i < RM_LEN; i++) {
        m->a[i] = m->ro[i] = (uint8_t)(i / 40 + 1);
        m->b[i] = (uint8_t)(i / 40 + 2);
        m->cow[i] = 0x33;
    }
    m->table[0] = (TrjittExtRegion){RM_A, RM_LEN, m->a, TRJITT_EXT_REGION_WRITABLE, 0};
    m->table[1] = (TrjittExtRegion){RM_B, RM_LEN, m->b, TRJITT_EXT_REGION_WRITABLE, 1};
    m->table[2] = (TrjittExtRegion){RM_COW, RM_LEN, m->cow, TRJITT_EXT_REGION_COW, 2};
    m->table[3] = (TrjittExtRegion){RM_RO, RM_LEN, m->ro, 0, 3};
    m->h.host_data = m;
    TrjittNativeCtx *c = &m->h.native;
    c->cu = cu;
    c->syscall_trampoline = region_mem_host;
    c->input_ptr = c->input_wptr = m->input;
    c->input_len = c->input_wlen = sizeof(m->input);
    c->ext_regions_ptr = m->table;
    c->ext_regions_count = 4;
    for (int i = 0; i < 4; i++) c->regs[1 + i] = arg[i];
    c->regs[0] = 99;
    c->regs[6] = LEAN_SVM_MM_INPUT_START;
    CHECK(trjitt_host_enable_region_mem(&m->h, 10, 250) == 1, "enable region memory");
    CHECK(m->h.mem_max_len == UINT32_MAX, "all lengths by default");
    if (max_len) m->h.mem_max_len = max_len;
    int64_t rc = trjitt_host_exec(p, c);
    CHECK(m->calls == want_calls, what);
    trjitt_host_free(p);
    return rc;
}

static void test_region_mem(void) {
    static RegionMem m;
    static const uint32_t modes[] = {0, TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_LAZY, TRJITT_HOST_FLAG_COMPACT};
    CHECK(trjitt_host_embed_ctx_size() == sizeof(TrjittHostCtx), "embedding context size");
#define CALL(id, a, b, n, cu, want, what) \
    region_mem_call(&m, modes[k], id, (const uint64_t[4]){(a), (b), (n), RM_OUT}, cu, 0, want, what)
    for (size_t k = 0; k < sizeof(modes) / sizeof(modes[0]); k++) {
        uint8_t model[RM_LEN];
        CHECK(CALL(RM_CPY, RM_A, RM_B, 100, 1000, 0, "disjoint copy") == 0 &&
              !memcmp(m.a, m.b, 100) && m.input[24] == 0 && m.h.native.cu == 1000 - 10 - 6, "disjoint copy");
        CHECK(CALL(RM_CPY, RM_A + 99, RM_A, 100, 1000, 1, "overlapping copy") == TRJITT_HOST_EXIT_SYSCALL_ABORT &&
              m.a[99] == 3, "overlapping copy is the host's to refuse");
        CHECK(CALL(RM_CPY, RM_A, RM_A + 99, 100, 1000, 1, "overlapping copy below") == TRJITT_HOST_EXIT_SYSCALL_ABORT,
              "overlapping copy below is the host's to refuse");

        CHECK(CALL(RM_MOVE, RM_A + 40, RM_A, 500, 1000, 0, "move up") == 0, "move up");
        for (int i = 0; i < RM_LEN; i++) model[i] = (uint8_t)((i >= 40 && i < 540 ? i - 40 : i) / 40 + 1);
        CHECK(!memcmp(m.a, model, RM_LEN), "overlapping move up");
        CHECK(CALL(RM_MOVE, RM_A, RM_A + 40, 500, 1000, 0, "move down") == 0, "move down");
        for (int i = 0; i < RM_LEN; i++) model[i] = (uint8_t)((i < 500 ? i + 40 : i) / 40 + 1);
        CHECK(!memcmp(m.a, model, RM_LEN), "overlapping move down");

        CHECK(CALL(RM_CPY, RM_COW + 8, RM_A, 64, 1000, 1, "copy onto pending COW") == 0 &&
              !memcmp(m.copy + 8, m.a, 64) && m.copy[72] == 0x33 && m.cow[8] == 0x33, "copy resolves COW");
        CHECK(CALL(RM_SET, RM_COW + 8, 7, 64, 1000, 1, "fill onto pending COW") == 0 &&
              m.copy[8] == 7 && m.copy[72] == 0x33 && m.cow[8] == 0x33, "fill resolves COW");

        CHECK(CALL(RM_CPY, RM_B - 8, RM_RO, 16, 1000, 1, "copy across entries") == TRJITT_HOST_EXIT_SYSCALL_ABORT &&
              m.a[RM_LEN - 8] == 26 && m.b[0] == 2, "no byte moved across entries");
        CHECK(CALL(RM_CPY, RM_RO, RM_B - 8, 16, 1000, 1, "copy from across entries") == TRJITT_HOST_EXIT_SYSCALL_ABORT,
              "source across entries");
        CHECK(CALL(RM_SET, RM_RO, 7, 1, 1000, 1, "fill read-only") == TRJITT_HOST_EXIT_SYSCALL_ABORT && m.ro[0] == 1,
              "read-only entry unchanged");

        const struct { uint32_t id; uint64_t b; } each[] = {{RM_CPY, RM_B}, {RM_MOVE, RM_B}, {RM_SET, 5}, {RM_CMP, RM_B}};
        for (int i = 0; i < 4; i++) {
            /* The call instruction itself costs 1; the budget then stands at `cost`, `cost - 1`. */
            CHECK(CALL(each[i].id, RM_A, each[i].b, 64, 11, 0, "exact budget") == TRJITT_HOST_EXIT_OOC, "exact budget");
            CHECK(each[i].id == RM_CMP ? m.input[16] == 0xFF : m.a[0] == (each[i].id == RM_SET ? 5 : 2),
                  "the call ran on its exact budget");
            CHECK(CALL(each[i].id, RM_A, each[i].b, 64, 10, 1, "one unit short") == TRJITT_HOST_EXIT_SYSCALL_ABORT &&
                  m.a[0] == 1 && m.input[16] == 0 && m.h.native.cu == 9, "one unit short changes nothing");
        }

        /* r0 is the call's result, 0; the difference is the signed word behind r4. */
        const struct { uint64_t a, b, n; int64_t want; } cmp[] = {
            {RM_A + 1, RM_B + 1, 32, -1}, {RM_B + 1, RM_A + 1, 32, 1}, {RM_A + 3, RM_RO + 3, 32, 0},
            {RM_A + 3, RM_RO + 3, 900, 0}, {RM_A + 5, RM_A + 325, 131, -8}, {RM_A + 325, RM_A + 5, 131, 8}};
        for (int i = 0; i < 6; i++)
            CHECK(CALL(RM_CMP, cmp[i].a, cmp[i].b, cmp[i].n, 1000, 0, "comparison") == 0 &&
                  !memcmp(m.input + 24, (uint8_t[8]){0}, 8) && (int64_t)m.h.native.regs[0] == cmp[i].want, "comparison result");

        const uint64_t arg[4] = {RM_A, RM_B, 101, 0};
        CHECK(region_mem_call(&m, modes[k], RM_CPY, arg, 1000, 100, 1, "over mem_max_len") ==
              TRJITT_HOST_EXIT_SYSCALL_ABORT, "longer than mem_max_len");
        CHECK(region_mem_call(&m, modes[k], RM_CPY, arg, 1000, 101, 0, "at mem_max_len") == 0, "at mem_max_len");
    }
#undef CALL
    printf("[region-mem] overlap, copy-on-write, entry edges, budgets and comparisons PASS\n");
}

/* The program, the transaction and the tapes of `Trjitt/Decompile/FissionTapeWitness.lean`, as bytes: an account's
 * word is raised by one if it is at least 5. */
#define FX_WORDS 128U
#define FX_WORD_AT ((1U << 24) + 8U)     /* account 1's data in the tape's memory, */
#define FX_WORD_VA 10432                 /* and in the program's input */
#define FX(op, aux, a, b, c, imm) {(uint64_t)(op) | (uint64_t)(aux) << 8 | (uint64_t)(a) << 16 | (uint64_t)(b) << 32 | (uint64_t)(c) << 48, (uint64_t)(imm) << 32}
/* `limit`: the tape compares its units (constant 2) with the limit in its memory, after the clock. */
static uint32_t certify_words(uint64_t w[FX_WORDS], const uint64_t (*ops)[2], uint32_t n_ops, uint64_t units, int limit) {
    uint32_t n = 0U;
    const uint64_t head[21] = {5U, 1000U, 0U, 0U, 1U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 2U, 1U, 0U, 3U, n_ops + (limit ? 3U : 0U), 0U, 0U};  /* two accounts, one instruction, three constants */
    for (uint32_t i = 0U; i < 21U; i++) w[n++] = head[i];
    const uint64_t accts[2][4] = {{1U | 2U | 16U, 0U, 0U, 0U}, {1U | 4U | 8U, UINT64_MAX, 8U, 0U}};    /* the program; a signer's, writable */
    for (uint32_t a = 0U; a < 2U; a++) {
        for (uint32_t i = 0U; i < 4U; i++) w[n++] = accts[a][i];
        for (uint32_t i = 0U; i < 4U; i++) w[n++] = a * 0x0101010101010101ULL;                 /* address */
        for (uint32_t i = 0U; i < 4U; i++) w[n++] = 0U;                                        /* owner */
    }
    const uint64_t ix[5] = {0U, 2U, 0U, 0U, 0x0100U};                                          /* program 0 on accounts 0 and 1, no data */
    for (uint32_t i = 0U; i < 5U; i++) w[n++] = ix[i];
    w[n++] = 5U; w[n++] = 1U; w[n++] = units;
    for (uint32_t i = 0U; i < n_ops; i++) { w[n++] = ops[i][0]; w[n++] = ops[i][1]; }
    const uint64_t last[3][2] = {FX(2, 8, 0, 0, 0, (127U << 24) + 40U), FX(28, 0, 2, 3U + n_ops, 0, 0), FX(46, 1, 4U + n_ops, 0, 0, 0)};    /* LOAD, LEU, GUARD */
    for (uint32_t i = 0U; limit && i < 3U; i++) { w[n++] = last[i][0]; w[n++] = last[i][1]; }
    return n;
}

static void test_certify_fission_tape(void) {
    const SbpfWord prog[8] = {
        sbpf(0x79, 2, 1, FX_WORD_VA, 0), sbpf(0xA5, 2, 0, 4, 5), sbpf(0x07, 2, 0, 0, 1), sbpf(0x7B, 1, 2, FX_WORD_VA, 0),
        sbpf(0xB7, 0, 0, 0, 0), sbpf(0x95, 0, 0, 0, 0), sbpf(0xB7, 0, 0, 0, 1), sbpf(0x95, 0, 0, 0, 0)};
    size_t len = 0U;
    uint8_t *elf = build_sbpf_elf(3U, (const uint8_t *)prog, sizeof(prog), NULL, 0U, 0ULL, &len);
    TrjittCertProgram *ps[1] = {trjitt_certify_program(elf, (uint64_t)len)};
    CHECK(ps[0] != NULL, "the program");
    CHECK(trjitt_certify_program(elf, 40U) == NULL && trjitt_certify_program(NULL, 0U) == NULL, "half an ELF header");
    free(elf);      /* the program has what it needs */
    enum { LOAD = 2, ADD = 3, SUB = 4, LTU = 27, GUARD = 46, STORE = 47, OUT = 48, RANGE = 51, STOREX = 53 };
    const uint64_t good[6][2]   = {FX(LOAD, 8, 0, 0, 0, FX_WORD_AT), FX(LTU, 0, 3, 0, 0, 0), FX(GUARD, 0, 4, 0, 0, 0), FX(ADD, 0, 3, 1, 0, 0), FX(STORE, 8, 6, 0, 0, FX_WORD_AT), FX(OUT, 0, 2, 0, 0, 0)};
    const uint64_t open_[6][2]  = {FX(LOAD, 8, 0, 0, 0, FX_WORD_AT), FX(LTU, 0, 3, 0, 0, 0), FX(0, 0, 0, 0, 0, 0),     FX(ADD, 0, 3, 1, 0, 0), FX(STORE, 8, 6, 0, 0, FX_WORD_AT), FX(OUT, 0, 2, 0, 0, 0)};
    const uint64_t other[6][2]  = {FX(LOAD, 8, 0, 0, 0, FX_WORD_AT), FX(LTU, 0, 3, 0, 0, 0), FX(GUARD, 1, 4, 0, 0, 0), FX(ADD, 0, 3, 1, 0, 0), FX(STORE, 8, 6, 0, 0, FX_WORD_AT), FX(OUT, 0, 2, 0, 0, 0)};
    const uint64_t value[6][2]  = {FX(LOAD, 8, 0, 0, 0, FX_WORD_AT), FX(LTU, 0, 3, 0, 0, 0), FX(GUARD, 0, 4, 0, 0, 0), FX(ADD, 0, 3, 0, 0, 0), FX(STORE, 8, 6, 0, 0, FX_WORD_AT), FX(OUT, 0, 2, 0, 0, 0)};
    const uint64_t place[6][2]  = {FX(LOAD, 8, 0, 0, 0, FX_WORD_AT), FX(LTU, 0, 3, 0, 0, 0), FX(GUARD, 0, 4, 0, 0, 0), FX(ADD, 0, 3, 1, 0, 0), FX(STORE, 8, 6, 0, 0, FX_WORD_AT + 8U), FX(OUT, 0, 2, 0, 0, 0)};
    const uint64_t none[6][2]   = {FX(LOAD, 8, 0, 0, 0, FX_WORD_AT), FX(LTU, 0, 3, 0, 0, 0), FX(GUARD, 0, 4, 0, 0, 0), FX(ADD, 0, 3, 1, 0, 0), FX(0, 0, 0, 0, 0, 0),      FX(OUT, 0, 2, 0, 0, 0)};
    const uint64_t window[8][2] = {FX(LOAD, 8, 0, 0, 0, FX_WORD_AT), FX(LTU, 0, 3, 0, 0, 0), FX(GUARD, 0, 4, 0, 0, 0), FX(ADD, 0, 3, 1, 0, 0), FX(SUB, 0, 3, 0, 0, 0),
                                   FX(RANGE, 0, 7, 1, 0, 0), FX(STOREX, 8, 6, 8, 0, FX_WORD_AT), FX(OUT, 0, 2, 0, 0, 0)};
    const uint64_t unknown[6][2] = {FX(LOAD, 8, 0, 0, 0, FX_WORD_AT), FX(LTU, 0, 3, 0, 0, 0), FX(GUARD, 0, 4, 0, 0, 0), FX(ADD, 0, 3, 1, 0, 0), FX(STORE, 8, 6, 0, 0, FX_WORD_AT), FX(200, 0, 2, 0, 0, 0)};
    const struct { const char *what; const uint64_t (*ops)[2]; uint32_t n; uint64_t units; int32_t want; } t[] = {
        {"the recording's own tape", good, 6U, 6U, 1}, {"a dropped guard", open_, 6U, 6U, 0}, {"a guard the other way", other, 6U, 6U, 0},
        {"a store of another value", value, 6U, 6U, 0}, {"a store at another place", place, 6U, 6U, 0}, {"a dropped store", none, 6U, 6U, 0},
        {"a range that is too wide", window, 8U, 6U, 0}, {"other compute units", good, 6U, 7U, 0}, {"an unknown operation", unknown, 6U, 6U, -1}};
    uint64_t w[FX_WORDS];
    for (size_t i = 0U; i < sizeof(t) / sizeof(t[0]); i++) {
        const uint32_t n = certify_words(w, t[i].ops, t[i].n, t[i].units, 1);
        CHECK(trjitt_certify_fission_tape(ps, 1U, w, n) == t[i].want, t[i].what);
    }
    CHECK(trjitt_certify_fission_tape(ps, 1U, w, certify_words(w, good, 6U, 6U, 0)) == 0, "a tape that does not ask for its limit");
    const uint32_t n = certify_words(w, good, 6U, 6U, 1);
    CHECK(trjitt_certify_fission_tape(ps, 1U, w, n - 1U) == -1, "a certificate cut short");
    CHECK(trjitt_certify_fission_tape(ps, 0U, w, n) == 0, "a program that is not there");
    CHECK(trjitt_certify_fission_tape(NULL, 1U, w, n) == -1 && trjitt_certify_fission_tape(ps, 1U, NULL, n) == -1, "missing arguments");
    /* the program's account is left alone; what the other one holds is compared and raised, and is no balance */
    TrjittAccountRole role[2] = {{.role = 9U}, {.role = 9U}};
    CHECK(trjitt_certify_account_roles(ps, 1U, w, n, role, 2U) == 1 && role[0].role == TRJITT_ROLE_KEPT && role[1].role == TRJITT_ROLE_EXCLUSIVE, "the roles of its accounts");
    CHECK(trjitt_certify_account_roles(ps, 1U, w, n, role, 1U) == -1 && trjitt_certify_account_roles(ps, 1U, w, n, NULL, 2U) == -1, "roles for another number of accounts");
    CHECK(trjitt_certify_account_roles(ps, 1U, w, n - 1U, role, 2U) == -1, "roles from a certificate cut short");
    CHECK(trjitt_certify_account_roles(ps, 1U, w, certify_words(w, open_, 6U, 6U, 1), role, 2U) == 0, "no roles without a proof");
    trjitt_certify_program_free(ps[0]);
    printf("[certify] a tape is proved; without its guard, with another store, range or units it is refused PASS\n");
}

/* A 128-bit shift to the right, as compiler-builtins has it, and versions of it that shift wrongly. */
static void test_intrinsics(void) {
    SbpfWord prog[24] = {
        sbpf(0x85, 0, 1, 0, 1),   sbpf(0x95, 0, 0, 0, 0),
        sbpf(0xBF, 0, 1, 0, 0),   sbpf(0xBF, 1, 3, 0, 0),   sbpf(0x57, 1, 0, 0, 64), sbpf(0x55, 1, 0, 12, 0), sbpf(0x15, 3, 0, 15, 0),
        sbpf(0xBF, 1, 3, 0, 0),   sbpf(0x57, 1, 0, 0, 63),  sbpf(0xBF, 4, 0, 0, 0),  sbpf(0x7F, 4, 1, 0, 0),  sbpf(0x87, 3, 0, 0, 0),
        sbpf(0x57, 3, 0, 0, 63),  sbpf(0xBF, 0, 2, 0, 0),   sbpf(0x6F, 0, 3, 0, 0),  sbpf(0x4F, 0, 4, 0, 0),  sbpf(0x7F, 2, 1, 0, 0),
        sbpf(0x05, 0, 0, 4, 0),   sbpf(0x57, 3, 0, 0, 63),  sbpf(0x7F, 2, 3, 0, 0),  sbpf(0xBF, 0, 2, 0, 0),  sbpf(0xB7, 2, 0, 0, 0),
        sbpf(0xBF, 1, 2, 0, 0),   sbpf(0x95, 0, 0, 0, 0)};
    const struct { const char *what; uint32_t at; SbpfWord w; int32_t want; } t[] = {
        {"the shift", 0U, prog[0], 1}, {"no case for a shift by nothing", 6U, sbpf(0x15, 3, 0, 0, 0), 0}, {"the wrong half", 9U, sbpf(0xBF, 4, 2, 0, 0), 0},
        {"a shift that is one off", 11U, sbpf(0x07, 3, 0, 0, 1), 0}, {"a high word left behind", 21U, sbpf(0xB7, 5, 0, 0, 0), 0}, {"a loop", 17U, sbpf(0x05, 0, 0, -1, 0), 0}};
    for (size_t i = 0U; i < sizeof(t) / sizeof(t[0]); i++) {
        const SbpfWord was = prog[t[i].at];
        prog[t[i].at] = t[i].w;
        size_t len = 0U;
        uint8_t *elf = build_sbpf_elf(3U, (const uint8_t *)prog, sizeof(prog), NULL, 0U, 0ULL, &len);
        prog[t[i].at] = was;
        TrjittIntrinsic f = {0}, g = {0};
        CHECK(trjitt_host_scan_intrinsics(elf, (uint64_t)len, &f, 1U) == t[i].want, t[i].what);
        TrjittCertProgram *p = trjitt_certify_program(elf, (uint64_t)len);
        CHECK(p != NULL && trjitt_certify_intrinsic(p, 2ULL, &g) == t[i].want, t[i].what);
        if (t[i].want) {
            CHECK(f.entry_pc == 2ULL && f.kind == TRJITT_INTRINSIC_SHR128 && f.in_registers == 1U && f.frames_below == 0U && f.max_insns >= 17U && f.max_insns <= 22U, "what it is");
            CHECK(memcmp(&f, &g, sizeof(f)) == 0, "the same answer for the function alone");
            CHECK(trjitt_host_scan_intrinsics(elf, (uint64_t)len, NULL, 0U) == 1, "how many there are");
            CHECK(trjitt_certify_intrinsic(p, 0ULL, &g) == 0 && trjitt_certify_intrinsic(p, 1ULL << 40, &g) == 0, "a function that is something else, and none");
        }
        CHECK(trjitt_certify_intrinsic(NULL, 2ULL, &g) == -1 && trjitt_certify_intrinsic(p, 2ULL, NULL) == -1 && trjitt_host_scan_intrinsics(elf, 40U, &f, 1U) == -1, "missing arguments");
        trjitt_certify_program_free(p);
        free(elf);
    }
    printf("[intrinsics] a 128-bit shift is proved; five wrong ones are refused PASS\n");
}

int main(int argc, char **argv) {
    test_region_mem();
    test_certify_fission_tape();
    test_intrinsics();
    test_abi_version_parse_and_verify();
    test_host_entry();
    test_frame_bounds();
    test_presets();
    test_dispatch(LEAN_SVM_MODE_ON_THE_FLY);
    test_dispatch(LEAN_SVM_MODE_COMPACT);
    test_dispatch_boundaries();
    test_syscall_windows();
    test_reentrant_cache_rollover();
    test_exec_native_callreg_and_syscalls();
    test_run_elf_and_litesvm();

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--dlopen") == 0 && i + 1 < argc) {
            test_dlopen_shared_lib(argv[++i]);
        } else if (strcmp(argv[i], "--elf") == 0 && i + 1 < argc) {
            const char *path = argv[++i];
            FILE *f = fopen(path, "rb");
            CHECK(f != NULL, "open external ELF file");
            fseek(f, 0, SEEK_END);
            long sz = ftell(f);
            fseek(f, 0, SEEK_SET);
            CHECK(sz > 64, "external ELF size > 64");
            uint8_t *buf = (uint8_t *)malloc((size_t)sz);
            CHECK(buf != NULL, "malloc external ELF");
            CHECK(fread(buf, 1, (size_t)sz, f) == (size_t)sz, "read external ELF");
            fclose(f);
            LeanSvmElfInfo info;
            int64_t rc = lean_svm_jit_parse_elf(buf, (uint64_t)sz, &info);
            CHECK(rc == 0, "parse_elf external .so");
            printf("[ext-elf] %s: v%" PRIu64 ", .text=%" PRIu64 "B, .rodata=%" PRIu64 "B, entry_pc=%" PRIu64 " PASS\n",
                   path, info.sbpf_version, info.text_len, info.rodata_len, info.entry_pc);
            free(buf);
        }
    }

    printf("\n[ALL PASS] 10/10 include/lean_svm_jit.h C ABI conformance tests PASSED!\n");
    return 0;
}
