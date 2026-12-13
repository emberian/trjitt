#include <lean/lean.h>
#include <pthread.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

#if defined(__APPLE__)
#include <libkern/OSCacheControl.h>
#endif

/*
 * Canonical 48-bit user virtual-address bound: every mapped code/context/guest buffer
 * `[ptr, ptr + len)` AND its one-past-end pointer `ptr + len` must lie strictly below `2^47`
 * (`0x0000800000000000ULL`), i.e. `ptr + len < 2^47`.
 *
 * The bound is the x86-64 4-level-paging canonical low half (`LA48`). ARMv8-A with 48-bit VAs
 * (TTBR0, T0SZ = 16) admits user addresses up to `2^48`, so on AArch64 this is deliberately the
 * stricter x86-style bound: one guard predicate for both ISAs, and it also excludes 5-level paging
 * (`LA57` / `Sv57`) high mappings. The end pointer itself is required to be canonical (strict `<`
 * rather than `<=`) because emitted code and the cache-maintenance loops below materialize
 * one-past-end host pointers (stack tops, `[beg, end)` loop bounds). This is exactly the mechanized
 * `HostSpan.canonicalLa48` invariant (`base + len < 2^47`) in `Trjitt.Emit.MemAndCallSim.Arena`.
 */
#define TRJITT_LA48_USER_LIMIT (1ULL << 47)

/*
 * Native ABI context passed in x0 (AArch64) / rdi (SysV x86-64) to Lean-emitted
 * native machine code: `void (*jit_entry)(TrjittNativeCtx *ctx)`.
 *
 * `TrjittNativeCtx` is a DISTINCT ABI from `LeanSvmJitContext` (`include/lean_svm_jit.h`).
 * The two layouts share only the 0x68-byte prefix `regs[11]`, `cu`, `exit_code`, `syscall_id`
 * (+0x00..+0x67, statically asserted below). From +0x68 onward they diverge (`rodata_ptr` here vs.
 * `next_pc` there; every later field is shifted), so machine code emitted for one ABI must never be
 * handed the other's context. The C ABI shim converts explicitly through
 * `trjitt_from_lean_svm_ctx` / `trjitt_to_lean_svm_ctx`.
 *
 * Byte offsets:
 *   +0    (0x00) : uint64_t regs[11]     (88 bytes: r0..r10 at +0..+80)
 *   +88   (0x58) : int64_t  cu           (remaining compute units)
 *   +96   (0x60) : uint32_t exit_code    (matches Trjitt.Sbpf.ExitCode.toUInt32)
 *   +100  (0x64) : uint32_t syscall_id   (Murmur3-32 static syscall hash)
 *   +104  (0x68) : uint8_t *rodata_ptr
 *   +112  (0x70) : uint64_t rodata_len
 *   +120  (0x78) : uint8_t *stack_ptr
 *   +128  (0x80) : uint64_t stack_len
 *   +136  (0x88) : uint8_t *heap_ptr
 *   +144  (0x90) : uint64_t heap_len
 *   +152  (0x98) : uint8_t *input_ptr
 *   +160  (0xA0) : uint64_t input_len
 *   +168  (0xA8) : uint64_t rodata_vaddr (0x100000000 + offset for v0..v2; 0 for v3)
 *   +176  (0xB0) : int64_t (*syscall_trampoline)(struct TrjittNativeCtx *)
 *   +184  (0xB8) : void    *user_data    (optional host callback / LeanSvmJitContext*)
 *   +192  (0xC0) : uint64_t halt_pc      (written by the native code on every halt: the sBPF pc
 *                                          of the instruction that halted, as solana-sbpf reports)
 *   +200  (0xC8) : uint8_t *stack_wptr   \  store view of `stack`: `stack_ptr`, and `stack_len` if
 *   +208  (0xD0) : uint64_t stack_wlen   /  the region is writable, 0 if read-only
 *   +216  (0xD8) : uint8_t *heap_wptr    \  store view of `heap`
 *   +224  (0xE0) : uint64_t heap_wlen    /
 *   +232  (0xE8) : uint8_t *input_wptr   \  store view of `input`
 *   +240  (0xF0) : uint64_t input_wlen   /
 */
typedef struct TrjittNativeCtx TrjittNativeCtx;
typedef int64_t (*trjitt_syscall_cb_t)(TrjittNativeCtx *);

struct TrjittNativeCtx {
    uint64_t regs[11];
    int64_t  cu;
    uint32_t exit_code;
    uint32_t syscall_id;
    uint8_t *rodata_ptr;
    uint64_t rodata_len;
    uint8_t *stack_ptr;
    uint64_t stack_len;
    uint8_t *heap_ptr;
    uint64_t heap_len;
    uint8_t *input_ptr;
    uint64_t input_len;
    uint64_t rodata_vaddr;
    trjitt_syscall_cb_t syscall_trampoline;
    void    *user_data;
    uint64_t halt_pc;
    uint8_t *stack_wptr;
    uint64_t stack_wlen;
    uint8_t *heap_wptr;
    uint64_t heap_wlen;
    uint8_t *input_wptr;
    uint64_t input_wlen;
};

_Static_assert(offsetof(TrjittNativeCtx, regs) == 0x00, "TrjittNativeCtx.regs offset");
_Static_assert(offsetof(TrjittNativeCtx, cu) == 0x58, "TrjittNativeCtx.cu offset");
_Static_assert(offsetof(TrjittNativeCtx, exit_code) == 0x60, "TrjittNativeCtx.exit_code offset");
_Static_assert(offsetof(TrjittNativeCtx, syscall_id) == 0x64, "TrjittNativeCtx.syscall_id offset");
_Static_assert(offsetof(TrjittNativeCtx, rodata_ptr) == 0x68, "TrjittNativeCtx.rodata_ptr offset");
_Static_assert(offsetof(TrjittNativeCtx, input_len) == 0xA0, "TrjittNativeCtx.input_len offset");
_Static_assert(offsetof(TrjittNativeCtx, rodata_vaddr) == 0xA8, "TrjittNativeCtx.rodata_vaddr offset");
_Static_assert(offsetof(TrjittNativeCtx, syscall_trampoline) == 0xB0, "TrjittNativeCtx.syscall_trampoline offset");
_Static_assert(offsetof(TrjittNativeCtx, user_data) == 0xB8, "TrjittNativeCtx.user_data offset");
_Static_assert(offsetof(TrjittNativeCtx, halt_pc) == 0xC0, "TrjittNativeCtx.halt_pc offset");
_Static_assert(offsetof(TrjittNativeCtx, stack_wptr) == 0xC8, "TrjittNativeCtx.stack_wptr offset");
_Static_assert(offsetof(TrjittNativeCtx, heap_wptr) == 0xD8, "TrjittNativeCtx.heap_wptr offset");
_Static_assert(offsetof(TrjittNativeCtx, input_wlen) == 0xF0, "TrjittNativeCtx.input_wlen offset");
_Static_assert(sizeof(TrjittNativeCtx) == 0xF8, "TrjittNativeCtx size == 248");

/*
 * ABI-locked `LeanSvmJitContext` (`0xCC0` = 3264 bytes) matching `lean_svm_jit.h` byte-for-byte.
 */
typedef struct LeanSvmJitContext {
    uint64_t regs[11];            /* 0x00: sBPF r0..r10 */
    uint64_t cu_remaining;        /* 0x58: compute units remaining */
    uint32_t exit_code;           /* 0x60: LEAN_SVM_EXIT_* */
    uint32_t syscall_id;          /* 0x64: Murmur3-32 static syscall hash */
    uint64_t next_pc;             /* 0x68: next sBPF PC (slot index) */
    uint64_t call_depth;          /* 0x70: active call frames (0..64) */
    uint64_t rodata_ptr;          /* 0x78: host pointer to guest .rodata (read-only) */
    uint64_t rodata_len;          /* 0x80: length of guest .rodata */
    uint64_t stack_ptr;           /* 0x88: host pointer to guest stack (RW) */
    uint64_t stack_len;           /* 0x90: length of guest stack */
    uint64_t heap_ptr;            /* 0x98: host pointer to guest heap (RW) */
    uint64_t heap_len;            /* 0xA0: length of guest heap */
    uint64_t input_ptr;           /* 0xA8: host pointer to guest input (RW) */
    uint64_t input_len;           /* 0xB0: length of guest input */
    uint64_t syscall_trampoline;  /* 0xB8: optional `int64_t (*cb)(LeanSvmJitContext*)` */
    uint64_t call_frames[64][6];  /* 0xC0: shadow stack (r6..r10, return_pc) */
} LeanSvmJitContext;

_Static_assert(offsetof(LeanSvmJitContext, regs) == 0x00, "LeanSvmJitContext.regs offset");
_Static_assert(offsetof(LeanSvmJitContext, cu_remaining) == 0x58, "LeanSvmJitContext.cu_remaining offset");
_Static_assert(offsetof(LeanSvmJitContext, exit_code) == 0x60, "LeanSvmJitContext.exit_code offset");
_Static_assert(offsetof(LeanSvmJitContext, syscall_id) == 0x64, "LeanSvmJitContext.syscall_id offset");
_Static_assert(offsetof(LeanSvmJitContext, rodata_ptr) == 0x78, "LeanSvmJitContext.rodata_ptr offset");
_Static_assert(offsetof(LeanSvmJitContext, syscall_trampoline) == 0xB8, "LeanSvmJitContext.syscall_trampoline offset");
_Static_assert(offsetof(LeanSvmJitContext, call_frames) == 0xC0, "LeanSvmJitContext.call_frames offset");
_Static_assert(sizeof(LeanSvmJitContext) == 0xCC0, "LeanSvmJitContext size == 0xCC0 (3264 bytes)");

/* The ONLY layout the two context ABIs share: the 0x68-byte register/CU/exit/syscall prefix. */
_Static_assert(offsetof(TrjittNativeCtx, regs) == offsetof(LeanSvmJitContext, regs), "shared prefix: regs");
_Static_assert(offsetof(TrjittNativeCtx, cu) == offsetof(LeanSvmJitContext, cu_remaining), "shared prefix: cu");
_Static_assert(offsetof(TrjittNativeCtx, exit_code) == offsetof(LeanSvmJitContext, exit_code), "shared prefix: exit_code");
_Static_assert(offsetof(TrjittNativeCtx, syscall_id) == offsetof(LeanSvmJitContext, syscall_id), "shared prefix: syscall_id");
_Static_assert(offsetof(TrjittNativeCtx, rodata_ptr) == 0x68 && offsetof(LeanSvmJitContext, next_pc) == 0x68,
               "ABIs diverge at +0x68 (rodata_ptr vs next_pc)");

typedef int64_t (*lean_svm_syscall_cb_t)(LeanSvmJitContext *);
typedef void (*trjitt_fn_t)(TrjittNativeCtx *);

/* Exit code constants matching Trjitt.Sbpf.ExitCode.toUInt32 */
#define TRJITT_EXIT_OK              0U
#define TRJITT_EXIT_OOC             1U
#define TRJITT_EXIT_DIV_ZERO        2U
#define TRJITT_EXIT_ACCESS_VIOL     3U
#define TRJITT_EXIT_CALL_DEPTH      4U
#define TRJITT_EXIT_INVALID_CALL    5U
#define TRJITT_EXIT_OVERRUN         6U
#define TRJITT_EXIT_SYSCALL_ABORT   7U

/* Canonical Solana Murmur3-32 syscall hashes (match Trjitt.SvmSyscalls) */
#define TRJITT_SYS_ABORT                 0xb6fc1a11U
#define TRJITT_SYS_SOL_PANIC             0x686093bbU
#define TRJITT_SYS_SOL_LOG               0x207559bdU
#define TRJITT_SYS_SOL_LOG_64            0x5c2a3178U
#define TRJITT_SYS_SOL_LOG_COMPUTE_UNITS 0x52ba5096U
#define TRJITT_SYS_SOL_MEMCPY            0x717cc4a3U
#define TRJITT_SYS_SOL_MEMMOVE           0x434371f8U
#define TRJITT_SYS_SOL_MEMSET            0x3770fb22U
#define TRJITT_SYS_SOL_MEMCMP            0x5fdcde31U
#define TRJITT_SYS_SOL_GET_CLOCK_SYSVAR  0xd56b5fe9U
#define TRJITT_SYS_SOL_GET_RENT_SYSVAR   0xbf7188f6U
#define TRJITT_SYS_SOL_GET_SYSVAR        0x13c1b505U

static const uint8_t TRJITT_SYSVAR_RENT_ID[32] = {
    0x06, 0xa7, 0xd5, 0x17, 0x19, 0x2c, 0x5c, 0x51,
    0x21, 0x8c, 0xc9, 0x4c, 0x3d, 0x4a, 0xf1, 0x7f,
    0x58, 0xda, 0xee, 0x08, 0x9b, 0xa1, 0xfd, 0x44,
    0xe3, 0xdb, 0xd9, 0x8a, 0x00, 0x00, 0x00, 0x00
};

static const uint8_t TRJITT_SYSVAR_CLOCK_ID[32] = {
    0x06, 0xa7, 0xd5, 0x17, 0x18, 0xc7, 0x74, 0xc9,
    0x28, 0x56, 0x63, 0x98, 0x69, 0x1d, 0x5e, 0xb6,
    0x8b, 0x5e, 0xb8, 0xa3, 0x9b, 0x4b, 0x6d, 0x5c,
    0x73, 0x55, 0x5b, 0x21, 0x00, 0x00, 0x00, 0x00
};

static const uint8_t TRJITT_DEFAULT_RENT_IN_MEM[24] = {
    0x98, 0x0d, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40,
    0x32, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
};

static const uint8_t TRJITT_DEFAULT_CLOCK_BYTES[40] = {
    0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
};

#define TRJITT_MM_RODATA_DEFAULT 0x100000000ULL
#define TRJITT_MM_STACK_START    0x200000000ULL
#define TRJITT_MM_HEAP_START     0x300000000ULL
#define TRJITT_MM_INPUT_START    0x400000000ULL

static inline uint64_t trjitt_abs_diff_u64(uint64_t a, uint64_t b) {
    return (a >= b) ? (a - b) : (b - a);
}

static inline uint64_t trjitt_mem_op_cu_cost(uint64_t len) {
    uint64_t scaled = len / 250ULL;
    return (scaled >= 10ULL) ? scaled : 10ULL;
}

static inline int trjitt_consume_cu(TrjittNativeCtx *ctx, uint64_t cost) {
    if (ctx->cu < 0 || cost > (uint64_t)ctx->cu) {
        ctx->cu = -1;
        ctx->exit_code = TRJITT_EXIT_OOC;
        return 0;
    }
    ctx->cu = (int64_t)((uint64_t)ctx->cu - cost);
    return 1;
}

static inline int trjitt_translate_region_slice(
    uint64_t base_vaddr,
    uint8_t *host_ptr,
    uint64_t region_len,
    uint64_t vaddr,
    uint64_t len,
    uint8_t **out_ptr
) {
    if (vaddr < base_vaddr) return 0;
    uint64_t off = vaddr - base_vaddr;
    if (off > region_len || len > region_len - off) return 0;
    if (len == 0) {
        /* Zero-length slice: never form `host_ptr + off` (`NULL + 0` is undefined in C). */
        *out_ptr = NULL;
        return 1;
    }
    if (host_ptr == NULL) return 0;
    *out_ptr = host_ptr + off;
    return 1;
}

/* Priority order matches Trjitt.SvmSyscalls.readGuestSlice: stack -> input -> heap -> rodata. */
static inline int trjitt_translate_read(
    const TrjittNativeCtx *ctx,
    uint64_t vaddr,
    uint64_t len,
    const uint8_t **out_ptr
) {
    uint8_t *p = NULL;
    if (trjitt_translate_region_slice(TRJITT_MM_STACK_START, ctx->stack_ptr, ctx->stack_len, vaddr, len, &p) ||
        trjitt_translate_region_slice(TRJITT_MM_INPUT_START, ctx->input_ptr, ctx->input_len, vaddr, len, &p) ||
        trjitt_translate_region_slice(TRJITT_MM_HEAP_START,  ctx->heap_ptr,  ctx->heap_len,  vaddr, len, &p) ||
        trjitt_translate_region_slice(ctx->rodata_vaddr,     ctx->rodata_ptr, ctx->rodata_len, vaddr, len, &p)) {
        *out_ptr = p;
        return 1;
    }
    return 0;
}

/* Priority order matches Trjitt.SvmSyscalls.writeGuestSlice: stack -> input -> heap (rodata forbidden). */
static inline int trjitt_translate_write(
    const TrjittNativeCtx *ctx,
    uint64_t vaddr,
    uint64_t len,
    uint8_t **out_ptr
) {
    uint8_t *p = NULL;
    if (trjitt_translate_region_slice(TRJITT_MM_STACK_START, ctx->stack_ptr, ctx->stack_len, vaddr, len, &p) ||
        trjitt_translate_region_slice(TRJITT_MM_INPUT_START, ctx->input_ptr, ctx->input_len, vaddr, len, &p) ||
        trjitt_translate_region_slice(TRJITT_MM_HEAP_START,  ctx->heap_ptr,  ctx->heap_len,  vaddr, len, &p)) {
        *out_ptr = p;
        return 1;
    }
    return 0;
}

/*
 * Native Solana built-in syscall trampoline matching `Trjitt.SvmSyscalls.solanaBuiltinSyscallHandler`
 * bit-for-bit across registers, CU accounting, overlap enforcement, exit codes, and guest memory.
 */
static int64_t trjitt_solana_builtin_trampoline(TrjittNativeCtx *ctx) {
    uint32_t hash = ctx->syscall_id;
    uint64_t r1 = ctx->regs[1];
    uint64_t r2 = ctx->regs[2];
    uint64_t r3 = ctx->regs[3];
    uint64_t r4 = ctx->regs[4];

    switch (hash) {
    case TRJITT_SYS_ABORT:
        ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
        return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;

    case TRJITT_SYS_SOL_PANIC:
        if (!trjitt_consume_cu(ctx, r2)) return (int64_t)TRJITT_EXIT_OOC;
        ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
        return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;

    case TRJITT_SYS_SOL_LOG: {
        uint64_t cost = (r2 >= 100ULL) ? r2 : 100ULL;
        if (!trjitt_consume_cu(ctx, cost)) return (int64_t)TRJITT_EXIT_OOC;
        if (r2 > 0) {
            const uint8_t *msg_ptr = NULL;
            if (!trjitt_translate_read(ctx, r1, r2, &msg_ptr)) {
                ctx->exit_code = TRJITT_EXIT_ACCESS_VIOL;
                return (int64_t)TRJITT_EXIT_ACCESS_VIOL;
            }
        }
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_LOG_64:
    case TRJITT_SYS_SOL_LOG_COMPUTE_UNITS:
        if (!trjitt_consume_cu(ctx, 100ULL)) return (int64_t)TRJITT_EXIT_OOC;
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;

    case TRJITT_SYS_SOL_MEMCPY: {
        if (!trjitt_consume_cu(ctx, trjitt_mem_op_cu_cost(r3))) return (int64_t)TRJITT_EXIT_OOC;
        if (r3 > 0 && trjitt_abs_diff_u64(r1, r2) < r3) {
            ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
            return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
        }
        if (r3 > 0) {
            const uint8_t *src = NULL;
            uint8_t *dst = NULL;
            if (!trjitt_translate_read(ctx, r2, r3, &src) ||
                !trjitt_translate_write(ctx, r1, r3, &dst)) {
                ctx->exit_code = TRJITT_EXIT_ACCESS_VIOL;
                return (int64_t)TRJITT_EXIT_ACCESS_VIOL;
            }
            memcpy(dst, src, (size_t)r3);
        }
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_MEMMOVE: {
        if (!trjitt_consume_cu(ctx, trjitt_mem_op_cu_cost(r3))) return (int64_t)TRJITT_EXIT_OOC;
        if (r3 > 0) {
            const uint8_t *src = NULL;
            uint8_t *dst = NULL;
            if (!trjitt_translate_read(ctx, r2, r3, &src) ||
                !trjitt_translate_write(ctx, r1, r3, &dst)) {
                ctx->exit_code = TRJITT_EXIT_ACCESS_VIOL;
                return (int64_t)TRJITT_EXIT_ACCESS_VIOL;
            }
            memmove(dst, src, (size_t)r3);
        }
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_MEMSET: {
        if (!trjitt_consume_cu(ctx, trjitt_mem_op_cu_cost(r3))) return (int64_t)TRJITT_EXIT_OOC;
        if (r3 > 0) {
            uint8_t *dst = NULL;
            if (!trjitt_translate_write(ctx, r1, r3, &dst)) {
                ctx->exit_code = TRJITT_EXIT_ACCESS_VIOL;
                return (int64_t)TRJITT_EXIT_ACCESS_VIOL;
            }
            memset(dst, (int)(uint8_t)(r2 & 0xFFULL), (size_t)r3);
        }
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_MEMCMP: {
        if (!trjitt_consume_cu(ctx, trjitt_mem_op_cu_cost(r3))) return (int64_t)TRJITT_EXIT_OOC;
        const uint8_t *p1 = NULL;
        const uint8_t *p2 = NULL;
        if (r3 > 0) {
            if (!trjitt_translate_read(ctx, r1, r3, &p1) ||
                !trjitt_translate_read(ctx, r2, r3, &p2)) {
                ctx->exit_code = TRJITT_EXIT_ACCESS_VIOL;
                return (int64_t)TRJITT_EXIT_ACCESS_VIOL;
            }
        }
        uint8_t *out_res = NULL;
        if (!trjitt_translate_write(ctx, r4, 4ULL, &out_res)) {
            ctx->exit_code = TRJITT_EXIT_ACCESS_VIOL;
            return (int64_t)TRJITT_EXIT_ACCESS_VIOL;
        }
        int32_t diff = 0;
        for (uint64_t i = 0; i < r3; i++) {
            if (p1[i] != p2[i]) {
                diff = (int32_t)p1[i] - (int32_t)p2[i];
                break;
            }
        }
        uint32_t diff_le = (uint32_t)diff;
        out_res[0] = (uint8_t)(diff_le & 0xFFU);
        out_res[1] = (uint8_t)((diff_le >> 8) & 0xFFU);
        out_res[2] = (uint8_t)((diff_le >> 16) & 0xFFU);
        out_res[3] = (uint8_t)((diff_le >> 24) & 0xFFU);
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_GET_RENT_SYSVAR: {
        if (!trjitt_consume_cu(ctx, 124ULL)) return (int64_t)TRJITT_EXIT_OOC;
        if (r1 >= TRJITT_MM_INPUT_START || (r1 & 7ULL) != 0ULL) {
            ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
            return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
        }
        uint8_t *dst = NULL;
        if (!trjitt_translate_write(ctx, r1, 24ULL, &dst)) {
            ctx->exit_code = TRJITT_EXIT_ACCESS_VIOL;
            return (int64_t)TRJITT_EXIT_ACCESS_VIOL;
        }
        memcpy(dst, TRJITT_DEFAULT_RENT_IN_MEM, 24);
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_GET_CLOCK_SYSVAR: {
        if (!trjitt_consume_cu(ctx, 140ULL)) return (int64_t)TRJITT_EXIT_OOC;
        if (r1 >= TRJITT_MM_INPUT_START || (r1 & 7ULL) != 0ULL) {
            ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
            return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
        }
        uint8_t *dst = NULL;
        if (!trjitt_translate_write(ctx, r1, 40ULL, &dst)) {
            ctx->exit_code = TRJITT_EXIT_ACCESS_VIOL;
            return (int64_t)TRJITT_EXIT_ACCESS_VIOL;
        }
        memcpy(dst, TRJITT_DEFAULT_CLOCK_BYTES, 40);
        ctx->regs[0] = 0;
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    case TRJITT_SYS_SOL_GET_SYSVAR: {
        if (!trjitt_consume_cu(ctx, 100ULL + trjitt_mem_op_cu_cost(r4))) {
            return (int64_t)TRJITT_EXIT_OOC;
        }
        if (r2 >= TRJITT_MM_INPUT_START) {
            ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
            return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
        }
        const uint8_t *id_ptr = NULL;
        if (!trjitt_translate_read(ctx, r1, 32ULL, &id_ptr)) {
            ctx->exit_code = TRJITT_EXIT_ACCESS_VIOL;
            return (int64_t)TRJITT_EXIT_ACCESS_VIOL;
        }
        uint8_t *dst = NULL;
        if ((r4 > 0 && !trjitt_translate_write(ctx, r2, r4, &dst)) || (r3 + r4 < r3)) {
            ctx->exit_code = TRJITT_EXIT_ACCESS_VIOL;
            return (int64_t)TRJITT_EXIT_ACCESS_VIOL;
        }
        const uint8_t *whole = NULL;
        uint64_t whole_len = 0;
        if (memcmp(id_ptr, TRJITT_SYSVAR_RENT_ID, 32) == 0) {
            whole = TRJITT_DEFAULT_RENT_IN_MEM;
            whole_len = 17ULL;
        } else if (memcmp(id_ptr, TRJITT_SYSVAR_CLOCK_ID, 32) == 0) {
            whole = TRJITT_DEFAULT_CLOCK_BYTES;
            whole_len = 40ULL;
        }
        if (whole_len == 0) {
            ctx->regs[0] = 2;
        } else if (r3 + r4 > whole_len) {
            ctx->regs[0] = 1;
        } else {
            if (r4 > 0) memcpy(dst, whole + r3, (size_t)r4);
            ctx->regs[0] = 0;
        }
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }

    default:
        ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT;
        return (int64_t)TRJITT_EXIT_SYSCALL_ABORT;
    }
}

/*
 * Explicit `LeanSvmJitContext` (0xCC0) <-> `TrjittNativeCtx` (0xF8) conversion for the
 * `lean_svm_jit.h` drop-in shim (`ffi/lean_svm_jit_cabi.c`) and external syscall callbacks.
 *
 * Round-trip contract (`from` then native run then `to` on the SAME `LeanSvmJitContext`):
 *   - fields native code can change (`regs`, `cu`, `exit_code`, `syscall_id`) are written back;
 *   - every `LeanSvmJitContext` field `TrjittNativeCtx` does not model (`next_pc`, `call_depth`,
 *     `call_frames`, the region pointer/length fields) is never written by `to`, so it survives the
 *     round trip bit-for-bit. Trjitt native code runs a whole program to `exit` and keeps its call
 *     frames on the host stack, so it has no suspended `next_pc` / shadow-stack state to report;
 *   - `cu` is transferred as raw 64-bit two's-complement bits in both directions;
 *   - `exit_code` maps onto the coarser `LEAN_SVM_EXIT_*` enum: `INVALID_CALL` and `OVERRUN` both
 *     become `LEAN_SVM_EXIT_INVALID_OP` (the header has no finer code for them).
 */
static int64_t trjitt_lean_svm_cb_adapter(TrjittNativeCtx *ctx) {
    LeanSvmJitContext *svm = (LeanSvmJitContext *)ctx->user_data;
    if (!svm || svm->syscall_trampoline == 0) {
        return trjitt_solana_builtin_trampoline(ctx);
    }
    memcpy(svm->regs, ctx->regs, sizeof(ctx->regs));
    svm->cu_remaining = (uint64_t)ctx->cu;
    svm->exit_code = 0;
    svm->syscall_id = ctx->syscall_id;
    lean_svm_syscall_cb_t cb = (lean_svm_syscall_cb_t)(uintptr_t)svm->syscall_trampoline;
    int64_t rc = cb(svm);
    memcpy(ctx->regs, svm->regs, sizeof(ctx->regs));
    ctx->cu = (int64_t)svm->cu_remaining;
    if (rc == 0 && svm->exit_code == 0) {
        ctx->exit_code = TRJITT_EXIT_OK;
        return 0;
    }
    switch (svm->exit_code) {
    case 1: ctx->exit_code = TRJITT_EXIT_OOC; break;
    case 2: ctx->exit_code = TRJITT_EXIT_DIV_ZERO; break;
    case 3: ctx->exit_code = TRJITT_EXIT_ACCESS_VIOL; break;
    case 4: ctx->exit_code = TRJITT_EXIT_CALL_DEPTH; break;
    case 6: ctx->exit_code = TRJITT_EXIT_OVERRUN; break;
    default: ctx->exit_code = TRJITT_EXIT_SYSCALL_ABORT; break;
    }
    return (int64_t)ctx->exit_code;
}

void trjitt_from_lean_svm_ctx(
    TrjittNativeCtx *dst,
    LeanSvmJitContext *src,
    uint64_t rodata_vaddr
) {
    memset(dst, 0, sizeof(*dst));
    memcpy(dst->regs, src->regs, sizeof(dst->regs));
    dst->cu = (int64_t)src->cu_remaining;
    dst->exit_code = 0;
    dst->syscall_id = src->syscall_id;
    dst->rodata_ptr = (uint8_t *)(uintptr_t)src->rodata_ptr;
    dst->rodata_len = src->rodata_len;
    dst->stack_ptr  = (uint8_t *)(uintptr_t)src->stack_ptr;
    dst->stack_len  = src->stack_len;
    dst->heap_ptr   = (uint8_t *)(uintptr_t)src->heap_ptr;
    dst->heap_len   = src->heap_len;
    dst->input_ptr  = (uint8_t *)(uintptr_t)src->input_ptr;
    dst->input_len  = src->input_len;
    /* `lean_svm_jit.h` regions are all writable except rodata. */
    dst->stack_wptr = dst->stack_ptr;
    dst->stack_wlen = dst->stack_len;
    dst->heap_wptr  = dst->heap_ptr;
    dst->heap_wlen  = dst->heap_len;
    dst->input_wptr = dst->input_ptr;
    dst->input_wlen = dst->input_len;
    dst->rodata_vaddr = rodata_vaddr;
    dst->user_data = src;
    dst->syscall_trampoline = src->syscall_trampoline
        ? trjitt_lean_svm_cb_adapter
        : trjitt_solana_builtin_trampoline;
}

void trjitt_to_lean_svm_ctx(
    LeanSvmJitContext *dst,
    const TrjittNativeCtx *src
) {
    /* Writes ONLY the shared mutable prefix; see the round-trip contract above. */
    memcpy(dst->regs, src->regs, sizeof(dst->regs));
    dst->cu_remaining = (uint64_t)src->cu;
    dst->syscall_id = src->syscall_id;
    switch (src->exit_code) {
    case TRJITT_EXIT_OK:            dst->exit_code = 0; break; /* LEAN_SVM_EXIT_OK            */
    case TRJITT_EXIT_OOC:           dst->exit_code = 1; break; /* LEAN_SVM_EXIT_OOC           */
    case TRJITT_EXIT_DIV_ZERO:      dst->exit_code = 2; break; /* LEAN_SVM_EXIT_DIV_ZERO      */
    case TRJITT_EXIT_ACCESS_VIOL:   dst->exit_code = 3; break; /* LEAN_SVM_EXIT_MEM_VIOLATION */
    case TRJITT_EXIT_CALL_DEPTH:    dst->exit_code = 4; break; /* LEAN_SVM_EXIT_CALL_DEPTH    */
    case TRJITT_EXIT_SYSCALL_ABORT: dst->exit_code = 5; break; /* LEAN_SVM_EXIT_SYSCALL       */
    default:                        dst->exit_code = 6; break; /* LEAN_SVM_EXIT_INVALID_OP    */
    }
}

LEAN_EXPORT uint64_t trjitt_lean_svm_ctx_size(void) {
    return (uint64_t)sizeof(LeanSvmJitContext);
}

LEAN_EXPORT uint32_t trjitt_host_arch(void) {
#if defined(__aarch64__) || defined(_M_ARM64)
    return 1;
#elif defined(__x86_64__) || defined(_M_X64)
    return 2;
#else
    return 0;
#endif
}

static uint64_t monotonic_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

/*
 * Overflow-safe check of `ptr + len < 2^47` (bytes `[ptr, ptr + len)` AND the one-past-end
 * pointer are canonical; see `TRJITT_LA48_USER_LIMIT`). Never computes `ptr + len` itself.
 */
static int ptr_range_strictly_below_la48(const void *ptr, size_t len) {
    if (len == 0) return 1;
    if (ptr == NULL) return 0;
    uint64_t start = (uint64_t)(uintptr_t)ptr;
    if (start >= TRJITT_LA48_USER_LIMIT) return 0;
    /* `start + len < LIMIT`  <=>  `len < LIMIT - start` (no wrap: start < LIMIT). */
    if ((uint64_t)len >= (TRJITT_LA48_USER_LIMIT - start)) return 0;
    return 1;
}

static lean_obj_res mk_la48_error(const char *label, uint64_t addr, size_t len) {
    char msg[256];
    snprintf(msg, sizeof(msg),
             "trjitt_exec_native: %s buffer [0x%llx, +0x%zx) violates canonical LA48 (< 2^47) user-VA guard",
             label, (unsigned long long)addr, len);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res mk_byte_array_copy(const uint8_t *buf, size_t len) {
    lean_object *ba = lean_alloc_sarray(1, len, len);
    if (len > 0 && buf != NULL) {
        memcpy(lean_sarray_cptr(ba), buf, len);
    }
    return ba;
}

#if defined(__linux__) && defined(__aarch64__)
/*
 * Explicit ARMv8-A Linux I-cache coherency sequence (ARM ARM B2.4.4 / SafeJIT s8):
 * read `CTR_EL0` to discover minimum D-cache & I-cache line sizes, clean D-cache lines
 * to PoU (`dc cvau`), barrier (`dsb ish`), invalidate I-cache lines to PoU (`ic ivau`),
 * barrier (`dsb ish`), and synchronize instruction stream (`isb`).
 */
static void trjitt_arm64_linux_sync_icache(void *start, size_t len) {
    if (len == 0) return;
    uint64_t ctr_el0 = 0;
    __asm__ volatile("mrs %0, ctr_el0" : "=r"(ctr_el0));
    uintptr_t dline = (uintptr_t)4U << ((ctr_el0 >> 16) & 0xFU);
    uintptr_t iline = (uintptr_t)4U << (ctr_el0 & 0xFU);
    if (dline == 0) dline = 64;
    if (iline == 0) iline = 64;

    uintptr_t beg = (uintptr_t)start;
    uintptr_t end = beg + len;

    for (uintptr_t addr = beg & ~(dline - 1); addr < end; addr += dline) {
        __asm__ volatile("dc cvau, %0" :: "r"(addr) : "memory");
    }
    __asm__ volatile("dsb ish" ::: "memory");

    for (uintptr_t addr = beg & ~(iline - 1); addr < end; addr += iline) {
        __asm__ volatile("ic ivau, %0" :: "r"(addr) : "memory");
    }
    __asm__ volatile("dsb ish" ::: "memory");
    __asm__ volatile("isb" ::: "memory");
}
#endif

static lean_obj_res trjitt_exec_core(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    int enable_syscalls,
    uint32_t dirty_mask,
    uint64_t iters,
    int return_mem
) {
    size_t code_len = lean_sarray_size(code_ba);
    if (code_len == 0 || entry_off >= (uint64_t)code_len) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: empty code buffer or out-of-bounds entry_off")));
    }
#if defined(__aarch64__) || defined(_M_ARM64)
    if ((entry_off & 3ULL) != 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: unaligned AArch64 entry_off (must be 4-byte aligned)")));
    }
#endif

    long page_sz = sysconf(_SC_PAGESIZE);
    if (page_sz <= 0) page_sz = 4096;
    if (code_len > SIZE_MAX - (size_t)page_sz) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: code buffer length overflow")));
    }
    size_t map_len = ((code_len + (size_t)page_sz - 1) / (size_t)page_sz) * (size_t)page_sz;

#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    void *mem = mmap(NULL, map_len, PROT_READ | PROT_WRITE | PROT_EXEC,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
    if (mem == MAP_FAILED) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: Apple Silicon MAP_JIT mmap failed")));
    }
    if (!ptr_range_strictly_below_la48(mem, map_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)mem;
        munmap(mem, map_len);
        return mk_la48_error("code", bad, map_len);
    }
    pthread_jit_write_protect_np(0);
    memcpy(mem, lean_sarray_cptr(code_ba), code_len);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(mem, code_len);
#else
    void *mem = mmap(NULL, map_len, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: RW mmap failed")));
    }
    if (!ptr_range_strictly_below_la48(mem, map_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)mem;
        munmap(mem, map_len);
        return mk_la48_error("code", bad, map_len);
    }
    memcpy(mem, lean_sarray_cptr(code_ba), code_len);
    if (mprotect(mem, map_len, PROT_READ | PROT_EXEC) != 0) {
        munmap(mem, map_len);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: W^X mprotect(PROT_READ|PROT_EXEC) failed")));
    }
#if defined(__linux__) && defined(__aarch64__)
    trjitt_arm64_linux_sync_icache(mem, code_len);
#else
    __builtin___clear_cache((char *)mem, (char *)mem + code_len);
#endif
#endif

    size_t ro_len = lean_sarray_size(rodata_ba);
    size_t st_len = lean_sarray_size(stack_ba);
    size_t hp_len = lean_sarray_size(heap_ba);
    size_t in_len = lean_sarray_size(input_ba);

    const uint8_t *ro_src = ro_len ? lean_sarray_cptr(rodata_ba) : NULL;
    const uint8_t *st_src = st_len ? lean_sarray_cptr(stack_ba) : NULL;
    const uint8_t *hp_src = hp_len ? lean_sarray_cptr(heap_ba) : NULL;
    const uint8_t *in_src = in_len ? lean_sarray_cptr(input_ba) : NULL;

    uint8_t *st_buf = st_len ? (uint8_t *)malloc(st_len) : NULL;
    uint8_t *hp_buf = hp_len ? (uint8_t *)malloc(hp_len) : NULL;
    uint8_t *in_buf = in_len ? (uint8_t *)malloc(in_len) : NULL;

    if ((st_len && !st_buf) || (hp_len && !hp_buf) || (in_len && !in_buf)) {
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_exec_native: guest buffer allocation failed")));
    }

    TrjittNativeCtx ctx;
    memset(&ctx, 0, sizeof(ctx));

    if (!ptr_range_strictly_below_la48(&ctx, sizeof(ctx))) {
        uint64_t bad = (uint64_t)(uintptr_t)&ctx;
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("ctx", bad, sizeof(ctx));
    }
    if (!ptr_range_strictly_below_la48(ro_src, ro_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)ro_src;
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("rodata", bad, ro_len);
    }
    if (!ptr_range_strictly_below_la48(st_buf, st_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)st_buf;
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("stack", bad, st_len);
    }
    if (!ptr_range_strictly_below_la48(hp_buf, hp_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)hp_buf;
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("heap", bad, hp_len);
    }
    if (!ptr_range_strictly_below_la48(in_buf, in_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)in_buf;
        munmap(mem, map_len);
        free(st_buf);
        free(hp_buf);
        free(in_buf);
        return mk_la48_error("input", bad, in_len);
    }

    uint64_t seed_regs[11];
    memset(seed_regs, 0, sizeof(seed_regs));
    size_t n_regs = lean_array_size(init_regs);
    for (size_t i = 0; i < 11 && i < n_regs; i++) {
        seed_regs[i] = lean_unbox_uint64(lean_array_get_core(init_regs, i));
    }

    ctx.syscall_id = 0;
    ctx.rodata_ptr = (uint8_t *)ro_src;
    ctx.rodata_len = (uint64_t)ro_len;
    ctx.stack_ptr  = st_buf;
    ctx.stack_len  = (uint64_t)st_len;
    ctx.heap_ptr   = hp_buf;
    ctx.heap_len   = (uint64_t)hp_len;
    ctx.input_ptr  = in_buf;
    ctx.input_len  = (uint64_t)in_len;
    ctx.stack_wptr = ctx.stack_ptr;
    ctx.stack_wlen = ctx.stack_len;
    ctx.heap_wptr  = ctx.heap_ptr;
    ctx.heap_wlen  = ctx.heap_len;
    ctx.input_wptr = ctx.input_ptr;
    ctx.input_wlen = ctx.input_len;
    ctx.rodata_vaddr = rodata_vaddr;
    ctx.syscall_trampoline = enable_syscalls ? trjitt_solana_builtin_trampoline : NULL;
    ctx.user_data  = NULL;

    trjitt_fn_t fn = (trjitt_fn_t)((uint8_t *)mem + entry_off);
    if (iters == 0) iters = 1;

    if (st_len) memcpy(st_buf, st_src, st_len);
    if (hp_len) memcpy(hp_buf, hp_src, hp_len);
    if (in_len) memcpy(in_buf, in_src, in_len);

    const int reset_st = (st_len != 0) && ((dirty_mask & 1U) != 0);
    const int reset_hp = (hp_len != 0) && ((dirty_mask & 2U) != 0);
    const int reset_in = (in_len != 0) && ((dirty_mask & 4U) != 0);
    const int any_mem_reset = reset_st | reset_hp | reset_in;

    uint64_t t0 = monotonic_ns();
    for (uint64_t it = 0; it < iters; it++) {
        if (any_mem_reset && it > 0) {
            if (reset_st) memcpy(st_buf, st_src, st_len);
            if (reset_hp) memcpy(hp_buf, hp_src, hp_len);
            if (reset_in) memcpy(in_buf, in_src, in_len);
        }
        memcpy(ctx.regs, seed_regs, sizeof(seed_regs));
        ctx.cu = (int64_t)init_cu_bits;
        ctx.exit_code = 0;
        ctx.syscall_id = 0;
        ctx.halt_pc = UINT64_MAX;
        fn(&ctx);
    }
    uint64_t elapsed = monotonic_ns() - t0;

    lean_object *out_stack = NULL;
    lean_object *out_heap  = NULL;
    lean_object *out_input = NULL;
    if (return_mem) {
        out_stack = mk_byte_array_copy(st_buf, st_len);
        out_heap  = mk_byte_array_copy(hp_buf, hp_len);
        out_input = mk_byte_array_copy(in_buf, in_len);
    }

    munmap(mem, map_len);
    free(st_buf);
    free(hp_buf);
    free(in_buf);

    lean_object *out_regs = lean_mk_empty_array_with_capacity(lean_box(12));
    for (size_t i = 0; i < 11; i++) {
        out_regs = lean_array_push(out_regs, lean_box_uint64(ctx.regs[i]));
    }
    /* Full results carry `halt_pc` as a 12th element (solana-sbpf's `registers[11]`). */
    if (return_mem) {
        out_regs = lean_array_push(out_regs, lean_box_uint64(ctx.halt_pc));
    }

    if (!return_mem) {
        /* Build nested pair: (exit_code, (out_regs, (cu_bits, elapsed))) */
        lean_object *p3 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p3, 0, lean_box_uint64((uint64_t)ctx.cu));
        lean_ctor_set(p3, 1, lean_box_uint64(elapsed));

        lean_object *p2 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p2, 0, out_regs);
        lean_ctor_set(p2, 1, p3);

        lean_object *p1 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p1, 0, lean_box_uint32(ctx.exit_code));
        lean_ctor_set(p1, 1, p2);

        return lean_io_result_mk_ok(p1);
    }

    /* Build nested pair: (exit_code, (out_regs, (cu_bits, (elapsed, (out_stack, (out_heap, out_input)))))) */
    lean_object *pm2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pm2, 0, out_heap);
    lean_ctor_set(pm2, 1, out_input);

    lean_object *pm1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pm1, 0, out_stack);
    lean_ctor_set(pm1, 1, pm2);

    lean_object *p4 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p4, 0, lean_box_uint64(elapsed));
    lean_ctor_set(p4, 1, pm1);

    lean_object *p3 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p3, 0, lean_box_uint64((uint64_t)ctx.cu));
    lean_ctor_set(p3, 1, p4);

    lean_object *p2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p2, 0, out_regs);
    lean_ctor_set(p2, 1, p3);

    lean_object *p1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p1, 0, lean_box_uint32(ctx.exit_code));
    lean_ctor_set(p1, 1, p2);

    return lean_io_result_mk_ok(p1);
}

/*
 * Backwards-compatible FFI entry:
 * `IO (UInt32 × (Array UInt64 × (UInt64 × UInt64)))` = `(exitCode, finalRegs, finalCuBits, elapsedNs)`.
 */
LEAN_EXPORT lean_obj_res trjitt_exec_native(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint64_t iters
) {
    return trjitt_exec_core(code_ba, entry_off, init_regs, init_cu_bits,
                            rodata_ba, TRJITT_MM_RODATA_DEFAULT,
                            stack_ba, heap_ba, input_ba, 0, 7U, iters, 0);
}

/*
 * Masked multi-iteration native entry: resets only guest buffers selected by `dirty_mask`
 * (bit 0 = stack, bit 1 = heap, bit 2 = input) between iterations, avoiding wasted `memcpy`
 * resets on regions statically proven read-only.
 */
LEAN_EXPORT lean_obj_res trjitt_exec_native_masked(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint32_t dirty_mask,
    uint64_t iters
) {
    return trjitt_exec_core(code_ba, entry_off, init_regs, init_cu_bits,
                            rodata_ba, TRJITT_MM_RODATA_DEFAULT,
                            stack_ba, heap_ba, input_ba, 0, dirty_mask, iters, 0);
}

/*
 * Full readback FFI entry: returns final writable guest memory buffers `(stack, heap, input)`
 * in addition to `(exitCode, finalRegs, finalCuBits, elapsedNs)`.
 */
LEAN_EXPORT lean_obj_res trjitt_exec_native_full(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint64_t iters
) {
    return trjitt_exec_core(code_ba, entry_off, init_regs, init_cu_bits,
                            rodata_ba, TRJITT_MM_RODATA_DEFAULT,
                            stack_ba, heap_ba, input_ba, 0, 7U, iters, 1);
}

/*
 * SVM-enabled FFI entrypoints with explicit `.rodata` virtual base and built-in Solana syscall trampoline.
 * `dirty_mask` selects which guest buffers are reset between timed iterations (bit 0 = stack,
 * bit 1 = heap, bit 2 = input); callers that cannot prove a region read-only pass `7`.
 */
LEAN_EXPORT lean_obj_res trjitt_exec_native_svm(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint8_t enable_syscalls,
    uint32_t dirty_mask,
    uint64_t iters
) {
    return trjitt_exec_core(code_ba, entry_off, init_regs, init_cu_bits,
                            rodata_ba, rodata_vaddr,
                            stack_ba, heap_ba, input_ba, enable_syscalls ? 1 : 0, dirty_mask, iters, 0);
}

LEAN_EXPORT lean_obj_res trjitt_exec_native_svm_full(
    b_lean_obj_arg code_ba,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint8_t enable_syscalls,
    uint64_t iters
) {
    return trjitt_exec_core(code_ba, entry_off, init_regs, init_cu_bits,
                            rodata_ba, rodata_vaddr,
                            stack_ba, heap_ba, input_ba, enable_syscalls ? 1 : 0, 7U, iters, 1);
}

/* ============================================================================
 * Zero-Alloc Persistent W^X Native Arena (`TrjittArena`)
 *
 * Allocates ONE upfront W^X code region (MAP_JIT on Apple Silicon; RX arena on
 * Linux) and ONE upfront contiguous guest memory slab (both LA48-verified once
 * at creation). Warm `execSlot` calls perform:
 *   - 0 mmap / munmap syscalls
 *   - 0 mprotect / pthread_jit_write_protect_np transitions
 *   - 0 I-cache flushes
 *   - 0 malloc / free heap allocations
 *
 * Slot discipline: `install_code` bump-allocates and NEVER wraps; a full arena returns an explicit
 * out-of-capacity error. Every successful install is recorded in a slot table
 * `(offset, code_len, generation, valid)` and returns an opaque handle
 * `(generation << 32) | slot_index`. `exec_slot` rejects handles that were never issued, belong to
 * an earlier generation (invalidated by `reset`), or whose `entry_off` lies outside that slot's own
 * installed code bytes. Generations start at 1, so the zero handle is never valid.
 *
 * Concurrency: one mutex per arena serializes install / reset / stats / exec, because execution
 * shares the guest slabs and (on Linux) installs re-`mprotect` code pages other slots live on.
 * ============================================================================ */

typedef struct {
    size_t   offset;
    size_t   code_len;
    uint32_t generation;
    uint8_t  valid;
} TrjittArenaSlot;

typedef struct {
    pthread_mutex_t lock;
    uint8_t *code_base;
    size_t   code_cap;
    size_t   code_used;
    size_t   page_sz;
    uint8_t *mem_slab;
    size_t   mem_slab_len;
    uint8_t *stack_buf;
    size_t   stack_cap;
    uint8_t *heap_buf;
    size_t   heap_cap;
    uint8_t *input_buf;
    size_t   input_cap;
    TrjittArenaSlot *slots;
    uint32_t slot_count;
    uint32_t slot_cap;
    uint32_t generation;
    uint64_t install_count;
    uint64_t exec_count;
} TrjittArena;

static lean_external_class *g_trjitt_arena_class = NULL;
static pthread_once_t g_trjitt_arena_once = PTHREAD_ONCE_INIT;

static void trjitt_arena_finalizer(void *ptr) {
    TrjittArena *a = (TrjittArena *)ptr;
    if (!a) return;
    if (a->code_base && a->code_cap > 0) {
        munmap(a->code_base, a->code_cap);
    }
    if (a->mem_slab && a->mem_slab_len > 0) {
        munmap(a->mem_slab, a->mem_slab_len);
    }
    free(a->slots);
    pthread_mutex_destroy(&a->lock);
    free(a);
}

static void trjitt_arena_foreach(void *ptr, b_lean_obj_arg f) {
    (void)ptr;
    (void)f;
}

static void init_trjitt_arena_class(void) {
    g_trjitt_arena_class = lean_register_external_class(
        trjitt_arena_finalizer, trjitt_arena_foreach);
}

static lean_external_class *get_trjitt_arena_class(void) {
    pthread_once(&g_trjitt_arena_once, init_trjitt_arena_class);
    return g_trjitt_arena_class;
}

static int round_up_checked(size_t val, size_t align, size_t *out) {
    if (align == 0) return 0;
    if (val > SIZE_MAX - (align - 1)) return 0;
    *out = ((val + align - 1) / align) * align;
    return 1;
}

LEAN_EXPORT lean_obj_res trjitt_arena_create(
    uint64_t code_cap_req,
    uint64_t stack_cap_req,
    uint64_t heap_cap_req,
    uint64_t input_cap_req
) {
    long page_sz_l = sysconf(_SC_PAGESIZE);
    size_t page_sz = (page_sz_l > 0) ? (size_t)page_sz_l : 4096U;

    size_t code_req = (code_cap_req == 0) ? page_sz : (size_t)code_cap_req;
    size_t code_cap = 0;
    if (!round_up_checked(code_req, page_sz, &code_cap) || code_cap == 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: code capacity overflow")));
    }

    size_t st_cap = (size_t)stack_cap_req;
    size_t hp_cap = (size_t)heap_cap_req;
    size_t in_cap = (size_t)input_cap_req;
    size_t st_aligned = 0, hp_aligned = 0, in_aligned = 0;
    if (!round_up_checked(st_cap, 16U, &st_aligned) ||
        !round_up_checked(hp_cap, 16U, &hp_aligned) ||
        !round_up_checked(in_cap, 16U, &in_aligned)) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: guest buffer capacity overflow")));
    }
    if (st_aligned > SIZE_MAX - hp_aligned ||
        st_aligned + hp_aligned > SIZE_MAX - in_aligned) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: guest slab size overflow")));
    }
    size_t raw_slab = st_aligned + hp_aligned + in_aligned;
    size_t slab_len = 0;
    if (!round_up_checked(raw_slab > 0 ? raw_slab : page_sz, page_sz, &slab_len)) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: guest slab page-alignment overflow")));
    }

#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    void *code_mem = mmap(NULL, code_cap, PROT_READ | PROT_WRITE | PROT_EXEC,
                          MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
#else
    void *code_mem = mmap(NULL, code_cap, PROT_READ | PROT_EXEC,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
#endif
    if (code_mem == MAP_FAILED) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: W^X code arena mmap failed")));
    }
    if (!ptr_range_strictly_below_la48(code_mem, code_cap)) {
        uint64_t bad = (uint64_t)(uintptr_t)code_mem;
        munmap(code_mem, code_cap);
        return mk_la48_error("arena-code", bad, code_cap);
    }

    void *slab_mem = mmap(NULL, slab_len, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (slab_mem == MAP_FAILED) {
        munmap(code_mem, code_cap);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: guest memory slab mmap failed")));
    }
    if (!ptr_range_strictly_below_la48(slab_mem, slab_len)) {
        uint64_t bad = (uint64_t)(uintptr_t)slab_mem;
        munmap(code_mem, code_cap);
        munmap(slab_mem, slab_len);
        return mk_la48_error("arena-slab", bad, slab_len);
    }

    TrjittArena *a = (TrjittArena *)calloc(1, sizeof(TrjittArena));
    if (!a) {
        munmap(code_mem, code_cap);
        munmap(slab_mem, slab_len);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: arena struct allocation failed")));
    }
    if (pthread_mutex_init(&a->lock, NULL) != 0) {
        free(a);
        munmap(code_mem, code_cap);
        munmap(slab_mem, slab_len);
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_create: arena mutex initialization failed")));
    }

    a->code_base     = (uint8_t *)code_mem;
    a->code_cap      = code_cap;
    a->code_used     = 0;
    a->page_sz       = page_sz;
    a->mem_slab      = (uint8_t *)slab_mem;
    a->mem_slab_len  = slab_len;
    a->stack_buf     = (uint8_t *)slab_mem;
    a->stack_cap     = st_cap;
    a->heap_buf      = (uint8_t *)slab_mem + st_aligned;
    a->heap_cap      = hp_cap;
    a->input_buf     = (uint8_t *)slab_mem + st_aligned + hp_aligned;
    a->input_cap     = in_cap;
    a->slots         = NULL;
    a->slot_count    = 0;
    a->slot_cap      = 0;
    a->generation    = 1;
    a->install_count = 0;
    a->exec_count    = 0;

    lean_object *ext = lean_alloc_external(get_trjitt_arena_class(), a);
    return lean_io_result_mk_ok(ext);
}

static lean_obj_res trjitt_arena_err(TrjittArena *a, const char *msg) {
    pthread_mutex_unlock(&a->lock);
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

LEAN_EXPORT lean_obj_res trjitt_arena_install_code(
    b_lean_obj_arg arena_obj,
    b_lean_obj_arg code_ba
) {
    TrjittArena *a = (TrjittArena *)lean_get_external_data(arena_obj);
    size_t code_len = lean_sarray_size(code_ba);
    pthread_mutex_lock(&a->lock);
    if (code_len == 0 || code_len > a->code_cap) {
        return trjitt_arena_err(a,
            "trjitt_arena_install_code: empty code buffer or exceeds arena capacity");
    }

    size_t aligned_len = 0;
    if (!round_up_checked(code_len, 16U, &aligned_len) || aligned_len > a->code_cap) {
        return trjitt_arena_err(a,
            "trjitt_arena_install_code: aligned code length exceeds arena capacity");
    }

    /* Bump-allocate a 16-byte-aligned slot. A full arena is an explicit error: never wrap and
     * silently overwrite code that live slot handles still denote. */
    if (aligned_len > a->code_cap - a->code_used) {
        char msg[192];
        snprintf(msg, sizeof(msg),
                 "trjitt_arena_install_code: arena out of code capacity (need %zu B, %zu of %zu B used); "
                 "Arena.reset invalidates all slots and reclaims the arena",
                 aligned_len, a->code_used, a->code_cap);
        return trjitt_arena_err(a, msg);
    }
    if (a->slot_count == UINT32_MAX) {
        return trjitt_arena_err(a, "trjitt_arena_install_code: slot table index space exhausted");
    }
    if (a->slot_count == a->slot_cap) {
        uint32_t new_cap = (a->slot_cap == 0) ? 16U
                         : (a->slot_cap > UINT32_MAX / 2U ? UINT32_MAX : a->slot_cap * 2U);
        TrjittArenaSlot *grown =
            (TrjittArenaSlot *)realloc(a->slots, (size_t)new_cap * sizeof(TrjittArenaSlot));
        if (!grown) {
            return trjitt_arena_err(a, "trjitt_arena_install_code: slot table allocation failed");
        }
        a->slots = grown;
        a->slot_cap = new_cap;
    }
    size_t slot_off = a->code_used;
    uint8_t *dst = a->code_base + slot_off;

#if defined(__APPLE__) && (defined(__aarch64__) || defined(_M_ARM64))
    pthread_jit_write_protect_np(0);
    memcpy(dst, lean_sarray_cptr(code_ba), code_len);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(dst, code_len);
#else
    uintptr_t p_mask = ~(uintptr_t)(a->page_sz - 1);
    uintptr_t p_beg = ((uintptr_t)dst) & p_mask;
    uintptr_t p_end = (((uintptr_t)dst + code_len) + a->page_sz - 1) & p_mask;
    size_t p_len = (size_t)(p_end - p_beg);
    if (mprotect((void *)p_beg, p_len, PROT_READ | PROT_WRITE) != 0) {
        return trjitt_arena_err(a,
            "trjitt_arena_install_code: W^X mprotect(PROT_READ|PROT_WRITE) failed");
    }
    memcpy(dst, lean_sarray_cptr(code_ba), code_len);
    if (mprotect((void *)p_beg, p_len, PROT_READ | PROT_EXEC) != 0) {
        return trjitt_arena_err(a,
            "trjitt_arena_install_code: W^X mprotect(PROT_READ|PROT_EXEC) failed");
    }
#if defined(__linux__) && defined(__aarch64__)
    trjitt_arm64_linux_sync_icache(dst, code_len);
#else
    __builtin___clear_cache((char *)dst, (char *)dst + code_len);
#endif
#endif

    uint32_t idx = a->slot_count;
    a->slots[idx].offset     = slot_off;
    a->slots[idx].code_len   = code_len;
    a->slots[idx].generation = a->generation;
    a->slots[idx].valid      = 1;
    a->slot_count = idx + 1;
    a->code_used = slot_off + aligned_len;
    a->install_count += 1;
    uint64_t handle = ((uint64_t)a->generation << 32) | (uint64_t)idx;
    pthread_mutex_unlock(&a->lock);
    return lean_io_result_mk_ok(lean_box_uint64(handle));
}

LEAN_EXPORT lean_obj_res trjitt_arena_reset(b_lean_obj_arg arena_obj) {
    TrjittArena *a = (TrjittArena *)lean_get_external_data(arena_obj);
    pthread_mutex_lock(&a->lock);
    if (a->generation == UINT32_MAX) {
        return trjitt_arena_err(a, "trjitt_arena_reset: slot generation space exhausted");
    }
    for (uint32_t i = 0; i < a->slot_count; i++) {
        a->slots[i].valid = 0;
    }
    a->slot_count = 0;
    a->code_used = 0;
    a->generation += 1;
    pthread_mutex_unlock(&a->lock);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res trjitt_arena_stats(b_lean_obj_arg arena_obj) {
    TrjittArena *a = (TrjittArena *)lean_get_external_data(arena_obj);
    pthread_mutex_lock(&a->lock);
    uint64_t used = (uint64_t)a->code_used;
    uint64_t cap = (uint64_t)a->code_cap;
    uint64_t installs = a->install_count;
    uint64_t execs = a->exec_count;
    uint64_t slots = (uint64_t)a->slot_count;
    uint64_t gen = (uint64_t)a->generation;
    pthread_mutex_unlock(&a->lock);

    /* (used, (cap, (installs, (execs, (slots, generation))))) */
    lean_object *p5 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p5, 0, lean_box_uint64(slots));
    lean_ctor_set(p5, 1, lean_box_uint64(gen));

    lean_object *p4 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p4, 0, lean_box_uint64(execs));
    lean_ctor_set(p4, 1, p5);

    lean_object *p3 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p3, 0, lean_box_uint64(installs));
    lean_ctor_set(p3, 1, p4);

    lean_object *p2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p2, 0, lean_box_uint64(cap));
    lean_ctor_set(p2, 1, p3);

    lean_object *p1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p1, 0, lean_box_uint64(used));
    lean_ctor_set(p1, 1, p2);

    return lean_io_result_mk_ok(p1);
}

/* Caller holds `a->lock`; every return path below leaves it held. */
static lean_obj_res trjitt_arena_exec_locked(
    TrjittArena *a,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    int enable_syscalls,
    uint32_t dirty_mask,
    uint64_t iters,
    int return_mem
) {
    uint32_t slot_gen = (uint32_t)(slot_handle >> 32);
    uint32_t slot_idx = (uint32_t)(slot_handle & 0xFFFFFFFFULL);
    if (slot_gen != a->generation || slot_idx >= a->slot_count || !a->slots[slot_idx].valid ||
        a->slots[slot_idx].generation != slot_gen) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot: stale, reset, or never-installed arena slot handle")));
    }
    const TrjittArenaSlot *slot = &a->slots[slot_idx];
    if (entry_off >= (uint64_t)slot->code_len) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot: entryOff outside the slot's installed code bytes")));
    }
    uint64_t total_off = (uint64_t)slot->offset + entry_off;
#if defined(__aarch64__) || defined(_M_ARM64)
    if ((total_off & 3ULL) != 0) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot: unaligned AArch64 entry offset (must be 4-byte aligned)")));
    }
#endif

    size_t ro_len = lean_sarray_size(rodata_ba);
    size_t st_len = lean_sarray_size(stack_ba);
    size_t hp_len = lean_sarray_size(heap_ba);
    size_t in_len = lean_sarray_size(input_ba);

    if (st_len > a->stack_cap || hp_len > a->heap_cap || in_len > a->input_cap) {
        return lean_io_result_mk_error(lean_mk_io_user_error(
            lean_mk_string("trjitt_arena_exec_slot: guest memory buffer exceeds persistent arena slab capacity")));
    }

    const uint8_t *ro_src = ro_len ? lean_sarray_cptr(rodata_ba) : NULL;
    const uint8_t *st_src = st_len ? lean_sarray_cptr(stack_ba) : NULL;
    const uint8_t *hp_src = hp_len ? lean_sarray_cptr(heap_ba) : NULL;
    const uint8_t *in_src = in_len ? lean_sarray_cptr(input_ba) : NULL;

    TrjittNativeCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    if (!ptr_range_strictly_below_la48(&ctx, sizeof(ctx))) {
        return mk_la48_error("arena-ctx", (uint64_t)(uintptr_t)&ctx, sizeof(ctx));
    }
    if (!ptr_range_strictly_below_la48(ro_src, ro_len)) {
        return mk_la48_error("arena-rodata", (uint64_t)(uintptr_t)ro_src, ro_len);
    }

    uint64_t seed_regs[11];
    memset(seed_regs, 0, sizeof(seed_regs));
    size_t n_regs = lean_array_size(init_regs);
    for (size_t i = 0; i < 11 && i < n_regs; i++) {
        seed_regs[i] = lean_unbox_uint64(lean_array_get_core(init_regs, i));
    }

    uint8_t *st_buf = st_len ? a->stack_buf : NULL;
    uint8_t *hp_buf = hp_len ? a->heap_buf  : NULL;
    uint8_t *in_buf = in_len ? a->input_buf : NULL;

    ctx.syscall_id = 0;
    ctx.rodata_ptr = (uint8_t *)ro_src;
    ctx.rodata_len = (uint64_t)ro_len;
    ctx.stack_ptr  = st_buf;
    ctx.stack_len  = (uint64_t)st_len;
    ctx.heap_ptr   = hp_buf;
    ctx.heap_len   = (uint64_t)hp_len;
    ctx.input_ptr  = in_buf;
    ctx.input_len  = (uint64_t)in_len;
    ctx.stack_wptr = ctx.stack_ptr;
    ctx.stack_wlen = ctx.stack_len;
    ctx.heap_wptr  = ctx.heap_ptr;
    ctx.heap_wlen  = ctx.heap_len;
    ctx.input_wptr = ctx.input_ptr;
    ctx.input_wlen = ctx.input_len;
    ctx.rodata_vaddr = rodata_vaddr;
    ctx.syscall_trampoline = enable_syscalls ? trjitt_solana_builtin_trampoline : NULL;
    ctx.user_data  = NULL;

    trjitt_fn_t fn = (trjitt_fn_t)(a->code_base + total_off);
    if (iters == 0) iters = 1;

    if (st_len) memcpy(st_buf, st_src, st_len);
    if (hp_len) memcpy(hp_buf, hp_src, hp_len);
    if (in_len) memcpy(in_buf, in_src, in_len);

    const int reset_st = (st_len != 0) && ((dirty_mask & 1U) != 0);
    const int reset_hp = (hp_len != 0) && ((dirty_mask & 2U) != 0);
    const int reset_in = (in_len != 0) && ((dirty_mask & 4U) != 0);
    const int any_mem_reset = reset_st | reset_hp | reset_in;

    uint64_t t0 = monotonic_ns();
    for (uint64_t it = 0; it < iters; it++) {
        if (any_mem_reset && it > 0) {
            if (reset_st) memcpy(st_buf, st_src, st_len);
            if (reset_hp) memcpy(hp_buf, hp_src, hp_len);
            if (reset_in) memcpy(in_buf, in_src, in_len);
        }
        memcpy(ctx.regs, seed_regs, sizeof(seed_regs));
        ctx.cu = (int64_t)init_cu_bits;
        ctx.exit_code = 0;
        ctx.syscall_id = 0;
        ctx.halt_pc = UINT64_MAX;
        fn(&ctx);
    }
    uint64_t elapsed = monotonic_ns() - t0;
    a->exec_count += iters;

    lean_object *out_stack = NULL;
    lean_object *out_heap  = NULL;
    lean_object *out_input = NULL;
    if (return_mem) {
        out_stack = mk_byte_array_copy(st_buf, st_len);
        out_heap  = mk_byte_array_copy(hp_buf, hp_len);
        out_input = mk_byte_array_copy(in_buf, in_len);
    }

    lean_object *out_regs = lean_mk_empty_array_with_capacity(lean_box(12));
    for (size_t i = 0; i < 11; i++) {
        out_regs = lean_array_push(out_regs, lean_box_uint64(ctx.regs[i]));
    }
    /* Full results carry `halt_pc` as a 12th element (solana-sbpf's `registers[11]`). */
    if (return_mem) {
        out_regs = lean_array_push(out_regs, lean_box_uint64(ctx.halt_pc));
    }

    if (!return_mem) {
        lean_object *p3 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p3, 0, lean_box_uint64((uint64_t)ctx.cu));
        lean_ctor_set(p3, 1, lean_box_uint64(elapsed));

        lean_object *p2 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p2, 0, out_regs);
        lean_ctor_set(p2, 1, p3);

        lean_object *p1 = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(p1, 0, lean_box_uint32(ctx.exit_code));
        lean_ctor_set(p1, 1, p2);

        return lean_io_result_mk_ok(p1);
    }

    lean_object *pm2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pm2, 0, out_heap);
    lean_ctor_set(pm2, 1, out_input);

    lean_object *pm1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pm1, 0, out_stack);
    lean_ctor_set(pm1, 1, pm2);

    lean_object *p4 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p4, 0, lean_box_uint64(elapsed));
    lean_ctor_set(p4, 1, pm1);

    lean_object *p3 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p3, 0, lean_box_uint64((uint64_t)ctx.cu));
    lean_ctor_set(p3, 1, p4);

    lean_object *p2 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p2, 0, out_regs);
    lean_ctor_set(p2, 1, p3);

    lean_object *p1 = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(p1, 0, lean_box_uint32(ctx.exit_code));
    lean_ctor_set(p1, 1, p2);

    return lean_io_result_mk_ok(p1);
}

static lean_obj_res trjitt_arena_exec_core(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    int enable_syscalls,
    uint32_t dirty_mask,
    uint64_t iters,
    int return_mem
) {
    TrjittArena *a = (TrjittArena *)lean_get_external_data(arena_obj);
    pthread_mutex_lock(&a->lock);
    lean_obj_res r = trjitt_arena_exec_locked(a, slot_handle, entry_off, init_regs, init_cu_bits,
                                              rodata_ba, rodata_vaddr, stack_ba, heap_ba, input_ba,
                                              enable_syscalls, dirty_mask, iters, return_mem);
    pthread_mutex_unlock(&a->lock);
    return r;
}

LEAN_EXPORT lean_obj_res trjitt_arena_exec_slot(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint64_t iters
) {
    return trjitt_arena_exec_core(arena_obj, slot_handle, entry_off, init_regs, init_cu_bits,
                                  rodata_ba, TRJITT_MM_RODATA_DEFAULT,
                                  stack_ba, heap_ba, input_ba, 0, 7U, iters, 0);
}

LEAN_EXPORT lean_obj_res trjitt_arena_exec_slot_masked(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint32_t dirty_mask,
    uint64_t iters
) {
    return trjitt_arena_exec_core(arena_obj, slot_handle, entry_off, init_regs, init_cu_bits,
                                  rodata_ba, TRJITT_MM_RODATA_DEFAULT,
                                  stack_ba, heap_ba, input_ba, 0, dirty_mask, iters, 0);
}

LEAN_EXPORT lean_obj_res trjitt_arena_exec_slot_full(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint64_t iters
) {
    return trjitt_arena_exec_core(arena_obj, slot_handle, entry_off, init_regs, init_cu_bits,
                                  rodata_ba, TRJITT_MM_RODATA_DEFAULT,
                                  stack_ba, heap_ba, input_ba, 0, 7U, iters, 1);
}

LEAN_EXPORT lean_obj_res trjitt_arena_exec_slot_svm(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint8_t enable_syscalls,
    uint32_t dirty_mask,
    uint64_t iters
) {
    return trjitt_arena_exec_core(arena_obj, slot_handle, entry_off, init_regs, init_cu_bits,
                                  rodata_ba, rodata_vaddr,
                                  stack_ba, heap_ba, input_ba, enable_syscalls ? 1 : 0, dirty_mask, iters, 0);
}

LEAN_EXPORT lean_obj_res trjitt_arena_exec_slot_svm_full(
    b_lean_obj_arg arena_obj,
    uint64_t slot_handle,
    uint64_t entry_off,
    b_lean_obj_arg init_regs,
    uint64_t init_cu_bits,
    b_lean_obj_arg rodata_ba,
    uint64_t rodata_vaddr,
    b_lean_obj_arg stack_ba,
    b_lean_obj_arg heap_ba,
    b_lean_obj_arg input_ba,
    uint8_t enable_syscalls,
    uint64_t iters
) {
    return trjitt_arena_exec_core(arena_obj, slot_handle, entry_off, init_regs, init_cu_bits,
                                  rodata_ba, rodata_vaddr,
                                  stack_ba, heap_ba, input_ba, enable_syscalls ? 1 : 0, 7U, iters, 1);
}
