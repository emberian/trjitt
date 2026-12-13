/*
 * trjitt_host.h
 * Host-embedding C ABI for the trjitt verified sBPF JIT: compile one sBPF `.text` once,
 * then execute it many times against a host-owned `TrjittNativeCtx` (the exact context
 * layout Lean-emitted native code is proved against).
 *
 * Differences from `lean_svm_jit.h`:
 *   - compilation and execution are split (no per-call content hashing);
 *   - each compiled program owns its own W^X mapping and is released with
 *     `trjitt_host_free`;
 *   - the context is `TrjittNativeCtx` itself, so the host sets `rodata_vaddr`,
 *     `syscall_trampoline` and `user_data` directly.
 */
#ifndef TRJITT_HOST_H
#define TRJITT_HOST_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Native exit codes written to `TrjittNativeCtx.exit_code` (`Trjitt.Sbpf.ExitCode.toUInt32`). */
#define TRJITT_HOST_EXIT_OK              0U
#define TRJITT_HOST_EXIT_OOC             1U
#define TRJITT_HOST_EXIT_DIV_ZERO        2U
#define TRJITT_HOST_EXIT_ACCESS_VIOL     3U
#define TRJITT_HOST_EXIT_CALL_DEPTH      4U
#define TRJITT_HOST_EXIT_INVALID_CALL    5U
#define TRJITT_HOST_EXIT_OVERRUN         6U
#define TRJITT_HOST_EXIT_SYSCALL_ABORT   7U

typedef struct TrjittNativeCtx TrjittNativeCtx;
typedef int64_t (*trjitt_host_syscall_cb_t)(TrjittNativeCtx *);

/* `0xF8` = 248 bytes; byte-identical to `struct TrjittNativeCtx` in `ffi/trjitt_ffi.c`.
 * A syscall callback reads `syscall_id`, `regs`, `cu`; it may rewrite `regs` and `cu`;
 * it stops execution by writing a non-zero `exit_code` (native code then exits with it). */
struct TrjittNativeCtx {
    uint64_t regs[11];                          /* 0x00 */
    int64_t  cu;                                /* 0x58 */
    uint32_t exit_code;                         /* 0x60 */
    uint32_t syscall_id;                        /* 0x64 */
    uint8_t *rodata_ptr;                        /* 0x68 */
    uint64_t rodata_len;                        /* 0x70 */
    uint8_t *stack_ptr;                         /* 0x78 */
    uint64_t stack_len;                         /* 0x80 */
    uint8_t *heap_ptr;                          /* 0x88 */
    uint64_t heap_len;                          /* 0x90 */
    uint8_t *input_ptr;                         /* 0x98 */
    uint64_t input_len;                         /* 0xA0 */
    uint64_t rodata_vaddr;                      /* 0xA8 (ignored by v3 code: rodata at 0) */
    trjitt_host_syscall_cb_t syscall_trampoline;/* 0xB0 (NULL: every syscall aborts) */
    void    *user_data;                         /* 0xB8 */
    uint64_t halt_pc;                           /* 0xC0 written on every halt: sBPF pc of the
                                                        instruction that halted (exit included) */
    /* Store views: pointer and length the store path uses. `*_wptr` is the region pointer;
       `*_wlen` is the region length if the region is writable and 0 if it is read-only. */
    uint8_t *stack_wptr;                        /* 0xC8 */
    uint64_t stack_wlen;                        /* 0xD0 */
    uint8_t *heap_wptr;                         /* 0xD8 */
    uint64_t heap_wlen;                         /* 0xE0 */
    uint8_t *input_wptr;                        /* 0xE8 */
    uint64_t input_wlen;                        /* 0xF0 */
};

/* Opaque compiled program. */
typedef struct TrjittHostProgram TrjittHostProgram;

/* Returns `sizeof(TrjittNativeCtx)` (`0xF8`) for host-side layout checks. */
uint64_t trjitt_host_ctx_size(void);

/* Verify + optimize + compile `code` (`code_len` bytes, multiple of 8) entered at `entry_pc`
 * for sBPF version `sbpf_ver` (0..3) to host-native code.
 * Returns 0 and stores the program in `*out`, or a negative status:
 *   -1 bad arguments / unsupported host, -2..-7 verifier rejection (`lean_svm_jit_verify_sbpf`
 *   codes), -8 empty native output, -10 runtime / mapping failure. */
int64_t trjitt_host_compile(const uint8_t *code, uint64_t code_len, uint64_t entry_pc,
                            uint32_t sbpf_ver, TrjittHostProgram **out);

/* Native code size in bytes. */
uint64_t trjitt_host_code_len(const TrjittHostProgram *prog);

/* Run `prog` on `ctx` until the native code returns. Returns `ctx->exit_code`, or -10 when a
 * region or the context lies outside the canonical 47-bit user range the code is proved for. */
int64_t trjitt_host_exec(const TrjittHostProgram *prog, TrjittNativeCtx *ctx);

/* Release the program's code mapping. */
void trjitt_host_free(TrjittHostProgram *prog);

#ifdef __cplusplus
}
#endif

#endif /* TRJITT_HOST_H */
