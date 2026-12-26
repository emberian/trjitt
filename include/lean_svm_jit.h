/*
 * lean_svm_jit.h
 * Exact drop-in C ABI header for the Lean 4 verified Solana sBPF v0..v3 JIT
 * compiler (`trjitt`), binary-compatible with `lean-svm-jit` / `LiteSVM` hosts.
 *
 * Usage:
 *   cc app.c -Iinclude -L.lake/build/lib -lleansvm_jit -Wl,-rpath,.lake/build/lib -o app
 * or via `dlopen(".lake/build/lib/libleansvm_jit.{dylib,so}", RTLD_NOW)`.
 */
#ifndef LEAN_SVM_JIT_H
#define LEAN_SVM_JIT_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Exit codes returned in `LeanSvmJitContext.exit_code` and by `lean_svm_jit_exec_native` */
#define LEAN_SVM_EXIT_OK            0
#define LEAN_SVM_EXIT_OOC           1
#define LEAN_SVM_EXIT_DIV_ZERO      2
#define LEAN_SVM_EXIT_MEM_VIOLATION 3
#define LEAN_SVM_EXIT_CALL_DEPTH    4
#define LEAN_SVM_EXIT_SYSCALL       5
#define LEAN_SVM_EXIT_INVALID_OP    6
#define LEAN_SVM_EXIT_BLOCK_CONT    7

/* Execution modes */
#define LEAN_SVM_MODE_EAGER      0
#define LEAN_SVM_MODE_ON_THE_FLY 1
#define LEAN_SVM_MODE_FULL       LEAN_SVM_MODE_EAGER
#define LEAN_SVM_MODE_QUICK      2
#define LEAN_SVM_MODE_TIERED     3
#define LEAN_SVM_MODE_COMPACT    4
#define LEAN_SVM_TIER_THRESHOLD  8U
#define LEAN_SVM_TIER1_DEFAULT_CALLS 2U
#define LEAN_SVM_TIER2_DEFAULT_CALLS 64U

/* Guest virtual address base constants */
#define LEAN_SVM_MM_RODATA_START 0x100000000ULL
#define LEAN_SVM_MM_STACK_START  0x200000000ULL
#define LEAN_SVM_MM_HEAP_START   0x300000000ULL
#define LEAN_SVM_MM_INPUT_START  0x400000000ULL

/* Fixed-layout JIT context (`0xCC0` = 3264 bytes) */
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

/* Parsed sBPF ELF64 `.so` metadata (`0x40` = 64 bytes) */
typedef struct LeanSvmElfInfo {
    uint64_t sbpf_version;        /* 0x00: 0..3 */
    uint64_t text_off;            /* 0x08 */
    uint64_t text_len;            /* 0x10 */
    uint64_t rodata_off;          /* 0x18 */
    uint64_t rodata_len;          /* 0x20 */
    uint64_t entry_pc;            /* 0x28 */
    uint64_t text_vaddr;          /* 0x30 */
    uint64_t rodata_vaddr;        /* 0x38 */
} LeanSvmElfInfo;

/* Opaque `mmap`-backed LiteSVM runtime handle */
typedef struct LiteSvmInstance LiteSvmInstance;

/* Opaque pre-compiled sBPF program handle for zero-hash, lock-free O(1) warm execution */
typedef struct LeanSvmCompiledProgram LeanSvmCompiledProgram;

/* Core JIT & Verifier C ABI */
uint64_t lean_svm_jit_abi_version(void);
int64_t  lean_svm_jit_parse_elf(const uint8_t *elf, uint64_t elf_len, LeanSvmElfInfo *out_info);
int64_t  lean_svm_jit_verify_sbpf(const uint8_t *code, uint64_t code_len, uint32_t sbpf_ver);
int64_t  lean_svm_jit_compile_block(const uint8_t *code, uint64_t code_len,
                                    uint64_t start_pc, uint32_t sbpf_ver,
                                    uint8_t *out_buf, uint64_t out_cap);
int64_t  lean_svm_jit_exec_native(const uint8_t *code, uint64_t code_len,
                                  uint32_t sbpf_ver, uint32_t mode,
                                  LeanSvmJitContext *ctx);
int64_t  lean_svm_jit_run_elf(const uint8_t *elf, uint64_t elf_len,
                              uint32_t mode, LeanSvmJitContext *ctx);

/* Reusable handles. ON_THE_FLY on x86-64 verifies at load and publishes
 * native functions on first entry. COMPACT emits the entire text at load
 * with shared runtime helpers. Both modes can materialize precise cold
 * continuations on demand. Other architectures use full emission. */
int64_t  lean_svm_jit_compile_program(const uint8_t *elf, uint64_t elf_len,
                                      LeanSvmCompiledProgram **out_prog);
/* Explicit mode takes priority. The original compile_program and legacy modes
 * of exec_native/run_elf read TRJITT_OPT_PRESET=full (default), quick, lazy,
 * compact, tiered or auto (tiered). On x86-64, a tiered handle starts in
 * ON_THE_FLY (Lazy: < 2 ms zero-lift verify, 0 upfront code bytes; QUICK on
 * ARM64) and promotes 100% asynchronously in the background (Lazy -> Quick at
 * TRJITT_TIER1_CALLS=2, Quick -> Full at TRJITT_TIER2_CALLS=64) without ever
 * blocking live execution threads, reclaiming superseded mappings lock-free
 * once active readers drain. */
int64_t  lean_svm_jit_compile_program_with_mode(const uint8_t *elf, uint64_t elf_len,
                                                uint32_t mode, LeanSvmCompiledProgram **out_prog);
typedef struct {
    const uint8_t *elf;
    uint64_t elf_len;
    uint32_t mode;
} LeanSvmJitBatchItem;

typedef struct {
    int64_t status;
    LeanSvmCompiledProgram *program;
} LeanSvmJitBatchResult;

/* Compile independent images on Lean's worker pool. A singleton batch
 * parallelizes large hot layouts. Inputs are borrowed until return.
 * A zero return means all results are populated in input order, including
 * per-item errors (negative status, NULL program). Free each success with
 * lean_svm_jit_free_program. On a call-level error no results are written.
 * Both arrays may be NULL for count zero and must otherwise be disjoint. */
int64_t lean_svm_jit_compile_batch_with_mode(const LeanSvmJitBatchItem *items, size_t count,
                                            LeanSvmJitBatchResult *results);

/* Borrow an immutable snapshot of the active code and its length. It
 * remains valid through promotion until the program is freed. A lazy
 * or compact image is discontiguous and returns NULL with length zero here. Use
 * program_code_len to measure its total active bytes. */
const uint8_t *lean_svm_jit_program_code(const LeanSvmCompiledProgram *prog, uint64_t *len);

/* Active emitted bytes, excluding retained old code, padding and read-only ELF data.
 * NULL returns 0. */
uint64_t lean_svm_jit_program_code_len(const LeanSvmCompiledProgram *prog);
/* Query the active generation's LEAN_SVM_MODE_* (FULL=0, ON_THE_FLY=1, QUICK=2, COMPACT=4),
 * or -1 for NULL. */
int32_t  lean_svm_jit_program_active_mode(const LeanSvmCompiledProgram *prog);
/* Wait for queued and in-flight background promotions and deferred unmaps to drain
 * (for deterministic tests and diagnostics; never needed on execution threads). */
void     lean_svm_jit_flush_promotions(void);
int64_t  lean_svm_jit_exec_program(const LeanSvmCompiledProgram *prog,
                                   LeanSvmJitContext *ctx);
void     lean_svm_jit_free_program(LeanSvmCompiledProgram *prog);

/* Drop-in LiteSVM C ABI */
LiteSvmInstance   *litesvm_new(void);
int64_t            litesvm_free(LiteSvmInstance *vm);
LeanSvmJitContext *litesvm_context(LiteSvmInstance *vm);
int64_t            litesvm_execute_elf(LiteSvmInstance *vm,
                                       const uint8_t *elf, uint64_t elf_len,
                                       uint64_t cu_limit, uint64_t *out_r0);

/* Checks that a fission tape does what the transaction it was recorded from does
 * (`Trjitt/Decompile/FissionTapeSound.lean`, `certifyWords_sound`): from every state of the accounts on
 * which the tape's guards hold, its instructions run, with the calls between programs, to the tape's compute
 * units and the accounts the tape's stores leave, or one of them returns the recorded error. `words` is the certificate `sim/pool_fission_cert.c`
 * describes, `programs` the ones it numbers. 1: proved. 0: refused. -1: an argument is missing or the
 * certificate cannot be read. -10: the Lean runtime did not start. */
typedef struct TrjittCertProgram TrjittCertProgram;
int32_t trjitt_certify_fission_tape(TrjittCertProgram *const *programs, uint32_t n_programs,
                                    const uint64_t *words, uint64_t n_words);
/* Tapes of paths of one structure as machine code for this host, proved to do what they do (`codeOk`, `code_sound` in
 * `Trjitt/Decompile/TapeCompiled.lean`; `x64_paths_run`, `arm64_paths_run` in `TapeMachine.lean`). `words`: how many tapes, and for each the numbers of its
 * constants, operations, calls and programs with data, and then these as in a certificate. Returns how many words there are to say (`out` has them if
 * `cap` suffices): 1 and the layout with the code (`Ready.words` in `TapeHost.lean`), or 0 and why there is none, as text. Below 0: an argument is
 * missing, or the runtime did not start. Milliseconds to some tens of them. */
int64_t trjitt_lower_tapes(TrjittCertProgram *const *programs, uint32_t n_programs, const uint64_t *words, uint64_t n_words, uint64_t *out, uint64_t cap);

/* A program for the checker, from its ELF file, which is not needed afterwards. To load one takes several times as
 * long as to check a tape with it, so it is worth keeping. NULL when it cannot be read. One thread at a time may use a
 * program: to check, or to free it. */
TrjittCertProgram *trjitt_certify_program(const uint8_t *elf, uint64_t elf_len);
void               trjitt_certify_program_free(TrjittCertProgram *program);

/* What a certified path does with an account (`Trjitt/Decompile/ShiftCert.lean`, `certified_shift` and `accountRole_sound`).
 * A balance that MOVES decides nothing: on every state on which the path holds, and with any `d` more in the balance, the transaction
 * does the same, takes the same compute units, and leaves `d` more in the balance. This holds for balances from `min_lamports` or
 * `min_amount` on, as long as neither the balance found nor the one left wraps with `d` more. No other byte of the account changes.
 * So transactions on paths that only move an account need not wait for each other because of it.
 * It is said of the path, not of the program: of a transaction that no certified path holds for, nothing is known. */
#define TRJITT_ROLE_EXCLUSIVE 0U    /* nothing is known */
#define TRJITT_ROLE_KEPT      1U    /* the path leaves the account as it was. It may well read it */
#define TRJITT_ROLE_LAMPORTS  2U    /* the lamports move */
#define TRJITT_ROLE_AMOUNT    3U    /* the word at 64 of the data moves, the amount of a token account */
#define TRJITT_ROLE_BOTH      4U    /* both move, as for wrapped SOL */
typedef struct TrjittAccountRole {
    uint32_t role;
    uint32_t reserved;
    uint64_t min_lamports, min_amount;
} TrjittAccountRole;
/* As `trjitt_certify_fission_tape`, and on 1 the roles of the transaction's accounts, in its order. `n_roles` is the number of
 * accounts of the certificate; with another number the answer is -1. */
int32_t trjitt_certify_account_roles(TrjittCertProgram *const *programs, uint32_t n_programs,
                                     const uint64_t *words, uint64_t n_words,
                                     TrjittAccountRole *roles, uint32_t n_roles);

/* As `trjitt_certify_fission_tape`, and what an accepted tape reads (`footprint`, `Trjitt/Decompile/PathTake.lean`; `take_sound` and `certified_take`,
 * `PathTakeSound.lean`): when all of it is as it was, and the words that move are in their room, the transaction does the same, and stores the same, but for as much more or less
 * in values that move as there is in their word. 0: refused. Above 0: how many words there are to say (`out` has them if `cap` suffices): 1; the numbers of reads, of accounts read as
 * wholes, of words that move, of needs and of stores; then the reads as (address, width); the accounts; the words that move, as addresses; the needs as (address of the word, value y, 0: y
 * stays in range, 1: and on its side of 0, 2 + x: and on its side of value x), values numbered as in the tape; and for each store of the tape 0, or 1 + the address of the word its
 * value moves with. An address is the account's position * 2^24 + the offset, 0 for the lamports and 8 for the first byte of the data. A single 0: accepted, but there is no
 * footprint. Below 0: as above. */
int64_t trjitt_certify_footprint(TrjittCertProgram *const *programs, uint32_t n_programs, const uint64_t *words, uint64_t n_words, uint64_t *out, uint64_t cap);

/* As `trjitt_certify_footprint`, running the certified tape on the initial memory slots in `run_words` and extracting
 * proved per-account delta lenses (`extractDeltaLens`, `Trjitt/Decompile/DeltaLensExtract.lean`; flat uint64_t word codec
 * and `decodeAcctLens_ok_hostTake_sound` / `certifyDeltaLensWords_sound`, `Trjitt/Decompile/DeltaLensExport.lean`).
 * `run_words` is a little-endian uint64_t packet:
 *   [1 (version), n_shifts (0 for canonical WaveState chunk shifts or n_accts), shift[0..n_shifts-1],
 *    n_slots, (slot, byte_len, ceil(byte_len/8) data words)*].
 * Return value:
 *   0: certificate refused;
 *  >0: payload word count (`out` receives them if count <= `cap`):
 *      - single 0 word: certificate accepted, no delta lens extracted;
 *      - [1, n_accts, (lam_lo, lam_hi, read_chunks, write_chunks, n_rooms, (byte_off, lo, hi)*)*]: proved per-account lenses;
 *  -1: invalid argument or malformed certificate / run packet; -10: Lean runtime failed to initialize. */
int64_t trjitt_certify_delta_lens(TrjittCertProgram *const *programs, uint32_t n_programs,
                                  const uint64_t *words, uint64_t n_words,
                                  const uint64_t *run_words, uint64_t n_run_words,
                                  uint64_t *out, uint64_t cap);

/* A function of a program that is proved to compute one of these on 128-bit numbers, a = r2 + 2^64 r3 and
 * b = r4 + 2^64 r5 (`Trjitt/Decompile/Udiv128Host.lean`, `intrinsics_sound` and `intrinsicAt_sound`; `words_shl` and `words_shr` for
 * the shifts): called with b not zero where it
 * divides, it stores the result at r1, low word first, takes at most `max_insns` instructions (`trjitt_certify_intrinsic_cost`: exactly how many) and changes nothing but these
 * bytes, its own stack frames and r0 to r5. The proof asks that `frames_below` more frames fit on the stack and that r1 names room
 * for the result in memory that can be written, outside these frames. It holds with and without gaps between stack frames.
 * The compiler's name, PCs, register use and stack layout do not matter. */
#define TRJITT_INTRINSIC_MUL128    1U    /* a * b, modulo 2^128 (`__multi3`) */
#define TRJITT_INTRINSIC_SHL128    2U    /* a << r4, for r4 < 128 (`__ashlti3`) */
#define TRJITT_INTRINSIC_SHR128    3U    /* a >> r4, for r4 < 128 (`__lshrti3`) */
#define TRJITT_INTRINSIC_DIVMOD128 4U    /* a / b, and a % b after it (`u128_div_rem`) */
#define TRJITT_INTRINSIC_DIV128    5U    /* a / b (`__udivti3`) */
#define TRJITT_INTRINSIC_MOD128    6U    /* a % b (`__umodti3`) */
typedef struct TrjittIntrinsic {
    uint64_t entry_pc;
    uint32_t kind;          /* TRJITT_INTRINSIC_* */
    uint32_t in_registers;  /* 1: a = r1 + 2^64 r2, b = r3 + 2^64 r4 (or the shift r3), result in r0 and r1 */
    uint32_t frames_below;
    uint32_t max_insns;
} TrjittIntrinsic;
/* All of a program's. Writes at most `cap` and returns how many there are; -1 when the ELF cannot be read, -10 when the
 * Lean runtime did not start. It looks at every function the program calls. */
int32_t trjitt_host_scan_intrinsics(const uint8_t *elf, uint64_t elf_len, TrjittIntrinsic *out, uint32_t cap);
/* The function at `entry_pc` alone, which is quicker. 1: proved, and `out` says what it is. 0: no proof. -1: an argument is
 * missing. -10: as above. */
int32_t trjitt_certify_intrinsic(TrjittCertProgram *program, uint64_t entry_pc, TrjittIntrinsic *out);
/* The same, and exactly how many instructions a call takes, its return included, as a function of the operands: words that
 * `Trjitt/Decompile/Udiv128Code.lean` describes (`decode`, `Cost.steps`). For a division this is what a tape's re-run of the callee
 * gives as well (`replay_intrinsic`), so a host that divides by itself needs no re-run. Returns the number of words, which can be more than
 * `cap`: then none were written, and `out` is set all the same. -2: no proof. -1, -10: as above. */
int32_t trjitt_certify_intrinsic_cost(TrjittCertProgram *program, uint64_t entry_pc, TrjittIntrinsic *out, uint64_t *words, uint32_t cap);

/* Keeps the path of one run of a program that calls no other: records it, has it certified, and writes code for it
 * that is checked (`Trjitt/Decompile/TapeKeep.lean`). What the code is good for is `kept_sound`
 * (`TapeKept.lean`). `job` is the run as `Record.rdJob` reads it (`FissionRecord.lean`): the units it may take, the
 * shape of its accounts, its instruction, and the accounts' bytes. `out` receives (`Kept.words`):
 *   1, the units the path needs at most, the result it returns, the number of inputs and of results,
 *   where the units used are (as with the results), the size of the code in bytes, the number of bytes the program
 *   returns and of the words they are in;
 *   the inputs: a word of the frame, and the address of the eight account bytes it holds before the run;
 *   the results: width, address, then 0 and the word of the frame that has the value, or 1 and the value;
 *   the words of the return data: 0 and the word of the frame, or 1 and the value;
 *   the code: an sBPF version 0 text for the compiler without its optimizer, entered at its start with a frame of
 *   4,096 bytes. It returns 1 when the path holds. Otherwise nothing it left means anything.
 * Returns the number of words, which can be more than `n_out`: then nothing was written. 0: there is no such path,
 * and `out` has the reason as a string. -1: an argument is missing. -10: the Lean runtime did not start. */
int64_t trjitt_keep_run(const uint8_t *elf, uint64_t elf_len, const uint64_t *job, uint64_t n_job,
                        uint64_t *out, uint64_t n_out);

#ifdef __cplusplus
}
#endif

#endif /* LEAN_SVM_JIT_H */
