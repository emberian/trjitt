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

/* Fine-grained fault classification written to `TrjittNativeCtx.fault_kind` on halt
 * (zeroed before every execution; matches `Trjitt.Sbpf.VmState.faultKind`). */
#define TRJITT_FAULT_NONE                0U
#define TRJITT_FAULT_LOAD_AV             1U
#define TRJITT_FAULT_STORE_AV            2U
#define TRJITT_FAULT_STACK_GAP_AV        3U
#define TRJITT_FAULT_DIV_BY_ZERO         4U
#define TRJITT_FAULT_DIV_OVERFLOW        5U
#define TRJITT_FAULT_UNSUPPORTED_INSN    6U

/* Bit flags for `TrjittExtRegion.flags`. */
#define TRJITT_EXT_REGION_WRITABLE       (1U << 0)
#define TRJITT_EXT_REGION_COW            (1U << 1)
#define TRJITT_EXT_REGION_GROWABLE       (1U << 2)
#define TRJITT_EXT_REGION_LAZY_READ      (1U << 3)

/* Optional multi-region descriptor (`0x20` = 32 bytes) for hosts with non-contiguous
 * subregions (`direct_mapping` / copy-on-write / lazy-read account regions).
 *
 * The table is sorted by `vm_addr`. An access has to lie inside one entry. Entries may overlap
 * if they give an address in both the same host address. A load is served by any entry that holds
 * it; when the last entry at or below `vaddr` does not cover `[vaddr, vaddr + len)` and carries
 * `TRJITT_EXT_REGION_LAZY_READ` (`0x8`), native code invokes `ctx->syscall_trampoline(ctx)` with
 * `fault_kind = TRJITT_FAULT_LOAD_AV` (`1`), `fault_vaddr = vaddr`, `fault_len = len`,
 * `exit_code = 0`, refreshes the window tables once the host raises `len`, and retries. The host opens the
 * row in place: `vm_addr`, `host_ptr` and the access flags of every row stay, and no `len` shrinks, because native code
 * keeps host pointers into the rows over a load. Only a store callback or a system call may move a row. The host may clear
 * `TRJITT_EXT_REGION_LAZY_READ` on a row that is open to its end. With `exit_code` 0 the host promises that the retried load hits. One that
 * takes the flag off without opening the bytes makes a good load fail; one that leaves the flag on is asked again without end. A store calls back or not by the last entry
 * that starts at or below its address, or goes through any other that holds it and can be stored
 * to directly: see `Trjitt/OverlapRegionLookup.lean`. */
typedef struct TrjittExtRegion {
    uint64_t vm_addr;        /* 0x00: guest virtual base address */
    uint64_t len;            /* 0x08: byte length of this subregion */
    uint8_t *host_ptr;       /* 0x10: host backing pointer (LA48-checked) */
    uint32_t flags;          /* 0x18: TRJITT_EXT_REGION_* bitmask */
    uint32_t region_index;   /* 0x1C: host memory-region index for COW callbacks */
} TrjittExtRegion;

/* Bit flags for `TrjittHostConfig.flags`. */
#define TRJITT_HOST_FLAG_EXEC_SEMANTICS  (1U << 0)
#define TRJITT_HOST_FLAG_QUICK           (1U << 1)
#define TRJITT_HOST_FLAG_TIERED          (1U << 2)
#define TRJITT_HOST_FLAG_LAZY            (1U << 3)
#define TRJITT_HOST_FLAG_COMPACT         (1U << 4)
#define TRJITT_HOST_FLAG_ASYNC           (1U << 5)

/* Returned in < 5 ns by `trjitt_host_exec` (and `trjitt_host_async_status`) when an
 * async program (`TRJITT_HOST_FLAG_ASYNC` / `trjitt_host_compile_*_async`) has not yet
 * published its initial native generation, signaling the host to run its Tier-0 interpreter. */
#define TRJITT_HOST_NOT_READY            (-11)

/* Default heat thresholds for non-blocking background tiering
 * (overridable via `TRJITT_TIER1_CALLS` and `TRJITT_TIER2_CALLS`). */
#define TRJITT_DEFAULT_TIER1_CALLS       2U
#define TRJITT_DEFAULT_TIER2_CALLS       64U

/* Order of the blocks in the machine code: `starts[0 .. count)` are instruction numbers at which
 * blocks start. Those blocks come first, in this order, the others behind them in program order.
 * It is a hint: a number inside a block stands for that block, one past the end for the last, a block
 * named twice counts once, and the code does the same whatever it holds. The library reads it during the compile call only. */
typedef struct TrjittBlockOrder {
    const uint32_t *starts;
    uint64_t        count;
} TrjittBlockOrder;

/* Where Agave has the text, in every sBPF version (`AgaveConfig.forVersion`). */
#define TRJITT_HOST_DEFAULT_TEXT_VADDR 0x100000000ULL

/* Compilation / runtime configuration mirroring `Trjitt.Sbpf.AgaveConfig` (`0x20` = 32 bytes).
 * When passed as `cfg != NULL` to `trjitt_host_compile_with_config`, `text_vaddr`,
 * `max_call_depth` (including 0!), and `enable_stack_frame_gaps` are honored verbatim, while
 * `stack_frame_size == 0` selects the default 4096 bytes. Passing `cfg == NULL` selects
 * the defaults: `text_vaddr` `TRJITT_HOST_DEFAULT_TEXT_VADDR`, depth 64, 4096 B frames, no gaps. For v3 the default `text_vaddr` was 0 until
 * 2026-12-26. Agave has the v3 text at 0x100000000 (only the read-only data is at 0), so a v3 `callx` failed under the old default.
 * Setting `TRJITT_HOST_FLAG_EXEC_SEMANTICS` in `flags` skips native codegen and prepares the
 * verified program for direct execution via formal Lean `Trjitt.Sbpf.runFuel`.
 * Native compilation accepts QUICK, TIERED, LAZY, COMPACT (mutually exclusive), optionally
 * combined with `TRJITT_HOST_FLAG_ASYNC` (`ASYNC`, `ASYNC | TIERED`, or `ASYNC | QUICK`).
 * With no mode bit set, `TRJITT_OPT_PRESET` selects full (default), quick, lazy, compact,
 * tiered or auto (=tiered).
 * On x86-64, TIERED starts in LAZY (< 2 ms zero-lift verify, 0 upfront code bytes; QUICK on
 * ARM64) and promotes 100% asynchronously in the background (`Lazy -> Quick` at
 * `TRJITT_TIER1_CALLS=2`, `Quick -> Full` at `TRJITT_TIER2_CALLS=64`) with zero mutexes on
 * execution and lock-free atomic active-reader reclamation of superseded RX mappings. */
typedef struct TrjittHostConfig {
    uint64_t text_vaddr;               /* 0x00: guest virtual base of `.text` (may be 0 for v3) */
    uint32_t max_call_depth;           /* 0x08: max call frames (0 is valid: immediately exceeds) */
    uint32_t stack_frame_size;         /* 0x0C: 0 => 4096 */
    uint32_t enable_stack_frame_gaps;  /* 0x10: non-zero => v0 4 KiB frame guard gaps */
    uint32_t flags;                    /* 0x14: TRJITT_HOST_FLAG_* bitmask (0 for native JIT) */
    const TrjittBlockOrder *order;     /* 0x18: blocks to place first, or NULL; not read by LAZY */
} TrjittHostConfig;

/* Stack and frame pointer. Native code for v0 and v3 reaches `[r10 + off]` without a bounds
 * check, because those versions fix `r10` per call depth. Every exec entry point therefore
 * returns -10 before running a v0 or v3 program that names `r10` unless, with
 * `f = stack_frame_size` and `d = (max_call_depth - 1) * f` (twice that with frame gaps, 0 for a
 * program without internal calls):
 *     0x200000000 + f <= regs[10]   and   regs[10] + d <= 0x200000000 + stack_len,
 * and `stack_wptr == stack_ptr` (or `stack_wlen == 0`). With frame gaps the buffer holds the gaps too; the reference
 * (`TRJITT_HOST_FLAG_EXEC_SEMANTICS`) leaves them out: its frame `k` begins at `k * stack_frame_size`. Frame-relative stores write through
 * `stack_ptr` anywhere in those frames, also past `stack_wlen`. The defaults (64 frames
 * of 4096 bytes, `regs[10] = 0x200001000`) need a 262144-byte stack; to run on less, lower
 * `max_call_depth`. A host that calls `trjitt_host_fn_ptr` directly must check this itself.
 * v1 and v2 programs move `r10` themselves; all their stack accesses are checked. */

#define TRJITT_REGION_GUESS_SHIFT 13
#define TRJITT_REGION_GUESS_COUNT 512ULL

typedef struct TrjittNativeCtx TrjittNativeCtx;
typedef void (*trjitt_fn_t)(TrjittNativeCtx *);
typedef int64_t (*trjitt_host_syscall_cb_t)(TrjittNativeCtx *);

/* `0x918` = 2328 bytes; canonical single-source layout shared by `ffi/trjitt_ffi.c`,
 * `ffi/lean_svm_jit_cabi.c`, `Trjitt/SvmSyscalls.lean`, and host embeddings.
 * Offsets `0x00..0xF0` are ABI-frozen across revisions.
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
                                                        instruction that halted (exit included).
                                                        At entry: see TRJITT_HOST_ANSWER_MEM */
    /* Store views: pointer and length the store path uses. `*_wptr` is the region pointer;
       `*_wlen` is the region length if the region is writable and 0 if it is read-only. */
    uint8_t *stack_wptr;                        /* 0xC8 */
    uint64_t stack_wlen;                        /* 0xD0 */
    uint8_t *heap_wptr;                         /* 0xD8 */
    uint64_t heap_wlen;                         /* 0xE0 */
    uint8_t *input_wptr;                        /* 0xE8 */
    uint64_t input_wlen;                        /* 0xF0 */
    /* Extended fault details written on fault (zeroed on entry): */
    uint64_t fault_vaddr;                       /* 0xF8 */
    uint32_t fault_len;                         /* 0x100 */
    uint32_t fault_kind;                        /* 0x104 (`TRJITT_FAULT_*`) */
    /* Optional multi-region `direct_mapping` / COW table (NULL / 0 when unused): */
    const TrjittExtRegion *ext_regions_ptr;     /* 0x108 */
    uint64_t ext_regions_count;                 /* 0x110 */
    /* Which entries of `ext_regions_ptr` to try first for an address: word
     * `(vaddr >> TRJITT_REGION_GUESS_SHIFT) % TRJITT_REGION_GUESS_COUNT` packs two 16-bit indices
     * (`row0 = word & 0xFFFF` primary MRU, `row1 = word >> 16` secondary MRU). A guess is checked
     * before use, so any content is safe, garbage included; a lookup that had to search shifts the
     * previous `row0` into `row1` and writes the entry it found. `trjitt_host_guess_regions` fills
     * it for a new table. */
    uint32_t region_guess[TRJITT_REGION_GUESS_COUNT]; /* 0x118 */
};

/* Pages of each entry that `trjitt_host_guess_regions` fills in. More would cost a large account
 * hundreds of stores per run, most of them never read, and take words from other entries. */
#define TRJITT_REGION_GUESS_SEED 2ULL

/* Call after `ext_regions_ptr` or `ext_regions_count` changed. An entry's first pages are enough:
 * the first access to a later one finds it. Where entries share an 8 KiB page, the first is placed
 * in `row0` (low 16 bits) and the next in `row1` (high 16 bits) so interleaved account header and
 * data accesses both hit without binary search. Purely write-only: callers need not clear
 * `region_guess` first. */
static inline void trjitt_host_guess_regions(TrjittNativeCtx *ctx) {
    const TrjittExtRegion *r = ctx->ext_regions_ptr;
    uint64_t seen[(TRJITT_REGION_GUESS_COUNT + 63U) / 64U] = {0};
    for (uint64_t i = ctx->ext_regions_count; i-- > 0ULL;) {
        if (i >= 65536ULL) continue;
        if (r[i].len == 0ULL && (r[i].flags & TRJITT_EXT_REGION_LAZY_READ) == 0U) continue;
        uint64_t at = r[i].vm_addr >> TRJITT_REGION_GUESS_SHIFT;
        uint64_t end = (r[i].vm_addr + (r[i].len != 0ULL ? r[i].len - 1ULL : 0ULL)) >> TRJITT_REGION_GUESS_SHIFT;
        if (end - at >= TRJITT_REGION_GUESS_SEED) end = at + TRJITT_REGION_GUESS_SEED - 1ULL;
        for (uint64_t p = end;; p--) {
            uint64_t slot = p % TRJITT_REGION_GUESS_COUNT;
            uint64_t mask = 1ULL << (slot & 63ULL);
            uint32_t hi   = (seen[slot >> 6] & mask) != 0ULL ? (ctx->region_guess[slot] & 0xFFFFU) : 0xFFFFU;
            ctx->region_guess[slot] = (hi << 16) | (uint32_t)i;
            seen[slot >> 6] |= mask;
            if (p == at) break;
        }
    }
}

/* In `halt_pc` when native code starts: the image may answer `sol_memcpy_`, `sol_memmove_`,
 * `sol_memset_` and `sol_memcmp_` itself, without the callback. It does so on x86-64 and ARM64 (not in
 * LAZY fragments) when every slice lies inside one region with the access the call needs, no entry it
 * writes to is pending copy-on-write, the operands of a copy do not overlap and the charge is the base
 * charge of 10 units; every other call reaches the callback as before. Proved: with this value the
 * image ends as the interpreter does if the callback would have answered those calls as the
 * built-in handler does (`X64OpSimCall.front_run`, `Arm64SlowMem.syscallHelper`, `HostEnv.answers`).
 * ARM64 also answers a `sol_memmove_` whose operands overlap, and wants the result of `sol_memcmp_` on
 * the stack at a multiple of four.
 *
 * So set it only if the callback has the standard hashes and prices (10 units, 250 bytes a unit) and
 * needs no notice of these calls. Set it before every run: a halt overwrites it. Any other value,
 * the pc a halt left there included, changes nothing. Works with and without a region table and leaves
 * `user_data` to the host. */
#define TRJITT_HOST_ANSWER_MEM (UINT64_MAX - 1ULL)

/* Explicitly opt a flat native context into the standard memory builtins
 * (10 CU through 128 bytes). Returns 1 on success. Requires a fallback
 * callback, no external regions and unused user_data. The callback must
 * implement the standard hashes, use canonical nonoverlapping flat regions
 * and preserve this configuration. Leave disabled for tracing, recorded
 * replay, custom costs, or custom syscall registries.
 *
 * With ext_regions_count=0 the pair (ext_regions_ptr=UINTPTR_MAX, user_data)
 * is reserved for the native leaf entry. Do not construct it manually.
 * To disable, clear both pointers before the next execution. */
int trjitt_host_enable_inline_mem(TrjittNativeCtx *ctx);

/* The same for hosts whose callback needs a pointer of its own.
 *
 * Emitted code calls the leaf through the word at 0xB8 (`user_data`), and `TrjittNativeCtx` has
 * no spare word: its size and offsets are fixed by the layout theorems and by every host that
 * checks them. So the host's pointer moves out: embed the context in a `TrjittHostCtx`, keep the
 * pointer in `host_data`, pass `&h->native` wherever a context is wanted, and read the pointer
 * in the callback with `trjitt_host_ctx_data(ctx)`.
 *
 * Requires a fallback callback and `ext_regions_count == 0`; returns 1 on success. It may be
 * called again at any time, including from the callback, for instance after a region table has
 * come and gone; a `user_data` that is not the leaf's is moved to `host_data` first. Setting
 * `ext_regions_ptr`/`ext_regions_count` to a real table switches the leaf off. */
typedef struct TrjittHostCtx {
    TrjittNativeCtx native;     /* first: `&h->native` and `h` are the same address */
    void           *host_data;
    /* Written by `trjitt_host_enable_region_mem`; zero until then. */
    trjitt_host_syscall_cb_t host_callback;
    uint64_t        mem_base_cost, mem_bytes_per_unit, mem_base_len;
    uint32_t        mem_hint[3];
    uint32_t        mem_max_len;    /* longer memory calls go to `host_callback`; the host may lower it */
} TrjittHostCtx;

static inline void *trjitt_host_ctx_data(const TrjittNativeCtx *ctx) {
    return ((const TrjittHostCtx *)(const void *)ctx)->host_data;
}

int trjitt_host_enable_inline_mem_ctx(TrjittHostCtx *h);

/* Answer the four memory syscalls inside the library when a region table is in use.
 *
 * Moves `h->native.syscall_trampoline` to `h->host_callback` and installs a callback that
 * executes `sol_memcpy_`, `sol_memmove_`, `sol_memset_` and `sol_memcmp_` itself when every slice
 * lies inside one flat region or one `ext_regions` entry, written slices are writable and not
 * pending copy-on-write, and the budget covers the charge
 * `max(base_cost, len / bytes_per_unit)` (mainnet: 10 and 250). Any other call, including every
 * store-fault callback, goes to `host_callback` unchanged. Works on every architecture and
 * compilation mode, and may be combined with the flat native leaf above.
 *
 * Requires what native code already requires of the table (entries sorted by address, pairwise
 * disjoint and disjoint from the flat regions) and, beyond that: standard syscall hashes, a stack
 * without frame gaps, `rodata_vaddr` set to where the program sees its read-only data (0 for v3),
 * and a host that needs no notice of these calls. Leave it off when tracing or replaying recorded
 * effects. The table may change between calls. Returns 1 on success, 0 on a missing callback or
 * unusable costs. To disable, move `host_callback` back.
 *
 * Every call sets `mem_max_len` to its maximum. A host that has confirmed only part of its own
 * price list may lower it afterwards; the base charge covers lengths up to `mem_base_len`. */
int trjitt_host_enable_region_mem(TrjittHostCtx *h, uint64_t base_cost, uint64_t bytes_per_unit);

/* `sizeof(TrjittHostCtx)`, for hosts that declare the struct in another language and load the
 * library at run time. */
uint64_t trjitt_host_embed_ctx_size(void);

/* Optional one-call hint for a successful, ordinary syscall. Call only if
 * all guest mappings (including backing addresses, lengths and permissions)
 * are unchanged. Guest data may change. Never use for fault/COW callbacks.
 * Compiled code clears fault_kind before dispatch and consumes this reserved
 * value before resuming. All other values request the usual conservative refresh.
 * Neither the callback result nor the context layout changes. */
#define TRJITT_HOST_REGIONS_UNCHANGED 0x80000000U
static inline void trjitt_host_regions_unchanged(TrjittNativeCtx *ctx) {
    ctx->fault_kind = TRJITT_HOST_REGIONS_UNCHANGED;
}

/* Opaque compiled program. */
typedef struct TrjittHostProgram TrjittHostProgram;

/* Returns `sizeof(TrjittNativeCtx)` (`0x918`) for host-side layout checks. */
uint64_t trjitt_host_ctx_size(void);

/* Verify + optimize + compile `code` (`code_len` bytes, multiple of 8) entered at `entry_pc`
 * for sBPF version `sbpf_ver` (0..3) to host-native code using standard defaults.
 * Returns 0 and stores the program in `*out`, or a negative status:
 *   -1 bad arguments / unsupported host, -2..-6 verifier rejection (`lean_svm_jit_verify_sbpf`
 *   codes), -7 no native code, -8 empty native output, -10 runtime / mapping failure.
 * -7 says nothing against the program: it is valid and has to be interpreted. ARM64 answers so
 * when a branch of the image would not reach its target (128 MiB for a call), x86-64 for an image
 * of 715 MB. None of 388 mainnet programs gets it. `Trjitt/ExportAccepts.lean` proves that the
 * compiler refuses a verified text for no other reason. */
int64_t trjitt_host_compile(const uint8_t *code, uint64_t code_len, uint64_t entry_pc,
                            uint32_t sbpf_ver, TrjittHostProgram **out);

/* Verify + optimize + compile `code` with explicit `TrjittHostConfig` parameters
 * (`cfg == NULL` selects standard defaults). In every mode the calls of `code` are taken as they
 * stand: `src = 1` is a relative call into this text, `src = 0` a system call by its number. Text
 * straight from a v0..v2 ELF names functions by hash and wants `trjitt_host_compile_with_registries`. */
int64_t trjitt_host_compile_with_config(const uint8_t *code, uint64_t code_len,
                                        uint64_t entry_pc, uint32_t sbpf_ver,
                                        const TrjittHostConfig *cfg,
                                        TrjittHostProgram **out);

/* Verify + optimize + compile raw un-mutated `code` with explicit `TrjittHostConfig`
 * parameters and flat v0..v2 dual-registry tables resolved inside verified Lean
 * (`Trjitt.LegacyRegistry.resolveLegacyCalls`):
 *   - `syscall_keys`: `syscall_keys_count` x `uint32_t` registered loader syscall keys
 *     (may be NULL when `syscall_keys_count == 0`);
 *   - `func_keys_and_pcs`: `func_pairs_count` x (`uint32_t` key, `uint32_t` target_pc) pairs
 *     from the executable's function registry (may be NULL when `func_pairs_count == 0`).
 * For sBPF v3 (`sbpf_ver == 3`), the registry tables are ignored and `code` is untouched.
 * `cfg == NULL` selects standard defaults. */
int64_t trjitt_host_compile_with_registries(const uint8_t *code, uint64_t code_len,
                                            uint64_t entry_pc, uint32_t sbpf_ver,
                                            const TrjittHostConfig *cfg,
                                            const uint32_t *syscall_keys,
                                            uint64_t syscall_keys_count,
                                            const uint32_t *func_keys_and_pcs,
                                            uint64_t func_pairs_count,
                                            TrjittHostProgram **out);

/* Optional x86-64 Full/Quick PIC image for root-frame continuations.
 * The ordinary entry skips a 16-byte descriptor (four little-endian u32:
 * 0x31520eeb, gate offset, table offset, count). Each 12-byte record in
 * ascending pc order holds guest pc, hot label offset, signed meter phi.
 * Use only with a matched, certified depth-zero state of this program.
 * Add phi to ctx->cu and put image + label in ctx->fault_vaddr, then
 * invoke image + gate as trjitt_fn_t. The gate clears fault_vaddr.
 * All offsets are relative to this exact image, including layout hints.
 * A missing pc needs a separate resume image. */
int64_t trjitt_host_compile_resumable_with_registries(const uint8_t *code, uint64_t code_len,
                                            uint64_t entry_pc, uint32_t sbpf_ver,
                                            const TrjittHostConfig *cfg,
                                            const uint32_t *syscall_keys,
                                            uint64_t syscall_keys_count,
                                            const uint32_t *func_keys_and_pcs,
                                            uint64_t func_pairs_count,
                                            TrjittHostProgram **out);

/* One-based index into the sorted leader table of a trusted resumable
 * image, zero if absent. Recheck the pc before using a cached index in
 * another layout. Never reuse machine offsets across images. */
uint32_t trjitt_host_resume_index(const uint8_t *image, uint64_t len, uint32_t pc);

/* Size of the code snapshot at the first code_len or code_ptr query. Both
 * accessors preserve that snapshot until free, including across promotion. */
uint64_t trjitt_host_code_len(const TrjittHostProgram *prog);

/* Live active native machine-code bytes currently published on `prog` (reflecting
 * on-demand `Lazy` page materialization and background `Tiered` promotions without
 * returning a latched initial `code_ptr` snapshot length). Returns 0 for NULL or semantics. */
uint64_t trjitt_host_live_code_len(const TrjittHostProgram *prog);

/* Optional explicit foreign-thread Lean TLS attachment / detachment.
 * Every compilation, verification, semantics, and cold-lazy entrypoint attaches
 * foreign caller threads automatically via a pthread TLS key and finalizes them
 * cleanly on thread exit; pure warm native execution (`trjitt_host_exec` /
 * `trjitt_host_fn_ptr`) makes zero Lean runtime or TLS calls. */
int trjitt_host_attach_thread(void);
void trjitt_host_detach_thread(void);

/* Read-only pointer to the native machine code bytes (`trjitt_host_code_len(prog)` bytes),
 * valid until `trjitt_host_free(prog)` is called. A tiered snapshot can be
 * non-executable. Returns NULL on allocation failure or for a NULL handle. */
const uint8_t *trjitt_host_code_ptr(const TrjittHostProgram *prog);

/* Borrow the unchecked native entry until trjitt_host_free. NULL for a NULL handle
 * or a semantics or tiered program. Prefer trjitt_host_exec unless the caller validates the
 * context, descriptor table and every nonempty buffer (non-NULL, exclusive end
 * strictly below 2^47, including after callbacks), and clears exit_code, fault_vaddr,
 * fault_len and fault_kind before entry. Read the result from ctx->exit_code. */
trjitt_fn_t trjitt_host_fn_ptr(const TrjittHostProgram *prog);

/* Call the native entry of `prog` and bound the guest stack it can have written, for a host that
 * clears only what a program used. The caller owes what a caller of `trjitt_host_fn_ptr` owes,
 * except for the stack check, which is done here.
 *
 * On 1 the program ran: read the result from the context. Stores through r10, which are not bounds
 * checked, stayed below guest stack offset `*stack_end`; 0 means there are none. Every other store
 * is checked against `stack_wlen` and `heap_wlen`, also in v1 and v2 programs. So a host may lower
 * those two and list the whole stack and heap in `ext_regions` as TRJITT_EXT_REGION_COW entries:
 * the first store past a limit calls back as a store fault, and the host raises the limit, clears
 * the fault and returns 0. What was written is then below the limits, `*stack_end`, and whatever
 * the host's own syscalls stored.
 *
 * On 0 nothing ran and the context is as it was: no native entry (lazy, compact, tiered), a stack
 * that does not cover the frames, a call depth above 291, more than 32 nested runs, no memory, or
 * a host other than x86-64 Linux. Use `trjitt_host_exec`, and take all of the stack as written.
 *
 * While it runs, `ctx->syscall_trampoline` is the library's. The callback must not replace it, but
 * may call `trjitt_host_enable_region_mem`, which then takes its place behind it.
 *
 * The code runs on a native stack the library keeps per thread and nesting level (64 KiB each);
 * callbacks run on the caller's. */
int trjitt_host_exec_tracked(const TrjittHostProgram *prog, TrjittNativeCtx *ctx,
                             uint64_t *stack_end);

/* Query the active native preset: 0 (full), TRJITT_HOST_FLAG_QUICK, TRJITT_HOST_FLAG_LAZY,
 * TRJITT_HOST_FLAG_COMPACT, or TRJITT_HOST_FLAG_ASYNC (while initial async compile is pending).
 * Returns TRJITT_HOST_FLAG_EXEC_SEMANTICS for a semantics handle and -1 for NULL. */
int32_t trjitt_host_active_preset(const TrjittHostProgram *prog);

/* Non-blocking (< 2 us) async compilation for hosts with a Tier-0 interpreter
 * (e.g. `fd_vm_interp` or `solana-sbpf` interpreter): copies `code` and optional v0..v2
 * registry tables into an owned program shell without touching the Lean runtime on the
 * caller thread, enqueues background `Quick -> Full` compilation (or `Quick`-only when
 * `cfg->flags` includes `TRJITT_HOST_FLAG_QUICK`) on the bounded background JIT worker
 * pool, and returns 0 immediately (-1 on invalid arguments, -10 on allocation failure).
 * Never blocks even under adversarial contract spam. */
int64_t trjitt_host_compile_async(const uint8_t *code, uint64_t code_len,
                                  uint64_t entry_pc, uint32_t sbpf_ver,
                                  const TrjittHostConfig *cfg,
                                  TrjittHostProgram **out);

int64_t trjitt_host_compile_with_registries_async(const uint8_t *code, uint64_t code_len,
                                                  uint64_t entry_pc, uint32_t sbpf_ver,
                                                  const TrjittHostConfig *cfg,
                                                  const uint32_t *syscall_keys,
                                                  uint64_t syscall_keys_count,
                                                  const uint32_t *func_keys_and_pcs,
                                                  uint64_t func_pairs_count,
                                                  TrjittHostProgram **out);

/* Lock-free readiness probe (< 2 ns single atomic acquire load):
 * returns 1 once a native generation (`Quick` or `Full`, or synchronous `Lazy`/`Compact`)
 * is atomically published and ready for `trjitt_host_exec`, or 0 while still compiling
 * in the background (or if `prog == NULL` / permanently rejected). */
int trjitt_host_is_ready(const TrjittHostProgram *prog);

/* Non-blocking status check for async handles:
 *   0                     : native generation is published and ready,
 *   TRJITT_HOST_NOT_READY : background compilation is still pending/running (-11),
 *   -1                    : `prog == NULL`,
 *   -2..-10               : background verifier or compiler permanently rejected the image. */
int64_t trjitt_host_async_status(const TrjittHostProgram *prog);

/* Wait until all currently queued and in-progress background promotions and deferred
 * RX page unmaps have drained. For deterministic tests and diagnostics; never called
 * on live validator execution threads. */
void trjitt_host_flush_promotions(void);

/* Diagnostic counters for zero-stall background tiering and lock-free RX reclamation. */
typedef struct TrjittTierStats {
    uint64_t bg_quick_completed;   /* background Quick compilations published */
    uint64_t bg_full_completed;    /* background Full compilations published */
    uint64_t bg_queue_drops;       /* non-blocking promotion hints dropped on full ring */
    uint64_t bg_compile_errors;    /* background verifier/compile rejections */
    uint64_t reclaimed_lazy_gens;  /* superseded Lazy generations destroyed & unmapped */
    uint64_t reclaimed_quick_gens; /* superseded Quick RX mappings unmapped */
    uint64_t reclaimed_rx_bytes;   /* total superseded RX page bytes munmapped */
    uint64_t active_bg_jobs;       /* currently queued + in-progress background jobs */
} TrjittTierStats;

void trjitt_host_tier_stats(TrjittTierStats *out_stats);

/* Run `prog` on `ctx` until execution halts (native machine code, or formal Lean `Sbpf.runFuel`
 * when compiled with `TRJITT_HOST_FLAG_EXEC_SEMANTICS`). Returns `TRJITT_HOST_NOT_READY` (-11)
 * in < 5 ns if `prog` was created asynchronously and its initial native generation is not ready
 * yet, negative verifier/compile error (-2..-10) if background verification rejected `prog`,
 * `ctx->exit_code` on halt, or -10 when a region or the context lies outside the canonical
 * 47-bit user range the native code is proved for.
 *
 * -10 also ends a run of a LAZY, COMPACT or TIERED program that needed more code when no memory for
 * it could be had; FULL and QUICK have all their code before the first run. `ctx->exit_code` is then
 * `UINT32_MAX`, no result is meaningful, the guest's buffers hold whatever it had written, and its
 * system calls have been made. Only a host that can take all of that back may run the program again,
 * here or in another engine. A validator has to stop. After every other negative status no guest
 * instruction has run, and `ctx->exit_code` is not `UINT32_MAX` if it was not before. The program
 * itself is unharmed and can be run at once. */
int64_t trjitt_host_exec(const TrjittHostProgram *prog, TrjittNativeCtx *ctx);

/* Explicitly execute `prog` (compiled with `TRJITT_HOST_FLAG_EXEC_SEMANTICS`) directly through
 * formal Lean `Trjitt.Sbpf.runFuel`. Returns `ctx->exit_code`, or -1 if `prog` is not in
 * semantics mode. */
int64_t trjitt_host_exec_semantics(const TrjittHostProgram *prog, TrjittNativeCtx *ctx);

/* Execute a handle from lean_svm_jit_compile_program with the full host ABI,
 * including disjoint input regions. During execution the handle supplies the
 * relocated read-only image. The caller's rodata fields are restored on return. */
struct LeanSvmCompiledProgram;
int64_t trjitt_host_exec_program(const struct LeanSvmCompiledProgram *prog, TrjittNativeCtx *ctx);

/* Per-slot partial evaluation. Filled by `trjitt_host_specialize_for_slot`. */
typedef struct TrjittSlotSpecInfo {
    uint32_t certified;      /* 1: residual certified; 0: `*out` is the unspecialized program */
    uint32_t prefix_steps;   /* template steps (compute units) evaluated ahead of time */
    uint32_t kept_slots;     /* instruction slots reachable after the prefix */
    uint32_t path_slots;     /* instruction slots executed by the prefix */
    uint32_t total_slots;    /* instruction slots of the program */
} TrjittSlotSpecInfo;

/* Compile `code` specialized for one slot environment.
 *
 * `template_ctx` is a context prepared exactly as for `trjitt_host_exec` on a representative
 * call: `regs`, the rodata, stack, heap and input buffers and `rodata_vaddr`
 * (`ext_regions_count` must be 0). `unknown_input_mask` has `template_ctx->input_len` bytes;
 * a non-zero byte marks an input byte that varies per call. Everything else in the template is
 * frozen for the slot.
 *
 * The returned program may be executed only on a context whose registers, stack, heap, rodata
 * and unmasked input bytes equal the template's, with the same region lengths and write
 * permissions and no external regions. `cu` is free. On such a context it produces the same
 * exit code, halt pc, remaining compute units, memory and `r0` as the unspecialized program
 * (`Trjitt.Ir.SlotSpecialize.specializeProg_sound`). If an indirect call stays reachable after the
 * prefix, the unspecialized program is returned and `info->certified` is 0;
 * `trjitt_host_specialize_slot` can use such a residual.
 *
 * `max_prefix_steps` bounds the ahead-of-time evaluation (0 selects 4096). Returns 0 and the
 * program in `*out`, or the status of `trjitt_host_compile_with_config`. */
int64_t trjitt_host_specialize_for_slot(const uint8_t *code, uint64_t code_len,
                                        uint64_t entry_pc, uint32_t sbpf_ver,
                                        const TrjittHostConfig *cfg,
                                        const TrjittNativeCtx *template_ctx,
                                        const uint8_t *unknown_input_mask,
                                        uint32_t max_prefix_steps,
                                        TrjittSlotSpecInfo *info,
                                        TrjittHostProgram **out);

/* Snapshot resume. Filled by `trjitt_host_specialize_resume`. */
typedef struct TrjittSlotResumeInfo {
    uint32_t ok;                    /* 1: `*out` is entered at `resume_pc` from the snapshot;
                                          0: `*out` is the unspecialized program (ordinary entry) */
    uint32_t skipped_steps;         /* compute units to debit before entering */
    uint32_t resume_pc;             /* sBPF pc the program is entered at */
    uint32_t residual_prefix_steps; /* further template steps evaluated ahead of time */
    uint32_t kept_slots;            /* instruction slots reachable after the prefix */
    uint32_t total_slots;
    uint32_t cpi_free;              /* 1: no matching call can reach `sol_invoke_signed_*` */
    uint32_t syscall_free;          /* 1: no matching call can reach any syscall */
    uint64_t regs[11];              /* snapshot registers */
} TrjittSlotResumeInfo;

/* Bit flags for `trjitt_host_specialize_resume`. */
/* The host's `sol_memcpy_`, `sol_memmove_`, `sol_memset_`, `sol_memcmp_`, `sol_log_`,
 * `sol_log_64_` and `sol_log_compute_units_` have the standard effect on registers and memory
 * whenever they return without stopping execution. The evaluator then steps through them. */
#define TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS (1U << 0)

/* Specialize `code` for one slot environment (as `trjitt_host_specialize_for_slot`) and skip
 * the part of the call that is the same for every matching call.
 *
 * On return with `info->ok == 1`, a matching call whose `cu >= info->skipped_steps` is run by
 * preparing its context as usual and then overwriting `regs` with `info->regs`, the stack
 * with `stack_snapshot` (`template_ctx->stack_len` bytes) and the heap with `heap_snapshot`
 * (`template_ctx->heap_len` bytes), subtracting `info->skipped_steps` from `cu`, and
 * executing `*out`. The exit code, halt pc, remaining compute units, memory and `r0` are those
 * of the unspecialized program on the original context
 * (`Trjitt.Ir.SlotSpecialize.specializeResume_sound`). A call with a smaller budget must run
 * the unspecialized program, so that running out of budget inside the skipped part is
 * reported at its instruction.
 *
 * `info->cpi_free` is a property of the envelope, not of the program: when set, the outcome of
 * every matching call is independent of what a cross-program invocation would do
 * (`Trjitt.Ir.SlotSpecialize.envelope_leaf`). A scheduler may treat the call as a leaf.
 *
 * Either snapshot pointer may be NULL when the corresponding length is 0. */
int64_t trjitt_host_specialize_resume(const uint8_t *code, uint64_t code_len,
                                      uint64_t entry_pc, uint32_t sbpf_ver,
                                      const TrjittHostConfig *cfg,
                                      const TrjittNativeCtx *template_ctx,
                                      const uint8_t *unknown_input_mask,
                                      uint32_t max_prefix_steps, uint32_t flags,
                                      TrjittSlotResumeInfo *info,
                                      uint8_t *stack_snapshot, uint8_t *heap_snapshot,
                                      TrjittHostProgram **out);

/* The host's system calls listed here behave as Agave's do when they return, with the sysvars of
 * `TrjittSlotSpecConfig` (`Trjitt.Ir.SlotSpec.HostSyscalls`): the calls of
 * `TRJITT_SLOT_SPEC_STD_MEM_SYSCALLS`, the clock, rent, epoch schedule and last restart slot getters,
 * `sol_get_sysvar`, `sol_sha256`, `sol_create_program_address`, `sol_try_find_program_address`,
 * `sol_log_pubkey`, `sol_log_data`, `sol_get_stack_height`, `sol_set_return_data` and
 * `sol_get_return_data`; and `abort` and `sol_panic_` do not return. What a call costs, and when it
 * stops the program, is not constrained. */
#define TRJITT_SLOT_SPEC_STD_SYSCALLS (1U << 1)
/* Every indirect call of a matching call enters a function whose address the program holds, in a
 * constant of its text or in an 8-byte word of its read-only data, or one the prefix called, and none
 * enters `entry_pc` (`Trjitt.Ir.SlotSpecialize.CallsLand`). Compiled Rust and C programs satisfy this:
 * they do not compute function addresses. With this flag a residual that keeps an indirect call is
 * used; without it the unspecialized program is returned. */
#define TRJITT_SLOT_SPEC_CALLS_LAND (1U << 2)
/* The residual starts at the first operation that depends on a per-call value, wherever that is: behind nested and
 * indirect calls, writes to the input, and system calls, which are not made again
 * (`Trjitt.Ir.SlotSpecialize.specializeBehind_sound`). The host asserts for the memory calls, `sol_log_`, the clock, rent,
 * epoch schedule and last restart slot getters and the two address derivations, as far as the other flags let the evaluator step through them,
 * that they do exactly what Agave's do, for its price (`Trjitt.Ir.SlotSpec.Exact`), on an input buffer that is 16-aligned on the host.
 *
 * `facts` must be given, and two things change for a call:
 *   - it runs the unspecialized program when its `cu` is below `facts->min_units`, which is more than `info->skipped_steps`;
 *   - before entering, the host logs `facts->skipped_log`. The proof is about registers, memory and compute units; it does not speak of the log.
 * Where no such start is found the program is as without this flag; `min_units` is then `skipped_steps`. */
#define TRJITT_SLOT_SPEC_SKIP_SYSCALLS (1U << 4)
/* With TRJITT_SLOT_SPEC_SKIP_SYSCALLS, which must be set too: the residual also leaves out stretches behind the first per-call
 * decision that go the same way for every matching call (`Trjitt.Ir.SlotSpecialize.checkPhased_sound`). Their units are charged, their
 * system calls are not made, and the calls that are made see the units the original program would have left. Three things change for a call:
 *   - The residual may make the system call `TRJITT_SYSCALL_BAIL`. The host's handler returns an error for it, the host undoes what
 *     the call wrote to the input and logged, and runs the unspecialized program from the start. The residual does this only before its
 *     first cross-program invocation.
 *   - When the residual runs out of compute units, so does the original program, but halt pc and memory are not those of the original, and
 *     the error may be another: a left-out stretch is charged at once and ends with TRJITT_HOST_EXIT_OOC, where the original may stop
 *     inside a system call it cannot pay for, TRJITT_HOST_EXIT_SYSCALL_ABORT (Agave: ProgramFailedToComplete against
 *     ComputationalBudgetExceeded). A host that reports the error undoes the call and runs the unspecialized program.
 *   - `halt_pc` counts slots of the residual, which has copies of functions behind the original ones.
 * No left-out stretch behind the snapshot contains a `sol_log_`, so the log is complete with `facts->skipped_log` in front.
 * Where no such residual is found the program is as without this flag. Planning takes seconds. */
#define TRJITT_SLOT_SPEC_PHASES (1U << 5)
/* trjitt_slot_prog_fast_prefix only. Export patches without making a lazy
 * or native residual. exec uses the base until compile_resume is called. */
#define TRJITT_SLOT_SPEC_PATCHES_ONLY (1U << 6)
/* Prefer a nearby checked block leader when the longest prefix ends
 * inside a block. Keep at least 16 steps and three quarters of the
 * prefix and move at most 16 steps to the base. */
#define TRJITT_SLOT_SPEC_PREFER_LEADER (1U << 7)
#define TRJITT_SYSCALL_BAIL 0x74724a42U

/* Account data of one sysvar, as the runtime's sysvar cache serves it: clock 40 bytes, rent 17,
 * epoch schedule 33, last restart slot 8. */
typedef struct TrjittSlotSysvar {
    uint8_t        id[32];
    const uint8_t *data;
    uint64_t       data_len;
} TrjittSlotSysvar;

typedef struct TrjittSlotSpecConfig {
    uint32_t                struct_size;      /* sizeof(TrjittSlotSpecConfig) */
    uint32_t                flags;            /* TRJITT_SLOT_SPEC_* */
    uint32_t                max_prefix_steps; /* 0 selects 200000 */
    uint32_t                max_forks;        /* 0 selects 16384 */
    const TrjittSlotSysvar *sysvars;          /* the slot's sysvars; a sysvar not listed ends the prefix */
    uint32_t                n_sysvars;
    uint32_t                reserved;         /* 0 */
    /* `input_len` bytes, non-zero where a cross-program invocation that returns may have changed the
     * input: lamports, owner, data length, data and growth area of each writable account. In guest
     * memory it may otherwise change only the data lengths in the account records the program passed
     * (as Agave does when an account is resized), and it returns 0 (`Trjitt.Ir.SlotSpec.CpiFrame`).
     * NULL: an invocation ends the prefix. */
    const uint8_t          *cpi_write_mask;
} TrjittSlotSpecConfig;

#define TRJITT_SLOT_MAX_CALLEES 32U
#define TRJITT_SLOT_MAX_SYSCALLS 64U
#define TRJITT_SLOT_MAX_LOG 2048U

/* What every matching call asks of the runtime. The outcome of the original program on a matching call
 * depends on the host's system calls only through calls these facts allow
 * (`Trjitt.Ir.SlotSpecialize.envelope_confined`). All zero when `info->ok` is 0. */
typedef struct TrjittSlotFacts {
    uint32_t kept_indirect_calls;  /* 1: the residual relies on TRJITT_SLOT_SPEC_CALLS_LAND */
    uint32_t callees_known;        /* 1: `callees` lists every program a matching call can invoke */
    uint32_t n_callees;
    uint32_t syscalls_known;       /* 1: `syscalls` lists every system call a matching call can make (with phases: that the program has) */
    uint32_t n_syscalls;
    uint32_t min_units;            /* a call with a smaller `cu` runs the unspecialized program */
    uint8_t  callees[TRJITT_SLOT_MAX_CALLEES][32];
    uint32_t syscalls[TRJITT_SLOT_MAX_SYSCALLS];   /* Murmur3 hashes */
    /* With TRJITT_SLOT_SPEC_SKIP_SYSCALLS: how many system calls are not made, and the messages of the `sol_log_` among
     * them, in order: a little-endian 32-bit length and the bytes of each. */
    uint32_t n_skipped_syscalls;
    uint32_t skipped_log_len;
    uint8_t  skipped_log[TRJITT_SLOT_MAX_LOG];
} TrjittSlotFacts;

/* As `trjitt_host_specialize_resume`, with the slot's sysvars, a model of invocations and the facts of
 * the envelope. `facts` may be NULL. A matching call is entered as described there. */
int64_t trjitt_host_specialize_slot(const uint8_t *code, uint64_t code_len,
                                    uint64_t entry_pc, uint32_t sbpf_ver,
                                    const TrjittHostConfig *cfg,
                                    const TrjittNativeCtx *template_ctx,
                                    const uint8_t *unknown_input_mask,
                                    const TrjittSlotSpecConfig *spec,
                                    TrjittSlotResumeInfo *info, TrjittSlotFacts *facts,
                                    uint8_t *stack_snapshot, uint8_t *heap_snapshot,
                                    TrjittHostProgram **out);

/* Direct-mapped `ext_regions` variant of `trjitt_host_specialize_slot`: specializes `code` directly
 * over `template_ctx->ext_regions_ptr[0 .. ext_regions_count)` without serializing accounts into a
 * flat input buffer, preserving unmapped growth gaps and per-subregion `TRJITT_EXT_REGION_WRITABLE`
 * permissions. `unknown_ext_masks[i]` points to `ext_regions_ptr[i].len` marker bytes (`0` = frozen,
 * non-zero = varies per call; NULL is allowed for a zero-length subregion or treated as all-frozen
 * when `unknown_ext_masks` itself is non-NULL and `unknown_ext_masks[i] == NULL`).
 * On a matching call the host address of each region is its `vm_addr` modulo 8, as Agave's serializer has it: a system call that
 * is skipped asks for alignment on the host. The template's own buffers may lie anywhere. */
int64_t trjitt_host_specialize_slot_ext(const uint8_t *code, uint64_t code_len,
                                        uint64_t entry_pc, uint32_t sbpf_ver,
                                        const TrjittHostConfig *cfg,
                                        const TrjittNativeCtx *template_ctx,
                                        const uint8_t *unknown_input_mask,
                                        const uint8_t *const *unknown_ext_masks,
                                        const TrjittSlotSpecConfig *spec,
                                        TrjittSlotResumeInfo *info, TrjittSlotFacts *facts,
                                        uint8_t *stack_snapshot, uint8_t *heap_snapshot,
                                        TrjittHostProgram **out);

/* Pre-lifted sBPF program handle and sparse prefix plan for sub-millisecond (< 0.4 ms)
 * pool- and user-general prefix specialization (`Trjitt.Ir.SlotSpecFast`).
 *
 * `trjitt_slot_prog_prepare` verifies and lifts `code` once per program load.
 * `trjitt_slot_prog_fast_prefix` runs a single O(prefix_steps) provenance scan across flat
 * `input` and/or direct-mapped `template_ctx->ext_regions_ptr` (supporting both unknown user
 * accounts and mutating pool reserves, plus skipped nested calls and syscalls when
 * `TRJITT_SLOT_SPEC_SKIP_SYSCALLS` is set in `spec->flags`), emitting verified sparse register
 * and memory delta patches (`Trjitt.Ir.SlotSpecFast.sparseFastPrefix_sound`) with zero
 * whole-program re-optimization and no `TRJITT_SLOT_SPEC_CALLS_LAND` requirement.
 * A call may use the patches only when the host address of each region is its `vm_addr` modulo 8 (see
 * `trjitt_host_specialize_slot_ext`). */
typedef struct TrjittSlotProg   TrjittSlotProg;
typedef struct TrjittFastPrefix TrjittFastPrefix;

typedef struct TrjittFastPrefixInfo {
    uint32_t ok;                 /* 1: specialized prefix active; 0: runs base program */
    uint32_t skipped_steps;      /* sBPF instructions skipped */
    uint32_t resume_pc;          /* slot index entered after sparse patching */
    uint32_t total_slots;        /* slots in the verified program */
    uint64_t cu_cost;            /* exact compute units debited for the skipped prefix */
    uint32_t n_skipped_syscalls; /* skipped memory/sysvar/log/PDA syscalls */
    uint32_t n_reg_patches;      /* sparse register-byte patches */
    uint32_t n_mem_patches;      /* sparse coalesced const/copy memory patches */
    uint32_t patch_bytes;        /* total bytes written by sparse patches per call */
    uint32_t skipped_log_len;
    uint8_t  skipped_log[TRJITT_SLOT_MAX_LOG];
} TrjittFastPrefixInfo;

int64_t trjitt_slot_prog_prepare(const uint8_t *code, uint64_t code_len,
                                 uint64_t entry_pc, uint32_t sbpf_ver,
                                 const TrjittHostConfig *cfg,
                                 TrjittSlotProg **out);
int64_t trjitt_slot_prog_prepare_with_registries(const uint8_t *code, uint64_t code_len,
                                                 uint64_t entry_pc, uint32_t sbpf_ver,
                                                 const TrjittHostConfig *cfg,
                                                 const uint32_t *syscall_keys,
                                                 uint64_t syscall_keys_count,
                                                 const uint32_t *func_keys_and_pcs,
                                                 uint64_t func_pairs_count,
                                                 TrjittSlotProg **out);
void    trjitt_slot_prog_free(TrjittSlotProg *prog);

int64_t trjitt_slot_prog_fast_prefix(const TrjittSlotProg *prog,
                                     const TrjittNativeCtx *template_ctx,
                                     const uint8_t *unknown_input_mask,
                                     const uint8_t *const *unknown_ext_masks,
                                     const TrjittSlotSpecConfig *spec,
                                     TrjittFastPrefixInfo *info,
                                     TrjittFastPrefix **out);
int64_t trjitt_fast_prefix_exec(const TrjittFastPrefix *fp, TrjittNativeCtx *ctx);
void    trjitt_fast_prefix_free(TrjittFastPrefix *fp);

typedef struct TrjittFastRegPatch {
    uint8_t  reg;
    uint8_t  byte;
    uint16_t pad;
    uint32_t src_tag;  /* 0xFFFFFFFF = flat input, else ext_regions index */
    uint64_t src_off;
} TrjittFastRegPatch;

typedef struct TrjittFastMemPatch {
    uint8_t  kind;     /* 1 = constRun, 2 = copyRun */
    uint8_t  pad[3];
    uint32_t dst_tag;  /* 0xFFFFFFFD = stack, 0xFFFFFFFE = heap, 0xFFFFFFFF = input, else ext index */
    uint64_t dst_off;
    uint32_t src_tag;  /* 0xFFFFFFFF = flat input, else ext_regions index */
    uint32_t len;
    uint64_t src_or_const_off;
} TrjittFastMemPatch;

/* Compile contiguous position-independent native machine code for `resumeBase(sprog, fp->resume_pc)`
 * (`quick != 0` => `OptPreset.quick`, `0` => `OptPreset.full`), upgrading `fp->resume_obj` to the
 * finalized native image and returning its code bytes (`*out_code_len` bytes, valid until `fp` is freed). */
const uint8_t *trjitt_fast_prefix_compile_resume(const TrjittSlotProg *sprog,
                                                 TrjittFastPrefix *fp,
                                                 uint8_t quick,
                                                 uint64_t *out_code_len);

trjitt_fn_t trjitt_fast_prefix_fn_ptr(const TrjittFastPrefix *fp);

int trjitt_fast_prefix_export_patches(const TrjittFastPrefix *fp,
                                      uint64_t out_base_regs[11],
                                      const TrjittFastRegPatch **out_reg_patches,
                                      uint32_t *out_n_reg_patches,
                                      const TrjittFastMemPatch **out_mem_patches,
                                      uint32_t *out_n_mem_patches,
                                      const uint8_t **out_const_pool,
                                      uint64_t *out_const_pool_len);

/* One prefix, a tree of recorded paths, and native code for the rest (`sim/pool_fission_slotspec_tree.c`;
 * `Trjitt/Decompile/SlotSpecFissionBridge.lean` proves the plan, the C is tested against `Sbpf.runFuel`).
 *
 * A tree belongs to one program and one kind of call: the region table and every byte the masks do not mark are the
 * template's. What these fix is the prefix of `trjitt_slot_prog_fast_prefix`; it is applied once, as patches. From there the
 * tree compares words of the call and ends in a leaf, which stores what the path stores, or at a place nobody recorded; then
 * the native code of `trjitt_fast_prefix_compile_resume` runs from the state the call is in, and nothing of the prefix is
 * done twice.
 *
 * Paths come from calls (`trjitt_hybrid_record`). A path may use every instruction of sBPF v0 to v3, internal and indirect
 * calls, the memory system calls, and with `TRJITT_SLOT_SPEC_SKIP_SYSCALLS` the getters of the sysvars in the
 * specialization's table and `sol_log_` of a message in the read-only data: the leaf has the host's own handler make that call, with
 * the units that are left there. An invocation, any other log, an address derivation or a fault on the way makes it a place
 * for the native code. */
typedef struct TrjittHybridTree TrjittHybridTree;

typedef enum TrjittHybridRoute {
    TRJITT_HYBRID_LEAF     = 0, /* the prefix, then a recorded path */
    TRJITT_HYBRID_HANDOVER = 1, /* the prefix, then native code from `prefix.resume_pc` */
    TRJITT_HYBRID_WHOLE    = 2  /* another kind of call, or fewer units than the prefix takes: the whole program */
} TrjittHybridRoute;

typedef struct TrjittHybridInfo {
    TrjittFastPrefixInfo prefix;
    uint64_t resume_code_len;   /* private native bytes, zero when whole supplies the leader */
    uint32_t guard_bytes;       /* compared before anything is written */
    uint32_t values;            /* distinct values of all paths; one that several paths compute is there once */
    uint32_t path_values;       /* the same counted path by path */
    uint32_t branches;
    uint32_t leaves;
    uint32_t cold;              /* places known to have no words for a path */
} TrjittHybridInfo;

/* `whole` is the program itself, compiled by the caller, `text` its verified text and `sbpf_ver` its version, as given to
 * `trjitt_slot_prog_prepare`; these and `prog` must outlive the tree. The other arguments are those of
 * `trjitt_slot_prog_fast_prefix`. The caller promises of every call what that function asks, and
 *   - the stack and the heap hold the template's bytes and are 16-aligned, and so does the read-only data;
 *   - a system call named above costs what it costs in Agave, and a `sol_log_` of ASCII text succeeds.
 * With `enable_stack_frame_gaps` the stack is laid out as native code has it: frame `k` begins at `2 * k * stack_frame_size`.
 * Returns 0; -1 for arguments or a program outside the above; -7 when there is no prefix, its log may not fit
 * `prefix.skipped_log`, or there is no native code for the rest; -10 without memory. */
int64_t trjitt_hybrid_new(const TrjittSlotProg *prog, const TrjittHostProgram *whole,
                          const uint8_t *text, uint64_t text_len, uint32_t sbpf_ver,
                          const TrjittHostConfig *cfg, const TrjittNativeCtx *template_ctx,
                          const uint8_t *unknown_input_mask, const uint8_t *const *unknown_ext_masks,
                          const TrjittSlotSpecConfig *spec, TrjittHybridTree **out);
void    trjitt_hybrid_free(TrjittHybridTree *t);

/* Follow the call in `ctx` behind the prefix and keep its path. `ctx` and its memory stay as they are, and no system call is
 * made. Returns 1 for a new leaf, 0 when the path is there already or has no words, -1 for a call of another kind, -10
 * without memory or when the tree is full. */
int64_t trjitt_hybrid_record(TrjittHybridTree *t, const TrjittNativeCtx *ctx);

/* Run the call: exit code, units, `r0`, `halt_pc` and all memory as `trjitt_host_exec(whole, ctx)` leaves them. On every route
 * but TRJITT_HYBRID_WHOLE the system calls of the prefix are not made: the host logs `prefix.skipped_log` in front of what the
 * run logs. One thread at a time for a tree. `route` may be NULL. */
int64_t trjitt_hybrid_exec(TrjittHybridTree *t, TrjittNativeCtx *ctx, TrjittHybridRoute *route);

void    trjitt_hybrid_info(const TrjittHybridTree *t, TrjittHybridInfo *out);

/* Release the program's code mapping or verified semantics handle. */
void trjitt_host_free(TrjittHostProgram *prog);

/* Block profiles. A host that interprets a program now and then reports which blocks a run entered,
 * and gets back an order for `TrjittHostConfig.order`: blocks that most runs use, then the usual
 * blocks of each kind of instruction, then what ran at all. `kind` is up to the host; the first
 * byte of the instruction data is a good one. A profile is not thread-safe. */
typedef struct TrjittBlockProfile TrjittBlockProfile;
TrjittBlockProfile *trjitt_profile_new(void);
void     trjitt_profile_free(TrjittBlockProfile *p);
/* Tells the profile, new or read, which program its runs are of: the text and the function registry as
 * `trjitt_host_compile_with_registries` takes them. Needed once before the first run is added. The text is not kept.
 * Returns 0, or -1 without memory. */
int      trjitt_profile_program(TrjittBlockProfile *p, const uint8_t *text, uint64_t text_len, uint32_t sbpf_ver,
                                const uint32_t *func_keys_and_pcs, uint64_t num_funcs);
/* Adds one run: the slots at which it entered a block by a jump, a call or a return, taken or not, and where it began, in
 * the order of first entry. Blocks that it fell into from the code in front of them need not be listed: they are added here.
 * Returns 0, or -1 without memory or a program (the profile stays usable). */
int      trjitt_profile_add_run(TrjittBlockProfile *p, uint32_t kind, const uint32_t *starts, uint32_t cnt);
uint32_t trjitt_profile_runs(const TrjittBlockProfile *p);
/* Writes the order if `cap` is large enough. Returns the number of starts, or -1 without memory. */
int64_t  trjitt_profile_order(const TrjittBlockProfile *p, uint32_t *out, uint64_t cap);
/* A profile as 32-bit words, to keep across restarts. `write` returns the words needed and writes
 * at most `cap_words`; `read` returns NULL for anything `write` did not produce whole. */
uint64_t trjitt_profile_write(const TrjittBlockProfile *p, uint32_t *out, uint64_t cap_words);
TrjittBlockProfile *trjitt_profile_read(const uint32_t *in, uint64_t words);

/* ============================================================================
 * Static contract analysis (`Trjitt.Analysis`)
 *
 * One analysis of a program for one *entry shape* answers, for every call of that shape,
 * how many compute units suffice, which input bytes can be read and which can be written.
 * An entry shape is a template context plus a per-byte marker of what varies per call:
 * the shape covers every context with the template's registers, zeroed stack and heap of
 * the template's lengths, rodata, input length, and input bytes equal to the template's
 * wherever `unknown_input_mask` is zero.
 *
 * What a certified summary means is proved in Lean over `Trjitt.Sbpf.runFuel`
 * (`Trjitt/Analysis/Contract.lean`, `Trjitt/Analysis/EntryPrecond.lean`):
 *   - with `max_cu` compute units the program halts with exit code 0 or inside one of the
 *     host calls the analysis models (`abort`, `sol_panic_`, the logging calls, `sol_memcpy_`,
 *     `sol_memmove_`, `sol_memset_`, `sol_memcmp_`); it meets no fault and no compute
 *     exhaustion in its own instructions (`hoisted_precond_no_fault`). With `host_calls == 0`
 *     it halts with exit code 0 under any syscall handler (`pure_no_syscall_run`);
 *   - bit i of `never_writes_mask`: on a successful exit account i's owner, lamports, data
 *     length and data are byte-identical to entry (`never_writes_preserves_account`);
 *   - bit i of `unobserved_lamports_mask` / `unobserved_spl_amount_mask`: replacing account
 *     i's lamports / data bytes [64, 72) changes neither the exit, the return value, the
 *     compute units nor any other byte the run leaves behind (`unobserved_u64_invariant`);
 *   - data bytes of account i outside [write_lo[i], write_hi[i]) are unchanged
 *     (`write_span_bounds_account`).
 * The proofs assume the syscall handler meets `Trjitt.Analysis.SysContract` for the modeled
 * calls (the reference handler does: `solanaBuiltin_sysContract`) and are stated for a flat
 * context (no external regions). A path that reaches any
 * other syscall is not certified.
 * ============================================================================ */

#define TRJITT_SUMMARY_MAX_ACCOUNTS 64U

/* Refusal kinds (`refusal_kind` when `certified == 0`). */
#define TRJITT_REFUSAL_NONE        0U
#define TRJITT_REFUSAL_PATH_LENGTH 1U  /* one path exceeded the step bound */
#define TRJITT_REFUSAL_BUDGET      2U  /* the exploration exceeded `max_steps` */
#define TRJITT_REFUSAL_FOOTPRINT   3U  /* an access left the footprint arrays */
#define TRJITT_REFUSAL_STEP        4U  /* an instruction could not be followed (`refusal_why`) */
#define TRJITT_REFUSAL_PROGRAM     5U  /* the ELF or the arguments were rejected */

/* Where one serialized account lives in the input region. `hdr_off == UINT64_MAX` marks a
 * duplicate record (no fields of its own). */
typedef struct trjitt_account_slot_t {
    uint64_t hdr_off;   /* offset of the account record (marker byte) in the input region */
    uint64_t data_len;  /* serialized data length */
} trjitt_account_slot_t;

/* `0x270` = 624 bytes, fixed layout. Masks cover the first 64 accounts. */
typedef struct trjitt_contract_summary_t {
    uint32_t certified;                   /* 0x00: 1 when every path was followed to an exit */
    uint32_t refusal_kind;                /* 0x04: TRJITT_REFUSAL_* */
    uint32_t refusal_why;                 /* 0x08: step refusal reason (13 = unmodeled syscall) */
    uint32_t n_accounts;                  /* 0x0C */
    uint64_t refusal_pc;                  /* 0x10: sBPF pc of the refused instruction */
    uint64_t max_cu;                      /* 0x18: compute units sufficient for every path */
    uint64_t never_writes_mask;           /* 0x20 */
    uint64_t unobserved_lamports_mask;    /* 0x28 */
    uint64_t unobserved_spl_amount_mask;  /* 0x30 */
    uint64_t read_bytes;                  /* 0x38: input bytes some path may read */
    uint64_t written_bytes;               /* 0x40: input bytes some path may write */
    uint64_t steps;                       /* 0x48: abstract steps explored */
    uint64_t forks;                       /* 0x50: branches on per-call values */
    uint64_t exits;                       /* 0x58: path ends */
    uint64_t host_calls;                  /* 0x60: host-call instructions on explored paths; 0 = no path makes a syscall */
    uint64_t analysis_ns;                 /* 0x68: wall time of this analysis */
    uint32_t write_lo[TRJITT_SUMMARY_MAX_ACCOUNTS]; /* 0x70 */
    uint32_t write_hi[TRJITT_SUMMARY_MAX_ACCOUNTS]; /* 0x170 */
} trjitt_contract_summary_t;

/* Analyze `elf` for the entry shape `(template_ctx, unknown_input_mask)`.
 *
 * `template_ctx` is prepared as for `trjitt_host_exec` on a representative call: `regs`,
 * `stack_len`, `heap_len`, `input_ptr`, `input_len` (`ext_regions_count` must be 0; the stack
 * and heap contents are taken as zero). `unknown_input_mask` has `input_len` bytes.
 * `accounts[i]` locates account i for the per-account fields. `max_steps` bounds the work
 * (0 selects 2,000,000 abstract steps).
 *
 * Returns 0 with `*out` filled (inspect `out->certified`), -1 for bad arguments, -10 for a
 * runtime failure. The summary is plain data: cache it per shape and consult it in O(1). */
int64_t trjitt_host_analyze_elf(const uint8_t *elf, uint64_t elf_len,
                                const TrjittNativeCtx *template_ctx,
                                const uint8_t *unknown_input_mask,
                                const trjitt_account_slot_t *accounts, uint32_t n_accounts,
                                uint64_t max_steps,
                                trjitt_contract_summary_t *out);

/* ============================================================================
 * Native 8-lane AVX-512 lockstep execution (`Trjitt.Backend.X64Simd8Emit`)
 *
 * One compiled image runs up to eight independent `TrjittNativeCtx` instances of the same
 * program at once: guest registers live in `zmm` registers (one 64-bit lane per instance),
 * lanes that take different branches are tracked with opmasks, and stack, heap and input
 * bytes are served from a transposed arena in which the eight lanes' copies of a guest word
 * share one 64-byte line. Each lane ends with the registers, compute meter, exit code,
 * `halt_pc` and fault fields `trjitt_host_exec` produces for it alone.
 * ============================================================================ */

typedef struct TrjittSimd8Program TrjittSimd8Program;

/* Counters for one `trjitt_host_exec_simd8` call. */
typedef struct TrjittSimd8Stats {
    uint64_t runtime_steps;   /* calls from emitted code into the scalar step */
    uint64_t runtime_terms;   /* calls, exits and syscalls executed by the runtime */
    uint64_t scalar_insns;    /* lane-instructions executed by the scalar step */
    uint64_t tile_fills;      /* lane columns copied into the transposed arena */
    uint64_t host_callbacks;  /* syscall and copy-on-write callbacks delivered */
    uint64_t syscalls;        /* syscall instructions executed across lanes */
    uint64_t stranded_lanes;  /* lanes finished outside emitted code; 0 unless there is a defect */
    uint64_t dispatches;      /* block transitions taken while the lanes were in different blocks */
} TrjittSimd8Stats;

/* 1 when the running CPU and OS support AVX-512 F, DQ, BW and VL. */
int trjitt_host_simd8_available(void);

/* Verify `code` and compile it for 8-lane execution. Arguments are those of
 * `trjitt_host_compile_with_registries`; `cfg->flags` must be 0 and both registry tables may be
 * empty. Compilation works on any host; execution needs `trjitt_host_simd8_available()`.
 * Returns 0, -1 for bad arguments or a host without x86-64, -2..-7 for a verifier rejection,
 * -10 for a runtime or mapping failure. */
int64_t trjitt_host_compile_simd8(const uint8_t *code, uint64_t code_len, uint64_t entry_pc,
                                  uint32_t sbpf_ver, const TrjittHostConfig *cfg,
                                  const uint32_t *syscall_keys, uint64_t syscall_keys_count,
                                  const uint32_t *func_keys_and_pcs, uint64_t func_pairs_count,
                                  TrjittSimd8Program **out);

/* Parse, relocate, verify and compile an sBPF ELF. The relocated read-only data is kept in
 * the program and bound to any lane whose `rodata_ptr` is NULL for the duration of a call. */
int64_t trjitt_host_compile_simd8_elf(const uint8_t *elf, uint64_t elf_len,
                                      TrjittSimd8Program **out);

/* Run `lane_count` distinct contexts of `prog` to completion, eight at a time. Every lane's
 * `regs`, `cu`, `exit_code`, `halt_pc`, `fault_vaddr`, `fault_len` and `fault_kind` are written
 * as by `trjitt_host_exec`. Returns 0, or -1 for bad arguments or a CPU without AVX-512. */
int64_t trjitt_host_exec_simd8(const TrjittSimd8Program *prog, TrjittNativeCtx *const *lanes,
                               size_t lane_count, TrjittSimd8Stats *out_stats);

uint64_t       trjitt_host_simd8_code_len(const TrjittSimd8Program *prog);
uint32_t       trjitt_host_simd8_version(const TrjittSimd8Program *prog);
uint64_t       trjitt_host_simd8_entry_pc(const TrjittSimd8Program *prog);
const uint8_t *trjitt_host_simd8_rodata(const TrjittSimd8Program *prog, uint64_t *out_len,
                                        uint64_t *out_vaddr);
void           trjitt_host_free_simd8(TrjittSimd8Program *prog);

/* SPL Token transfers without the VM: `trjitt_token_answer` of include/trjitt_token.h, which says
 * what an answer means and what the caller answers for. */
struct TrjittTokenAccount;
uint64_t trjitt_token_transfer(const struct TrjittTokenAccount *accounts, uint32_t n_accounts,
                               const uint8_t *ix_data, uint64_t ix_len);

#ifdef __cplusplus
}
#endif

#endif /* TRJITT_HOST_H */
