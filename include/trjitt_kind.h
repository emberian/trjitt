// SPDX-License-Identifier: Apache-2.0
/*
 * trjitt_kind.h
 * Code for one kind of runs of a program (the program, and what it is asked to do), made from some of them.
 *
 * `trjitt_kind_build` runs the program on the given runs, merges the ways they took into one graph and writes the graph as code. Both are right by their
 * making (`Trjitt/Decompile/KindSynth.lean`); nothing is checked afterwards and no graph is refused. The code does less than the program: values that are known need no instructions, stores that nobody reads are left out. What the runs did not show
 * makes it give up. The theorem is `kept_kind_sound` (`Trjitt/Decompile/KindKept.lean`): if the code ends with a hit, the program ends well on the same
 * memory with the same result, units, return data and accounts; if not, the undo program puts every account back.
 */
#ifndef TRJITT_KIND_H
#define TRJITT_KIND_H

#include "trjitt_host.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct TrjittKind TrjittKind;

/* `elf`: the program. `job`: words, as `rdJob` reads them (`Trjitt/Decompile/KindKeep.lean`):
 *   1, the size of the stack (262144) and of the heap, the number of sysvars, the number of runs;
 *   for every sysvar its key (32 bytes), its length and its bytes;
 *   for every run `r2`, the units it may take, the number of further regions, the length of the input and its bytes, and for every region its address, its
 *   length, whether it may be written, and its bytes;
 *   if the first word is 2, for every run then the number of calls into other programs, and for each what it returned, the units that were left, the number of
 *   ranges it changed, and for each of them its address, its length and its bytes.
 *   if the first word is 3, then as in 2, but behind every call into another program also the id of the program (32 bytes) that the return data is from
 *   when the call returns, the length of that data and its bytes; behind the calls of a run the number of sysvars that it saw with other bytes than
 *   those above, each as above (the clock: a program that finds an account written after "now" goes a way that no run goes); and behind all runs the number of facts, for each its address, its length and its bytes; and the number of
 *   ranges that calls into other programs may change, for each its address and its length.
 * A fact is a piece of memory that the runs of the kind start with, in one region: bytes of an account that nobody changes for a while. What the program works out from
 * it is worked out now. `trjitt_kind_exec` compares the facts before a run (TRJITT_KIND_FACTS_HOLD). The program's read-only data is a fact without being named. The ranges
 * are a promise of the host, and nobody compares them: keys, flags and accounts that the instruction may not write can be left out, and what is known of them outlives a call.
 * Before version 3 a call into another program may change all of the input.
 * Bytes are filled up to words. A run starts as the runtime starts the program, with the input at 0x400000000.
 * 0: `*out` has the kind. 1: there is none, and `why` says why, if it is not NULL. -1: an argument is missing. -10: the runtime did not start, or the
 * code could not be mapped. It takes milliseconds, and some seconds where the runs are long; call it on a thread of its own.
 * Nothing limits it: for long runs whose accounts have different sizes it can take minutes and more than 10 GB, and mostly makes no kind then. Give it runs of one layout, or a process with
 * a limit of its own. */
int64_t trjitt_kind_build(const uint8_t *elf, uint64_t elf_len, const uint64_t *job, uint64_t n_job, TrjittKind **out, char *why, uint64_t n_why);

/* Build a synthesized `TrjittKind` directly from relocated `(code, rodata)` and optional sBPF v0..v2
 * `(syscall_keys, func_keys_and_pcs)` registries (matching `trjitt_host_compile_with_registries`)
 * without requiring an ELF64 container. */
int64_t trjitt_kind_build_with_registries(const uint8_t *code, uint64_t code_len,
                                          const uint8_t *rodata, uint64_t rodata_len,
                                          uint64_t rodata_vaddr,
                                          uint64_t entry_pc, uint32_t sbpf_ver,
                                          const TrjittHostConfig *cfg,
                                          const uint32_t *syscall_keys, uint64_t syscall_keys_count,
                                          const uint32_t *func_keys_and_pcs, uint64_t func_pairs_count,
                                          const uint64_t *job, uint64_t n_job,
                                          TrjittKind **out, char *why, uint64_t n_why);

/* As above, for hosts that consume trjitt_kind_export. On success cut[1]
 * is zero for an ordinary kind. Otherwise this is an export-only image
 * (trjitt_kind_exec refuses it). On an OK hit (r0=1), read the sentinel
 * at stack + cut[1] + 88. Zero is final. 0x484f4e444f564552 certifies
 * depth-zero continuation at cut[0] with 11 registers at stack + cut[1]
 * and units at units_off. Commit writes, clear the code's dirty stack
 * from cut[1] up (originally zero), retain guest stack below and heap.
 * A failure or a miss is never a cut. Passing NULL requests no cut. */
int64_t trjitt_kind_build_forward_with_registries(const uint8_t *code, uint64_t code_len,
                                          const uint8_t *rodata, uint64_t rodata_len,
                                          uint64_t rodata_vaddr,
                                          uint64_t entry_pc, uint32_t sbpf_ver,
                                          const TrjittHostConfig *cfg,
                                          const uint32_t *syscall_keys, uint64_t syscall_keys_count,
                                          const uint32_t *func_keys_and_pcs, uint64_t func_pairs_count,
                                          const uint64_t *job, uint64_t n_job,
                                          TrjittKind **out, char *why, uint64_t n_why, uint64_t cut[2]);

/* Self-contained export view of a compiled `TrjittKind` for shared-memory placement
 * (e.g. multi-process sandboxed executor tiles mapping a read-execute code arena). */
typedef struct TrjittKindExport {
    const uint8_t *code_ptr;
    uint64_t       code_len;
    uint64_t       ret_off;       /* stack offset of result r0 */
    uint64_t       units_off;     /* stack offset of remaining compute units */
    uint64_t       jnl_vaddr;     /* guest stack vaddr of 16-byte undo journal start */
    uint64_t       jnl_end_vaddr; /* guest stack vaddr of undo journal end */
    uint64_t       fp;            /* initial r10 frame pointer */
    uint64_t       stack_reach;   /* checked stack store bound */
    uint64_t       heap_reach;    /* checked heap store bound */
    uint64_t       lines[64];     /* 4096-bit dirty 64B stack-cacheline mask */
    const uint8_t *facts_ptr;     /* `n_facts` records of `{u64 vaddr, u64 len, u8 bytes[len]}` */
    uint64_t       facts_bytes;
    uint64_t       n_facts;
    int            copy;          /* 0 = zero-copy stack-journaled kind; 1 = CPI-copying kind */
    int            solid;         /* 1 = requires non-touching input/ext regions */
} TrjittKindExport;

int trjitt_kind_export(const TrjittKind *kind, TrjittKindExport *out);

/* Runs the kind in place of the program. `ctx` is set up as for the program's own image: registers, units, regions, callback, a zeroed stack of 262144
 * bytes and a zeroed heap. The callback must answer the runtime's system calls as the runtime does.
 *   1: a hit. `regs[0]`, `cu` and the accounts are as the program leaves them.
 *   0: no hit. The accounts and the context are as they were, and the stack and the heap are zero again: run the program.
 *   2: no hit, as 0, but the callback has made calls into other programs. What those did outside of this program's memory (the accounts as the runtime has
 *      them, logs, units of the transaction) is for the host to take back before it runs the program, or it would do it twice. Entries of the region table
 *      whose address or length the callback has changed, and their bytes, are the host's to put back too.
 *  -1: the accounts could not be put back. Nothing may use them.
 * A call into another program may change the input and the data of accounts that the instruction may write (also where a region is read-only for this program), and
 * nothing else that the program sees. A called program that
 * changes the length of an account's data makes the kind miss (2): a host writes the new length to the caller's heap too, and may give a region another length.
 * If `rodata_ptr` is NULL the kind lends the program's read-only data, relocated, for the time of the call.
 * What the callback did outside of the guest's memory is not taken back: logs, and the return data. A host takes them back itself after a 0.
 * A context with the native memory leaf (`trjitt_host_enable_inline_mem`) is refused with 0: the leaf charges the context's units, and those are the code's
 * own here. `trjitt_host_enable_region_mem` works. TRJITT_HOST_ANSWER_MEM in `halt_pc` holds for the program's image, not for the kind's: after a miss it is there again. */
int trjitt_kind_exec(const TrjittKind *kind, TrjittNativeCtx *ctx);

/* The same. A kind of a program that calls others keeps what may change of the accounts, a large region only when it is first written: while the
 * kind's code runs, `ctx` has a region table of the library, and the callback finds the host's own in it. The 10,240 bytes behind each account's data are most of the input; they
 * need not be kept while they are zero, but are looked at. With TRJITT_KIND_EMPTY_ROOMS the host promises that they are zero, as the runtime writes them. */
#define TRJITT_KIND_EMPTY_ROOMS (1U << 0)
/* The facts that a kind was made for (jobs of version 3) are compared before every run, those that a run of the job read; where one does not hold the answer is 0. With this
 * flag the host says that they hold: it has seen a run of this kind that was not refused, and no account of the facts has changed since. Where that is not so a hit can be wrong. */
#define TRJITT_KIND_FACTS_HOLD (1U << 1)
int trjitt_kind_exec_with(const TrjittKind *kind, TrjittNativeCtx *ctx, uint32_t flags);

/* The runs it was made from, their instructions, the graph's nodes and operations, the instructions of the code, and the bytes of the image. */
void trjitt_kind_stats(const TrjittKind *kind, uint64_t out[6]);
void trjitt_kind_free(TrjittKind *kind);

/* ---- kinds that a program makes for itself ----
 *
 * After `trjitt_host_enable_kinds`, `trjitt_host_exec` looks at the first eight bytes of the instruction (`tag_bytes`), its length and the number of accounts. The first runs of each such key are
 * copied before they run; a thread of the library makes a kind of them; then the kind is timed against the program's own image on 64 calls each, misses
 * included, and used only if it is at least 3% faster. If more than a quarter of the calls miss later, it is timed again. A few runs that missed make a better kind.
 * What a call returns does not depend on any of this, but for `halt_pc`, which a hit leaves unspecified.
 *
 * `trjitt_host_exec` and `trjitt_host_exec_tracked` do it, and `trjitt_host_exec_program` for a program with `trjitt_host_enable_kinds_program`. Calls through
 * `trjitt_host_fn_ptr` run the image as ever. After a hit `trjitt_host_exec_tracked` says that all of the stack may be written: a kind has words of its own there.
 * A context that does not start as the runtime starts a program (registers, a stack of 262144 bytes, no native memory leaf) runs the image too. */
typedef struct TrjittKindSysvar { uint8_t key[32]; const uint8_t *data; uint64_t len; } TrjittKindSysvar;

typedef struct TrjittKindsConfig {
    const uint8_t *elf;                 /* the file that the program is from; copied, as are the sysvars */
    uint64_t elf_len;
    const TrjittKindSysvar *sysvars;    /* what learning runs find of a sysvar that nobody saw them read; what they read is recorded */
    uint64_t n_sysvars;
    /* The host promises that stack and heap are all zero at every `trjitt_host_exec` of this program. Without it no kind is right, and nothing is enabled.
     * After any run all of both counts as written. */
    int zeroed_stack_and_heap;
    /* What a system call left with the host (logs, return data, whatever is not in the guest's memory) stays when a kind misses, and then the program runs from
     * its start and does it again. `mark` is called before a kind runs and `rollback` with its result after a miss. Without `rollback` a key is given up as
     * soon as one of its learning runs makes such a call: anything but the memory calls, the sysvars, sha256, program addresses, the stack height and
     * get_return_data. With `rollback` programs that call others get kinds too: it then has to take back all that the called programs did. */
    void *(*mark)(TrjittNativeCtx *ctx);
    void (*rollback)(TrjittNativeCtx *ctx, void *mark);
    /* 0 takes the default. */
    uint32_t max_kinds;                 /* keys; further ones run the image. 32, at most 1024 */
    uint32_t tag_bytes;                 /* of the instruction that name a kind: 8, at most 8. 1 for a program whose arguments begin behind one byte */
    uint32_t learn_runs;                /* 3, at most 8 */
    uint32_t max_relearn;               /* 3, at most 7; UINT32_MAX: never */
    uint64_t max_run_bytes;             /* of one copied run: 256 KiB. A key with a longer one is given up */
    int empty_rooms;                    /* the promise of TRJITT_KIND_EMPTY_ROOMS */
} TrjittKindsConfig;

/* 0; -1: an argument or the promise is missing, or it is enabled already; -10: no memory. No call of the program may be running, here and in `_disable_`. */
int  trjitt_host_enable_kinds(TrjittHostProgram *prog, const TrjittKindsConfig *cfg);
/* `trjitt_host_free` does it too. It does not wait for a kind that is being made. */
void trjitt_host_disable_kinds(TrjittHostProgram *prog);
/* Until nothing is being made for this program. */
void trjitt_host_kinds_wait(const TrjittHostProgram *prog);

/* The same for `trjitt_host_exec_program`; `lean_svm_jit_free_program` disables. */
struct LeanSvmCompiledProgram;
struct TrjittKindsStats;
struct TrjittKindStats;
int  trjitt_host_enable_kinds_program(struct LeanSvmCompiledProgram *prog, const TrjittKindsConfig *cfg);
void trjitt_host_disable_kinds_program(struct LeanSvmCompiledProgram *prog);
void trjitt_host_kinds_wait_program(const struct LeanSvmCompiledProgram *prog);
uint32_t trjitt_host_kinds_stats_program(const struct LeanSvmCompiledProgram *prog, struct TrjittKindsStats *sum, struct TrjittKindStats *each, uint32_t n_each);

enum { TRJITT_KINDS_LEARNS = 0, TRJITT_KINDS_BUILDS = 1, TRJITT_KINDS_TRIAL = 2, TRJITT_KINDS_ON = 3, TRJITT_KINDS_OFF = 4 };
/* why a key is off */
enum {
    TRJITT_KINDS_SLOWER = 1,            /* not faster than the image */
    TRJITT_KINDS_EFFECTS = 2,           /* system calls that cannot be taken back */
    TRJITT_KINDS_LARGE = 3,             /* a run is longer than `max_run_bytes` */
    TRJITT_KINDS_FEW = 4,               /* too few runs end well */
    TRJITT_KINDS_REFUSED = 5            /* no kind could be made; `why` */
};
typedef struct TrjittKindStats {
    uint64_t key;                       /* a hash */
    uint32_t state, reason;
    uint32_t program_ns, kind_ns;       /* the last trial, for one call; misses count for the kind with the run behind them */
    uint32_t builds, build_ms;
    char why[96];
} TrjittKindStats;
typedef struct TrjittKindsStats {
    uint32_t keys, on, off, undecided;
    uint64_t kind_runs, misses, program_runs;   /* the first and the last are counted in steps of 16 */
} TrjittKindsStats;
/* Returns the number of keys and fills in at most `n_each`. */
uint32_t trjitt_host_kinds_stats(const TrjittHostProgram *prog, TrjittKindsStats *sum, TrjittKindStats *each, uint32_t n_each);

#ifdef __cplusplus
}
#endif

#endif /* TRJITT_KIND_H */
