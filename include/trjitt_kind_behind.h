// SPDX-License-Identifier: Apache-2.0
/*
 * trjitt_kind_behind.h
 * Code for what a program does behind a loop.
 *
 * A swap checks its accounts, walks ticks or bins, and settles. How often the loop goes round differs from run to run, and what comes behind it does not. `trjitt_behind_build` looks for a loop that goes round differently often in
 * the given runs, takes the one that costs most, and makes code for the rest of the run, as `trjitt_kind_build` makes it for a whole one (`trjitt_kind.h`). `trjitt_behind_exec` runs the program's own image to that place, then
 * the code. Where the code has no answer, the program goes on from that place: nothing is run twice.
 *
 * Proved: the image does what the program does until it gets there (`stopAt_seg`, `Trjitt/Decompile/KindLoopSandwich.lean`); if the code hits, the program ends well from there with the same result, units,
 * return data and accounts (`begun_kind_sound`, `Trjitt/Decompile/KindKept.lean`); if not, the journal takes the accounts back, and only bytes that are named can have changed on the stack and the heap
 * (`begun_kind_clean`). The three pieces together: `loopSandwich_runFuel_sound`, `loopSandwich_exact` (`Trjitt/Decompile/KindLoopSandwich.lean`).
 */
#ifndef TRJITT_KIND_BEHIND_H
#define TRJITT_KIND_BEHIND_H

#include "trjitt_kind.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct TrjittBehind TrjittBehind;

/* `elf` and `job` as `trjitt_kind_build` takes them. `head_pc`, `behind_pc`: the head of the loop and the place behind it; if `behind_pc` is 0 both are found. A
 * program is refused if it moves its own stack frames (versions 1 and 2), or if the loop is in a function that is called: the run can only be cut where no caller waits.
 * Returns what `trjitt_kind_build` does. */
int64_t trjitt_behind_build(const uint8_t *elf, uint64_t elf_len, const uint64_t *job, uint64_t n_job, uint64_t head_pc, uint64_t behind_pc, TrjittBehind **out, char *why, uint64_t n_why);

/* The same for a program as `trjitt_kind_build_with_registries` takes it. */
int64_t trjitt_behind_build_with_registries(const uint8_t *code, uint64_t code_len, const uint8_t *rodata, uint64_t rodata_len, uint64_t rodata_vaddr,
                            uint64_t entry_pc, uint32_t sbpf_ver, const TrjittHostConfig *cfg,
                            const uint32_t *syscall_keys, uint64_t syscall_keys_count, const uint32_t *func_keys_and_pcs, uint64_t func_pairs_count,
                            const uint64_t *job, uint64_t n_job, uint64_t head_pc, uint64_t behind_pc, TrjittBehind **out, char *why, uint64_t n_why);

/* What a system call leaves with the host (logs, return data, all that a called program did) has to be taken back when the code misses behind it. `mark` is called in front of the first such call that the code
 * makes, while it runs (`ctx` is the code's: look at `user_data`), and `rollback` with its result after a miss, before the program goes on. A run without such a call costs neither. Without them the code makes no such call: it misses in front of it. */
typedef struct TrjittBehindHost {
    void *(*mark)(TrjittNativeCtx *ctx);
    void (*rollback)(TrjittNativeCtx *ctx, void *mark);
} TrjittBehindHost;

/* Runs the program from its start. `ctx` is set up as for `trjitt_host_exec`, or with `rodata_ptr` NULL: then the program's read-only data is lent for the time of the call; `flags` as for `trjitt_kind_exec_with`; `host` may be NULL.
 *   1: it ended well in the code: `regs[0]`, `cu` and the accounts are as the program leaves them, `exit_code` is 0. The stack and the heap are not.
 *   0: the program ended by itself, well or not: all of `ctx` is as `trjitt_host_exec` leaves it.
 *  -1: the program came to the place while a caller waited, or the accounts could not be put back: nothing may use them. A build looks that no call it sees leads there; an indirect one still can.
 *  -10: as `trjitt_host_exec`. */
int trjitt_behind_exec(const TrjittBehind *behind, TrjittNativeCtx *ctx, uint32_t flags, const TrjittBehindHost *host);

typedef struct TrjittBehindStats {
    uint64_t head_pc, behind_pc;
    uint64_t runs, steps_before, steps_behind;      /* the runs it was made from, and their instructions on either side of the cut */
    uint64_t nodes, ops, code_insns, code_bytes;    /* of the code behind */
    uint64_t pins, words;                           /* registers and words that are compared at the cut */
    uint64_t kept_stack, kept_heap;                 /* bytes of the stack and the heap that are kept before the code runs */
    uint64_t hits, misses, refused, early;          /* since it was made: the code answered; gave up; was not started, as the comparison failed; the program ended before the cut */
} TrjittBehindStats;
void trjitt_behind_stats(const TrjittBehind *behind, TrjittBehindStats *out);
void trjitt_behind_free(TrjittBehind *behind);

#ifdef __cplusplus
}
#endif

#endif /* TRJITT_KIND_BEHIND_H */
