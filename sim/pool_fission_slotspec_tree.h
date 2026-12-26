/* SPDX-License-Identifier: Apache-2.0 */
/*
 * One prefix, a tree of paths, and the program for the rest: the run-time side of
 * `Trjitt/Decompile/SlotSpecFissionBridge.lean`.
 *
 * A tree belongs to one program and one kind of call: the region table and every byte that `unknown_*` does not mark are those of the
 * template. The part of the program that these fix is the prefix (`trjitt_slot_prog_fast_prefix`). It is applied once, as patches. From
 * there the tree compares words of the call and ends in a leaf, which stores what the path stores, or at a place that nobody recorded;
 * then the pruned native code for the rest runs from the state the call is in, and nothing is done twice.
 *
 * Paths are recorded from the program (`trjitt_hybrid_record`), never written by hand: the recorder runs the instructions behind the
 * prefix on a copy and keeps what depends on a varying byte. Where it meets something it has no words for (an invocation, a log, a
 * fault, `callx`) the path ends in a place that goes to the native code. It reads sBPF v0 without frame gaps.
 *
 * The theorem is about the plan of the Lean module, not about this C; `tests/slotspec_fission_tree.c` compares this C with
 * `Sbpf.runFuel`.
 */
#ifndef TRJITT_POOL_FISSION_SLOTSPEC_TREE_H
#define TRJITT_POOL_FISSION_SLOTSPEC_TREE_H

#include "trjitt_host.h"

#ifdef __cplusplus
extern "C" {
#endif

typedef struct TrjittHybridTree TrjittHybridTree;

typedef enum TrjittHybridRoute {
    TRJITT_HYBRID_LEAF     = 0, /* a recorded path */
    TRJITT_HYBRID_HANDOVER = 1, /* the prefix, then native code from `resume_pc` */
    TRJITT_HYBRID_WHOLE    = 2, /* another kind of call, or too few units for the prefix: the whole program */
} TrjittHybridRoute;

typedef struct TrjittHybridInfo {
    TrjittFastPrefixInfo prefix;
    uint64_t resume_code_len;   /* bytes of native code for the rest */
    uint32_t guard_bytes;       /* compared before anything is written */
    uint32_t values;            /* distinct values of all paths; one that several paths compute is there once */
    uint32_t path_values;       /* the same counted path by path */
    uint32_t branches;
    uint32_t leaves;
    uint32_t cold;              /* places known to have no words for a path */
} TrjittHybridInfo;

/* `whole` is the program itself, compiled by the caller, and `text` its verified text; both and `prog` must outlive the tree. The other
 * arguments are those of `trjitt_slot_prog_fast_prefix`. What the caller promises of every call is what that function asks: the stack and
 * the heap hold the template's bytes, and so does the read-only data. Returns 0; -1 for arguments or a program outside the above; -7 when
 * there is no prefix or no native code for the rest; -10 without memory. */
int64_t trjitt_hybrid_new(const TrjittSlotProg *prog, const TrjittHostProgram *whole, const uint8_t *text, uint64_t text_len,
                          const TrjittHostConfig *cfg, const TrjittNativeCtx *template_ctx, const uint8_t *unknown_input_mask,
                          const uint8_t *const *unknown_ext_masks, const TrjittSlotSpecConfig *spec, TrjittHybridTree **out);
void    trjitt_hybrid_free(TrjittHybridTree *t);

/* Follow the call in `ctx` behind the prefix and keep its path. `ctx` and its memory stay as they are. Returns 1 for a new leaf, 0 when the
 * path is there already or has no words, -1 for a call of another kind, -10 without memory. */
int64_t trjitt_hybrid_record(TrjittHybridTree *t, const TrjittNativeCtx *ctx);

/* Run the call: exit code, units, `r0`, `halt_pc` and all memory as `trjitt_host_exec(whole, ctx)` leaves them. One thread at a time for a
 * tree. `route` may be NULL. */
int64_t trjitt_hybrid_exec(TrjittHybridTree *t, TrjittNativeCtx *ctx, TrjittHybridRoute *route);

void    trjitt_hybrid_info(const TrjittHybridTree *t, TrjittHybridInfo *out);

#ifdef __cplusplus
}
#endif
#endif
