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
 *   length, whether it may be written, and its bytes.
 * Bytes are filled up to words. A run starts as the runtime starts the program, with the input at 0x400000000.
 * 0: `*out` has the kind. 1: there is none, and `why` says why, if it is not NULL. -1: an argument is missing. -10: the runtime did not start, or the
 * code could not be mapped. It takes milliseconds, and some seconds where the runs are long; call it on a thread of its own. */
int64_t trjitt_kind_build(const uint8_t *elf, uint64_t elf_len, const uint64_t *job, uint64_t n_job, TrjittKind **out, char *why, uint64_t n_why);

/* Runs the kind in place of the program. `ctx` is set up as for the program's own image: registers, units, regions, callback, a zeroed stack of 262144
 * bytes and a zeroed heap. The callback must answer the runtime's system calls as the runtime does.
 *   1: a hit. `regs[0]`, `cu` and the accounts are as the program leaves them.
 *   0: no hit. The accounts and the context are as they were, and the stack and the heap are zero again: run the program.
 *  -1: the accounts could not be put back. Nothing may use them.
 * If `rodata_ptr` is NULL the kind lends the program's read-only data, relocated, for the time of the call.
 * What the callback did outside of the guest's memory is not taken back: logs, and the return data. A host takes them back itself after a 0.
 * A context with the native memory leaf (`trjitt_host_enable_inline_mem`) is refused with 0: the leaf charges the context's units, and those are the code's
 * own here. `trjitt_host_enable_region_mem` works. */
int trjitt_kind_exec(const TrjittKind *kind, TrjittNativeCtx *ctx);

/* The runs it was made from, their instructions, the graph's nodes and operations, the instructions of the code, and the bytes of the image. */
void trjitt_kind_stats(const TrjittKind *kind, uint64_t out[6]);
void trjitt_kind_free(TrjittKind *kind);

#ifdef __cplusplus
}
#endif

#endif /* TRJITT_KIND_H */
