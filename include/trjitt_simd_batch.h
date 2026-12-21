/*
 * trjitt_simd_batch.h
 * Lockstep CPU Vector sBPF v0..v3 Batch Executor:
 *   - 8-Lane AVX-512 (`__m512i` ZMM + `__mmask8` opmasks on Zen 5 / Sapphire Rapids)
 *   - 4-Lane AVX2    (`__m256i` YMM on Alder Lake / Haswell+)
 *   - 4-Lane Portable Vector Fallback (ARM64 NEON / generic C17)
 *
 * Matches the mechanized lockstep lane-projection semantics of `Trjitt/SimdBatch.lean`
 * (`project (runSimd ...) i = runFuel ... (initial i)`) across all sBPF v0..v3 opcodes,
 * divergent control flow (`subgroupMin(pc)` active-mask reconvergence), internal calls,
 * shared `.rodata` / pool L1D broadcasts, per-lane `64 B` Sparse-CoW overlays, and
 * per-lane host syscall / CPI callbacks (`TrjittNativeCtx`).
 */
#ifndef TRJITT_SIMD_BATCH_H
#define TRJITT_SIMD_BATCH_H

#include "trjitt_host.h"
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define TRJITT_SIMD_MAX_LANES       8U
#define TRJITT_SIMD_AVX512_LANES    8U
#define TRJITT_SIMD_AVX2_LANES      4U
#define TRJITT_SIMD_PORTABLE_LANES  4U

/* Vector backend selection flags */
#define TRJITT_SIMD_BACKEND_AUTO     0U
#define TRJITT_SIMD_BACKEND_PORTABLE 1U
#define TRJITT_SIMD_BACKEND_AVX2     2U
#define TRJITT_SIMD_BACKEND_AVX512   3U

/* Opaque pre-decoded & relocated sBPF v0..v3 program for lockstep SIMD execution. */
typedef struct TrjittSimdProgram TrjittSimdProgram;

/* Runtime SIMD execution telemetry for a batch invocation. */
typedef struct TrjittSimdStats {
    uint64_t vector_ticks;          /* Total lockstep vector ticks issued */
    uint64_t uniform_block_ticks;   /* Straight-line uniform basic-block vector steps */
    uint64_t divergent_ticks;       /* Divergent masked `subgroupMin(pc)` steps */
    uint64_t lane_insns_retired;    /* Sum of retired guest instructions across all lanes */
    uint64_t broadcast_loads;       /* Shared 1-load-serves-N-lanes L1D broadcasts */
    uint64_t syscall_dispatches;    /* Host syscall / CPI invocations across lanes */
    uint32_t effective_backend;     /* TRJITT_SIMD_BACKEND_* actually used */
    uint32_t vector_width;          /* Hardware vector width in 64-bit lanes (8 or 4) */
} TrjittSimdStats;

/* Query hardware vector capabilities on the running CPU. */
int      trjitt_simd_has_avx512(void);
int      trjitt_simd_has_avx2(void);
uint32_t trjitt_simd_best_backend(void);
uint32_t trjitt_simd_best_width(void);

/* Compile / pre-decode raw relocated sBPF `code` (`code_len` bytes, multiple of 8)
 * with optional v0..v2 legacy syscall & function registries and optional read-only
 * `.rodata` image (`rodata_ptr`, `rodata_len` borrowed or copied into the handle).
 * Returns 0 on success and stores the handle in `*out`, or negative error status. */
int64_t trjitt_simd_compile_code(const uint8_t *code,
                                 uint64_t code_len,
                                 uint64_t entry_pc,
                                 uint32_t sbpf_ver,
                                 const TrjittHostConfig *cfg,
                                 const uint8_t *rodata,
                                 uint64_t rodata_len,
                                 TrjittSimdProgram **out);

/* Parse, dynamically relocate (`R_BPF_64_64`, `R_BPF_64_RELATIVE`, `R_BPF_64_32`,
 * legacy internal PC-relative calls, and sBPF v3 strict RO/text split), and pre-decode
 * an unmodified Solana sBPF v0..v3 ELF64 `.so` binary for lockstep SIMD batch execution.
 * `cfg == NULL` uses canonical Solana defaults for the ELF's sBPF version.
 * Returns 0 on success, negative error code on malformed/unsupported ELF. */
int64_t trjitt_simd_compile_elf(const uint8_t *elf,
                                uint64_t elf_len,
                                const TrjittHostConfig *cfg,
                                TrjittSimdProgram **out);

/* Inspect metadata of a pre-decoded `TrjittSimdProgram`. */
uint32_t       trjitt_simd_program_version(const TrjittSimdProgram *prog);
uint64_t       trjitt_simd_program_entry_pc(const TrjittSimdProgram *prog);
uint64_t       trjitt_simd_program_num_slots(const TrjittSimdProgram *prog);
const uint8_t *trjitt_simd_program_rodata(const TrjittSimdProgram *prog, uint64_t *out_len);
uint64_t       trjitt_simd_program_rodata_vaddr(const TrjittSimdProgram *prog);
uint64_t       trjitt_simd_program_text_vaddr(const TrjittSimdProgram *prog);

/* Release a `TrjittSimdProgram`. */
void trjitt_simd_free(TrjittSimdProgram *prog);

/* Execute `lane_count` (`1 .. N`) independent `TrjittNativeCtx` guest instances of `prog`
 * in lockstep 8-lane `AVX-512` (`ZMM`) or 4-lane `AVX2` (`YMM`) vector batches.
 *
 * If `prog` was loaded from an ELF (`trjitt_simd_compile_elf`) and a lane's `rodata_ptr == NULL`,
 * the program's relocated `.rodata` image is bound automatically during execution and restored
 * on return (matching `trjitt_host_exec_program`).
 *
 * Each lane receives exact bit-for-bit and single-CU parity with `trjitt_host_exec`:
 *   - `lanes[i]->regs[0..10]`, `lanes[i]->cu`, `lanes[i]->exit_code`, `lanes[i]->halt_pc`,
 *     `lanes[i]->fault_vaddr`, `lanes[i]->fault_len`, `lanes[i]->fault_kind` are updated in place.
 *   - `TRJITT_EXT_REGION_COW` and `TRJITT_EXT_REGION_GROWABLE` regions invoke
 *     `lanes[i]->syscall_trampoline` on first store and retry transparently.
 *   - `backend` selects `TRJITT_SIMD_BACKEND_AUTO` (0) or forces a specific vector width for
 *     differential conformance testing.
 *
 * Returns 0 when all lanes executed to completion/halt, or negative on invalid arguments
 * or unavailable forced backend. */
int64_t trjitt_simd_exec_batch(const TrjittSimdProgram *prog,
                               TrjittNativeCtx * const *lanes,
                               size_t lane_count,
                               uint32_t backend,
                               TrjittSimdStats *out_stats);

#ifdef __cplusplus
}
#endif

#endif /* TRJITT_SIMD_BATCH_H */
