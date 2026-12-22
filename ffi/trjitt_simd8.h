/*
 * ffi/trjitt_simd8.h
 * Internal interface of the native 8-lane AVX-512 lockstep backend runtime
 * (`ffi/trjitt_simd8.c`) and the pieces it shares with other translation units.
 */
#ifndef TRJITT_FFI_SIMD8_H
#define TRJITT_FFI_SIMD8_H

#include "../include/trjitt_host.h"
#include "trjitt_simd_batch.h"

#define TRJITT_INTERNAL __attribute__((visibility("hidden")))

/* Build a program from an image produced by `Trjitt.Backend.X64Simd8Emit.compile`. `rodata`
 * (may be NULL) is copied and bound to lanes whose `rodata_ptr` is NULL. Returns 0, -1 on a
 * malformed image or unsupported host, -10 on a mapping failure. */
TRJITT_INTERNAL int64_t trjitti_simd8_load_image(const uint8_t *image, size_t image_len,
                                                 const uint8_t *rodata, uint64_t rodata_len,
                                                 uint64_t rodata_vaddr,
                                                 TrjittSimd8Program **out);

/* Per-lane guest memory access with the scalar backends' exact semantics
 * (`ffi/trjitt_simd_batch.c`): region priority, stack frame gaps, external regions and the
 * copy-on-write store callback. `prog` supplies `sbpf_ver`, `stack_frame_size` and
 * `enable_stack_frame_gaps` only. Return 1 on success, 0 with `*out_fault_kind` set. */
TRJITT_INTERNAL int trjitti_guest_load(const TrjittSimdProgram *prog, const TrjittNativeCtx *ctx,
                                       uint64_t vaddr, uint8_t width, uint64_t *out_val,
                                       uint8_t *out_fault_kind);
TRJITT_INTERNAL int trjitti_guest_store(const TrjittSimdProgram *prog, TrjittNativeCtx *ctx,
                                        const uint64_t lane_regs[11], int64_t *inout_cu,
                                        uint64_t vaddr, uint8_t width, uint64_t val,
                                        uint8_t *out_fault_kind);

#endif /* TRJITT_FFI_SIMD8_H */
