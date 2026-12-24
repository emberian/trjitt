/* SPDX-License-Identifier: Apache-2.0 */
/* The byte-slab reads and writes of Trjitt/FastByteSlab.lean, inlined into the C that Lean generates. Every pass uses them several
 * times per slot, and calling them took 4 to 7% of the compiler's instructions. The build puts this file in front of each generated
 * file (lakefile.lean, weakLeancArgs). ffi/trjitt_ffi.c has the same functions for everyone else. The generated prototypes of the
 * old names become second declarations of the static functions, which C allows. */
#ifndef TRJITT_INLINE_H
#define TRJITT_INLINE_H
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#include <lean/lean.h>

#define TRJITT_INLINE_SLAB(BITS, TYPE)                                                                                        \
    static inline __attribute__((unused)) TYPE trjitt_inl_read_u##BITS(b_lean_obj_arg ba, b_lean_obj_arg off_obj) {           \
        if (LEAN_UNLIKELY(!lean_is_scalar(off_obj))) return 0;                                                                \
        size_t off = lean_unbox(off_obj), sz = lean_sarray_size(ba);                                                          \
        if (LEAN_UNLIKELY(off > sz || sz - off < sizeof(TYPE))) return 0;                                                     \
        TYPE v;                                                                                                               \
        __builtin_memcpy(&v, lean_sarray_cptr(ba) + off, sizeof v);                                                                     \
        return v;                                                                                                             \
    }                                                                                                                         \
    static inline __attribute__((unused)) lean_obj_res trjitt_inl_write_u##BITS(lean_obj_arg ba, b_lean_obj_arg off_obj, TYPE v) { \
        if (LEAN_UNLIKELY(!lean_is_scalar(off_obj))) return ba;                                                               \
        size_t off = lean_unbox(off_obj), sz = lean_sarray_size(ba);                                                          \
        if (LEAN_UNLIKELY(off > sz || sz - off < sizeof(TYPE))) return ba;                                                    \
        lean_object *out = LEAN_LIKELY(lean_is_exclusive(ba)) ? ba : lean_sarray_ensure_exclusive(ba);                        \
        __builtin_memcpy(lean_sarray_cptr(out) + off, &v, sizeof v);                                                                    \
        return out;                                                                                                           \
    }
TRJITT_INLINE_SLAB(16, uint16_t)
TRJITT_INLINE_SLAB(32, uint32_t)
TRJITT_INLINE_SLAB(64, uint64_t)
#undef TRJITT_INLINE_SLAB

#define trjitt_ba_read_u16_le trjitt_inl_read_u16
#define trjitt_ba_read_u32_le trjitt_inl_read_u32
#define trjitt_ba_read_u64_le trjitt_inl_read_u64
#define trjitt_ba_write_u16_le trjitt_inl_write_u16
#define trjitt_ba_write_u32_le trjitt_inl_write_u32
#define trjitt_ba_write_u64_le trjitt_inl_write_u64
#endif
#endif
