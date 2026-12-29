/* SPDX-License-Identifier: Apache-2.0 */
/* The byte-slab reads, writes, and appends of Trjitt/FastByteSlab.lean, plus the exclusive
 * in-capacity fast paths of `lean_byte_array_push` and `lean_array_push`, inlined into the C
 * that Lean generates. Every pass and emitter calls these several times per slot; inlining the
 * exclusive fast path turns cross-TU / shared-library calls into a few register instructions
 * while keeping the shared/growing cold path out-of-line. The build puts this file in front of
 * each generated file (lakefile.lean, weakLeancArgs); `ffi/trjitt_ffi.c` and the Lean runtime
 * define the out-of-line functions for cold/shared paths and non-Lean callers. The generated prototypes of the old names become second declarations of
 * the static functions, which C allows. */
#ifndef TRJITT_INLINE_H
#define TRJITT_INLINE_H
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
#include <lean/lean.h>

extern lean_obj_res trjitt_ba_push_pair(lean_obj_arg ba, uint8_t a, uint8_t b);
extern lean_obj_res trjitt_ba_push_triple(lean_obj_arg ba, uint8_t a, uint8_t b, uint8_t c);
extern lean_obj_res trjitt_ba_push_u32_le(lean_obj_arg ba, uint32_t v);
extern lean_obj_res trjitt_ba_push_u64_le(lean_obj_arg ba, uint64_t v);
extern lean_obj_res trjitt_ba_push_packed(lean_obj_arg ba, uint64_t w, uint8_t n);
extern lean_obj_res trjitt_ba_push_fixup(lean_obj_arg ba, uint32_t pos, uint32_t target, uint8_t kind);

#define TRJITT_INLINE_SLAB(BITS, TYPE)                                                                                        \
    static inline __attribute__((unused)) TYPE trjitt_inl_read_u##BITS(b_lean_obj_arg ba, b_lean_obj_arg off_obj) {           \
        if (LEAN_UNLIKELY(!lean_is_scalar(off_obj))) return 0;                                                                \
        size_t off = lean_unbox(off_obj), sz = lean_sarray_size(ba);                                                          \
        if (LEAN_UNLIKELY(off + sizeof(TYPE) > sz)) return 0; /* off < 2^63, no carry */                                      \
        TYPE v;                                                                                                               \
        __builtin_memcpy(&v, lean_sarray_cptr(ba) + off, sizeof v);                                                           \
        return v;                                                                                                             \
    }                                                                                                                         \
    static inline __attribute__((unused)) lean_obj_res trjitt_inl_write_u##BITS(lean_obj_arg ba, b_lean_obj_arg off_obj, TYPE v) { \
        if (LEAN_UNLIKELY(!lean_is_scalar(off_obj))) return ba;                                                               \
        size_t off = lean_unbox(off_obj), sz = lean_sarray_size(ba);                                                          \
        if (LEAN_UNLIKELY(off + sizeof(TYPE) > sz)) return ba;                                                                \
        lean_object *out = LEAN_LIKELY(lean_is_exclusive(ba)) ? ba : lean_sarray_ensure_exclusive(ba);                        \
        __builtin_memcpy(lean_sarray_cptr(out) + off, &v, sizeof v);                                                          \
        return out;                                                                                                           \
    }
TRJITT_INLINE_SLAB(16, uint16_t)
TRJITT_INLINE_SLAB(32, uint32_t)
TRJITT_INLINE_SLAB(64, uint64_t)
#undef TRJITT_INLINE_SLAB

/* The words of Trjitt/ByteBounds.lean: the caller has proved that they lie inside the array. */
#define TRJITT_INLINE_BOUNDED(BITS, TYPE)                                                                                     \
    static inline __attribute__((unused)) TYPE trjitt_inl_get_u##BITS(b_lean_obj_arg ba, size_t off) {                        \
        assert(off <= lean_sarray_size(ba) && lean_sarray_size(ba) - off >= sizeof(TYPE));                                    \
        TYPE v;                                                                                                               \
        __builtin_memcpy(&v, lean_sarray_cptr(ba) + off, sizeof v);                                                           \
        return v;                                                                                                             \
    }                                                                                                                         \
    static inline __attribute__((unused)) lean_obj_res trjitt_inl_set_u##BITS(lean_obj_arg ba, size_t off, TYPE v) {          \
        assert(off <= lean_sarray_size(ba) && lean_sarray_size(ba) - off >= sizeof(TYPE));                                    \
        lean_object *out = LEAN_LIKELY(lean_is_exclusive(ba)) ? ba : lean_sarray_ensure_exclusive(ba);                        \
        __builtin_memcpy(lean_sarray_cptr(out) + off, &v, sizeof v);                                                          \
        return out;                                                                                                           \
    }
TRJITT_INLINE_BOUNDED(32, uint32_t)
TRJITT_INLINE_BOUNDED(64, uint64_t)
#undef TRJITT_INLINE_BOUNDED

static inline __attribute__((unused)) lean_obj_res trjitt_inl_byte_array_push(lean_obj_arg ba, uint8_t b) {
    size_t n = lean_sarray_size(ba);
    if (LEAN_LIKELY(lean_is_exclusive(ba) && n < lean_sarray_capacity(ba))) {
        lean_sarray_cptr(ba)[n] = b;
        lean_sarray_set_size(ba, n + 1U);
        return ba;
    }
    return lean_byte_array_push(ba, b);
}

static inline __attribute__((unused)) lean_obj_res trjitt_inl_array_push(lean_obj_arg a, lean_obj_arg v) {
    size_t n = lean_array_size(a);
    if (LEAN_LIKELY(lean_is_exclusive(a) && n < lean_array_capacity(a))) {
        lean_array_cptr(a)[n] = v;
        lean_array_set_size(a, n + 1U);
        return a;
    }
    return lean_array_push(a, v);
}

static inline __attribute__((unused)) lean_obj_res trjitt_inl_push_pair(lean_obj_arg ba, uint8_t a, uint8_t b) {
    size_t n = lean_sarray_size(ba);
    if (LEAN_LIKELY(lean_is_exclusive(ba) && n + 2U <= lean_sarray_capacity(ba))) {
        uint8_t *dst = lean_sarray_cptr(ba) + n;
        dst[0] = a;
        dst[1] = b;
        lean_sarray_set_size(ba, n + 2U);
        return ba;
    }
    return trjitt_ba_push_pair(ba, a, b);
}

static inline __attribute__((unused)) lean_obj_res trjitt_inl_push_triple(lean_obj_arg ba, uint8_t a, uint8_t b, uint8_t c) {
    size_t n = lean_sarray_size(ba);
    if (LEAN_LIKELY(lean_is_exclusive(ba) && n + 3U <= lean_sarray_capacity(ba))) {
        uint8_t *dst = lean_sarray_cptr(ba) + n;
        dst[0] = a;
        dst[1] = b;
        dst[2] = c;
        lean_sarray_set_size(ba, n + 3U);
        return ba;
    }
    return trjitt_ba_push_triple(ba, a, b, c);
}

static inline __attribute__((unused)) lean_obj_res trjitt_inl_push_u32_le(lean_obj_arg ba, uint32_t v) {
    size_t n = lean_sarray_size(ba);
    if (LEAN_LIKELY(lean_is_exclusive(ba) && n + 4U <= lean_sarray_capacity(ba))) {
        __builtin_memcpy(lean_sarray_cptr(ba) + n, &v, 4U);
        lean_sarray_set_size(ba, n + 4U);
        return ba;
    }
    return trjitt_ba_push_u32_le(ba, v);
}

static inline __attribute__((unused)) lean_obj_res trjitt_inl_push_u64_le(lean_obj_arg ba, uint64_t v) {
    size_t n = lean_sarray_size(ba);
    if (LEAN_LIKELY(lean_is_exclusive(ba) && n + 8U <= lean_sarray_capacity(ba))) {
        __builtin_memcpy(lean_sarray_cptr(ba) + n, &v, 8U);
        lean_sarray_set_size(ba, n + 8U);
        return ba;
    }
    return trjitt_ba_push_u64_le(ba, v);
}

static inline __attribute__((unused)) lean_obj_res trjitt_inl_push_fixup(
    lean_obj_arg ba, uint32_t pos, uint32_t target, uint8_t kind
) {
    size_t n = lean_sarray_size(ba);
    if (LEAN_LIKELY(lean_is_exclusive(ba) && n + 9U <= lean_sarray_capacity(ba))) {
        uint8_t *dst = lean_sarray_cptr(ba) + n;
        __builtin_memcpy(dst, &pos, 4U);
        __builtin_memcpy(dst + 4U, &target, 4U);
        dst[8] = kind;
        lean_sarray_set_size(ba, n + 9U);
        return ba;
    }
    return trjitt_ba_push_fixup(ba, pos, target, kind);
}

/* One store of eight bytes whatever n is: the bytes past the new size stay inside the capacity and are written again.
 * One copy per file and not one per instruction emitted: there are thousands of calls, and a call is smaller. */
static __attribute__((unused, noinline)) lean_obj_res trjitt_inl_push_packed(lean_obj_arg ba, uint64_t w, uint8_t n) {
    size_t size = lean_sarray_size(ba);
    if (LEAN_LIKELY(n <= 8U && lean_is_exclusive(ba) && lean_sarray_capacity(ba) - size >= 8U)) {
        __builtin_memcpy(lean_sarray_cptr(ba) + size, &w, 8U);
        lean_sarray_set_size(ba, size + n);
        return ba;
    }
    return trjitt_ba_push_packed(ba, w, n);
}

/* The same in the loops that emit the hot code, where the call would cost more than the store. */
static inline __attribute__((unused)) lean_obj_res trjitt_inl_push_packed_here(lean_obj_arg ba, uint64_t w, uint8_t n) {
    size_t size = lean_sarray_size(ba);
    if (LEAN_LIKELY(n <= 8U && lean_is_exclusive(ba) && lean_sarray_capacity(ba) - size >= 8U)) {
        __builtin_memcpy(lean_sarray_cptr(ba) + size, &w, 8U);
        lean_sarray_set_size(ba, size + n);
        return ba;
    }
    return trjitt_ba_push_packed(ba, w, n);
}

#define trjitt_ba_read_u16_le  trjitt_inl_read_u16
#define trjitt_ba_read_u32_le  trjitt_inl_read_u32
#define trjitt_ba_read_u64_le  trjitt_inl_read_u64
#define trjitt_ba_write_u16_le trjitt_inl_write_u16
#define trjitt_ba_write_u32_le trjitt_inl_write_u32
#define trjitt_ba_write_u64_le trjitt_inl_write_u64
#define trjitt_ba_get_u32_le   trjitt_inl_get_u32
#define trjitt_ba_get_u64_le   trjitt_inl_get_u64
#define trjitt_ba_set_u32_le   trjitt_inl_set_u32
#define trjitt_ba_set_u64_le   trjitt_inl_set_u64
#define trjitt_ba_push_pair    trjitt_inl_push_pair
#define trjitt_ba_push_triple  trjitt_inl_push_triple
#define trjitt_ba_push_u32_le  trjitt_inl_push_u32_le
#define trjitt_ba_push_u64_le  trjitt_inl_push_u64_le
#define trjitt_ba_push_packed  trjitt_inl_push_packed
#define trjitt_ba_push_packed_here trjitt_inl_push_packed_here
#define trjitt_ba_push_fixup   trjitt_inl_push_fixup
#define lean_byte_array_push   trjitt_inl_byte_array_push
#define lean_array_push        trjitt_inl_array_push
#endif
#endif
