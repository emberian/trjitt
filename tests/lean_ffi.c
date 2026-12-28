/* SPDX-License-Identifier: Apache-2.0
 * What Lean's interpreter calls when it meets one of the `@[extern]` byte primitives. The released library hides these
 * names, so tests/run_lean.sh builds this file with ffi/trjitt_ffi.c into a library of its own.
 * The file includes itself once: the interpreter's names carry the package only in a build by lake. */
#ifndef NAME
#include <lean/lean.h>
extern lean_object *trjitt_zero_byte_array(b_lean_obj_arg);
extern uint16_t trjitt_ba_read_u16_le(b_lean_obj_arg, b_lean_obj_arg);
extern uint32_t trjitt_ba_read_u32_le(b_lean_obj_arg, b_lean_obj_arg);
extern uint64_t trjitt_ba_read_u64_le(b_lean_obj_arg, b_lean_obj_arg);
extern lean_object *trjitt_ba_write_u16_le(lean_object *, b_lean_obj_arg, uint16_t);
extern lean_object *trjitt_ba_write_u32_le(lean_object *, b_lean_obj_arg, uint32_t);
extern lean_object *trjitt_ba_write_u64_le(lean_object *, b_lean_obj_arg, uint64_t);
extern lean_object *trjitt_ba_push_pair(lean_object *, uint8_t, uint8_t);
extern lean_object *trjitt_ba_push_triple(lean_object *, uint8_t, uint8_t, uint8_t);
extern lean_object *trjitt_ba_push_fixup(lean_object *, uint32_t, uint32_t, uint8_t);
extern lean_object *trjitt_ba_push_u32_le(lean_object *, uint32_t);
extern lean_object *trjitt_ba_push_u64_le(lean_object *, uint64_t);
extern lean_object *trjitt_ba_push_packed(lean_object *, uint64_t, uint8_t);
extern lean_object *trjitt_fill_bytes(lean_object *, b_lean_obj_arg, b_lean_obj_arg, uint8_t);
static uint32_t u32(lean_object *v) { uint32_t x = lean_unbox_uint32(v); lean_dec(v); return x; }
static uint64_t u64(lean_object *v) { uint64_t x = lean_unbox_uint64(v); lean_dec(v); return x; }
#define NAME(n) lp_trjitt_Trjitt_##n##___boxed
#include "lean_ffi.c"
#undef NAME
#define NAME(n) l_Trjitt_##n##___boxed
#endif

#define FN(n) LEAN_EXPORT lean_object *NAME(n)
#define READ(n, f, box) FN(FastByteSlab_##n)(lean_object *b, lean_object *o) { lean_object *r = box(f(b, o)); lean_dec(b); lean_dec(o); return r; }
#define WRITE(n, f, get) FN(FastByteSlab_##n)(lean_object *b, lean_object *o, lean_object *v) { lean_object *r = f(b, o, get(v)); lean_dec(o); return r; }
FN(ElfReloc_zeroByteArray)(lean_object *n) { lean_object *r = trjitt_zero_byte_array(n); lean_dec(n); return r; }
READ(baReadU16LE, trjitt_ba_read_u16_le, lean_box)
READ(baReadU32LE, trjitt_ba_read_u32_le, lean_box_uint32)
READ(baReadU64LE, trjitt_ba_read_u64_le, lean_box_uint64)
WRITE(baWriteU16LE, trjitt_ba_write_u16_le, (uint16_t)lean_unbox)
WRITE(baWriteU32LE, trjitt_ba_write_u32_le, u32)
WRITE(baWriteU64LE, trjitt_ba_write_u64_le, u64)
FN(Tactics_FrameSpec_CodeBuf_pushPair)(lean_object *b, lean_object *x, lean_object *y) { return trjitt_ba_push_pair(b, lean_unbox(x), lean_unbox(y)); }
FN(Tactics_FrameSpec_CodeBuf_pushTriple)(lean_object *b, lean_object *x, lean_object *y, lean_object *z) { return trjitt_ba_push_triple(b, lean_unbox(x), lean_unbox(y), lean_unbox(z)); }
FN(Tactics_FrameSpec_CodeBuf_pushWord)(lean_object *b, lean_object *v) { return trjitt_ba_push_u32_le(b, u32(v)); }
FN(Tactics_FrameSpec_CodeBuf_appendFixup)(lean_object *b, lean_object *p, lean_object *t, lean_object *k) { uint32_t x = u32(p), y = u32(t); return trjitt_ba_push_fixup(b, x, y, lean_unbox(k)); }
FN(Backend_X64CodeBuf_pushPacked)(lean_object *b, lean_object *v, lean_object *n) { return trjitt_ba_push_packed(b, u64(v), lean_unbox(n)); }
FN(Backend_X64CodeBuf_pushLe64Fast)(lean_object *b, lean_object *v) { return trjitt_ba_push_u64_le(b, u64(v)); }
FN(SvmSyscalls_fillBytes)(lean_object *b, lean_object *o, lean_object *n, lean_object *v) { lean_object *r = trjitt_fill_bytes(b, o, n, lean_unbox(v)); lean_dec(o); lean_dec(n); return r; }
#undef FN
#undef READ
#undef WRITE
