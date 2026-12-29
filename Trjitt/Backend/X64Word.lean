/- SPDX-License-Identifier: Apache-2.0 -/
import Trjitt.Backend.X64Packed
import Trjitt.Backend.SlotWord

/-!
# x86-64 instructions as words

An instruction of the hot code is a 64-bit word, its first byte lowest, and a length. Registers are the numbers that x86 gives them. Each function here appends
the code of one slot with one store, or two where it is longer than eight bytes.
-/

namespace Trjitt.Backend.X64Word

open Trjitt.Ir Trjitt.Sbpf Trjitt.Tactics.FrameSpec
open X64CodeBuf (pushPacked)

abbrev W := UInt64

-- a shifted word is a word of the same width, and a literal beside it too
local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

/-- `pushPacked`, which C compiles in place here and not as a call. -/
@[extern "trjitt_ba_push_packed_here"]
def pushHere (buf : ByteArray) (w : UInt64) (n : UInt8) : ByteArray := pushPacked buf w n

@[inline] def put (out : ByteArray) (w n : W) : ByteArray := pushHere out w n.toUInt8

/-- The machine register of guest register `r`; `rax` for the frame pointer, which is loaded there first. -/
@[inline] def host (r : UInt8) : W := if r < 10 then (0xEDCBA98673 >>> (r.toUInt64 <<< 2)) &&& 15 else 0

@[inline] def small (d : UInt32) : Bool := d + 128 < 256

/-- `mov rax, [rsp + 32]`: the guest's frame pointer. -/
@[inline] def loadR10 (out : ByteArray) : ByteArray := put out 0x2024448B48 5

@[inline] def rm (reg b : W) : W := ((reg &&& 7) <<< 3) ||| (b &&& 7)
/-- Prefix bits of `reg` and `r/m`. -/
@[inline] def rx (reg b : W) : W := ((reg >>> 3) <<< 2) ||| (b >>> 3)

/-- `REX.W opc /r`, both registers. -/
@[inline] def rr64 (opc reg b : W) : W := 0x48 ||| rx reg b ||| (opc <<< 8) ||| ((0xC0 ||| rm reg b) <<< 16)

/-- A body of `n` bytes behind the prefix byte `p`, or alone when `p` is 0. -/
@[inline] def pre (p body : W) : W := if p == 0 then body else p ||| (body <<< 8)
@[inline] def preLen (p n : W) : W := if p == 0 then n else n + 1
/-- The prefix of a 32-bit operation: none unless a register needs one. -/
@[inline] def opt (r : W) : W := if r == 0 then 0 else 0x40 ||| r

@[inline] def put32 (out : ByteArray) (r body n : W) : ByteArray := put out (pre (opt r) body) (preLen (opt r) n)

/-- ModRM and displacement for `[b + d]`, where `b` is none of `rsp`, `r12`. -/
@[inline] def mem (reg b : W) (d : UInt32) : W :=
  if d == 0 && b &&& 7 != 5 then rm reg b
  else if small d then 0x40 ||| rm reg b ||| ((d &&& 255).toUInt64 <<< 8)
  else 0x80 ||| rm reg b ||| (d.toUInt64 <<< 8)
@[inline] def memLen (b : W) (d : UInt32) : W := if d == 0 && b &&& 7 != 5 then 1 else if small d then 2 else 5

/-- `reg := [b + d]`, `2 ^ a` bytes. -/
@[inline] def load (out : ByteArray) (a : UInt8) (reg b : W) (d : UInt32) : ByteArray :=
  let m := mem reg b d
  let n := memLen b d
  if a ≥ 3 then put out (0x8B48 ||| rx reg b ||| (m <<< 16)) (n + 2)
  else if a == 2 then put32 out (rx reg b) (0x8B ||| (m <<< 8)) (n + 1)
  else put32 out (rx reg b) (0xB60F ||| (a.toUInt64 <<< 8) ||| (m <<< 16)) (n + 2)

/-- `[b + d] := reg`, `2 ^ a` bytes. -/
@[inline] def store (out : ByteArray) (a : UInt8) (reg b : W) (d : UInt32) : ByteArray :=
  let m := mem reg b d
  let n := memLen b d
  let r := rx reg b
  if a ≥ 3 then put out (0x8948 ||| r ||| (m <<< 16)) (n + 2)
  else if a == 2 then put32 out r (0x89 ||| (m <<< 8)) (n + 1)
  else if a == 1 then
    let p := opt r
    put out (0x66 ||| (pre p (0x89 ||| (m <<< 8)) <<< 8)) (preLen p (n + 1) + 1)
  else
    let p := if b < 8 && reg < 4 then 0 else 0x40 ||| r
    put out (pre p (0x88 ||| (m <<< 8))) (preLen p (n + 1))

/-- `reg := sext imm`. -/
@[inline] def constant (out : ByteArray) (reg : W) (imm : UInt32) : ByteArray :=
  if imm == 0 then put32 out (rx reg reg) (0xC031 ||| (rm reg reg <<< 8)) 2
  else if imm < 0x80000000 then put32 out (reg >>> 3) (0xB8 ||| (reg &&& 7) ||| (imm.toUInt64 <<< 8)) 5
  else put out (0xC0C748 ||| (reg >>> 3) ||| ((reg &&& 7) <<< 16) ||| (imm.toUInt64 <<< 24)) 7

/-- `[b + d] := sext imm`, `2 ^ a` bytes. -/
@[inline] def storeImm (out : ByteArray) (a : UInt8) (b : W) (d imm : UInt32) : ByteArray :=
  if a == 2 then
    let m := mem 0 b d
    let n := memLen b d
    let out := put32 out (b >>> 3) (0xC7 ||| (m <<< 8)) (n + 1)
    put out imm.toUInt64 4
  else if a ≥ 3 && imm != 0 then
    let m := mem 0 b d
    let n := memLen b d
    put (put out (0xC748 ||| (b >>> 3) ||| (m <<< 16)) (n + 2)) imm.toUInt64 4
  else store (constant out 0 imm) a 0 b d

/-- `op reg, imm` of group 1 in 64 bits, `x` its number. -/
@[inline] def ri64 (out : ByteArray) (x reg : W) (imm : UInt32) : ByteArray :=
  let m := (0xC0 ||| rm x reg) <<< 16
  if small imm then put out (0x8348 ||| (reg >>> 3) ||| m ||| ((imm &&& 255).toUInt64 <<< 24)) 4
  else put out (0x8148 ||| (reg >>> 3) ||| m ||| (imm.toUInt64 <<< 24)) 7
@[inline] def ri32 (out : ByteArray) (x reg : W) (imm : UInt32) : ByteArray :=
  let m := (0xC0 ||| rm x reg) <<< 8
  if small imm then put32 out (reg >>> 3) (0x83 ||| m ||| ((imm &&& 255).toUInt64 <<< 16)) 3
  else put32 out (reg >>> 3) (0x81 ||| m ||| (imm.toUInt64 <<< 16)) 6

/-- `movsxd reg, reg32`. -/
@[inline] def widen (out : ByteArray) (reg : W) : ByteArray := put out (rr64 0x63 reg reg) 3

/-- The number of an operation in group 1, or 8. -/
@[inline] def group1 (a : UInt8) : W := ((0x68888418850 : W) >>> (a.toUInt64 <<< 2)) &&& 15
/-- The opcode of `op r/m, reg`, by the operation. -/
@[inline] def opcRR (a : UInt8) : W := (group1 a <<< 3) ||| 1

/-- The operations of group 1 that the table holds: `add`, `sub`, `or`, `and`, `xor`. -/
@[inline] def inGroup1 (a : UInt8) : Bool := SlotWord.among 0x433 a

/-- `movq xmm, reg` (`6E`) and back (`7E`). -/
@[inline] def movq (opc xmm reg : W) : W :=
  0x0F0066 ||| ((0x48 ||| ((xmm &&& 8) >>> 1) ||| (reg >>> 3)) <<< 8) ||| (opc <<< 24) ||| ((0xC0 ||| ((xmm &&& 7) <<< 3) ||| (reg &&& 7)) <<< 32)

/-- The condition of a branch, as x86 numbers it. -/
@[inline] def ccOf (a : UInt8) : W := ((0xEC62DF55374 : W) >>> ((if a < 10 then a else 10).toUInt64 <<< 2)) &&& 15

end Trjitt.Backend.X64Word
