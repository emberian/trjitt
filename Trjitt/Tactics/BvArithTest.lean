import Trjitt.Tactics.BvArith

namespace Trjitt.Tactics.BvArithTest
open Trjitt.Backend.BitVecBridges

theorem hiLo (x : BitVec 64) :
    ((x >>> 32) <<< 32) + (x.setWidth 32).setWidth 64 = x := by trjitt_bv_arith

theorem maskSplit (x : BitVec 64) :
    x = ((x >>> 32) <<< 32) + (x &&& 0xffffffff) := by trjitt_bv_arith

theorem signedWindowMiss (len : UInt64) (span : UInt32) (off : BitVec 32)
    (hl : len.toNat ≤ 2 ^ 32) :
    decide ((len.toBitVec - span.toUInt64.toBitVec).toInt < (off.setWidth 64).toInt) =
      decide (len.toNat < span.toNat + off.toNat) := by trjitt_bv_arith

/-- The span check must precede the truncated natural subtraction. Both the
access end and the end of the selected 32-bit band fit in a word. -/
theorem windowEnd (vaddr effLen : BitVec 64) (span : UInt32)
    (htag : vaddr >>> 32 ≤ 4) (hlen : effLen.toNat ≤ 2^32)
    (hspan : span.toNat ≤ effLen.toNat)
    (hoff : (vaddr &&& 0xffffffff).toNat ≤ effLen.toNat - span.toNat) :
    (vaddr + span.toUInt64.toBitVec).toNat = vaddr.toNat + span.toNat ∧
    vaddr.toNat + span.toNat ≤ ((vaddr >>> 32) <<< 32).toNat + effLen.toNat ∧
    ((vaddr >>> 32) <<< 32).toNat + effLen.toNat < 2^64 := by trjitt_bv_arith

theorem satNat (x y : BitVec 64) :
    (satSub64 x y).toNat = x.toNat - y.toNat := by trjitt_bv_arith

theorem carry (a b : UInt64) :
    decide (2 ^ 64 ≤ a.toBitVec.toNat + b.toBitVec.toNat) = !(decide ((a + b) ≥ b)) := by
  trjitt_bv_arith

open Trjitt.Emit.Arm64Encoder Trjitt.Emit.X64Encoder
open ZellicX86 (Rflags borrowSub carryAdd overflowSub overflowAdd auxSub auxAdd)

theorem clamp (x y : BitVec 64) :
    (if borrowSub x y false then 0 else x - y) = satSub64 x y := by trjitt_bv_flags

/-- Low-word carry feeds the high word even when the latter wraps. -/
theorem u128Add (a b c d : BitVec 64) :
    ((a + c + (BitVec.ofBool (carryAdd b d false)).setWidth 64) ++ (b + d)) =
      (a ++ b) + (c ++ d) := by trjitt_bv_flags

/-- Low-word borrow feeds the high word, including subtraction from zero. -/
theorem u128Sub (a b c d : BitVec 64) :
    ((a - c - (BitVec.ofBool (borrowSub b d false)).setWidth 64) ++ (b - d)) =
      (a ++ b) - (c ++ d) := by trjitt_bv_flags

theorem above (f : Rflags) (x y : BitVec 64) (ovf af : Bool) :
    ({ ({ f with rf := false }.arith (x - y) (borrowSub x y false) ovf af) with rf := false }).cond
      X64Cond.a.code = decide (y.toNat < x.toNat) := by trjitt_bv_flags

theorem signedLess (f : Rflags) (x y : BitVec 64) :
    (f.arith (x - y) (borrowSub x y false) (overflowSub x y (x - y)) (auxSub x y false)).cond
      X64Cond.l.code = decide (x.toInt < y.toInt) := by trjitt_bv_flags

theorem armBorrow (x y : BitVec 64) (s : ArmState) (rd : BitVec 5) :
    ConditionHolds Cond.cc (w (.GPR rd) (x - y) (write_pstate (AddWithCarry x (~~~y) 1#1).snd s)) =
      decide (x.toNat < y.toNat) := by trjitt_bv_flags

theorem armLess (x y : BitVec 64) (s : ArmState) :
    ConditionHolds Cond.lt (write_pstate (AddWithCarry x (~~~y) 1#1).snd s) =
      decide (x.toInt < y.toInt) := by trjitt_bv_flags

theorem armCarry (x y : BitVec 64) :
    (AddWithCarry x y 0#1).snd.c = if 2^64 ≤ x.toNat + y.toNat then 1#1 else 0#1 := by
  trjitt_bv_flags


theorem borrowWrap {w : Nat} (x y : BitVec w) : x < y ↔ x < x - y := by trjitt_bv_arith

theorem mixed (x : UInt8) (y : UInt16) :
    ((x.toUInt32 * 256 + y.toUInt32).toUInt64 <<< 8).toNat =
      (x.toNat * 256 + y.toNat) * 256 := by trjitt_bv_arith

theorem signed (x : Int32) :
    x.toInt64.toInt = x.toInt ∧ (x.toInt64 >>> 3).toInt = x.toInt / 8 := by trjitt_bv_arith

theorem signBit (x : UInt64) :
    (x &&& 0x8000000000000000) = 0 ↔ x.toInt64.toInt ≥ 0 := by trjitt_bv_arith

theorem range128 (x : BitVec 128) :
    -(2^127) ≤ x.toInt ∧ x.toInt < 2^127 ∧ x.toNat < 2^128 := by trjitt_bv_arith

theorem adjBase (host start : BitVec 64) :
    start + (host - ((start >>> 32) <<< 32)) = host + (start.setWidth 32).setWidth 64 := by
  trjitt_bv_arith

theorem addOverflow (x y : BitVec 64) :
    overflowAdd x y (x + y) =
      decide (x.toInt + y.toInt < -(2^63) ∨ 2^63 ≤ x.toInt + y.toInt) := by trjitt_bv_flags

theorem adc (x y : BitVec 64) (c : Bool) :
    (x + y + (BitVec.ofBool c).setWidth 64).toNat + (carryAdd x y c).toNat * 2^64 =
      x.toNat + y.toNat + c.toNat := by trjitt_bv_flags

theorem sbb (x y : BitVec 64) (c : Bool) :
    (x - y - (BitVec.ofBool c).setWidth 64).toNat + y.toNat + c.toNat =
      x.toNat + (borrowSub x y c).toNat * 2^64 := by trjitt_bv_flags

theorem subOverflow (x y : BitVec 64) :
    overflowSub x y (x - y) =
      decide (x.toInt - y.toInt < -(2^63) ∨ 2^63 ≤ x.toInt - y.toInt) := by trjitt_bv_flags

theorem zeroAdd (x y : BitVec 64) (f : Rflags) :
    (f.arith (x + y) (carryAdd x y false) (overflowAdd x y (x + y)) (auxAdd x y false)).zf =
      decide (x.toNat + y.toNat = 0 ∨ x.toNat + y.toNat = 2^64) := by trjitt_bv_flags

theorem armAbove (x y : BitVec 64) (s : ArmState) :
    ConditionHolds Cond.hi (write_pstate (AddWithCarry x (~~~y) 1#1).snd s) =
      decide (y.toNat < x.toNat) := by trjitt_bv_flags

theorem armAddSign (x y : BitVec 64) :
    (AddWithCarry x y 0#1).snd.n = 1#1 ↔ (x + y).toInt < 0 := by trjitt_bv_flags

theorem armAddOverflow (x y : BitVec 64) :
    (AddWithCarry x y 0#1).snd.v = 1#1 ↔
      x.toInt + y.toInt < -(2^63) ∨ 2^63 ≤ x.toInt + y.toInt := by trjitt_bv_flags

end Trjitt.Tactics.BvArithTest
