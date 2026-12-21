import Trjitt.Tactics.BvFlags

namespace Trjitt.Tactics.BvArithTest
open Trjitt.Backend.BitVecBridges
open Trjitt.Tactics.BvArith (packHi packLo field bvOr_eq_add)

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

/-! ## Bit fields

The packed words are the production encoders. Every field is recovered by
arithmetic alone once the disjoint `|||` chain has become a sum. -/

theorem addImmWord (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (encodeAddImm64 rd rn imm12 sh).toNat =
      0x91000000 + sh.toNat * 2^22 + imm12.toNat * 2^10 + rn.toNat * 2^5 + rd.toNat := by
  unfold encodeAddImm64; trjitt_bv_arith

theorem addImmFields (rd rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1) :
    (encodeAddImm64 rd rn imm12 sh).extractLsb' 0 5 = rd ∧
    (encodeAddImm64 rd rn imm12 sh).extractLsb' 5 5 = rn ∧
    (encodeAddImm64 rd rn imm12 sh).extractLsb' 10 12 = imm12 ∧
    (encodeAddImm64 rd rn imm12 sh).extractLsb' 22 1 = sh ∧
    (encodeAddImm64 rd rn imm12 sh) >>> 23 = 0x122#32 := by
  unfold encodeAddImm64; trjitt_bv_arith

theorem movzFields (rd : BitVec 5) (imm16 : BitVec 16) (hw : BitVec 2) :
    (encodeMovz64 rd imm16 hw).extractLsb' 5 16 = imm16 ∧
    (encodeMovz64 rd imm16 hw).extractLsb' 21 2 = hw ∧
    ((encodeMovz64 rd imm16 hw) &&& 0x1f#32) = rd.setWidth 32 := by
  unfold encodeMovz64; trjitt_bv_arith

theorem shiftedField (immr : BitVec 5) :
    (immr.setWidth 32 <<< 16).extractLsb' 16 6 = immr.setWidth 6 := by trjitt_bv_arith

theorem fetchWord (b0 b1 b2 b3 : UInt8) :
    (BitVec.ofNat 32 b0.toNat ||| BitVec.ofNat 32 b1.toNat <<< 8 |||
      BitVec.ofNat 32 b2.toNat <<< 16 ||| BitVec.ofNat 32 b3.toNat <<< 24).toNat =
      b0.toNat + b1.toNat * 2^8 + b2.toNat * 2^16 + b3.toNat * 2^24 := by trjitt_bv_arith

/-- ModRM: `mod`, `reg` and `rm` are read back from the byte. -/
theorem modrm (md : BitVec 2) (reg rm : BitVec 3) :
    ((md.setWidth 8 <<< 6 ||| reg.setWidth 8 <<< 3 ||| rm.setWidth 8) >>> 6 = md.setWidth 8) ∧
    ((md.setWidth 8 <<< 6 ||| reg.setWidth 8 <<< 3 ||| rm.setWidth 8) >>> 3 &&& 7 =
      reg.setWidth 8) ∧
    ((md.setWidth 8 <<< 6 ||| reg.setWidth 8 <<< 3 ||| rm.setWidth 8) &&& 7 = rm.setWidth 8) := by
  trjitt_bv_arith

/-- The REX and ModRM bytes of the XMM move, for a host register below 16. -/
theorem xmmRexModrm (xmm r : UInt8) (hx : xmm < 16) (hr : r < 16) :
    ((0x48 : UInt8) ||| ((xmm &&& 8) >>> 1) ||| (r >>> 3)).toNat =
      0x48 + xmm.toNat / 8 * 4 + r.toNat / 8 ∧
    ((0xc0 : UInt8) ||| ((xmm &&& 7) <<< 3) ||| (r &&& 7)).toNat =
      0xc0 + xmm.toNat % 8 * 8 + r.toNat % 8 := by trjitt_bv_arith

theorem rexBits (w r x b : Bool) :
    ((0x40 : UInt8) ||| (w.toUInt8 <<< 3) ||| (r.toUInt8 <<< 2) ||| (x.toUInt8 <<< 1) |||
      b.toUInt8).toNat = 64 + w.toNat * 8 + r.toNat * 4 + x.toNat * 2 + b.toNat := by
  trjitt_bv_arith

/-- The operand fields the one-pass sBPF scanner reads from a raw word. -/
theorem scanFields (raw : UInt64) :
    ((raw >>> 8).toUInt8 &&& 15).toNat = raw.toNat / 2^8 % 16 ∧
    ((raw >>> 8).toUInt8 >>> 4).toNat = raw.toNat / 2^12 % 16 ∧
    (raw >>> 32).toUInt32.toNat = raw.toNat / 2^32 ∧
    (raw >>> 16).toUInt16.toNat = raw.toNat / 2^16 % 2^16 ∧
    raw.toUInt8.toNat = raw.toNat % 256 := by trjitt_bv_arith

theorem scanRepack (op regs : UInt8) (off : UInt16) (imm : UInt32) :
    ((op.toUInt64 ||| regs.toUInt64 <<< 8 ||| off.toUInt64 <<< 16 ||| imm.toUInt64 <<< 32) >>> 8
      ).toUInt8 = regs ∧
    ((op.toUInt64 ||| regs.toUInt64 <<< 8 ||| off.toUInt64 <<< 16 ||| imm.toUInt64 <<< 32) >>> 32
      ).toUInt32 = imm ∧
    ((op.toUInt64 ||| regs.toUInt64 <<< 8 ||| off.toUInt64 <<< 16 ||| imm.toUInt64 <<< 32) >>> 16
      ).toUInt16 = off ∧
    (op.toUInt64 ||| regs.toUInt64 <<< 8 ||| off.toUInt64 <<< 16 ||| imm.toUInt64 <<< 32).toUInt8 =
      op := by trjitt_bv_arith

theorem fieldMask (x : BitVec 32) : (x &&& 0x3e0#32).toNat = x.toNat / 32 % 32 * 32 := by
  trjitt_bv_arith

theorem maskOnLeft (x : Nat) : 0xff00 &&& x = x / 256 % 256 * 256 := by trjitt_bv_arith

theorem rotateXor (x : BitVec 64) : (x <<< 13) ^^^ (x >>> 51) = (x <<< 13) ||| (x >>> 51) := by
  trjitt_bv_arith

/-- Truncations agree under a shift that is not a literal. -/
theorem shiftCount (a b : UInt64) :
    (a <<< (b &&& 63)).toBitVec = a.toBitVec <<< ((b.toBitVec.setWidth 8).toNat % 64) := by
  trjitt_bv_arith

/-- The normalizer stops at the normal form and the caller continues. -/
theorem normThenUse (a b : BitVec 8) (h : b.toNat < 16) (P : Nat → Prop)
    (hp : P (a.toNat * 16 % 256 + b.toNat)) : P ((a <<< 4 ||| b).toNat) := by
  trjitt_bv_norm
  exact hp

theorem normAtHyp (a b : BitVec 8) (h : b.toNat < 16) (c : Nat)
    (hc : (a <<< 4 ||| b).toNat = c) : c % 16 = b.toNat := by
  trjitt_bv_norm at hc
  omega

/-- Arithmetic conjuncts are closed, the nonlinear one is handed back. -/
theorem partialClose (a b : BitVec 8) (x y : Nat) (h : x * y = 6) :
    (a + b).toNat = (a.toNat + b.toNat) % 256 ∧ y * x = 6 := by
  trjitt_bv_progress
  rw [Nat.mul_comm]; exact h

/-! ### Controls: overlapping fields stay as they are -/

/-- Without a bound on the low field the `|||` is not a sum. -/
example (a b : BitVec 8) (P : Nat → Prop) (hp : P (a.toNat * 16 % 256 + b.toNat)) : True := by
  fail_if_success (have : P ((a <<< 4 ||| b).toNat) := by trjitt_bv_norm; exact hp)
  trivial

example (a b : BitVec 8) : True := by
  fail_if_success (have : (a ||| b).toNat = a.toNat + b.toNat := by trjitt_bv_arith)
  trivial

/-- A five-bit value overlaps a field that starts at bit four. -/
example (a b : BitVec 8) (h : b.toNat < 32) : True := by
  fail_if_success (have : ((a <<< 4 ||| b) >>> 4).toNat = a.toNat % 16 := by trjitt_bv_arith)
  trivial

/-- A mask with a hole is not a field. -/
example (x : Nat) : True := by
  fail_if_success (have : x &&& 0x50 = x / 16 % 8 * 16 := by trjitt_bv_arith)
  trivial

/-- The same statements with the missing bound are theorems. -/
example (a b : BitVec 8) (h : b.toNat < 16) :
    ((a <<< 4 ||| b) >>> 4).toNat = a.toNat % 16 ∧ (a <<< 4 ||| b).toNat % 16 = b.toNat := by
  trjitt_bv_arith

/--
error: trjitt_bv_arith: 1 goal(s) remain after normalization. Continue from `trjitt_bv_norm at *`, or use `trjitt_bv_progress`.
case right
x y : Nat
a b : BitVec 8
⊢ x * y = y * x
-/
#guard_msgs in
example (x y : Nat) (a b : BitVec 8) :
    (a <<< 4 ||| (b &&& 15)).toNat % 16 = b.toNat % 16 ∧ x * y = y * x := by
  trjitt_bv_arith

/-! ### The stated lemmas, for a shift that is a variable -/

example (a b k : Nat) (hb : b < 2^k) : (a <<< k ||| b) >>> k = a := packHi a b k hb
example (a b k : Nat) (hb : b < 2^k) : (a <<< k ||| b) &&& (2^k - 1) = b := packLo a b k hb
example (x k w : Nat) : (x >>> k) &&& (2^w - 1) = x / 2^k % 2^w := field x k w
example (a b : BitVec 32) (h : a &&& b = 0#32) : a ||| b = a + b := bvOr_eq_add a b h

end Trjitt.Tactics.BvArithTest
