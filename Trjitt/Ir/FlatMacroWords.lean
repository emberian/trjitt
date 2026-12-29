-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatParts

/-!
# The words of a slot, for the macros

What the tests of the matchers on the two words of a slot say of its operation.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Ir.IrOpView

/-! ## Fields -/

theorem u32_toNat_u8 (x : UInt8) : x.toUInt32.toNat = x.toNat := by simp
theorem u32_toNat_u16 (x : UInt16) : x.toUInt32.toNat = x.toNat := by simp

theorem byte0_nat (w : UInt64) : (byte0 w).toNat = w.toNat % 256 := by unfold byte0; simp
theorem byte1_nat (w : UInt64) : (byte1 w).toNat = w.toNat / 256 % 256 := by
  unfold byte1; rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftRight_eq_div_pow]
theorem byte2_nat (w : UInt64) : (byte2 w).toNat = w.toNat / 65536 % 256 := by
  unfold byte2; rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftRight_eq_div_pow]
theorem byte3_nat (w : UInt64) : (byte3 w).toNat = w.toNat / 16777216 % 256 := by
  unfold byte3; rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, show (24 : UInt64).toNat % 64 = 24 from rfl, Nat.shiftRight_eq_div_pow]
theorem half2_nat (w : UInt64) : (half2 w).toNat = w.toNat / 4294967296 % 65536 := by
  unfold half2; rw [UInt64.toNat_toUInt16, UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
theorem half3_nat (w : UInt64) : (half3 w).toNat = w.toNat / 281474976710656 % 65536 := by
  unfold half3; rw [UInt64.toNat_toUInt16, UInt64.toNat_shiftRight, show (48 : UInt64).toNat % 64 = 48 from rfl, Nat.shiftRight_eq_div_pow]

theorem low8_nat (x : UInt32) : (x &&& 0xFF).toNat = x.toNat % 256 := by
  rw [UInt32.toNat_and, show (0xFF : UInt32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem low16_nat (x : UInt32) : (x &&& 0xFFFF).toNat = x.toNat % 65536 := by
  rw [UInt32.toNat_and, show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
theorem shr_nat (x k : UInt32) (h : k.toNat < 32) : (x >>> k).toNat = x.toNat / 2 ^ k.toNat := by
  rw [UInt32.toNat_shiftRight, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
theorem shr64_nat (x k : UInt64) (h : k.toNat < 64) : (x >>> k).toNat = x.toNat / 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]

theorem tagOf_eq (w : UInt64) : tagOf w = (byte0 w).toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [u32_toNat_u8, byte0_nat]; unfold tagOf; rw [low8_nat, UInt64.toNat_toUInt32]; omega
theorem opOf_eq (w : UInt64) : opOf w = (byte1 w).toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [u32_toNat_u8, byte1_nat]
  show ((w.toUInt32 >>> (8 : UInt32)) &&& 0xFF).toNat = _
  rw [low8_nat, shr_nat _ _ (by decide), UInt64.toNat_toUInt32, show 2 ^ (8 : UInt32).toNat = 256 from rfl]; omega
theorem dstOf_eq (w : UInt64) : dstOf w = (byte2 w).toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [u32_toNat_u8, byte2_nat]
  show ((w.toUInt32 >>> (16 : UInt32)) &&& 0xFF).toNat = _
  rw [low8_nat, shr_nat _ _ (by decide), UInt64.toNat_toUInt32, show 2 ^ (16 : UInt32).toNat = 65536 from rfl]; omega
theorem srcOf_eq (w : UInt64) : srcOf w = (byte3 w).toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [u32_toNat_u8, byte3_nat]
  show (w.toUInt32 >>> (24 : UInt32)).toNat = _
  rw [shr_nat _ _ (by decide), UInt64.toNat_toUInt32, show 2 ^ (24 : UInt32).toNat = 16777216 from rfl]; omega
theorem off16_eq (w : UInt64) : off16 w = (half2 w).toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [u32_toNat_u16, half2_nat]
  show ((w >>> (32 : UInt64)).toUInt32 &&& 0xFFFF).toNat = _
  rw [low16_nat, UInt64.toNat_toUInt32, shr64_nat _ _ (by decide), show 2 ^ (32 : UInt64).toNat = 4294967296 from rfl]; omega
theorem offOf_eq (w : UInt64) : offOf w = (Int16.ofUInt16 (half2 w)).toInt32.toUInt32 := rfl
theorem hi48_eq (w : UInt64) : (ShiftRight.shiftRight w (48 : UInt64)).toUInt32 = (half3 w).toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [u32_toNat_u16, half3_nat]
  show (w >>> (48 : UInt64)).toUInt32.toNat = _
  have := w.toNat_lt
  rw [UInt64.toNat_toUInt32, shr64_nat _ _ (by decide), show 2 ^ (48 : UInt64).toNat = 281474976710656 from rfl]; omega
theorem keyOf_nat (w : UInt64) : (keyOf w).toNat = (byte0 w).toNat + 256 * (byte1 w).toNat := by
  rw [byte0_nat, byte1_nat]; unfold keyOf; rw [low16_nat, UInt64.toNat_toUInt32]; omega

theorem u8_inj32 {a b : UInt8} : a.toUInt32 = b.toUInt32 ↔ a = b :=
  ⟨fun h => UInt8.toNat_inj.mp (by rw [← u32_toNat_u8 a, h, u32_toNat_u8]), congrArg _⟩
theorem u16_inj32 {a b : UInt16} : a.toUInt32 = b.toUInt32 ↔ a = b :=
  ⟨fun h => UInt16.toNat_inj.mp (by rw [← u32_toNat_u16 a, h, u32_toNat_u16]), congrArg _⟩

/-- A test on tag and operation together. -/
theorem key_split {w : UInt64} {k : UInt32} (h : keyOf w = k) : byte0 w = k.toUInt8 ∧ byte1 w = (k >>> 8).toUInt8 := by
  have e := keyOf_nat w
  rw [h] at e
  have h0 := (byte0 w).toNat_lt
  have h1 := (byte1 w).toNat_lt
  constructor <;> apply UInt8.toNat_inj.mp
  · rw [UInt32.toNat_toUInt8]; omega
  · rw [UInt32.toNat_toUInt8, shr_nat _ _ (by decide), show 2 ^ (8 : UInt32).toNat = 256 from rfl]; omega
theorem tag_split {w : UInt64} {k : UInt32} (h : tagOf w = k) : byte0 w = k.toUInt8 := by
  rw [← h, tagOf_eq]; simp

/-! ## The operation of a slot -/

/-- Slot `q` of `p` has the words `lo` and `hi`, and they are the code of its operation. -/
structure Slot (p : PackedIrProg) (q : Nat) (lo : UInt64) (im : UInt32) : Prop where
  ex : ∃ hi, p.getSlot q = decodeSlot lo hi ∧ word0 hi = im ∧ (decodeSlot lo hi).encodeSlot = (lo, hi)

/-- The operation by its fields, of which `t` and `o` decide the kind. -/
def opBy (t o d s : UInt8) (off dl : UInt16) (im : UInt32) : IrOpView :=
  match t with
  | 1  => .alu64Imm (aluOpOfU8 o) d (Int32.ofUInt32 im)
  | 2  => .alu64Reg (aluOpOfU8 o) d s
  | 3  => .alu32Imm (aluOpOfU8 o) d (Int32.ofUInt32 im)
  | 4  => .alu32Reg (aluOpOfU8 o) d s
  | 10 => .ja (Int16.ofUInt16 off)
  | 11 => .jcc64Imm (jmpCondOfU8 o) d (Int16.ofUInt16 off) (Int32.ofUInt32 im)
  | 12 => .jcc64Reg (jmpCondOfU8 o) d s (Int16.ofUInt16 off)
  | 13 => .jcc32Imm (jmpCondOfU8 o) d (Int16.ofUInt16 off) (Int32.ofUInt32 im)
  | 25 => .fastWinLoad (o &&& 1) (memWidthOfU8 (o >>> 1)) d s (Int16.ofUInt16 off) dl
  | 26 => .fastWinStoreReg (o &&& 1) (memWidthOfU8 (o >>> 1)) d s (Int16.ofUInt16 off) dl
  | _  => .empty

theorem Slot.op {p : PackedIrProg} {q : Nat} {lo : UInt64} {im : UInt32} (h : Slot p q lo im) {t : UInt8} (ht : byte0 lo = t)
    (hk : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 25 ∨ t = 26) :
    p.getSlot q = opBy t (byte1 lo) (byte2 lo) (byte3 lo) (half2 lo) (half3 lo) im := by
  obtain ⟨hi, h, e, -⟩ := h
  rw [h, ← e]; unfold decodeSlot
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [ht] <;> rfl

/-- The operation of a slot whose tag and operation were compared with `k`. -/
theorem Slot.key {p : PackedIrProg} {q : Nat} {lo : UInt64} {im : UInt32} (h : Slot p q lo im) {k : UInt32} (hk : keyOf lo = k)
    (ht : k.toUInt8 = 1 ∨ k.toUInt8 = 2 ∨ k.toUInt8 = 3 ∨ k.toUInt8 = 4 ∨ k.toUInt8 = 10 ∨ k.toUInt8 = 11 ∨ k.toUInt8 = 12 ∨ k.toUInt8 = 13 ∨ k.toUInt8 = 25 ∨ k.toUInt8 = 26) :
    p.getSlot q = opBy k.toUInt8 (k >>> 8).toUInt8 (byte2 lo) (byte3 lo) (half2 lo) (half3 lo) im := by
  obtain ⟨h0, h1⟩ := key_split hk
  rw [h.op h0 ht, h1]

/-- The code of a condition or an operation is its own. -/
theorem Slot.cond {p : PackedIrProg} {q : Nat} {lo : UInt64} {im : UInt32} (h : Slot p q lo im) (ht : byte0 lo = 11 ∨ byte0 lo = 12 ∨ byte0 lo = 13) :
    jmpCondToU8 (jmpCondOfU8 (byte1 lo)) = byte1 lo := by
  obtain ⟨hi, -, -, e⟩ := h
  have e : (decodeSlot lo hi).encodeSlot.1 = lo := by rw [e]
  have e := congrArg byte1 e
  unfold decodeSlot at e
  rcases ht with ht | ht | ht <;> rw [ht] at e <;> simpa [encodeSlot] using e
theorem Slot.alu {p : PackedIrProg} {q : Nat} {lo : UInt64} {im : UInt32} (h : Slot p q lo im) (ht : byte0 lo = 1 ∨ byte0 lo = 2 ∨ byte0 lo = 3 ∨ byte0 lo = 4) :
    aluOpToU8 (aluOpOfU8 (byte1 lo)) = byte1 lo := by
  obtain ⟨hi, -, -, e⟩ := h
  have e : (decodeSlot lo hi).encodeSlot.1 = lo := by rw [e]
  have e := congrArg byte1 e
  unfold decodeSlot at e
  rcases ht with ht | ht | ht | ht <;> rw [ht] at e <;> simpa [encodeSlot] using e

/-! ## The words of a macro -/

theorem shl_or32 {a b : UInt32} (k : UInt32) (hk : k.toNat < 32) (ha : a.toNat < 2 ^ k.toNat) (hb : b.toNat * 2 ^ k.toNat < 2 ^ 32) :
    (a ||| (b <<< k)).toNat = a.toNat + b.toNat * 2 ^ k.toNat := by
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, Nat.add_comm]
theorem or_shl64 {a b : UInt64} (k : UInt64) (hk : k.toNat < 64) (ha : a.toNat < 2 ^ k.toNat) (hb : b.toNat * 2 ^ k.toNat < 2 ^ 64) :
    (a ||| (b <<< k)).toNat = a.toNat + b.toNat * 2 ^ k.toNat := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, Nat.add_comm]
theorem or_shl16 {a b : UInt8} : (a.toUInt16 ||| (b.toUInt16 <<< 8)).toNat = a.toNat + b.toNat * 256 := by
  have ha := a.toNat_lt; have hb := b.toNat_lt
  rw [UInt16.toNat_or, UInt16.toNat_shiftLeft, show (8 : UInt16).toNat % 16 = 8 from rfl, Nat.shiftLeft_eq, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16,
    Nat.mod_eq_of_lt (by omega), Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega

theorem packLo_nat (b0 b1 b2 b3 : UInt8) (u v : UInt16) :
    (packLo b0 b1 b2 b3 u v).toNat = b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 + u.toNat * 4294967296 + v.toNat * 281474976710656 := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt; have h4 := u.toNat_lt; have h5 := v.toNat_lt
  have e1 : (b0.toUInt64 ||| (b1.toUInt64 <<< 8)).toNat = b0.toNat + b1.toNat * 256 := by
    rw [or_shl64 8 (by decide) (by simp; omega) (by simp; omega)]; simp
  have e2 : (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16)).toNat = b0.toNat + b1.toNat * 256 + b2.toNat * 65536 := by
    rw [or_shl64 16 (by decide) (by rw [e1]; simp; omega) (by simp; omega), e1]; simp
  have e3 : (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24)).toNat = b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 := by
    rw [or_shl64 24 (by decide) (by rw [e2]; simp; omega) (by simp; omega), e2]; simp
  have e4 : (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) ||| (u.toUInt64 <<< 32)).toNat =
      b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 + u.toNat * 4294967296 := by
    rw [or_shl64 32 (by decide) (by rw [e3]; simp; omega) (by simp; omega), e3]; simp
  unfold packLo
  rw [or_shl64 48 (by decide) (by rw [e4]; simp; omega) (by simp; omega), e4]; simp

theorem bytes4_nat (a b c d : UInt8) : (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)).toNat =
    a.toNat + b.toNat * 256 + c.toNat * 65536 + d.toNat * 16777216 := by
  have h0 := a.toNat_lt; have h1 := b.toNat_lt; have h2 := c.toNat_lt; have h3 := d.toNat_lt
  have e1 : (a.toUInt32 ||| (b.toUInt32 <<< 8)).toNat = a.toNat + b.toNat * 256 := by
    rw [shl_or32 8 (by decide) (by simp; omega) (by simp; omega)]; simp
  have e2 : (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16)).toNat = a.toNat + b.toNat * 256 + c.toNat * 65536 := by
    rw [shl_or32 16 (by decide) (by rw [e1]; simp; omega) (by simp; omega), e1]; simp
  rw [shl_or32 24 (by decide) (by rw [e2]; simp; omega) (by simp; omega), e2]; simp

theorem macro_eq (k sp cu r0 r1 r2 r3 : UInt8) :
    macro_ k.toUInt32 sp.toUInt32 cu.toUInt32 r0.toUInt32 r1.toUInt32 r2.toUInt32 r3.toUInt32 =
      packLo 29 k sp cu (r0.toUInt16 ||| (r1.toUInt16 <<< 8)) (r2.toUInt16 ||| (r3.toUInt16 <<< 8)) := by
  apply UInt64.toNat_inj.mp
  have h0 := r0.toNat_lt; have h1 := r1.toNat_lt; have h2 := r2.toNat_lt; have h3 := r3.toNat_lt
  have k0 := k.toNat_lt; have k1 := sp.toNat_lt; have k2 := cu.toNat_lt
  rw [packLo_nat, or_shl16, or_shl16]
  show (((29 : UInt8).toUInt32 ||| (k.toUInt32 <<< 8) ||| (sp.toUInt32 <<< 16) ||| (cu.toUInt32 <<< 24)).toUInt64 |||
    ((r0.toUInt32 ||| (r1.toUInt32 <<< 8) ||| (r2.toUInt32 <<< 16) ||| (r3.toUInt32 <<< 24)).toUInt64 <<< 32)).toNat = _
  rw [or_shl64 32 (by decide) (by rw [UInt32.toNat_toUInt64, bytes4_nat]; simp; omega) (by rw [UInt32.toNat_toUInt64, bytes4_nat]; simp; omega),
    UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, bytes4_nat, bytes4_nat]
  simp; omega

/-- The two words of a macro as the matchers write them. -/
theorem macro_code (k : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) :
    (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).encodeSlot =
      (macro_ k.toU8.toUInt32 sp.toUInt32 ((ct &&& (0x0F : UInt8)) ||| ((ca &&& (0x0F : UInt8)) <<< (4 : UInt8))).toUInt32 r0.toUInt32 r1.toUInt32 r2.toUInt32 r3.toUInt32, two a0 a1) := by
  rw [macro_eq]; rfl

theorem fused_code (is32 isImm : Bool) (a : AluOp) (c : JmpCond) (d s : UInt8) (off : Int16) (i j : Int32) :
    (IrOpView.fusedCmpBranch is32 isImm a c d s off i j).encodeSlot =
      (((28 : UInt32) ||| ((aluOpToU8 a).toUInt32 <<< 8) ||| (((if is32 then (1 : UInt8) else 0) ||| (if isImm then (2 : UInt8) else 0) ||| (jmpCondToU8 c <<< 2)).toUInt32 <<< 16)).toUInt64 |||
        ((off.toUInt16.toUInt32 ||| (d.toUInt32 <<< 16) ||| (s.toUInt32 <<< 24)).toUInt64 <<< 32), two i.toUInt32 j.toUInt32) := by
  refine Prod.ext ?_ rfl
  generalize hf : ((if is32 then (1 : UInt8) else 0) ||| (if isImm then (2 : UInt8) else 0) ||| (jmpCondToU8 c <<< 2)) = f
  show packLo 28 (aluOpToU8 a) ((if is32 then (1 : UInt8) else 0) ||| (if isImm then (2 : UInt8) else 0) ||| (jmpCondToU8 c <<< 2)) 0 off.toUInt16 (d.toUInt16 ||| (s.toUInt16 <<< 8)) = _
  rw [hf]
  generalize aluOpToU8 a = o
  generalize off.toUInt16 = u
  apply UInt64.toNat_inj.mp
  have h0 := o.toNat_lt; have h1 := f.toNat_lt; have h2 := d.toNat_lt; have h3 := s.toNat_lt; have h4 := u.toNat_lt
  have e1 : ((28 : UInt32) ||| (o.toUInt32 <<< 8)).toNat = 28 + o.toNat * 256 := by
    rw [shl_or32 8 (by decide) (by decide) (by simp; omega)]; simp
  have e2 : ((28 : UInt32) ||| (o.toUInt32 <<< 8) ||| (f.toUInt32 <<< 16)).toNat = 28 + o.toNat * 256 + f.toNat * 65536 := by
    rw [shl_or32 16 (by decide) (by rw [e1]; simp; omega) (by simp; omega), e1]; simp
  have e3 : (u.toUInt32 ||| (d.toUInt32 <<< 16)).toNat = u.toNat + d.toNat * 65536 := by
    rw [shl_or32 16 (by decide) (by simp; omega) (by simp; omega)]; simp
  have e4 : (u.toUInt32 ||| (d.toUInt32 <<< 16) ||| (s.toUInt32 <<< 24)).toNat = u.toNat + d.toNat * 65536 + s.toNat * 16777216 := by
    rw [shl_or32 24 (by decide) (by rw [e3]; simp; omega) (by simp; omega), e3]; simp
  rw [packLo_nat, or_shl16]
  rw [or_shl64 32 (by decide) (by rw [UInt32.toNat_toUInt64, e2]; simp; omega) (by rw [UInt32.toNat_toUInt64, e4]; simp; omega), UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, e2, e4]
  simp; omega

theorem byte0_macro (k : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) : byte0 (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).encodeSlot.1 = 29 := by
  simp [encodeSlot]
theorem byte1_macro (k : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) : byte1 (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).encodeSlot.1 = k.toU8 := by
  simp [encodeSlot]
theorem byte2_macro (k : MacroKind) (sp ct ca r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) : byte2 (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).encodeSlot.1 = sp := by
  simp [encodeSlot]
theorem byte0_fused (is32 isImm : Bool) (a : AluOp) (c : JmpCond) (d s : UInt8) (off : Int16) (i j : Int32) :
    byte0 (IrOpView.fusedCmpBranch is32 isImm a c d s off i j).encodeSlot.1 = 28 := by
  simp [encodeSlot]

end Trjitt.Ir.FlatOptimizer
