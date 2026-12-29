import Trjitt.Ir.QuickFrontRuns
import Trjitt.Ir.QuickFrontCells

/-! # The words of accesses as numbers -/
namespace Trjitt.Ir.QuickFront
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor FusedPipeline

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

theorem packLo_toNat (a b c d : UInt8) (x y : UInt16) :
    (IrOpView.packLo a b c d x y).toNat = a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat + 2 ^ 24 * d.toNat + 2 ^ 32 * x.toNat + 2 ^ 48 * y.toNat := by
  have ha := a.toNat_lt; have hb := b.toNat_lt; have hc := c.toNat_lt; have hd := d.toNat_lt; have hx := x.toNat_lt; have hy := y.toNat_lt
  unfold IrOpView.packLo
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt16.toNat_toUInt64, show (8 : UInt64).toNat % 64 = 8 from rfl, show (16 : UInt64).toNat % 64 = 16 from rfl,
    show (24 : UInt64).toNat % 64 = 24 from rfl, show (32 : UInt64).toNat % 64 = 32 from rfl, show (48 : UInt64).toNat % 64 = 48 from rfl]
  repeat rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  rw [or_shl _ _ 8 (by omega), or_shl _ _ 16 (by omega), or_shl _ _ 24 (by omega), or_shl _ _ 32 (by omega), or_shl _ _ 48 (by omega)]
  omega

/-- A word by its fields. -/
theorem lo_fields (lo : UInt64) : lo = IrOpView.packLo (IrOpView.byte0 lo) (IrOpView.byte1 lo) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (IrOpView.half2 lo) (IrOpView.half3 lo) := by
  apply UInt64.toNat_inj.mp
  rw [packLo_toNat, b0_toNat, b1_toNat, b2_toNat, b3_toNat, h2_toNat, h3_toNat]
  have := lo.toNat_lt
  omega

theorem top_zero {lo : UInt64} (h : lo ▷ 48 = 0) : IrOpView.half3 lo = 0 := by
  show (lo ▷ 48).toUInt16 = 0; rw [h]; rfl

theorem nat_mask (s k m : Nat) : s &&& ((2 ^ m - 1) * 2 ^ k) = s / 2 ^ k % 2 ^ m * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : k ≤ i
  · simp only [h, decide_true, Bool.true_and, Nat.sub_add_cancel]
    rw [Bool.and_comm]
  · simp [h]

theorem nat_xor_top (k a : Nat) (h : a < 2 * 2 ^ k) : a ^^^ 2 ^ k = (a + 2 ^ k) % (2 * 2 ^ k) := by
  have pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have d : (a ^^^ 2 ^ k) / 2 ^ k = a / 2 ^ k ^^^ 1 := by rw [Nat.xor_div_two_pow, Nat.div_self pos]
  have m : (a ^^^ 2 ^ k) % 2 ^ k = a % 2 ^ k := by rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have e := Nat.div_add_mod (a ^^^ 2 ^ k) (2 ^ k)
  rw [d, m] at e
  by_cases c : a < 2 ^ k
  · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, show 0 ^^^ 1 = 1 from rfl] at e
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : a / 2 ^ k = 1 := by rw [Nat.div_eq_iff pos]; omega
    have h2 : a % 2 ^ k = a - 2 ^ k := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, show 1 ^^^ 1 = 0 from rfl] at e
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem xor_top (x : UInt64) (h : x.toNat < 2 ^ 16) : ((x ◁ 48) ^^^ 0x8000000000000000).toNat = (x.toNat + 2 ^ 15) % 2 ^ 16 * 2 ^ 48 := by
  have e : (x ◁ 48).toNat = x.toNat * 2 ^ 48 := by
    show (x <<< 48).toNat = _
    rw [UInt64.toNat_shiftLeft, show (48 : UInt64).toNat % 64 = 48 from rfl, Nat.shiftLeft_eq]; omega
  rw [UInt64.toNat_xor, e, show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl, nat_xor_top 63 _ (by omega)]
  omega

theorem winLo_pack (tag w d b : UInt8) (off : UInt16) (ws : Bool) (m : UInt32) (hw : w.toNat < 4) (ht : tag.toNat ≤ 18) (hm : m.toNat < 2 ^ 16) (off' : UInt16)
    (ho : off'.toNat = (off.toNat + 2 ^ 15 + 2 ^ 16 - m.toNat) % 2 ^ 16) :
    winLo (IrOpView.packLo tag w d b off 0) (addOf ws m) = IrOpView.packLo (tag + 18) (2 * w + (if ws then 1 else 0)) d b off off' := by
  have hx := off.toNat_lt; have hd := d.toNat_lt; have hb := b.toNat_lt; have ho' := off'.toNat_lt
  have e := packLo_toNat tag w d b off 0
  have z : (0 : UInt16).toNat = 0 := rfl
  rw [z] at e
  have t18 : (tag + 18).toNat = tag.toNat + 18 := by rw [UInt8.toNat_add]; exact Nat.mod_eq_of_lt (by show tag.toNat + 18 < _; omega)
  have w2 : (2 * w + (if ws then 1 else 0)).toNat = 2 * w.toNat + (if ws then 1 else 0) := by
    cases ws
    · rw [UInt8.toNat_add, UInt8.toNat_mul]; show ((2 * w.toNat) % 256 + 0) % 256 = _; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [UInt8.toNat_add, UInt8.toNat_mul]; show ((2 * w.toNat) % 256 + 1) % 256 = _; simp only [↓reduceIte]; omega
  apply UInt64.toNat_inj.mp
  rw [packLo_toNat, t18, w2]
  generalize hs : IrOpView.packLo tag w d b off 0 = s at e
  have m1 : (s &&& 0xFF00).toNat = 2 ^ 8 * w.toNat := by
    rw [UInt64.toNat_and, show (0xFF00 : UInt64).toNat = (2 ^ 8 - 1) * 2 ^ 8 from rfl, nat_mask, e]; omega
  have m2 : ((s ◁ 16) &&& 0xFFFF000000000000).toNat = 2 ^ 48 * off.toNat := by
    rw [UInt64.toNat_and, show (0xFFFF000000000000 : UInt64).toNat = (2 ^ 16 - 1) * 2 ^ 48 from rfl, nat_mask]
    show (s <<< 16).toNat / _ % _ * _ = _
    rw [UInt64.toNat_shiftLeft, show (16 : UInt64).toNat % 64 = 16 from rfl, Nat.shiftLeft_eq, e]; omega
  have m3 := xor_top m.toUInt64 (by rw [UInt32.toNat_toUInt64]; exact hm)
  rw [UInt32.toNat_toUInt64] at m3
  unfold winLo addOf
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, m1, m2, UInt64.toNat_sub, m3, e, ho]
  cases ws
  · simp only [Bool.false_eq_true, ↓reduceIte, show (18 : UInt64).toNat = 18 from rfl]; omega
  · simp only [↓reduceIte, show (274 : UInt64).toNat = 274 from rfl]; omega

/-- The offset from `-2^15` on. -/
theorem biased (h : UInt16) : (h ^^^ 0x8000).toUInt32.toNat = (h.toNat + 2 ^ 15) % 2 ^ 16 := by
  have := h.toNat_lt
  rw [UInt16.toNat_toUInt32, UInt16.toNat_xor, show (0x8000 : UInt16).toNat = 2 ^ 15 from rfl, nat_xor_top 15 _ (by omega)]

theorem i32_cases (i : Int32) : i.toInt = if 2 * i.toUInt32.toNat < 2 ^ 32 then (i.toUInt32.toNat : Int) else (i.toUInt32.toNat : Int) - 2 ^ 32 :=
  BitVec.toInt_eq_toNat_cond i.toBitVec
theorem i16_cases (i : Int16) : i.toInt = if 2 * i.toUInt16.toNat < 2 ^ 16 then (i.toUInt16.toNat : Int) else (i.toUInt16.toNat : Int) - 2 ^ 16 :=
  BitVec.toInt_eq_toNat_cond i.toBitVec

/-- An offset as a number of 32 bits. -/
theorem sext_nat (h : UInt16) : (Int16.ofUInt16 h).toInt32.toUInt32.toNat = if h.toNat < 2 ^ 15 then h.toNat else h.toNat + 2 ^ 32 - 2 ^ 16 := by
  have a := i32_cases (Int16.ofUInt16 h).toInt32
  have b := i16_cases (Int16.ofUInt16 h)
  rw [Int16.toInt_toInt32, b, show (Int16.ofUInt16 h).toUInt16 = h from by simp] at a
  have := h.toNat_lt
  have := (Int16.ofUInt16 h).toInt32.toUInt32.toNat_lt
  split at a <;> split at a <;> split <;> omega

theorem delta_nat (h : UInt16) (m : UInt32) (hm : m.toNat < 2 ^ 16) :
    (((Int16.ofUInt16 h).toInt32 - Int32.ofUInt32 (m - 0x8000)).toUInt32.toUInt16).toNat = (h.toNat + 2 ^ 15 + 2 ^ 16 - m.toNat) % 2 ^ 16 := by
  have := h.toNat_lt
  rw [UInt32.toNat_toUInt16, Int32.toUInt32_sub, UInt32.toNat_sub, sext_nat, show (Int32.ofUInt32 (m - 0x8000)).toUInt32 = m - 0x8000 from by simp, UInt32.toNat_sub,
    show (0x8000 : UInt32).toNat = 2 ^ 15 from rfl]
  split <;> omega

theorem writeSlot_words (s : ByteArray) (c q : Nat) (a b : UInt64) (h : 16 * c + 16 ≤ s.size) :
    loW (writeSlotRawSlots s (16 * c) a b) q = (if q = c then a else loW s q) ∧ hiW (writeSlotRawSlots s (16 * c) a b) q = if q = c then b else hiW s q := by
  unfold writeSlotRawSlots
  rw [ite_eq_left h]
  unfold loW hiW
  constructor
  · rw [baReadU64LE_write_disjoint _ _ _ _ (by omega)]
    split
    · rename_i e; subst e; exact baReadU64LE_write_self _ _ _ (by omega)
    · exact baReadU64LE_write_disjoint _ _ _ _ (by omega)
  · split
    · rename_i e; subst e; exact baReadU64LE_write_self _ _ _ (by rw [baWriteU64LE_size]; omega)
    · rw [baReadU64LE_write_disjoint _ _ _ _ (by omega)]; exact baReadU64LE_write_disjoint _ _ _ _ (by omega)

end Trjitt.Ir.QuickFront
