import Trjitt.Ir.QuickFrontMatch

/-! # `macroLo` is main's matcher -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

/-- A shift by `x` to the left and by `y` back, the second opcode `Y`. -/
def shW (x y : UInt32) (Y : UInt8) (k : UInt64) : UInt64 :=
  if x == y && zextWidth x != 0 then (if Y == 0x77 then k ||| (7 ◁ 8) else if Y == 0xc7 then k ||| (8 ◁ 8) else 0) else 0
def fdW (x y : UInt32) (Y : UInt8) (k : UInt64) : UInt64 :=
  if Y == 0x57 && x - 1 < 63 && maskWidth y != 0 && x + maskWidth y ≤ 64 then k ||| (9 ◁ 8) else 0

theorem u64_beq (a b : UInt32) : (a.toUInt64 == b.toUInt64) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => by have := congrArg UInt64.toUInt32 h; simpa using this, fun h => by rw [h]⟩
theorem u8_beq (a b : UInt8) : (a.toUInt64 == b.toUInt64) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => by have := congrArg UInt64.toUInt8 h; simpa using this, fun h => by rw [h]⟩
theorem u8_bne (a b : UInt8) : (a.toUInt64 != b.toUInt64) = (a != b) := by unfold bne; rw [u8_beq]

/-- `macroLo` in the fields of the instructions. -/
theorem macroLo_eq {T lead : ByteArray} {n q : Nat} (hT : T.size = 8 * n) (hn : n < 2 ^ 25) (h1 : q + 1 < n) :
    macroLo T lead n.toUInt32 q.toUInt32 (wordAt T q.toUInt32) (wordAt T (q + 1).toUInt32) =
      (let d := regsT T q &&& 15
       let s := regsT T q ▷ 4
       if opcT T q == 0xbf then
         if opcT T (q + 1) == 0x07 then (if d != s then 0x22020B1D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40) else 0)
         else if s < 10 && decide (q + 3 ≤ n) && (opcT T (q + 1) == 0x67 || opcT T (q + 1) == 0x77) then
           if regsT T (q + 2) &&& 15 == d && !(⟨n, lead⟩ : BitSet).test (q + 2) then
             if opcT T (q + 1) == 0x67 then shW (immT T (q + 1)) (immT T (q + 2)) (opcT T (q + 2)) (0x3303001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40))
             else fdW (immT T (q + 1)) (immT T (q + 2)) (opcT T (q + 2)) (0x3303001D ||| (d.toUInt64 ◁ 32) ||| (s.toUInt64 ◁ 40))
           else 0
         else 0
       else if opcT T q == 0x67 then shW (immT T q) (immT T (q + 1)) (opcT T (q + 1)) (0x2202001D ||| (d.toUInt64 ◁ 32) ||| (d.toUInt64 ◁ 40))
       else fdW (immT T q) (immT T (q + 1)) (opcT T (q + 1)) (0x2202001D ||| (d.toUInt64 ◁ 32) ||| (d.toUInt64 ◁ 40))) := by
  obtain ⟨a1, a2, a3, a4⟩ := word_fields T q (by omega) (by omega)
  obtain ⟨b1, b2, b3, b4⟩ := word_fields T (q + 1) (by omega) (by omega)
  have p2 : q.toUInt32 + 2 = (q + 2).toUInt32 := UInt32.toNat_inj.mp (by
    rw [UInt32.toNat_add, toUInt32_toNat (by omega), toUInt32_toNat (by omega), show (2 : UInt32).toNat = 2 from rfl]; omega)
  have p3 : (decide (q.toUInt32 + 3 ≤ n.toUInt32)) = decide (q + 3 ≤ n) := decide_eq_decide.mpr (by
    rw [UInt32.le_iff_toNat_le, UInt32.toNat_add, toUInt32_toNat (by omega), toUInt32_toNat (by omega), show (3 : UInt32).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega)])
  have c0 : (10 : UInt64) = (10 : UInt8).toUInt64 := rfl
  have lt8 : ∀ x : UInt8, (x.toUInt64 < 10) = (x < 10) := fun x => by
    apply propext; rw [UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; rfl
  unfold macroLo shW fdW
  dsimp only
  simp only [a1, a2, a3, a4, b1, b2, b3, b4, u64_beq, u8_beq, u8_bne, UInt32.toUInt32_toUInt64, p2, p3, lt8]
  by_cases h3 : q + 3 ≤ n
  · obtain ⟨c1, c2, c3, c4⟩ := word_fields T (q + 2) (by omega) (by omega)
    have hb : bitAt lead (q + 2).toUInt32 = (⟨n, lead⟩ : BitSet).test (q + 2) := by rw [bitAt_eq n, toUInt32_toNat (by omega)]
    simp only [c1, c2, c4, u64_beq, u8_beq, UInt32.toUInt32_toUInt64, hb]
  · simp only [h3, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem zext_iff (u : UInt32) : (zextWidth u != 0) = (u == 32 || u == 48 || u == 56) := by
  unfold zextWidth
  by_cases h1 : u = 56
  · subst h1; decide
  by_cases h2 : u = 48
  · subst h2; decide
  by_cases h3 : u = 32
  · subst h3; decide
  simp [h1, h2, h3]

theorem zext_val {u : UInt32} (h : (u == 32 || u == 48 || u == 56) = true) : zextWidth u = if u == 56 then 8 else if u == 48 then 16 else 32 := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide

theorem lsb_iff (x : UInt32) : (decide (x - 1 < 63)) = (decide (1 ≤ x) && decide (x < 64)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
    UInt32.toNat_sub, show (1 : UInt32).toNat = 1 from rfl, show (63 : UInt32).toNat = 63 from rfl, show (64 : UInt32).toNat = 64 from rfl]
  have := x.toNat_lt
  omega

end Trjitt.Ir.QuickFront.Fuse
