import Trjitt.Ir.QuickFrontStep

/-! # Sums of a distance and an offset, and the word of an access -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor StackAliasFold

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

open_private Trjitt.Ir.StackAliasFold.Rep Trjitt.Ir.StackAliasFold.Rep.mask Trjitt.Ir.StackAliasFold.foldBaseOff Trjitt.Ir.StackAliasFold.get?_rep
  Trjitt.Ir.StackAliasFold.liveM Trjitt.Ir.StackAliasFold.offOf Trjitt.Ir.StackAliasFold.sumOff Trjitt.Ir.StackAliasFold.fits16
  Trjitt.Ir.StackAliasFold.fold_rep Trjitt.Ir.StackAliasFold.off_pos Trjitt.Ir.StackAliasFold.killM from Trjitt.Ir.StackAliasFold

theorem u64_int (x : Int64) : (x.toUInt64.toNat : Int) = x.toInt % 18446744073709551616 := by
  show ((x.toBitVec.toNat : Nat) : Int) = x.toBitVec.toInt % _
  have := x.toBitVec.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem ofInt32 {s : Int} (h1 : -2147483648 ≤ s) (h2 : s ≤ 2147483647) (x : UInt32) (hx : (x.toNat : Int) = s % 4294967296) : Int32.ofUInt32 x = Int32.ofInt s := by
  apply Int32.toInt_inj.mp
  rw [s32, Int32.toInt_ofInt_of_le (by omega) (by omega)]
  split <;> omega

/-- The new distance of a copy of `r10`. -/
theorem moved_eq (t : ByteArray) (d : UInt32) (down : Bool) (c : UInt32) :
    let s : Int := if down then (Int32.ofUInt32 (r32 t (d ◁ 2))).toInt - (Int32.ofUInt32 c).toInt else (Int32.ofUInt32 (r32 t (d ◁ 2))).toInt + (Int32.ofUInt32 c).toInt
    if (decide (-65536 ≤ s) && decide (s ≤ 65536)) = true then moved t d down c ≠ 0x80000000 ∧ Int32.ofUInt32 (moved t d down c) = Int32.ofInt s
    else moved t d down c = 0x80000000 := by
  intro s
  have hs : s = if down then (Int32.ofUInt32 (r32 t (d ◁ 2))).toInt - (Int32.ofUInt32 c).toInt else (Int32.ofUInt32 (r32 t (d ◁ 2))).toInt + (Int32.ofUInt32 c).toInt := rfl
  unfold moved
  generalize r32 t (d ◁ 2) = u at hs ⊢
  have ha := u64_int u.toInt32.toInt64
  have hc := u64_int c.toInt32.toInt64
  rw [Int32.toInt_toInt64] at ha hc
  rw [show (u.toInt32.toInt) = (Int32.ofUInt32 u).toInt from rfl] at ha
  rw [show (c.toInt32.toInt) = (Int32.ofUInt32 c).toInt from rfl] at hc
  have b1 := s32 u; have b2 := s32 c; have l1 := u.toNat_lt; have l2 := c.toNat_lt
  generalize (Int32.ofUInt32 u).toInt = iu at *
  generalize (Int32.ofUInt32 c).toInt = ic at *
  dsimp only
  generalize u.toInt32.toInt64.toUInt64 = a at *
  generalize c.toInt32.toInt64.toUInt64 = c' at *
  have hx : ((((if down = true then a - c' else a + c') + 0x10000 : UInt64)).toNat : Int) = (s + 65536) % 18446744073709551616 := by
    have := a.toNat_lt; have := c'.toNat_lt
    cases down
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
      rw [UInt64.toNat_add, UInt64.toNat_add, show (0x10000 : UInt64).toNat = 65536 from rfl]; omega
    · simp only [↓reduceIte] at hs ⊢
      rw [UInt64.toNat_add, UInt64.toNat_sub, show (0x10000 : UInt64).toNat = 65536 from rfl]; omega
  have hsb : -4294967296 ≤ s ∧ s ≤ 4294967296 := by
    cases down <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs <;> split at b1 <;> split at b2 <;> omega
  generalize ((if down = true then a - c' else a + c') + 0x10000 : UInt64) = x at hx ⊢
  by_cases h : (decide (-65536 ≤ s) && decide (s ≤ 65536)) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hx' : x ≤ 0x20000 := UInt64.le_iff_toNat_le.mpr (by show x.toNat ≤ 131072; omega)
    rw [ite_eq_left hx']
    have hv : (x.toUInt32 - 0x10000).toNat = (x.toNat + 4294901760) % 4294967296 := by
      rw [UInt32.toNat_sub, UInt64.toNat_toUInt32, show (0x10000 : UInt32).toNat = 65536 from rfl]; omega
    refine ⟨fun h0 => ?_, ofInt32 (by omega) (by omega) _ (by rw [hv]; omega)⟩
    have := congrArg UInt32.toNat h0
    rw [hv, show (0x80000000 : UInt32).toNat = 2147483648 from rfl] at this
    omega
  · rw [ite_eq_right h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ite_eq_right fun hx' => ?_
    have := UInt64.le_iff_toNat_le.mp hx'
    rw [show (0x20000 : UInt64).toNat = 131072 from rfl] at this
    omega

/-- The offset from `r10` of an access by way of a copy. -/
theorem fold_word {m : UInt64} {t : ByteArray} {e : AliasEnv} (hr : RelA m t e) {b : UInt8} (hb : b ≤ 10) (off : UInt16) :
    foldBaseOff e b (Int16.ofUInt16 off) =
      if b < 10 ∧ bit m b.toUInt64 = true ∧ r32 t (b.toUInt32 ◁ 2) + signed off + 0x8000 < 0x10000 then
        some (Int16.ofUInt16 (r32 t (b.toUInt32 ◁ 2) + signed off).toUInt16) else none := by
  rw [fold_rep hr]
  by_cases h10 : b < 10
  · rw [bit16 m h10]
    have e0 : (b != 10) = true := by rw [bne, not10 h10]; rfl
    rw [e0]
    cases hl : liveM m.toUInt16 b
    · simp
    have he : offOf t b = Int32.ofUInt32 (r32 t (b.toUInt32 ◁ 2)) := rfl
    rw [he]
    generalize r32 t (b.toUInt32 ◁ 2) = u
    have hs : (sumOff (Int32.ofUInt32 u) (Int16.ofUInt16 off)).toInt = (Int32.ofUInt32 u).toInt + (Int16.ofUInt16 off).toInt := by
      have h1 := (Int32.ofUInt32 u).toInt_lt; have h2 := (Int32.ofUInt32 u).le_toInt
      have h3 := (Int16.ofUInt16 off).toInt_lt; have h4 := (Int16.ofUInt16 off).le_toInt
      unfold sumOff
      rw [Int64.toInt_add, Int32.toInt_toInt64, Int32.toInt_toInt64, Int16.toInt_toInt32]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have hw := signed_toNat off
    have b1 := s32 u; have b2 := s16 off; have l1 := u.toNat_lt; have l2 := off.toNat_lt
    generalize sumOff (Int32.ofUInt32 u) (Int16.ofUInt16 off) = x at hs ⊢
    generalize (Int32.ofUInt32 u).toInt = iu at *
    generalize (Int16.ofUInt16 off).toInt = io at *
    have hv : (((u + signed off).toNat : Nat) : Int) = (iu + io) % 4294967296 := by rw [UInt32.toNat_add]; omega
    have hf : fits16 x = decide (u + signed off + 0x8000 < 0x10000) := by
      unfold fits16
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Int64.le_iff_toInt_le, UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
      rw [hs, show (-32768 : Int64).toInt = -32768 from rfl, show (32767 : Int64).toInt = 32767 from rfl, show (0x8000 : UInt32).toNat = 32768 from rfl,
        show (0x10000 : UInt32).toNat = 65536 from rfl]
      rw [UInt32.toNat_add] at hv
      split at b1 <;> split at b2 <;> omega
    rw [hf]
    by_cases hc : u + signed off + 0x8000 < 0x10000
    · simp only [h10, hc, decide_true, Bool.and_self, ↓reduceIte, and_self]
      congr 1
      apply Int16.toInt_inj.mp
      rw [Int64.toInt_toInt16, s16, hs, UInt32.toNat_toUInt16]
      have hc := UInt32.lt_iff_toNat_lt.mp hc
      rw [UInt32.toNat_add, show (0x8000 : UInt32).toNat = 32768 from rfl, show (0x10000 : UInt32).toNat = 65536 from rfl] at hc
      have : iu + io ≤ 32767 ∧ -32768 ≤ iu + io := by split at b1 <;> split at b2 <;> omega
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
      split <;> omega
    · simp [hc]
  · have : b = 10 := UInt8.toNat_inj.mp (by
      have h1 := UInt8.le_iff_toNat_le.mp hb
      have h2 := mt UInt8.lt_iff_toNat_lt.mpr h10
      have e : (10 : UInt8).toNat = 10 := rfl
      omega)
    subst this
    simp

end Trjitt.Ir.QuickFront.Fuse
