import Lean

/-!
# Bit-field lemmas shared by the ISA simulation tactics (`Trjitt.Tactics.Core`)

The `trjitt_arm64_simp` simp set and the 32-bit packing, extraction and masking
lemmas used by the decoder automation in `LnsymSim` and by `FrameSpec`.
-/

register_simp_attr trjitt_arm64_simp

namespace Trjitt.Tactics

open Lean Elab Tactic Meta

/-! ## 1. Pure-Kernel Bitfield Normalization Theorems (Zero `bv_decide`) -/

section BitfieldLemmas

theorem bv_getLsbD_of_ge {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi))

theorem bv_extractLsb'_or {w : Nat} (x y : BitVec w) (lo len : Nat) :
    (x ||| y).extractLsb' lo len = x.extractLsb' lo len ||| y.extractLsb' lo len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_or, hi]

theorem bv_extractLsb'_zero {w : Nat} (lo len : Nat) :
    (0#w).extractLsb' lo len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem bv_or_and {w : Nat} (x y m : BitVec w) :
    (x ||| y) &&& m = (x &&& m) ||| (y &&& m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases m.getLsbD i <;> rfl

theorem bv_or_ushiftRight {w : Nat} (x y : BitVec w) (r : Nat) :
    (x ||| y) >>> r = (x >>> r) ||| (y >>> r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]

theorem bv_extractLsb'_setWidth_shiftLeft_disjoint {k : Nat} (v : BitVec k)
    (s lo len : Nat) (hdisj : lo + len ≤ s ∨ s + k ≤ lo) :
    ((v.setWidth 32) <<< s).extractLsb' lo len = 0#len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  rcases hdisj with h1 | h2
  · have hlt : lo + i < s := by omega
    simp [hlt]
  · by_cases h32 : lo + i < 32
    · by_cases hs : lo + i < s
      · simp [h32, hs]
      · have hge : k ≤ lo + i - s := by omega
        have hv : v.getLsbD (lo + i - s) = false := bv_getLsbD_of_ge v hge
        simp [h32, hs, hv]
    · simp [h32]

theorem bv_extractLsb'_setWidth_disjoint {k : Nat} (v : BitVec k)
    (lo len : Nat) (hdisj : k ≤ lo) :
    (v.setWidth 32).extractLsb' lo len = 0#len := by
  have h := bv_extractLsb'_setWidth_shiftLeft_disjoint v 0 lo len (Or.inr (by omega))
  simpa using h

theorem bv_extractLsb'_setWidth_shiftLeft_exact {k : Nat} (v : BitVec k)
    (s : Nat) (hbound : s + k ≤ 32) :
    ((v.setWidth 32) <<< s).extractLsb' s k = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h32 : s + i < 32 := by omega
  have hlt : ¬ (s + i < s) := by omega
  have hsub : s + i - s = i := Nat.add_sub_cancel_left s i
  simp [hi, h32, hlt, hsub]

theorem bv_extractLsb'_setWidth_exact {k : Nat} (v : BitVec k) (hbound : k ≤ 32) :
    (v.setWidth 32).extractLsb' 0 k = v := by
  have h := bv_extractLsb'_setWidth_shiftLeft_exact v 0 (by omega)
  simpa using h

theorem bv_and_setWidth_shiftLeft_eq_zero {k : Nat} (v : BitVec k)
    (s : Nat) (m : BitVec 32) (hm : m.extractLsb' s k = 0#k) :
    ((v.setWidth 32) <<< s) &&& m = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  by_cases hlt : i < s
  · simp [hlt]
  · by_cases hge : k ≤ i - s
    · have hv : v.getLsbD (i - s) = false := bv_getLsbD_of_ge v hge
      simp [hlt, hv]
    · have hk : i - s < k := by omega
      have hmi : m.getLsbD i = false := by
        have heq := congrArg (fun b => b.getLsbD (i - s)) hm
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero, hk, decide_true,
                   Bool.true_and] at heq
        have hadd : s + (i - s) = i := by omega
        rwa [hadd] at heq
      simp [hlt, hmi]

theorem bv_and_setWidth_eq_zero {k : Nat} (v : BitVec k)
    (m : BitVec 32) (hm : m.extractLsb' 0 k = 0#k) :
    (v.setWidth 32) &&& m = 0#32 := by
  have h := bv_and_setWidth_shiftLeft_eq_zero v 0 m hm
  simpa using h

theorem bv_ushiftRight_setWidth_shiftLeft_eq_zero {k : Nat} (v : BitVec k)
    (s r : Nat) (h : s + k ≤ r) :
    ((v.setWidth 32) <<< s) >>> r = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
  by_cases h32 : r + i < 32
  · have hns : ¬ (r + i < s) := by omega
    have hge : k ≤ r + i - s := by omega
    have hv : v.getLsbD (r + i - s) = false := bv_getLsbD_of_ge v hge
    simp [h32, hns, hv]
  · simp [h32]

theorem bv_ushiftRight_setWidth_eq_zero {k : Nat} (v : BitVec k)
    (r : Nat) (h : k ≤ r) :
    (v.setWidth 32) >>> r = 0#32 := by
  have h0 := bv_ushiftRight_setWidth_shiftLeft_eq_zero v 0 r (by omega)
  simpa using h0

/-- Lift `UInt32` left shift by `b` (`b.toNat < 32`) to `BitVec 32` Nat shift. -/
theorem u32_toBitVec_shiftLeft_lt (a b : UInt32) (hb : b.toNat < 32) :
    (a <<< b).toBitVec = a.toBitVec <<< b.toNat := by
  rw [UInt32.toBitVec_shiftLeft]
  have hmod : b.toNat % 32 = b.toNat := Nat.mod_eq_of_lt hb
  simp [hmod]

/-- Lift `UInt32` right shift by `b` (`b.toNat < 32`) to `BitVec 32` Nat shift. -/
theorem u32_toBitVec_shiftRight_lt (a b : UInt32) (hb : b.toNat < 32) :
    (a >>> b).toBitVec = a.toBitVec >>> b.toNat := by
  rw [UInt32.toBitVec_shiftRight]
  have hmod : b.toNat % 32 = b.toNat := Nat.mod_eq_of_lt hb
  simp [hmod]

theorem u16_toUInt32_toBitVec (x : UInt16) :
    x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : x.toUInt32.toBitVec.toNat = x.toNat := by
    rw [UInt32.toNat_toBitVec, UInt16.toNat_toUInt32]
  have h2 : (x.toBitVec.setWidth 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, UInt16.toNat_toBitVec]
    have hx : x.toNat < 2 ^ 16 := x.toBitVec.isLt
    exact Nat.mod_eq_of_lt (by omega)
  exact h1.trans h2.symm

theorem u8_toUInt32_toBitVec (x : UInt8) :
    x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have h1 : x.toUInt32.toBitVec.toNat = x.toNat := by
    rw [UInt32.toNat_toBitVec, UInt8.toNat_toUInt32]
  have h2 : (x.toBitVec.setWidth 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
    have hx : x.toNat < 2 ^ 8 := x.toBitVec.isLt
    exact Nat.mod_eq_of_lt (by omega)
  exact h1.trans h2.symm

theorem u32_toUInt8_toBitVec (x : UInt32) :
    x.toUInt8.toBitVec = x.toBitVec.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-- Pure-kernel 4-byte little-endian `UInt32` roundtrip lemma. -/
theorem u32_le_pack_unpack (w : UInt32) :
    (w &&& 0xFF).toUInt8.toUInt32 |||
    (((w >>> 8) &&& 0xFF).toUInt8.toUInt32 <<< 8) |||
    (((w >>> 16) &&& 0xFF).toUInt8.toUInt32 <<< 16) |||
    (((w >>> 24) &&& 0xFF).toUInt8.toUInt32 <<< 24) = w := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt32.toBitVec_or, UInt32.toBitVec_or, UInt32.toBitVec_or,
      u32_toBitVec_shiftLeft_lt _ 8 (by decide),
      u32_toBitVec_shiftLeft_lt _ 16 (by decide),
      u32_toBitVec_shiftLeft_lt _ 24 (by decide),
      u8_toUInt32_toBitVec, u8_toUInt32_toBitVec, u8_toUInt32_toBitVec, u8_toUInt32_toBitVec,
      u32_toUInt8_toBitVec, u32_toUInt8_toBitVec, u32_toUInt8_toBitVec, u32_toUInt8_toBitVec,
      UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_and, UInt32.toBitVec_and,
      u32_toBitVec_shiftRight_lt _ 8 (by decide),
      u32_toBitVec_shiftRight_lt _ 16 (by decide),
      u32_toBitVec_shiftRight_lt _ 24 (by decide)]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
             BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
             Nat.zero_add, hi, decide_true, Bool.true_and]
  have hmask : ∀ j, j < 8 → (255#32).getLsbD j = true := by
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  by_cases h8 : i < 8
  · have h16 : i < 16 := by omega
    have h24 : i < 24 := by omega
    simp [h8, h16, h24, hmask i h8]
  · by_cases h16 : i < 16
    · have hi8 : i - 8 < 8 := by omega
      have hi8_32 : i - 8 < 32 := by omega
      have h24 : i < 24 := by omega
      have hadd : 8 + (i - 8) = i := by omega
      simp [h8, h16, h24, hi8, hi8_32, hmask (i - 8) hi8, hadd]
    · by_cases h24 : i < 24
      · have hi16 : i - 16 < 8 := by omega
        have hi16_32 : i - 16 < 32 := by omega
        have hadd : 16 + (i - 16) = i := by omega
        have hge8 : ¬ (i - 8 < 8) := by omega
        simp [h8, h16, h24, hi16, hi16_32, hge8, hmask (i - 16) hi16, hadd]
      · have hi24 : i - 24 < 8 := by omega
        have hi24_32 : i - 24 < 32 := by omega
        have hadd : 24 + (i - 24) = i := by omega
        have hge8 : ¬ (i - 8 < 8) := by omega
        have hge16 : ¬ (i - 16 < 8) := by omega
        simp [h8, h16, h24, hi24, hi24_32, hge8, hge16, hmask (i - 24) hi24, hadd]

theorem bv_zeroExtend_eq_setWidth {k : Nat} (n : Nat) (v : BitVec k) :
    v.zeroExtend n = v.setWidth n := rfl

end BitfieldLemmas

end Trjitt.Tactics

