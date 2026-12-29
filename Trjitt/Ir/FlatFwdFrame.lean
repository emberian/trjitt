-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdKnown

/-!
# Places in the frame

Which entries `overlap` leaves, what a store does to them, and the arithmetic of offsets and distances.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab

/-- The rows of a record: distances, and offsets. -/
def rowD (F : ByteArray) (at_ : UInt32) (r : UInt32) : UInt32 := r32 F (at_ + HShiftLeft.hShiftLeft r (2 : UInt32))
def rowX (F : ByteArray) (at_ : UInt32) (i : UInt32) : UInt16 := r16 F (at_ + HShiftLeft.hShiftLeft i (1 : UInt32))

/-- The eight bytes at `a` lie apart from the `b` bytes at `u`. -/
def Apart (a u : UInt16) (b : Nat) : Prop := a.toInt16.toInt + 8 ≤ u.toInt16.toInt ∨ u.toInt16.toInt + (b : Int) ≤ a.toInt16.toInt

/-! ## Numbers -/

theorem int16_val (a : UInt16) : a.toInt16.toInt = if a.toNat < 32768 then (a.toNat : Int) else (a.toNat : Int) - 65536 := by
  have h := a.toNat_lt
  show a.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  show (if 2 * a.toNat < 2 ^ 16 then (a.toNat : Int) else (a.toNat : Int) - (2 ^ 16 : Nat)) = _
  split <;> split <;> omega
theorem int32_val (a : UInt32) : a.toInt32.toInt = if a.toNat < 2147483648 then (a.toNat : Int) else (a.toNat : Int) - 4294967296 := by
  have h := a.toNat_lt
  show a.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  show (if 2 * a.toNat < 2 ^ 32 then (a.toNat : Int) else (a.toNat : Int) - (2 ^ 32 : Nat)) = _
  split <;> split <;> omega
theorem ext16_int (a : UInt16) : (ext16 a).toInt32.toInt = a.toInt16.toInt := by
  show (a.toInt16.toInt32.toUInt32.toInt32).toInt = _
  rw [show a.toInt16.toInt32.toUInt32.toInt32 = a.toInt16.toInt32 from rfl, Int16.toInt_toInt32]
theorem ext16_nat (a : UInt16) : (ext16 a).toNat = if a.toNat < 32768 then a.toNat else a.toNat + 4294901760 := by
  have h1 := ext16_int a
  rw [int32_val, int16_val] at h1
  have h := a.toNat_lt
  have h2 := (ext16 a).toNat_lt
  split at h1 <;> split at h1 <;> split <;> omega
theorem ext16_back (a : UInt16) : (ext16 a).toUInt16 = a := by
  apply UInt16.toNat_inj.mp
  rw [UInt32.toNat_toUInt16, ext16_nat]
  have h := a.toNat_lt
  split <;> omega
theorem frameIdx_nat (off : UInt32) : (frameIdx off).toNat = off.toNat / 8 % 16 := by
  show (HShiftRight.hShiftRight off (3 : UInt32) &&& 15).toNat = _
  rw [UInt32.toNat_and, SlabCursor.u32_shr3]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
theorem frameIdx_lt (off : UInt32) : frameIdx off < 16 := by
  rw [UInt32.lt_iff_toNat_lt, frameIdx_nat]; show _ < 16; omega
theorem next_nat (i : UInt32) (h : i < 16) : ((i + 1) &&& 15).toNat = (i.toNat + 1) % 16 := by
  have h := lt16 h
  rw [UInt32.toNat_and, show (15 : UInt32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt32.toNat_add]
  show (i.toNat + 1) % 2 ^ 32 % 16 = _; omega
theorem prev_nat (i : UInt32) (h : i < 16) : ((i - 1) &&& 15).toNat = (i.toNat + 15) % 16 := by
  have h := lt16 h
  rw [UInt32.toNat_and, show (15 : UInt32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt32.toNat_sub]
  show (2 ^ 32 - 1 + i.toNat) % 2 ^ 32 % 16 = _; omega
theorem and15_lt (i : UInt32) : i &&& 15 < 16 := by
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- Entries that meet a store sit at its own index or beside it. -/
theorem apart_of_idx {a u : UInt16} {b : Nat} (hb : b ≤ 8) {i : UInt32} (ha : frameIdx (ext16 a) = i) (h0 : i ≠ frameIdx (ext16 u)) (h1 : i ≠ (frameIdx (ext16 u) + 1) &&& 15)
    (h2 : i ≠ (frameIdx (ext16 u) - 1) &&& 15) : Apart a u b := by
  have e := congrArg UInt32.toNat ha
  have h0 := u32_ne h0; have h1 := u32_ne h1; have h2 := u32_ne h2
  rw [next_nat _ (frameIdx_lt _)] at h1
  rw [prev_nat _ (frameIdx_lt _)] at h2
  rw [frameIdx_nat, ext16_nat] at h0 h1 h2 e
  have := a.toNat_lt; have := u.toNat_lt
  unfold Apart
  rw [int16_val, int16_val]
  split at e <;> split at h0 <;> simp only [*, ↓reduceIte] at * <;> omega

theorem apart_of_test {a u : UInt16} {b : UInt32} (hb : b.toNat ≤ 8) (h : ¬ ext16 a - ext16 u + 7 < b + 7) : Apart a u b.toNat := by
  have h : ¬ (ext16 a - ext16 u + 7).toNat < (b + 7).toNat := fun e => h (UInt32.lt_iff_toNat_lt.mpr e)
  rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_sub, ext16_nat, ext16_nat, show (7 : UInt32).toNat = 7 from rfl] at h
  have := a.toNat_lt; have := u.toNat_lt
  unfold Apart
  rw [int16_val, int16_val]
  split at h <;> split at h <;> simp only [*, ↓reduceIte] <;> omega

/-! ## `overlap`, `lookup` -/

theorem meetAt_sub (F : ByteArray) (at_ : UInt32) (t : UInt64) {i : UInt32} (hi : i < 16) (off b : UInt32) : Sub (meetAt F at_ t i off b) t := by
  unfold meetAt; dsimp only
  split
  · exact .refl _
  · split
    · exact clr_sub t hi
    · exact .refl _
theorem meetAt_test (F : ByteArray) (at_ : UInt32) (t : UInt64) {i : UInt32} (hi : i < 16) (off b : UInt32) (h : nib (meetAt F at_ t i off b) i ≠ 0) :
    ¬ ext16 (rowX F at_ i) - off + 7 < b + 7 := by
  unfold meetAt at h; dsimp only at h
  split at h
  · rename_i h0; exact absurd (eq_of_beq h0) h
  · split at h
    · rw [nib_clr t hi hi] at h; simp at h
    · assumption

theorem overlap_sub (F : ByteArray) (at_ : UInt32) (t : UInt64) (off b : UInt32) : Sub (overlap F at_ t off b) t := by
  unfold overlap; dsimp only
  split
  · exact .zero _
  · exact ((meetAt_sub _ _ _ (and15_lt _) _ _).trans (meetAt_sub _ _ _ (and15_lt _) _ _)).trans (meetAt_sub _ _ _ (frameIdx_lt _) _ _)
theorem overlap_apart {F : ByteArray} {at_ : UInt32} {t : UInt64} (hp : Places t (rowX F at_)) {u : UInt16} {b : UInt32} (hb : b.toNat ≤ 8) {i : UInt32} (hi : i < 16)
    (h : nib (overlap F at_ t (ext16 u) b) i ≠ 0) : Apart (rowX F at_ i) u b.toNat := by
  have hidx := (hp i hi (by rw [← (overlap_sub F at_ t (ext16 u) b).ne hi h]; exact h)).2
  unfold overlap at h; dsimp only at h
  split at h
  · exact absurd (nib_zero i) h
  · have h2 := (meetAt_sub F at_ _ (and15_lt (frameIdx (ext16 u) - 1)) (ext16 u) b).ne hi h
    have h1 := (meetAt_sub F at_ _ (and15_lt (frameIdx (ext16 u) + 1)) (ext16 u) b).ne hi (h2 ▸ h)
    by_cases e0 : i = frameIdx (ext16 u)
    · refine apart_of_test hb (meetAt_test F at_ t hi (ext16 u) b ?_)
      rw [e0] at h h1 h2 ⊢; rw [← h1, ← h2]; exact h
    · by_cases e1 : i = (frameIdx (ext16 u) + 1) &&& 15
      · refine apart_of_test hb (meetAt_test F at_ (meetAt F at_ t (frameIdx (ext16 u)) (ext16 u) b) hi (ext16 u) b ?_)
        rw [e1] at h h2 ⊢; rw [← h2]; exact h
      · by_cases e2 : i = (frameIdx (ext16 u) - 1) &&& 15
        · refine apart_of_test hb (meetAt_test F at_ (meetAt F at_ (meetAt F at_ t (frameIdx (ext16 u)) (ext16 u) b) ((frameIdx (ext16 u) + 1) &&& 15) (ext16 u) b) hi (ext16 u) b ?_)
          rw [e2] at h ⊢; exact h
        · exact apart_of_idx hb hidx e0 e1 e2

theorem lookup_hit {F : ByteArray} {at_ : UInt32} {t : UInt64} {u : UInt16} (h : lookup F at_ t (ext16 u) ≠ 0) :
    lookup F at_ t (ext16 u) = nib t (frameIdx (ext16 u)) ∧ nib t (frameIdx (ext16 u)) ≠ 0 ∧ rowX F at_ (frameIdx (ext16 u)) = u := by
  unfold lookup at h ⊢; dsimp only at h ⊢
  split at h
  · exact absurd rfl h
  · rename_i h0
    split at h
    · rename_i h1
      rw [ite_eq_right h0, ite_eq_left h1]
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h1
      exact ⟨rfl, h1.1, h1.2.trans (ext16_back u)⟩
    · exact absurd rfl h

/-! ## Stores -/

theorem Known.stored {cfg : AgaveConfig} {c o l k l' k' : UInt64} {d : UInt32 → UInt32} {x y : UInt32 → UInt16} {vm : VmState} {m : GuestMem} (h : Known cfg c o l k d x y vm)
    (hl : Sub l' l) (hk : Sub k' k) {w : MemWidth} {u : UInt16} {v : UInt64} (hs : vm.mem.storeWithCfg cfg w (Rg vm 10 + off64 u) v = some m)
    (al : ∀ i < 16, nib l' i ≠ 0 → Apart (x i) u w.bytes.toNat) (ak : ∀ i < 16, nib k' i ≠ 0 → Apart (y i) u w.bytes.toNat) :
    Known cfg c o l' k' d x y { vm with mem := m } where
  copy := h.copy
  dist := h.dist
  load i hi h0 := by
    have e := hl.ne hi h0
    have ha := al i hi h0
    rw [e] at h0 ⊢
    exact guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 cfg vm.mem m _ (x i).toInt16 u.toInt16 w v _ (h.load i hi h0) hs ha
  store i hi h0 := by
    have e := hk.ne hi h0
    have ha := ak i hi h0
    rw [e] at h0 ⊢
    exact DeadStoreAndCopyDce.guestMem_storeWithCfg_b8_disjoint_r10 cfg _ (y i).toInt16 u.toInt16 w v _ (h.store i hi h0) hs ha

/-! ## Distances -/

theorem fits16_ext {v : UInt32} (h : fits16 v = true) : ext16 v.toUInt16 = v := by
  have h : (v + 32768).toNat < 65536 := UInt32.lt_iff_toNat_lt.mp (by simpa [fits16] using h)
  rw [UInt32.toNat_add, show (32768 : UInt32).toNat = 32768 from rfl] at h
  have := v.toNat_lt
  apply UInt32.toNat_inj.mp
  rw [ext16_nat, UInt32.toNat_toUInt16]
  split <;> omega

/-- An offset folded into the distance of a root. -/
theorem folded {a : UInt16} {w : UInt32} (h : fits16 (ext16 a + w) = true) : off64 (ext16 a + w).toUInt16 = dist64 w + off64 a := by
  have e := fits16_ext h
  have e1 := congrArg UInt32.toNat e
  rw [ext16_nat, UInt32.toNat_add, ext16_nat] at e1
  unfold off64 dist64
  rw [StackAliasFold.sextInt64_add]
  refine congrArg sextInt64 ?_
  rw [int16_val, int16_val, int32_val]
  have := a.toNat_lt; have := w.toNat_lt; have := (ext16 a + w).toUInt16.toNat_lt
  split at e1 <;> split at e1 <;> omega

theorem moved64 {z : Int64} (h : (z == z.toInt32.toInt64) = true) : dist64 z.toInt32.toUInt32 = z.toUInt64 := by
  have h := eq_of_beq h
  show Int64.toUInt64 (Int64.ofInt z.toInt32.toInt) = _
  rw [show Int64.ofInt z.toInt32.toInt = z.toInt32.toInt64 from ?_, ← h]
  apply Int64.toInt_inj.mp
  rw [Int32.toInt_toInt64, Int64.toInt_ofInt]
  have := z.toInt32.toInt_lt; have := z.toInt32.le_toInt
  have hs : Int64.size = 18446744073709551616 := rfl
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wide64 (w : UInt32) : w.toInt32.toInt64.toUInt64 = dist64 w := by
  show _ = Int64.toUInt64 (Int64.ofInt w.toInt32.toInt)
  refine congrArg Int64.toUInt64 ?_
  apply Int64.toInt_inj.mp
  rw [Int32.toInt_toInt64, Int64.toInt_ofInt]
  have := w.toInt32.toInt_lt; have := w.toInt32.le_toInt
  have hs : Int64.size = 18446744073709551616 := rfl
  exact (Int.bmod_eq_of_le (by omega) (by omega)).symm
theorem moved_add {v w : UInt32} (h : (v.toInt32.toInt64 + w.toInt32.toInt64 == (v.toInt32.toInt64 + w.toInt32.toInt64).toInt32.toInt64) = true) :
    dist64 (v.toInt32.toInt64 + w.toInt32.toInt64).toInt32.toUInt32 = dist64 v + dist64 w := by
  rw [moved64 h, ← wide64, ← wide64]; rfl
theorem moved_sub {v w : UInt32} (h : (v.toInt32.toInt64 - w.toInt32.toInt64 == (v.toInt32.toInt64 - w.toInt32.toInt64).toInt32.toInt64) = true) :
    dist64 (v.toInt32.toInt64 - w.toInt32.toInt64).toInt32.toUInt32 = dist64 v - dist64 w := by
  rw [moved64 h, ← wide64, ← wide64]; rfl

end Trjitt.Ir.FlatOptimizer.Fwd
