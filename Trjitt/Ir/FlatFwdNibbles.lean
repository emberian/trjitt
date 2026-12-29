-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatParts
import Trjitt.Tactics.OpenPrivate

/-!
# Words of nibbles

What the table operations of `forward` leave in each of the 16 nibbles of a word. All of them only take entries away, but `ins`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab

open_private Trjitt.FastByteSlab.u64_shl_getLsbD Trjitt.FastByteSlab.u64_shr_getLsbD Trjitt.FastByteSlab.u64_toUInt32_getLsbD Trjitt.FastByteSlab.u32_toUInt64_getLsbD from Trjitt.FastByteSlab

theorem shl64 (x s : UInt64) (hs : s.toNat < 64) (i : Nat) (hi : i < 64) : (x <<< s).toBitVec.getLsbD i = (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) :=
  u64_shl_getLsbD x s hs i hi
theorem shr64 (x s : UInt64) (hs : s.toNat < 64) (i : Nat) : (x >>> s).toBitVec.getLsbD i = x.toBitVec.getLsbD (s.toNat + i) :=
  u64_shr_getLsbD x s hs i
theorem to32 (x : UInt64) (i : Nat) (hi : i < 32) : x.toUInt32.toBitVec.getLsbD i = x.toBitVec.getLsbD i :=
  u64_toUInt32_getLsbD x i hi
theorem to64 (x : UInt32) (i : Nat) : x.toUInt64.toBitVec.getLsbD i = (decide (i < 32) && x.toBitVec.getLsbD i) :=
  u32_toUInt64_getLsbD x i

theorem lt16 {i : UInt32} (h : i < 16) : i.toNat < 16 := UInt32.lt_iff_toNat_lt.mp h
theorem sh4 {i : UInt32} (h : i < 16) : (HShiftLeft.hShiftLeft i.toUInt64 (2 : UInt64)).toNat = 4 * i.toNat := by
  have h := lt16 h
  rw [UInt64.toNat_shiftLeft, show (2 : UInt64).toNat % 64 = 2 from rfl, Nat.shiftLeft_eq, UInt32.toNat_toUInt64]; omega

/-- Bit `j` of nibble `i`. -/
theorem nib_bit (t : UInt64) {i : UInt32} (hi : i < 16) (j : Nat) (hj : j < 32) : (nib t i).toBitVec.getLsbD j = (decide (j < 4) && t.toBitVec.getLsbD (4 * i.toNat + j)) := by
  have h := lt16 hi
  have e : nib t i = (HShiftRight.hShiftRight t (HShiftLeft.hShiftLeft i.toUInt64 (2 : UInt64))).toUInt32 &&& 15 := rfl
  have h15 : ∀ k : Fin 32, (15 : UInt32).toBitVec.getLsbD k.val = decide (k.val < 4) := by decide
  rw [e, UInt32.toBitVec_and, BitVec.getLsbD_and, h15 ⟨j, hj⟩, to32 _ _ hj, shr64 _ _ (by rw [sh4 hi]; omega), sh4 hi, Bool.and_comm]

theorem nib_ext {a b : UInt64} {i k : UInt32} (hi : i < 16) (hk : k < 16) (h : ∀ j < 4, a.toBitVec.getLsbD (4 * i.toNat + j) = b.toBitVec.getLsbD (4 * k.toNat + j)) : nib a i = nib b k := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [nib_bit _ hi j hj, nib_bit _ hk j hj]
  by_cases h4 : j < 4
  · rw [h j h4]
  · simp [h4]
theorem nib_eq_zero {a : UInt64} {i : UInt32} (hi : i < 16) (h : ∀ j < 4, a.toBitVec.getLsbD (4 * i.toNat + j) = false) : nib a i = 0 := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [nib_bit _ hi j hj]
  by_cases h4 : j < 4
  · rw [h j h4]; simp
  · simp [h4]
theorem nib_bits_zero {a : UInt64} {i : UInt32} (hi : i < 16) (h : nib a i = 0) (j : Nat) (hj : j < 4) : a.toBitVec.getLsbD (4 * i.toNat + j) = false := by
  have := nib_bit a hi j (by omega)
  rw [h] at this; simpa [hj] using this.symm

theorem nib_zero (i : UInt32) : nib 0 i = 0 := by
  show (HShiftRight.hShiftRight (0 : UInt64) (HShiftLeft.hShiftLeft i.toUInt64 (2 : UInt64))).toUInt32 &&& 15 = 0
  simp
theorem nib_lt (t : UInt64) (i : UInt32) : nib t i < 16 := by
  show _ &&& (15 : UInt32) < 16
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem mask_bit {d : UInt32} (hd : d < 16) {i j : Nat} (hi : i < 16) (hj : j < 4) :
    (HShiftLeft.hShiftLeft (15 : UInt64) (HShiftLeft.hShiftLeft d.toUInt64 (2 : UInt64))).toBitVec.getLsbD (4 * i + j) = decide (i = d.toNat) := by
  have h := lt16 hd
  have h15 : ∀ k : Fin 64, (15 : UInt64).toBitVec.getLsbD k.val = decide (k.val < 4) := by decide
  rw [shl64 _ _ (by rw [sh4 hd]; omega) _ (by omega), sh4 hd, h15 ⟨4 * i + j - 4 * d.toNat, by omega⟩]
  by_cases h1 : i = d.toNat
  · subst h1; simp; omega
  · simp [h1]; omega
theorem clr_bit (t : UInt64) {d : UInt32} (hd : d < 16) {i j : Nat} (hi : i < 16) (hj : j < 4) :
    (clr t d).toBitVec.getLsbD (4 * i + j) = (t.toBitVec.getLsbD (4 * i + j) && !decide (i = d.toNat)) := by
  show (t &&& ~~~(HShiftLeft.hShiftLeft (15 : UInt64) (HShiftLeft.hShiftLeft d.toUInt64 (2 : UInt64)))).toBitVec.getLsbD _ = _
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_not, BitVec.getLsbD_not, mask_bit hd hi hj, decide_eq_true (show 4 * i + j < 64 by omega), Bool.true_and]

theorem u32_ne {a b : UInt32} (h : a ≠ b) : a.toNat ≠ b.toNat := fun e => h (UInt32.toNat_inj.mp e)

theorem nib_clr (t : UInt64) {d i : UInt32} (hd : d < 16) (hi : i < 16) : nib (clr t d) i = if i = d then 0 else nib t i := by
  split
  · rename_i e; subst e
    exact nib_eq_zero hi fun j hj => by rw [clr_bit t hd (lt16 hi) hj]; simp
  · rename_i e
    exact nib_ext hi hi fun j hj => by rw [clr_bit t hd (lt16 hi) hj]; simp [u32_ne e]

theorem nib_ins (t : UInt64) {d i v : UInt32} (hd : d < 16) (hi : i < 16) (hv : v < 16) : nib (ins t d v) i = if i = d then v else nib t i := by
  have h := lt16 hd
  have hv := lt16 hv
  have vb : ∀ k, 4 ≤ k → v.toBitVec.getLsbD k = false := fun k hk => by
    show v.toNat.testBit k = false
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (n := 2) (by decide) hk))
  have b : ∀ j < 4, (ins t d v).toBitVec.getLsbD (4 * i.toNat + j) = if i = d then v.toBitVec.getLsbD j else t.toBitVec.getLsbD (4 * i.toNat + j) := fun j hj => by
    have hi := lt16 hi
    show (clr t d ||| HShiftLeft.hShiftLeft v.toUInt64 (HShiftLeft.hShiftLeft d.toUInt64 (2 : UInt64))).toBitVec.getLsbD _ = _
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or, clr_bit t hd hi hj, shl64 _ _ (by rw [sh4 hd]; omega) _ (by omega), sh4 hd, to64]
    split
    · rename_i e; subst e
      simp; omega
    · rename_i e
      have e := u32_ne e
      by_cases hle : 4 * d.toNat ≤ 4 * i.toNat + j
      · rw [vb _ (by omega)]; simp [e]
      · simp [e, hle]
  split
  · rename_i e; subst e
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [nib_bit _ hi j hj]
    by_cases h4 : j < 4
    · rw [b j h4]; simp [h4]
    · rw [vb j (by omega)]; simp [h4]
  · rename_i e
    exact nib_ext hi hi fun j hj => by rw [b j hj, ite_eq_right e]

/-! ## `zeros` -/

theorem sevens_bit : ∀ k : Fin 64, sevens.toBitVec.getLsbD k.val = decide (k.val % 4 ≠ 3) := by decide
theorem ones_bit : ∀ k : Fin 64, ones.toBitVec.getLsbD k.val = decide (k.val % 4 = 0) := by decide

/-- No carry leaves a nibble. -/
theorem carry_nib (x : UInt64) (i : Nat) (hi : i < 16) : BitVec.carry (4 * i) (x &&& sevens).toBitVec sevens.toBitVec false = false := by
  cases i with
  | zero => exact BitVec.carry_zero
  | succ i =>
    rw [show 4 * (i + 1) = 4 * i + 3 + 1 by omega, BitVec.carry_succ, UInt64.toBitVec_and, BitVec.getLsbD_and, sevens_bit ⟨4 * i + 3, by omega⟩]
    simp [show (4 * i + 3) % 4 = 3 by omega, Bool.atLeastTwo]

theorem sum_bit (x : UInt64) (i : Nat) (hi : i < 16) :
    ((x &&& sevens) + sevens).toBitVec.getLsbD (4 * i + 3) = (x.toBitVec.getLsbD (4 * i) || x.toBitVec.getLsbD (4 * i + 1) || x.toBitVec.getLsbD (4 * i + 2)) := by
  rw [UInt64.toBitVec_add, BitVec.getLsbD_add (by omega), BitVec.carry_succ, BitVec.carry_succ, BitVec.carry_succ, carry_nib x i hi]
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and]
  rw [sevens_bit ⟨4 * i + 3, by omega⟩, sevens_bit ⟨4 * i + 2, by omega⟩, sevens_bit ⟨4 * i + 1, by omega⟩, sevens_bit ⟨4 * i, by omega⟩]
  simp only [show (4 * i + 3) % 4 = 3 by omega, show (4 * i + 2) % 4 = 2 by omega, show (4 * i + 1) % 4 = 1 by omega, show (4 * i) % 4 = 0 by omega]
  generalize x.toBitVec.getLsbD (4 * i) = a, x.toBitVec.getLsbD (4 * i + 1) = b, x.toBitVec.getLsbD (4 * i + 2) = c, x.toBitVec.getLsbD (4 * i + 3) = d
  revert a b c d; decide

theorem times15 (z : BitVec 64) (hz : ∀ k < 64, k % 4 ≠ 0 → z.getLsbD k = false) (i j : Nat) (hi : i < 16) (hj : j < 4) : (z * 15#64).getLsbD (4 * i + j) = z.getLsbD (4 * i) := by
  have e : z * 15#64 = ((z + z <<< 1) + z <<< 2) + z <<< 3 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  have o1 : z + z <<< 1 = z ||| z <<< 1 := by
    apply BitVec.add_eq_or_of_and_eq_zero
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases h : k % 4 = 0
    · by_cases h1 : k < 1
      · simp [h1]
      · rw [hz (k - 1) (by omega) (by omega)]; simp
    · rw [hz k hk h]; simp
  have o2 : (z ||| z <<< 1) + z <<< 2 = z ||| z <<< 1 ||| z <<< 2 := by
    apply BitVec.add_eq_or_of_and_eq_zero
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases h2 : k < 2
    · simp [h2]
    · by_cases h : (k - 2) % 4 = 0
      · rw [hz k hk (by omega), hz (k - 1) (by omega) (by omega)]; simp
      · rw [hz (k - 2) (by omega) h]; simp
  have o3 : (z ||| z <<< 1 ||| z <<< 2) + z <<< 3 = z ||| z <<< 1 ||| z <<< 2 ||| z <<< 3 := by
    apply BitVec.add_eq_or_of_and_eq_zero
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
    by_cases h2 : k < 3
    · simp [h2]
    · by_cases h : (k - 3) % 4 = 0
      · rw [hz k hk (by omega), hz (k - 1) (by omega) (by omega), hz (k - 2) (by omega) (by omega)]; simp
      · rw [hz (k - 3) (by omega) h]; simp
  rw [e, o1, o2, o3]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have hz' : ∀ k, k % 4 ≠ 0 → z.getLsbD k = false := fun k h => by
    by_cases hk : k < 64
    · exact hz k hk h
    · exact BitVec.getLsbD_of_ge z k (by omega)
  match j, hj with
  | 0, _ =>
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [hz' (4 * i + 0 - 1) (by omega), hz' (4 * i + 0 - 2) (by omega), hz' (4 * i + 0 - 3) (by omega)]; simp
  | 1, _ =>
    rw [hz' (4 * i + 1) (by omega)]
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [hz' (4 * i + 1 - 2) (by omega), hz' (4 * i + 1 - 3) (by omega)]; simp; omega
  | 2, _ =>
    rw [hz' (4 * i + 2) (by omega), hz' (4 * i + 2 - 1) (by omega)]
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [hz' (4 * i + 2 - 3) (by omega)]; simp; omega
  | 3, _ =>
    rw [hz' (4 * i + 3) (by omega), hz' (4 * i + 3 - 1) (by omega), hz' (4 * i + 3 - 2) (by omega)]; simp; omega

theorem zeros_bit (x : UInt64) {i : UInt32} (hi : i < 16) (j : Nat) (hj : j < 4) : (zeros x).toBitVec.getLsbD (4 * i.toNat + j) = decide (nib x i = 0) := by
  have h := lt16 hi
  let z : UInt64 := (HShiftRight.hShiftRight (~~~(((x &&& sevens) + sevens) ||| x)) (3 : UInt64)) &&& ones
  have hb : ∀ k < 64, z.toBitVec.getLsbD k = ((~~~(((x &&& sevens) + sevens) ||| x)).toBitVec.getLsbD (3 + k) && decide (k % 4 = 0)) := fun k hk => by
    show (_ &&& ones).toBitVec.getLsbD k = _
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, ones_bit ⟨k, hk⟩, shr64 _ _ (by decide)]; rfl
  show (z * 15).toBitVec.getLsbD _ = _
  rw [UInt64.toBitVec_mul]
  rw [show (15 : UInt64).toBitVec = 15#64 from rfl, times15 z.toBitVec (fun k hk h4 => by rw [hb k hk]; simp [h4]) i.toNat j h hj, hb _ (by omega), UInt64.toBitVec_not,
    BitVec.getLsbD_not, UInt64.toBitVec_or, BitVec.getLsbD_or, Nat.add_comm 3, sum_bit x _ h]
  by_cases h0 : nib x i = 0
  · have b := nib_bits_zero hi h0
    have b0 := b 0 (by omega)
    rw [Nat.add_zero] at b0
    rw [b0, b 1 (by omega), b 2 (by omega), b 3 (by omega)]; simp [h0]; omega
  · have key : ¬ ((x.toBitVec.getLsbD (4 * i.toNat) || x.toBitVec.getLsbD (4 * i.toNat + 1) || x.toBitVec.getLsbD (4 * i.toNat + 2)) || x.toBitVec.getLsbD (4 * i.toNat + 3)) = false := fun e => by
      simp only [Bool.or_eq_false_iff] at e
      refine h0 (nib_eq_zero hi fun j hj => ?_)
      match j, hj with
      | 0, _ => exact e.1.1.1
      | 1, _ => exact e.1.1.2
      | 2, _ => exact e.1.2
      | 3, _ => exact e.2
    rw [Bool.not_eq_false] at key
    rw [key]; simp [h0]

/-- `t` without the nibbles where `x` is 0. -/
theorem nib_andnot_zeros (t x : UInt64) {i : UInt32} (hi : i < 16) : nib (t &&& ~~~(zeros x)) i = if nib x i = 0 then 0 else nib t i := by
  have b : ∀ j < 4, (t &&& ~~~(zeros x)).toBitVec.getLsbD (4 * i.toNat + j) = (t.toBitVec.getLsbD (4 * i.toNat + j) && !decide (nib x i = 0)) := fun j hj => by
    have h := lt16 hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, UInt64.toBitVec_not, BitVec.getLsbD_not, zeros_bit x hi j hj, decide_eq_true (show 4 * i.toNat + j < 64 by omega), Bool.true_and]
  split
  · rename_i h; exact nib_eq_zero hi fun j hj => by rw [b j hj]; simp [h]
  · rename_i h; exact nib_ext hi hi fun j hj => by rw [b j hj]; simp [h]
theorem nib_and_zeros (t x : UInt64) {i : UInt32} (hi : i < 16) : nib (t &&& zeros x) i = if nib x i = 0 then nib t i else 0 := by
  have b : ∀ j < 4, (t &&& zeros x).toBitVec.getLsbD (4 * i.toNat + j) = (t.toBitVec.getLsbD (4 * i.toNat + j) && decide (nib x i = 0)) := fun j hj => by
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, zeros_bit x hi j hj]
  split
  · rename_i h; exact nib_ext hi hi fun j hj => by rw [b j hj]; simp [h]
  · rename_i h; exact nib_eq_zero hi fun j hj => by rw [b j hj]; simp [h]

theorem nib_xor_zero (a b : UInt64) {i : UInt32} (hi : i < 16) : nib (a ^^^ b) i = 0 ↔ nib a i = nib b i := by
  have e : ∀ j, (a ^^^ b).toBitVec.getLsbD j = (a.toBitVec.getLsbD j ^^ b.toBitVec.getLsbD j) := fun j => by rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  constructor
  · intro h
    refine nib_ext hi hi fun j hj => ?_
    have := nib_bits_zero hi h j hj
    rw [e] at this; simpa using this
  · intro h
    refine nib_eq_zero hi fun j hj => ?_
    have h1 := nib_bit a hi j (by omega)
    have h2 := nib_bit b hi j (by omega)
    rw [h, h2] at h1
    simp only [hj, decide_true, Bool.true_and] at h1
    rw [e, h1]; simp

/-! ## The table operations -/

/-- `t'` has some of the entries of `t`. -/
def Sub (t' t : UInt64) : Prop := ∀ i < 16, nib t' i = 0 ∨ nib t' i = nib t i

theorem Sub.refl (t : UInt64) : Sub t t := fun _ _ => .inr rfl
theorem Sub.zero (t : UInt64) : Sub 0 t := fun i _ => .inl (nib_zero i)
theorem Sub.trans {a b c : UInt64} (h : Sub a b) (k : Sub b c) : Sub a c := fun i hi => by
  rcases h i hi with e | e
  · exact .inl e
  · rw [e]; exact k i hi
theorem Sub.ne {t' t : UInt64} (h : Sub t' t) {i : UInt32} (hi : i < 16) (h0 : nib t' i ≠ 0) : nib t' i = nib t i := (h i hi).resolve_left h0

theorem clr_sub (t : UInt64) {d : UInt32} (hd : d < 16) : Sub (clr t d) t := fun i hi => by rw [nib_clr t hd hi]; split <;> simp

theorem all_nib : ∀ d : Fin 15, ∀ i : Fin 16, nib (ones * (d.val.toUInt32.toUInt64 + 1)) i.val.toUInt32 = d.val.toUInt32 + 1 := by decide

theorem u32_ofNat (d : UInt32) : d.toNat.toUInt32 = d := by simp

theorem drop_sub (t : UInt64) (d : UInt32) : Sub (drop t d) t := fun i hi => by
  unfold drop
  split
  · exact .inl (nib_zero i)
  · rw [nib_andnot_zeros _ _ hi]; split <;> simp
theorem drop_ne (t : UInt64) {d i : UInt32} (hd : d < 15) (hi : i < 16) : nib (drop t d) i = 0 ∨ nib (drop t d) i ≠ d + 1 := by
  unfold drop
  split
  · exact .inl (nib_zero i)
  · rw [nib_andnot_zeros _ _ hi]
    split
    · exact .inl rfl
    · rename_i h
      rw [nib_xor_zero _ _ hi] at h
      have := all_nib ⟨d.toNat, UInt32.lt_iff_toNat_lt.mp hd⟩ ⟨i.toNat, lt16 hi⟩
      simp only [u32_ofNat] at this
      rw [this] at h; exact .inr h

theorem killReg_sub (t : UInt64) {d : UInt32} (hd : d < 16) : Sub (killReg t d) t := by
  unfold killReg
  split
  · exact .zero _
  · exact (drop_sub _ _).trans (clr_sub t hd)
theorem killReg_ne (t : UInt64) {d i : UInt32} (hd : d < 15) (hi : i < 16) : nib (killReg t d) i = 0 ∨ nib (killReg t d) i ≠ d + 1 := by
  unfold killReg
  split
  · exact .inl (nib_zero i)
  · exact drop_ne _ hd hi
theorem killReg_self (t : UInt64) {d : UInt32} (hd : d < 16) : nib (killReg t d) d = 0 := by
  unfold killReg
  split
  · exact nib_zero d
  · rcases drop_sub (clr t d) d d hd with e | e
    · exact e
    · rw [e, nib_clr t hd hd]; simp
theorem killIn_sub (t : UInt64) (d : UInt32) : Sub (killIn t d) t := by
  unfold killIn
  split
  · exact .zero _
  · exact drop_sub _ _
theorem killIn_ne (t : UInt64) {d i : UInt32} (hd : d < 15) (hi : i < 16) : nib (killIn t d) i = 0 ∨ (nib (killIn t d) i ≠ d + 1 ∧ d ≠ 10) := by
  unfold killIn
  split
  · exact .inl (nib_zero i)
  · rename_i h
    rcases drop_ne t hd hi with e | e
    · exact .inl e
    · exact .inr ⟨e, fun e => h (by simp [e])⟩
theorem killIn_ten (t : UInt64) : killIn t 10 = 0 := rfl

theorem same_nib (a b : UInt64) {i : UInt32} (hi : i < 16) : nib (same a b) i = 0 ∨ (nib (same a b) i = nib a i ∧ nib (same a b) i = nib b i) := by
  unfold same
  rw [nib_and_zeros _ _ hi]
  split
  · rename_i h; rw [nib_xor_zero _ _ hi] at h; exact .inr ⟨rfl, h⟩
  · exact .inl rfl

/-- The registers copied: `r` itself, or the entry of `r`. -/
theorem copyOf_cases (t : UInt64) (r : UInt32) : copyOf t r = r ∨ (nib t r ≠ 0 ∧ copyOf t r = nib t r - 1) := by
  unfold copyOf
  split
  · exact .inl rfl
  · dsimp only
    split
    · exact .inl rfl
    · rename_i h; exact .inr ⟨by simpa using h, rfl⟩

/-- An entry read behind the test that the table is not empty. -/
theorem nib_guard (t : UInt64) (r : UInt32) : (if t == 0 then 0 else nib t r) = nib t r := by
  split
  · rename_i h; rw [eq_of_beq h, nib_zero]
  · rfl

end Trjitt.Ir.FlatOptimizer.Fwd
