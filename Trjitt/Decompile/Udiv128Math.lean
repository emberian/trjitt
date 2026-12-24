-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Mk

/-!
# Why the division is right

The numbers behind compiler-builtins' 128-bit division: what each of its ways to an answer computes, for a
dividend `u` and a divisor `d` with `lu` and `ld` leading zeros of 128 (`Lz`).
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf

/-- `l` leading zeros of 128. -/
def Lz (l n : Nat) : Prop := (n = 0 → l = 128) ∧ (n ≠ 0 → l ≤ 127 ∧ 2 ^ (127 - l) ≤ n ∧ n < 2 ^ (128 - l))

theorem Lz.pos {l n : Nat} (h : Lz l n) (hl : l < 128) : l ≤ 127 ∧ 2 ^ (127 - l) ≤ n ∧ n < 2 ^ (128 - l) :=
  h.2 fun hn => by have := h.1 hn; omega

theorem Lz.lt {l n : Nat} (h : Lz l n) : n < 2 ^ (128 - l) := by
  by_cases hn : n = 0
  · subst hn; exact Nat.two_pow_pos _
  · exact (h.2 hn).2.2

/-- Fewer leading zeros, larger number. -/
theorem Lz.lt_of_lt {l l' n n' : Nat} (h : Lz l n) (h' : Lz l' n') (hl : l < l') : n' < n := by
  have a := h.pos (by have := h'.1; have := h'.2; by_cases hn : n' = 0 <;> simp_all <;> omega)
  have b := h'.lt
  exact Nat.lt_of_lt_of_le b (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) a.2.1)

theorem pow_split {a b c : Nat} (h : a = b + c) : 2 ^ a = 2 ^ b * 2 ^ c := by rw [h, Nat.pow_add]

theorem lt_succ_div (u : Nat) (s : Nat) : u < (u / 2 ^ s + 1) * 2 ^ s := by
  have := Nat.div_add_mod u (2 ^ s)
  have := Nat.mod_lt u (Nat.two_pow_pos s)
  rw [Nat.add_mul, Nat.mul_comm (u / 2 ^ s)]
  omega

theorem div_bounds {l n s : Nat} (h : Lz l n) (hl : l < 128) (hs : s ≤ 127 - l) :
    2 ^ (127 - l - s) ≤ n / 2 ^ s ∧ n / 2 ^ s < 2 ^ (128 - l - s) := by
  obtain ⟨-, a, b⟩ := h.pos hl
  constructor
  · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos s), ← Nat.pow_add]
    rwa [show 127 - l - s + s = 127 - l by omega]
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add]
    rwa [show 128 - l - s + s = 128 - l by omega]

/-! ## The quotient is one of two -/

theorem two_quotients {u d lu ld : Nat} (hu : Lz lu u) (hd : Lz ld d) (h1 : lu < ld) (h2 : ld < lu + 32) (h3 : lu ≤ 63) :
    let s := 64 - lu
    let q := u / 2 ^ s / (d / 2 ^ s)
    u / 2 ^ s < 2 ^ 64 ∧ d / 2 ^ s < 2 ^ 64 ∧ 0 < d / 2 ^ s ∧ q < 2 ^ 32 ∧ q * d < u + d + 1 ∧
      (q * d ≤ u → u / d = q ∧ u % d = u - q * d) ∧ (u < q * d → 1 ≤ q ∧ u / d = q - 1 ∧ u % d = u + d - q * d) := by
  intro s q
  obtain ⟨-, ul⟩ := div_bounds hu (s := s) (by omega) (by omega)
  obtain ⟨dg, dl⟩ := div_bounds hd (s := s) (by omega) (by omega)
  have ul' : u / 2 ^ s < 2 ^ 64 := Nat.lt_of_lt_of_le ul (Nat.pow_le_pow_right (by decide) (by omega))
  have dl' : d / 2 ^ s < 2 ^ 64 := Nat.lt_of_lt_of_le dl (Nat.pow_le_pow_right (by decide) (by omega))
  have dg' : 2 ^ 32 ≤ d / 2 ^ s := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) dg
  have hdp : 0 < d := by have := (hd.pos (by omega)).2.1; have := Nat.two_pow_pos (127 - ld); omega
  have hq : q < 2 ^ 32 := by
    show u / 2 ^ s / (d / 2 ^ s) < _
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq ul' (by decide : 2 ^ 64 = 2 ^ 32 * 2 ^ 32)) (Nat.mul_le_mul_left _ dg')
  have hqm : q * (d / 2 ^ s) ≤ u / 2 ^ s := Nat.div_mul_le_self _ _
  have hsucc : u / 2 ^ s < d / 2 ^ s * (q + 1) := Nat.lt_mul_div_succ _ (by omega)
  clear_value q
  -- the quotient is not too small
  have big : u < (q + 1) * d := by
    have a : u / 2 ^ s + 1 ≤ (q + 1) * (d / 2 ^ s) := by
      rw [Nat.mul_comm] at hsucc; exact hsucc
    calc u < (u / 2 ^ s + 1) * 2 ^ s := lt_succ_div u s
      _ ≤ (q + 1) * (d / 2 ^ s) * 2 ^ s := Nat.mul_le_mul_right _ a
      _ = (q + 1) * (d / 2 ^ s * 2 ^ s) := Nat.mul_assoc _ _ _
      _ ≤ (q + 1) * d := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  -- and at most one too large
  have small : 1 ≤ q → (q - 1) * d ≤ u := by
    intro h1
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel]
    have a : r * (d / 2 ^ s + 1) ≤ u / 2 ^ s := by
      rw [hr, Nat.add_mul] at hqm
      rw [Nat.mul_add]
      omega
    calc r * d ≤ r * ((d / 2 ^ s + 1) * 2 ^ s) := Nat.mul_le_mul_left _ (Nat.le_of_lt (lt_succ_div d s))
      _ = r * (d / 2 ^ s + 1) * 2 ^ s := (Nat.mul_assoc _ _ _).symm
      _ ≤ u / 2 ^ s * 2 ^ s := Nat.mul_le_mul_right _ a
      _ ≤ u := Nat.div_mul_le_self _ _
  rw [Nat.add_mul, Nat.one_mul] at big
  have small' : 1 ≤ q → q * d ≤ u + d := by
    intro h1
    have := small h1
    rw [Nat.sub_mul, Nat.one_mul] at this
    omega
  refine ⟨ul', dl', by omega, hq, ?_, ?_, ?_⟩
  · by_cases h1 : 1 ≤ q
    · have := small' h1; omega
    · have : q = 0 := by omega
      rw [this]; omega
  · intro h
    have e : u / d = q := Nat.div_eq_of_lt_le h (by rw [Nat.add_mul, Nat.one_mul]; exact big)
    refine ⟨e, ?_⟩
    have := Nat.div_add_mod u d
    rw [e, Nat.mul_comm] at this
    omega
  · intro h
    have h1 : 1 ≤ q := by
      apply Decidable.byContradiction; intro h0
      rw [show q = 0 by omega, Nat.zero_mul] at h
      exact absurd h (Nat.not_lt_zero _)
    have lo := small h1
    have e : u / d = q - 1 := Nat.div_eq_of_lt_le lo (by rw [show q - 1 + 1 = q by omega]; exact h)
    refine ⟨h1, e, ?_⟩
    have := Nat.div_add_mod u d
    rw [e, Nat.mul_comm, Nat.sub_mul, Nat.one_mul] at this
    rw [Nat.sub_mul, Nat.one_mul] at lo
    have : d ≤ q * d := Nat.le_mul_of_pos_left d h1
    omega

/-! ## One step of the long division -/

theorem long_step {u d lu ld : Nat} (hu : Lz lu u) (hd : Lz ld d) (h1 : lu < ld) (h3 : lu ≤ 63) (h4 : ld ≤ 95)
    (h5 : 96 - ld ≤ 64 - lu) :
    let E := 64 - lu
    let D := 96 - ld
    let part := u / 2 ^ E / (d / 2 ^ D + 1)
    u / 2 ^ E < 2 ^ 64 ∧ d / 2 ^ D < 2 ^ 32 ∧ part * 2 ^ (E - D) * d ≤ u ∧ u - part * 2 ^ (E - D) * d < 2 ^ (98 - lu) := by
  intro E D part
  obtain ⟨-, ul⟩ := div_bounds hu (s := E) (by omega) (by omega)
  obtain ⟨dg, dl⟩ := div_bounds hd (s := D) (by omega) (by omega)
  rw [show 128 - lu - E = 64 by omega] at ul
  rw [show 127 - ld - D = 31 by omega] at dg
  rw [show 128 - ld - D = 32 by omega] at dl
  have hpq : part * (d / 2 ^ D + 1) ≤ u / 2 ^ E := Nat.div_mul_le_self _ _
  have hE : 2 ^ (E - D) * 2 ^ D = 2 ^ E := by rw [← Nat.pow_add]; congr 1; omega
  have part_lt : part < 2 ^ 33 := by
    show u / 2 ^ E / (d / 2 ^ D + 1) < _
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq ul (by decide : 2 ^ 64 = 2 ^ 33 * 2 ^ 31)) (Nat.mul_le_mul_left _ (by omega))
  have hsucc : u / 2 ^ E < (d / 2 ^ D + 1) * (part + 1) := Nat.lt_mul_div_succ _ (by omega)
  clear_value part
  have le : part * 2 ^ (E - D) * d ≤ part * (d / 2 ^ D + 1) * 2 ^ E := by
    calc part * 2 ^ (E - D) * d ≤ part * 2 ^ (E - D) * ((d / 2 ^ D + 1) * 2 ^ D) :=
          Nat.mul_le_mul_left _ (Nat.le_of_lt (lt_succ_div d D))
      _ = part * (d / 2 ^ D + 1) * (2 ^ (E - D) * 2 ^ D) := by ac_rfl
      _ = _ := by rw [hE]
  have ge : part * (d / 2 ^ D) * 2 ^ E ≤ part * 2 ^ (E - D) * d := by
    calc part * (d / 2 ^ D) * 2 ^ E = part * 2 ^ (E - D) * (d / 2 ^ D * 2 ^ D) := by rw [← hE]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  refine ⟨ul, dl, Nat.le_trans le (Nat.le_trans (Nat.mul_le_mul_right _ hpq) (Nat.div_mul_le_self _ _)), ?_⟩
  have up : u / 2 ^ E + 1 ≤ part * (d / 2 ^ D) + (part + d / 2 ^ D + 1) := by
    have e : (d / 2 ^ D + 1) * (part + 1) = part * (d / 2 ^ D) + (part + d / 2 ^ D + 1) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm (d / 2 ^ D) part]; omega
    omega
  have u_lt := lt_succ_div u E
  have fin : (part + d / 2 ^ D + 1) * 2 ^ E ≤ 2 ^ (98 - lu) := by
    rw [show 98 - lu = 34 + E by omega, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (by omega)
  have : u < part * (d / 2 ^ D) * 2 ^ E + (part + d / 2 ^ D + 1) * 2 ^ E := by
    rw [← Nat.add_mul]
    exact Nat.lt_of_lt_of_le u_lt (Nat.mul_le_mul_right _ up)
  have := Nat.two_pow_pos (98 - lu)
  omega

/-! ## A divisor of 32 bits -/

theorem short_div {uh ul d mid low : Nat} (hd : 0 < d) (hd' : d < 2 ^ 32) (hl : ul < 2 ^ 64)
    (hm : mid = uh % d * 2 ^ 32 + ul / 2 ^ 32) (hw : low = mid % d * 2 ^ 32 + ul % 2 ^ 32) :
    mid < 2 ^ 64 ∧ low < 2 ^ 64 ∧ mid / d < 2 ^ 32 ∧ low / d < 2 ^ 32 ∧
      (ul + 2 ^ 64 * uh) / d = low / d + 2 ^ 32 * (mid / d) + 2 ^ 64 * (uh / d) ∧ (ul + 2 ^ 64 * uh) % d = low % d := by
  have r3 := Nat.mod_lt uh hd
  have r1 := Nat.mod_lt mid hd
  have mlt : mid < d * 2 ^ 32 := by
    have : (uh % d + 1) * 2 ^ 32 ≤ d * 2 ^ 32 := Nat.mul_le_mul_right _ r3
    omega
  have llt : low < d * 2 ^ 32 := by
    have : (mid % d + 1) * 2 ^ 32 ≤ d * 2 ^ 32 := Nat.mul_le_mul_right _ r1
    omega
  have dle : d * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
  have key : ul + 2 ^ 64 * uh = low % d + d * (low / d + 2 ^ 32 * (mid / d) + 2 ^ 64 * (uh / d)) := by
    have e3 := Nat.div_add_mod uh d
    have e1 := Nat.div_add_mod mid d
    have e0 := Nat.div_add_mod low d
    have x1 : d * (2 ^ 32 * (mid / d)) = 2 ^ 32 * (d * (mid / d)) := by ac_rfl
    have x3 : d * (2 ^ 64 * (uh / d)) = 2 ^ 64 * (d * (uh / d)) := by ac_rfl
    rw [Nat.mul_add, Nat.mul_add, x1, x3]
    omega
  refine ⟨by omega, by omega, (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact mlt),
    (Nat.div_lt_iff_lt_mul hd).mpr (by rw [Nat.mul_comm]; exact llt), ?_, ?_⟩
  · rw [key]
    generalize low / d + 2 ^ 32 * (mid / d) + 2 ^ 64 * (uh / d) = q
    rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (Nat.mod_lt _ hd), Nat.zero_add]
  · rw [key]
    generalize low / d + 2 ^ 32 * (mid / d) + 2 ^ 64 * (uh / d) = q
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

/-- With no more leading zeros than the dividend, the divisor goes at most once. -/
theorem once {u d lu ld : Nat} (hu : Lz lu u) (hd : Lz ld d) (h : ld ≤ lu) (hdu : d ≤ u) (h0 : 0 < d) :
    u / d = 1 ∧ u % d = u - d := by
  have a := hu.lt
  have b := (hd.2 (by omega)).2.1
  have hl := (hd.2 (by omega)).1
  have hl' := (hu.2 (by omega)).1
  have : 2 ^ (128 - lu) ≤ 2 * 2 ^ (127 - ld) := by
    rw [show 2 * 2 ^ (127 - ld) = 2 ^ (128 - ld) by rw [show 128 - ld = (127 - ld) + 1 by omega, Nat.pow_succ]; omega]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : u < 2 * d := by omega
  have e : u / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  refine ⟨e, ?_⟩
  have := Nat.div_add_mod u d
  rw [e] at this; omega

/-- What is left to divide after a part of the quotient is found. -/
theorem rest_div {n d q u : Nat} (h0 : 0 < d) (h : q * d + u = n) : n / d = q + u / d ∧ n % d = u % d := by
  subst h
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.add_comm]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right]

/-! ## Two words -/

theorem nat2_lt (a b : UInt64) : nat2 a b < 2 ^ 128 := by
  have := a.toNat_lt; have := b.toNat_lt; unfold nat2; omega

theorem lowW_toNat (n : Nat) : (lowW n).toNat = n % 2 ^ 64 := UInt64.toNat_ofNat'
theorem highW_toNat (n : Nat) : (highW n).toNat = n / 2 ^ 64 % 2 ^ 64 := UInt64.toNat_ofNat'

theorem words_eq {a b : UInt64} {n : Nat} (h : nat2 a b = n % 2 ^ 128) : a = lowW n ∧ b = highW n := by
  have := a.toNat_lt; have := b.toNat_lt
  unfold nat2 at h
  constructor <;> apply UInt64.toNat_inj.mp
  · rw [lowW_toNat]; omega
  · rw [highW_toNat]; omega

theorem nat2_words (n : Nat) : nat2 (lowW n) (highW n) = n % 2 ^ 128 := by
  unfold nat2; rw [lowW_toNat, highW_toNat]; omega

theorem bit_toNat (b : Bool) : (bit b).toNat = if b then 1 else 0 := by cases b <;> rfl

theorem nat2_add (a b c d : UInt64) :
    nat2 (a + c) (b + d + bit (decide (a + c < a))) = (nat2 a b + nat2 c d) % 2 ^ 128 := by
  unfold nat2
  simp only [UInt64.toNat_add, bit_toNat, UInt64.lt_iff_toNat_lt, decide_eq_true_eq]
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  split <;> omega

theorem nat2_sub (a b c d : UInt64) :
    nat2 (a - c) (b - d - bit (decide (a < c))) = (nat2 a b + 2 ^ 128 - nat2 c d) % 2 ^ 128 := by
  unfold nat2
  simp only [UInt64.toNat_sub, bit_toNat, UInt64.lt_iff_toNat_lt, decide_eq_true_eq]
  have := a.toNat_lt; have := b.toNat_lt; have := c.toNat_lt; have := d.toNat_lt
  split <;> omega

theorem nat2_mul (a b c : UInt64) :
    nat2 (a * c) (highW (a.toNat * c.toNat) + b * c) = nat2 a b * c.toNat % 2 ^ 128 := by
  unfold nat2
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, highW_toNat, Nat.add_mul, Nat.mul_assoc]
  omega

theorem and64 (s : UInt64) : s &&& 64 = 0 ↔ s.toNat / 64 % 2 = 0 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and, show (64 : UInt64).toNat = 2 ^ 6 from rfl, show (0 : UInt64).toNat = 0 from rfl]
  have h := Nat.testBit_eq_decide_div_mod_eq (x := s.toNat) (i := 6)
  rw [show (2 : Nat) ^ 6 = 64 from rfl] at h ⊢
  constructor
  · intro h0
    have : (s.toNat &&& 64).testBit 6 = false := by rw [h0]; rfl
    rw [Nat.testBit_and, show (64 : Nat).testBit 6 = true from rfl, Bool.and_true, h, decide_eq_false_iff_not] at this
    omega
  · intro h0
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show (64 : Nat) = 2 ^ 6 from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : 6 = i
    · subst hi; rw [h, decide_eq_false (by omega)]; rfl
    · simp [hi]

theorem neg63 (s : UInt64) (h0 : s ≠ 0) (h : s.toNat < 64) : (0 - s).toNat % 64 = 64 - s.toNat := by
  have : s.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
  rw [UInt64.toNat_sub]
  have := s.toNat_lt
  simp only [show (0 : UInt64).toNat = 0 from rfl]
  omega

/-- The pieces of a word shifted across two do not meet. -/
theorem join {x y n k : Nat} (hx : x < 2 ^ n) : x ||| y * 2 ^ n = x + 2 ^ n * y := by
  rw [Nat.mul_comm, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

theorem shrLo_toNat (x y s : UInt64) (hs : s.toNat < 128) :
    (Fn.shrLo.eval x y s 0).toNat = nat2 x y / 2 ^ s.toNat % 2 ^ 64 := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [Fn.eval, and64]
  split
  · rename_i h
    have hs' : s.toNat < 64 := by omega
    split
    · rename_i h0; subst h0; unfold nat2; simp only [show (0 : UInt64).toNat = 0 from rfl]; omega
    · rename_i h0
      have hn : s.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
      rw [UInt64.toNat_or, shr_toNat, shl_toNat, neg63 s h0 hs', Nat.mod_eq_of_lt hs']
      have e : 2 ^ 64 = 2 ^ s.toNat * 2 ^ (64 - s.toNat) := pow_split (by omega)
      have hlt : x.toNat / 2 ^ s.toNat < 2 ^ (64 - s.toNat) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← e]; exact hx
      have em : y.toNat * 2 ^ (64 - s.toNat) % 2 ^ 64 = y.toNat % 2 ^ s.toNat * 2 ^ (64 - s.toNat) := by
        rw [e, Nat.mul_mod_mul_right]
      rw [em, join (k := 0) hlt]
      have ed : nat2 x y / 2 ^ s.toNat = x.toNat / 2 ^ s.toNat + 2 ^ (64 - s.toNat) * y.toNat := by
        unfold nat2
        rw [e, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
      rw [ed]
      have ey : 2 ^ (64 - s.toNat) * y.toNat = 2 ^ (64 - s.toNat) * (y.toNat % 2 ^ s.toNat) + 2 ^ 64 * (y.toNat / 2 ^ s.toNat) := by
        have := Nat.div_add_mod y.toNat (2 ^ s.toNat)
        calc 2 ^ (64 - s.toNat) * y.toNat = 2 ^ (64 - s.toNat) * (2 ^ s.toNat * (y.toNat / 2 ^ s.toNat) + y.toNat % 2 ^ s.toNat) := by rw [this]
          _ = 2 ^ (64 - s.toNat) * (y.toNat % 2 ^ s.toNat) + 2 ^ s.toNat * 2 ^ (64 - s.toNat) * (y.toNat / 2 ^ s.toNat) := by
            rw [Nat.mul_add, Nat.add_comm]; congr 1; ac_rfl
          _ = _ := by rw [← e]
      rw [ey, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
      have : (y.toNat % 2 ^ s.toNat + 1) * 2 ^ (64 - s.toNat) ≤ 2 ^ s.toNat * 2 ^ (64 - s.toNat) :=
        Nat.mul_le_mul_right _ (Nat.mod_lt _ (Nat.two_pow_pos _))
      rw [← e, Nat.add_mul, Nat.mul_comm (y.toNat % _)] at this
      exact (Nat.mod_eq_of_lt (by omega)).symm
  · rename_i h
    rw [shr_toNat]
    have e : 2 ^ s.toNat = 2 ^ 64 * 2 ^ (s.toNat % 64) := pow_split (by omega)
    rw [e, ← Nat.div_div_eq_div_mul]
    have : nat2 x y / 2 ^ 64 = y.toNat := by unfold nat2; omega
    rw [this, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hy)]

theorem shl_nat2 (x y s : UInt64) (hs : s.toNat < 128) :
    nat2 (Fn.shlLo.eval x s 0 0) (Fn.shlHi.eval x y s 0) = nat2 x y * 2 ^ s.toNat % 2 ^ 128 := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  simp only [Fn.eval, and64]
  split
  · rename_i h
    have hs' : s.toNat < 64 := by omega
    split
    · rename_i h0; subst h0
      have := nat2_lt x y
      simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt this]
      simp
    · rename_i h0
      have hn : s.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp h)
      unfold nat2
      rw [UInt64.toNat_or, shr_toNat, shl_toNat, shl_toNat, neg63 s h0 hs', Nat.mod_eq_of_lt hs']
      have e : 2 ^ 64 = 2 ^ (64 - s.toNat) * 2 ^ s.toNat := pow_split (by omega)
      have hlt : x.toNat / 2 ^ (64 - s.toNat) < 2 ^ s.toNat := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← e]; exact hx
      have em : ∀ z : Nat, z * 2 ^ s.toNat % 2 ^ 64 = z % 2 ^ (64 - s.toNat) * 2 ^ s.toNat := by
        intro z; rw [e, Nat.mul_mod_mul_right]
      rw [em, em, Nat.or_comm, join (k := 0) hlt]
      have ex : x.toNat * 2 ^ s.toNat = 2 ^ 64 * (x.toNat / 2 ^ (64 - s.toNat)) + x.toNat % 2 ^ (64 - s.toNat) * 2 ^ s.toNat := by
        have := Nat.div_add_mod x.toNat (2 ^ (64 - s.toNat))
        calc x.toNat * 2 ^ s.toNat = (2 ^ (64 - s.toNat) * (x.toNat / 2 ^ (64 - s.toNat)) + x.toNat % 2 ^ (64 - s.toNat)) * 2 ^ s.toNat := by rw [this]
          _ = 2 ^ (64 - s.toNat) * 2 ^ s.toNat * (x.toNat / 2 ^ (64 - s.toNat)) + x.toNat % 2 ^ (64 - s.toNat) * 2 ^ s.toNat := by
            rw [Nat.add_mul]; congr 1; ac_rfl
          _ = _ := by rw [← e]
      have ey := em y.toNat
      have b1 : x.toNat % 2 ^ (64 - s.toNat) * 2 ^ s.toNat < 2 ^ 64 := by rw [← em]; omega
      rw [Nat.add_mul, Nat.mul_assoc]
      rw [Nat.mul_comm (2 ^ s.toNat)]
      have b2 : y.toNat % 2 ^ (64 - s.toNat) * 2 ^ s.toNat + 2 ^ s.toNat ≤ 2 ^ 64 := by
        have : (y.toNat % 2 ^ (64 - s.toNat) + 1) * 2 ^ s.toNat ≤ 2 ^ (64 - s.toNat) * 2 ^ s.toNat :=
          Nat.mul_le_mul_right _ (Nat.mod_lt _ (Nat.two_pow_pos _))
        rw [← e, Nat.add_mul, Nat.one_mul] at this; exact this
      omega
  · rename_i h
    unfold nat2
    rw [shl_toNat]
    have e : 2 ^ s.toNat = 2 ^ 64 * 2 ^ (s.toNat % 64) := pow_split (by omega)
    have e2 : (x.toNat + 2 ^ 64 * y.toNat) * 2 ^ s.toNat = 2 ^ 64 * (x.toNat * 2 ^ (s.toNat % 64)) + 2 ^ 128 * (y.toNat * 2 ^ (s.toNat % 64)) := by
      rw [e, Nat.add_mul, show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]
      congr 1 <;> ac_rfl
    rw [e2, show (0 : UInt64).toNat = 0 from rfl]
    omega

end Trjitt.Decompile.Udiv128
