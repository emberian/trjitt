-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Term

/-!
# The constructors mean what they say

Every constructor of `Udiv128Term` gives a term with the value its name promises, wherever the facts hold.
The bit count that stands for "leading zeros" is proved to count them (`clzF_spec`).
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf

variable {ρ : Nat → UInt64}

/-! ## Linear combinations -/

theorem den_addK (z : UInt64) (t : T) : (addK z t).den ρ = t.den ρ + z := by
  induction t with
  | add c a r _ ih => simp only [addK, T.den, ih]; grind
  | k y => rfl
  | var i => simp only [addK, T.den]; grind
  | app f a b c d => simp only [addK, T.den]; grind

theorem den_insertL (c : UInt64) (a t : T) : (insertL c a t).den ρ = c * a.den ρ + t.den ρ := by
  induction t with
  | add c' a' r _ ih =>
    simp only [insertL]
    split
    · rename_i h; subst h
      split
      · simp only [T.den]; grind
      · simp only [T.den]; grind
    · split
      · rfl
      · simp only [T.den, ih]; grind
  | k y => rfl
  | var i => rfl
  | app f a b c d => rfl

theorem den_addL (a t : T) : (addL a t).den ρ = a.den ρ + t.den ρ := by
  induction a with
  | add c x r _ ih => simp only [addL, den_insertL, ih, T.den]; grind
  | k y => simp only [addL, den_addK, T.den]; grind
  | var i => simp only [addL, den_insertL, T.den]; grind
  | app f a b c d => simp only [addL, den_insertL, T.den]; grind

theorem den_toL (t : T) : (toL t).den ρ = t.den ρ := by
  cases t <;> simp only [toL, T.den] <;> grind

theorem den_ofL (t : T) : (ofL t).den ρ = t.den ρ := by
  unfold ofL
  split
  · split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h; simp only [T.den]; grind
    · rfl
  · rfl

theorem den_scaleL (m : UInt64) (t : T) : (scaleL m t).den ρ = m * t.den ρ := by
  induction t with
  | add c a r _ ih =>
    simp only [scaleL]
    split
    · simp only [ih, T.den]; grind
    · simp only [ih, T.den]; grind
  | k y => rfl
  | var i => simp only [scaleL]; split <;> simp only [T.den] <;> grind
  | app f a b c d => simp only [scaleL]; split <;> simp only [T.den] <;> grind

theorem popStep_den {a b t : T} (h : popStep a b = some t) : t.den ρ = a.den ρ - b.den ρ := by
  unfold popStep at h
  split at h
  · split at h
    · rename_i hh; obtain ⟨rfl, rfl, rfl⟩ := hh; cases h; rfl
    · cases h
  · cases h

theorem popStep2_den {a b t : T} (h : popStep2 a b = some t) : t.den ρ = a.den ρ + b.den ρ := by
  unfold popStep2 at h
  split at h
  · split at h
    · rename_i hh; obtain ⟨rfl, rfl, rfl, rfl⟩ := hh; cases h; rfl
    · cases h
  · cases h

theorem den_popSum (t : T) : (popSum t).den ρ = t.den ρ := by
  unfold popSum
  split
  · rename_i c a c' b z
    dsimp only
    split
    · rename_i hz; subst hz
      split
      · rename_i h; obtain ⟨rfl, rfl⟩ := h
        cases hp : popStep a b with
        | none => rfl
        | some t => simp only [Option.getD_some, popStep_den hp, T.den]; grind
      · split
        · rename_i h; obtain ⟨rfl, rfl⟩ := h
          cases hp : popStep b a with
          | none => rfl
          | some t => simp only [Option.getD_some, popStep_den hp, T.den]; grind
        · split
          · rename_i h; obtain ⟨rfl, rfl⟩ := h
            cases hp : popStep2 a b with
            | some t => simp only [Option.orElse_some, Option.getD_some, popStep2_den hp, T.den]; grind
            | none =>
              cases hq : popStep2 b a with
              | none => rfl
              | some t => simp only [Option.orElse_none, Option.getD_some, popStep2_den hq, T.den]; grind
          · rfl
    · rfl
  · rfl

theorem den_mkAdd (a b : T) : (mkAdd a b).den ρ = a.den ρ + b.den ρ := by
  rw [mkAdd, den_popSum, den_ofL, den_addL, den_toL]

theorem den_mkScale (m : UInt64) (a : T) : (mkScale m a).den ρ = m * a.den ρ := by
  rw [mkScale, den_ofL, den_scaleL]

theorem den_mkSub (a b : T) : (mkSub a b).den ρ = a.den ρ - b.den ρ := by
  rw [mkSub, den_mkAdd, den_scaleL]; grind

theorem den_mkNeg (a : T) : (mkNeg a).den ρ = 0 - a.den ρ := by
  rw [mkNeg, den_mkScale]; grind

theorem den_dropL (t : T) : (dropL t).den ρ = t.den ρ - constL t := by
  rw [dropL, den_ofL, den_addK, den_toL]; grind

theorem half_step {h c a r s : UInt64} (hc : 4294967296 * h = c) (hr : 4294967296 * r = s) :
    4294967296 * (h * a + r) = c * a + s := by subst hc hr; grind

theorem den_div32L {t b : T} (h : div32L t = some b) : 4294967296 * b.den ρ = t.den ρ := by
  induction t generalizing b with
  | add c a r _ ih =>
    simp only [div32L] at h
    split at h
    · rename_i hc
      cases hr : div32L r with
      | none => rw [hr] at h; cases h
      | some r' =>
        rw [hr] at h; cases h
        exact half_step hc (ih hr)
    · cases h
  | k z =>
    simp only [div32L] at h
    split at h
    · rename_i hc; cases h; exact hc
    · cases h
  | var i => cases h
  | app f a b c d => cases h

theorem den_div32 {t b : T} (h : div32 t = some b) : 4294967296 * b.den ρ = t.den ρ := by
  unfold div32 at h
  cases hr : div32L t with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; cases h; rw [den_ofL]; exact den_div32L hr

/-! ## Leading zeros -/

theorem smearF_testBit (x : UInt64) (j : Nat) (hj : j ≤ 6) (i : Nat) :
    (smearF j x).toNat.testBit i = decide (∃ d, d < 2 ^ j ∧ x.toNat.testBit (i + d) = true) := by
  induction j generalizing i with
  | zero =>
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨fun h => ⟨0, by omega, h⟩, fun ⟨d, hd, h⟩ => by
      have : d = 0 := by omega
      subst this; exact h⟩
  | succ j ih =>
    have hs : ((UInt64.ofNat (2 ^ j) &&& 63).toNat) % 64 = 2 ^ j := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [smearF, UInt64.toNat_or, UInt64.toNat_shiftRight, hs, Nat.testBit_or, Nat.testBit_shiftRight,
      ih (by omega), ih (by omega), Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by omega]
    constructor
    · rintro (⟨d, hd, h⟩ | ⟨d, hd, h⟩)
      · exact ⟨d, by omega, h⟩
      · exact ⟨2 ^ j + d, by omega, by rw [show i + (2 ^ j + d) = 2 ^ j + i + d by omega]; exact h⟩
    · rintro ⟨d, hd, h⟩
      by_cases hl : d < 2 ^ j
      · exact .inl ⟨d, hl, h⟩
      · exact .inr ⟨d - 2 ^ j, by omega, by rw [show 2 ^ j + i + (d - 2 ^ j) = i + d by omega]; exact h⟩

theorem smear6 {x : UInt64} {w : Nat} (lo : 2 ^ w ≤ x.toNat) (hi : x.toNat < 2 ^ (w + 1)) :
    smearF 6 x = UInt64.ofNat (2 ^ (w + 1) - 1) := by
  have hw : w < 64 := by
    have := x.toNat_lt
    exact (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt lo this)
  have hlt : 2 ^ (w + 1) - 1 < 2 ^ 64 := by
    have : 2 ^ (w + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat_of_lt' hlt]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [smearF_testBit x 6 (by omega), Nat.testBit_two_pow_sub_one, decide_eq_decide]
  constructor
  · rintro ⟨d, hd, h⟩
    have := Nat.ge_two_pow_of_testBit h
    have := (Nat.pow_lt_pow_iff_right (a := 2) (by decide)).mp (Nat.lt_of_le_of_lt this hi)
    omega
  · intro h
    refine ⟨w - i, by omega, ?_⟩
    rw [show i + (w - i) = w by omega]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
      Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]

theorem clz_table : ∀ b : Fin 65, (m4 * pop3F (pop2F (pop1F (UInt64.ofNat (2 ^ b.val - 1) ^^^ 0xFFFFFFFFFFFFFFFF)))) >>> (56 &&& 63) =
    UInt64.ofNat (64 - b.val) := by decide +kernel

theorem smear0 (j : Nat) : smearF j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [smearF, ih]; simp

theorem clzF_zero : clzF 0 = 64 := by
  rw [clzF, smear0]; exact clz_table ⟨0, by decide⟩

theorem clzF_val {x : UInt64} {w : Nat} (lo : 2 ^ w ≤ x.toNat) (hi : x.toNat < 2 ^ (w + 1)) :
    (clzF x).toNat = 63 - w := by
  have hw : w < 64 := (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt lo x.toNat_lt)
  rw [clzF, smear6 lo hi, clz_table ⟨w + 1, by omega⟩]
  show (UInt64.ofNat (64 - (w + 1))).toNat = _
  rw [UInt64.toNat_ofNat_of_lt' (show 64 - (w + 1) < 2 ^ 64 by omega)]
  omega

/-- `clzF` counts the leading zeros. -/
theorem clzF_spec (x : UInt64) : (clzF x).toNat ≤ 64 ∧ x.toNat < 2 ^ (64 - (clzF x).toNat) ∧
    (x ≠ 0 → (clzF x).toNat ≤ 63 ∧ 2 ^ (63 - (clzF x).toNat) ≤ x.toNat) := by
  by_cases h : x = 0
  · subst h; rw [clzF_zero]; exact ⟨by decide, by decide, fun h => absurd rfl h⟩
  · have hn : x.toNat ≠ 0 := fun h' => h (UInt64.toNat_inj.mp h')
    have lo := Nat.log2_self_le hn
    have hi : x.toNat < 2 ^ (x.toNat.log2 + 1) := Nat.lt_log2_self
    have hw : x.toNat.log2 < 64 := (Nat.pow_lt_pow_iff_right (by decide)).mp (Nat.lt_of_le_of_lt lo x.toNat_lt)
    have hv := clzF_val lo hi
    rw [hv]
    exact ⟨by omega, by rw [show 64 - (63 - x.toNat.log2) = x.toNat.log2 + 1 by omega]; exact hi,
      fun _ => ⟨by omega, by rw [show 63 - (63 - x.toNat.log2) = x.toNat.log2 by omega]; exact lo⟩⟩

/-! ## Facts and bounds -/

def Holds (ρ : Nat → UInt64) (F : Facts) : Prop := ∀ f ∈ F, (f.1.den ρ != 0) = f.2

theorem Holds.cons {F : Facts} {c : T} {b : Bool} (h : Holds ρ F) (hc : (c.den ρ != 0) = b) : Holds ρ ((c, b) :: F) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hc
  · exact h f hf

theorem look_sound {F : Facts} (h : Holds ρ F) {c : T} {b : Bool} (hl : look F c = some b) : (c.den ρ != 0) = b := by
  unfold look at hl
  cases hf : F.find? fun f => decide (f.1 = c) with
  | none => rw [hf] at hl; cases hl
  | some f =>
    rw [hf] at hl; cases hl
    have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    subst this
    exact h f (List.mem_of_find?_eq_some hf)

theorem ltu_den (a b c d : T) : ((T.app .ltu a b c d).den ρ != 0) = decide (a.den ρ < b.den ρ) := by
  simp only [T.den, Fn.eval]; split <;> simp [*]

theorem eqz_den (a b c d : T) : ((T.app .eqz a b c d).den ρ != 0) = decide (a.den ρ = 0) := by
  simp only [T.den, Fn.eval]; split <;> simp [*]

theorem foldl_min {α : Type} {n : Nat} (g : α → Nat) (l : List α) : ∀ m, n ≤ m → (∀ x ∈ l, n ≤ g x) → n ≤ l.foldl (fun m x => min m (g x)) m := by
  induction l with
  | nil => intro m h _; exact h
  | cons a l ih =>
    intro m h hg
    exact ih _ (Nat.le_min.mpr ⟨h, hg a List.mem_cons_self⟩) fun x hx => hg x (List.mem_cons_of_mem _ hx)

theorem foldl_max {α : Type} {n : Nat} (g : α → Nat) (l : List α) : ∀ m, m ≤ n → (∀ x ∈ l, g x ≤ n) → l.foldl (fun m x => max m (g x)) m ≤ n := by
  induction l with
  | nil => intro m h _; exact h
  | cons a l ih =>
    intro m h hg
    exact ih _ (Nat.max_le.mpr ⟨h, hg a List.mem_cons_self⟩) fun x hx => hg x (List.mem_cons_of_mem _ hx)

theorem le_max64 (x : UInt64) : x.toNat ≤ 2 ^ 64 - 1 := by have := x.toNat_lt; omega

theorem ubFact_sound {F : Facts} (h : Holds ρ F) (t : T) : ∀ f ∈ F, (t.den ρ).toNat ≤ ubFact t f := by
  intro f hf
  have hh := h f hf
  have hm := le_max64 (t.den ρ)
  unfold ubFact
  split
  · split
    · rename_i a c _ _ he; subst he
      simp only [ltu_den] at hh
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, T.den] at hh
      omega
    · exact hm
  · split
    · rename_i he; subst he
      simp only [ltu_den] at hh
      simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, T.den] at hh
      omega
    · exact hm
  · split
    · rename_i c a _ _ _ _ _ he; obtain ⟨rfl, hc⟩ := he
      simp only [ltu_den, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at hh
      simp only [T.den, Fn.eval] at hh
      have hs := (clzF_spec (a.den ρ)).2.1
      have hp : 2 ^ (64 - (clzF (a.den ρ)).toNat) ≤ 2 ^ (63 - c.toNat) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · exact hm
  · split
    · rename_i a _ _ _ he; subst he
      simp only [eqz_den, decide_eq_false_iff_not] at hh
      exact ((clzF_spec (a.den ρ)).2.2 hh).1
    · exact hm
  · exact hm

theorem ubFacts_sound {F : Facts} (h : Holds ρ F) (t : T) : (t.den ρ).toNat ≤ ubFacts F t :=
  foldl_min _ _ _ (le_max64 _) (ubFact_sound h t)

theorem lbFact_sound {F : Facts} (h : Holds ρ F) (t : T) : ∀ f ∈ F, lbFact t f ≤ (t.den ρ).toNat := by
  intro f hf
  have hh := h f hf
  unfold lbFact
  split
  · split
    · rename_i he; subst he
      simp only [ltu_den] at hh
      simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, T.den] at hh
      omega
    · omega
  · split
    · rename_i he; subst he
      simp only [ltu_den] at hh
      simp only [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, T.den] at hh
      omega
    · omega
  · omega

theorem lbFacts_sound {F : Facts} (h : Holds ρ F) (t : T) : lbFacts F t ≤ (t.den ρ).toNat :=
  foldl_max _ _ _ (Nat.zero_le _) (lbFact_sound h t)

theorem sgn_mod (c : UInt64) : ∃ z : Int, (c.toNat : Int) = sgn c + 2 ^ 64 * z := by
  unfold sgn
  split
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

/-- The value before it wraps lies in the interval. -/
def In (i : Int × Int) (x : UInt64) : Prop := ∃ l z : Int, i.1 ≤ l ∧ l ≤ i.2 ∧ (x.toNat : Int) = l + 2 ^ 64 * z

theorem In.exact {i : Int × Int} {x : UInt64} (h : In i x) (h0 : 0 ≤ i.1) (h1 : i.2 < 2 ^ 64) :
    i.1 ≤ x.toNat ∧ (x.toNat : Int) ≤ i.2 := by
  obtain ⟨l, z, a, b, e⟩ := h
  have := x.toNat_lt
  have : z = 0 := by omega
  subst this; omega

theorem top_sound {i : Int × Int} {x : UInt64} (h : In i x) : x.toNat ≤ top i := by
  unfold top
  split
  · rename_i hh; have := h.exact hh.1 hh.2; omega
  · exact le_max64 x

theorem mul_step (c a r : UInt64) (lc la lr zc za zr : Int) (hc : (c.toNat : Int) = lc + 2 ^ 64 * zc)
    (ha : (a.toNat : Int) = la + 2 ^ 64 * za) (hr : (r.toNat : Int) = lr + 2 ^ 64 * zr) :
    ∃ z : Int, ((c * a + r).toNat : Int) = lc * la + lr + 2 ^ 64 * z := by
  rw [UInt64.toNat_add, UInt64.toNat_mul]
  have e : ((c.toNat * a.toNat % 2 ^ 64 + r.toNat) % 2 ^ 64 : Nat) = (c.toNat * a.toNat + r.toNat) % 2 ^ 64 := by omega
  rw [e]
  refine ⟨lc * za + zc * la + 2 ^ 64 * (zc * za) + zr - ((c.toNat * a.toNat + r.toNat) / 2 ^ 64 : Nat), ?_⟩
  have h1 : ((c.toNat * a.toNat + r.toNat : Nat) : Int) = (lc + 2 ^ 64 * zc) * (la + 2 ^ 64 * za) + (lr + 2 ^ 64 * zr) := by
    rw [Int.natCast_add, Int.natCast_mul, hc, ha, hr]
  have h2 : (lc + 2 ^ 64 * zc) * (la + 2 ^ 64 * za) = lc * la + 2 ^ 64 * (lc * za + zc * la + 2 ^ 64 * (zc * za)) := by grind
  rw [h2] at h1
  omega

theorem iv_sound {F : Facts} (h : Holds ρ F) (t : T) : In (iv F t) (t.den ρ) := by
  induction t with
  | k c => obtain ⟨z, hz⟩ := sgn_mod c; exact ⟨sgn c, z, Int.le_refl _, Int.le_refl _, hz⟩
  | var i =>
    refine ⟨((T.var i).den ρ).toNat, 0, ?_, ?_, by omega⟩
    · exact Int.ofNat_le.mpr (lbFacts_sound h _)
    · exact Int.ofNat_le.mpr (ubFacts_sound h _)
  | add c a r iha ihr =>
    obtain ⟨la, za, a1, a2, a3⟩ := iha
    obtain ⟨lr, zr, r1, r2, r3⟩ := ihr
    obtain ⟨zc, hc⟩ := sgn_mod c
    obtain ⟨z, hz⟩ := mul_step c (a.den ρ) (r.den ρ) _ _ _ _ _ _ hc a3 r3
    simp only [iv]
    split
    · rename_i hs
      have m1 := Int.mul_le_mul_of_nonneg_left a1 hs
      have m2 := Int.mul_le_mul_of_nonneg_left a2 hs
      exact ⟨sgn c * la + lr, z, by dsimp only; omega, by dsimp only; omega, hz⟩
    · rename_i hs
      have m1 := Int.mul_le_mul_of_nonpos_left (a := sgn c) (by omega) a1
      have m2 := Int.mul_le_mul_of_nonpos_left (a := sgn c) (by omega) a2
      exact ⟨sgn c * la + lr, z, by dsimp only; omega, by dsimp only; omega, hz⟩
  | app f a b c d iha _ _ _ =>
    refine ⟨((T.app f a b c d).den ρ).toNat, 0, Int.ofNat_le.mpr (lbFacts_sound h _), ?_, by omega⟩
    refine Int.ofNat_le.mpr (Nat.le_min.mpr ⟨ubFacts_sound h _, ?_⟩)
    have hu := top_sound iha
    split
    · exact (clzF_spec _).1
    · have : ((T.app Fn.low32 a b c d).den ρ).toNat = (a.den ρ).toNat % 2 ^ 32 := by
        simp only [T.den, Fn.eval, UInt64.toNat_and]
        exact Nat.and_two_pow_sub_one_eq_mod _ 32
      rw [this]; omega
    · simp only [T.den, Fn.eval]; split <;> decide
    · simp only [T.den, Fn.eval]; split <;> decide
    · simp only [T.den, Fn.eval, UInt64.toNat_div]
      exact Nat.le_trans (Nat.div_le_self _ _) hu
    · rename_i s
      simp only [T.den, Fn.eval, UInt64.toNat_shiftRight, UInt64.toNat_and, Nat.shiftRight_eq_div_pow]
      rw [show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 6 ≤ 64))]
      exact Nat.div_le_div_right hu
    · simp only [T.den, Fn.eval, UInt64.toNat_and]; exact Nat.and_le_right
    · exact le_max64 _

theorem ub_sound {F : Facts} (h : Holds ρ F) (t : T) : (t.den ρ).toNat ≤ ub F t := by
  cases t with
  | k c => exact Nat.le_refl _
  | _ => exact top_sound (iv_sound h _)

theorem lb_sound {F : Facts} (h : Holds ρ F) (t : T) : lb F t ≤ (t.den ρ).toNat := by
  have key : ∀ t : T, (if 0 ≤ (iv F t).1 ∧ (iv F t).2 < 2 ^ 64 then (iv F t).1.toNat else 0) ≤ (t.den ρ).toNat := by
    intro t
    split
    · rename_i hh; have := (iv_sound h t).exact hh.1 hh.2; omega
    · omega
  cases t with
  | k c => exact Nat.le_refl _
  | _ => exact key _

theorem UB_sound {F : Facts} (h : Holds ρ F) (t : T) : (t.den ρ).toNat ≤ UB F t := by
  refine foldl_min _ _ _ (ub_sound h t) fun f hf => Nat.le_min.mpr ⟨ubFact_sound h t f hf, ?_⟩
  have hh := h f hf
  unfold ubDiff
  split
  · split
    · rename_i a b _ _ he; subst he
      simp only [ltu_den, decide_eq_true_eq] at hh
      rw [den_mkSub, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hh)]
      exact Nat.le_trans (Nat.sub_le _ _) (ub_sound h b)
    · exact le_max64 _
  · split
    · rename_i a b _ _ he; subst he
      simp only [ltu_den, decide_eq_false_iff_not, UInt64.not_lt] at hh
      rw [den_mkSub, UInt64.toNat_sub_of_le _ _ hh]
      exact Nat.le_trans (Nat.sub_le _ _) (ub_sound h a)
    · exact le_max64 _
  · exact le_max64 _

theorem LB_sound {F : Facts} (h : Holds ρ F) (t : T) : LB F t ≤ (t.den ρ).toNat := by
  refine foldl_max _ _ _ (lb_sound h t) fun f hf => Nat.max_le.mpr ⟨lbFact_sound h t f hf, ?_⟩
  have hh := h f hf
  unfold lbDiff
  split
  · split
    · rename_i a b _ _ he; subst he
      simp only [ltu_den, decide_eq_true_eq] at hh
      have hl := UInt64.lt_iff_toNat_lt.mp hh
      rw [den_mkSub, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hh)]
      omega
    · omega
  · omega

end Trjitt.Decompile.Udiv128
