-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Sim
import Trjitt.Decompile.Udiv128Math

/-!
# One symbolic instruction is one instruction
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf MemFrame Summary

variable {ρ : Nat → UInt64} {F : Facts}

/-! ## What the facts say of zeros and leading zeros -/

theorem isZero_sound (h : Holds ρ F) {a : T} {b : Bool} (hz : isZero F a = some b) : decide (a.den ρ = 0) = b := by
  unfold isZero at hz
  split at hz
  · rename_i he; subst he; cases hz; rfl
  · split at hz
    · rename_i ha; cases hz
      obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp ha
      have hh := h f hf
      split at hm
      · rename_i x y _ _ _ _ _
        rw [eqz_den, decide_eq_true_eq] at hh
        have hh : x.den ρ ||| y.den ρ = 0 := hh
        have := congrArg UInt64.toNat hh
        rw [UInt64.toNat_or] at this
        have h2 := Nat.or_eq_zero_iff.mp this
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
        rw [decide_eq_true_eq]
        rcases hm with rfl | rfl
        · exact UInt64.toNat_inj.mp h2.1
        · exact UInt64.toNat_inj.mp h2.2
      · cases hm
    · exact look_eqz h hz

theorem lz_hi {lo hi : UInt64} (hn : hi ≠ 0) : Lz (clzF hi).toNat (nat2 lo hi) := by
  obtain ⟨-, a, b⟩ := clzF_spec hi
  obtain ⟨b, c⟩ := b hn
  have hl := lo.toNat_lt
  have hp : hi.toNat ≠ 0 := fun h => hn (UInt64.toNat_inj.mp h)
  unfold nat2
  refine ⟨fun h => by omega, fun _ => ⟨by omega, ?_, ?_⟩⟩
  · rw [show 127 - (clzF hi).toNat = 64 + (63 - (clzF hi).toNat) by omega, Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ 64) c
    omega
  · rw [show 128 - (clzF hi).toNat = 64 + (64 - (clzF hi).toNat) by omega, Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ 64) (Nat.succ_le_of_lt a)
    rw [Nat.succ_eq_add_one, Nat.mul_add] at this
    omega

theorem lz_lo (lo : UInt64) : Lz ((clzF lo).toNat + 64) (nat2 lo 0) := by
  obtain ⟨-, a, b⟩ := clzF_spec lo
  have e : nat2 lo 0 = lo.toNat := by unfold nat2; simp
  rw [e]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : lo = 0 := UInt64.toNat_inj.mp h
    subst this; rw [clzF_zero]; rfl
  · obtain ⟨b, c⟩ := b fun h0 => h (by rw [h0]; rfl)
    refine ⟨by omega, ?_, ?_⟩
    · rw [show 127 - ((clzF lo).toNat + 64) = 63 - (clzF lo).toNat by omega]; exact c
    · rw [show 128 - ((clzF lo).toNat + 64) = 64 - (clzF lo).toNat by omega]; exact a

theorem lzT_sound (h : Holds ρ F) {lo hi L : T} (hl : lzT F lo hi = some L) : Lz (L.den ρ).toNat (nat2 (lo.den ρ) (hi.den ρ)) := by
  unfold lzT at hl
  split at hl
  · rename_i hz
    have hz := of_decide_eq_true (isZero_sound h hz)
    cases hl
    rw [hz]
    split
    · rename_i hy
      rw [of_decide_eq_true (isZero_sound h hy)]
      exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
    · rw [den_mkAdd]
      have : ((clzF (lo.den ρ)) + 64).toNat = (clzF (lo.den ρ)).toNat + 64 := by
        have := (clzF_spec (lo.den ρ)).1
        rw [UInt64.toNat_add, show (64 : UInt64).toNat = 64 from rfl]; omega
      show Lz ((clzF (lo.den ρ)) + 64).toNat _
      rw [this]; exact lz_lo _
  · rename_i hz
    cases hl
    exact lz_hi (of_decide_eq_false (isZero_sound h hz))
  · cases hl

theorem ltu_one (h : Holds ρ F) {a b : T} (hl : mkLtu F a b = .k 1) : (a.den ρ).toNat < (b.den ρ).toNat := by
  have := den_mkLtu h a b
  rw [hl] at this
  by_cases hc : a.den ρ < b.den ρ
  · exact UInt64.lt_iff_toNat_lt.mp hc
  · rw [decide_eq_false hc] at this; exact absurd this (by decide : (1 : UInt64) ≠ 0)

theorem ltu_zero (h : Holds ρ F) {a b : T} (hl : mkLtu F a b = .k 0) : (b.den ρ).toNat ≤ (a.den ρ).toNat := by
  have := den_mkLtu h a b
  rw [hl] at this
  by_cases hc : a.den ρ < b.den ρ
  · rw [decide_eq_true hc] at this; exact absurd this (by decide : (0 : UInt64) ≠ 1)
  · exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hc)

theorem eqz_zero (h : Holds ρ F) {a : T} (hl : mkEqz F a = .k 0) : a.den ρ ≠ 0 := by
  have := den_mkEqz h a
  rw [hl] at this
  intro hc
  rw [decide_eq_true hc] at this; exact absurd this (by decide : (0 : UInt64) ≠ 1)

theorem eqz_one (h : Holds ρ F) {a : T} (hl : mkEqz F a = .k 1) : a.den ρ = 0 := by
  have := den_mkEqz h a
  rw [hl] at this
  apply Decidable.byContradiction
  intro hc
  rw [decide_eq_false hc] at this; exact absurd this (by decide : (1 : UInt64) ≠ 0)

theorem sub_le_toNat {a b : UInt64} {n : Nat} (ha : a.toNat = n) (h : b.toNat ≤ n) : (a - b).toNat = n - b.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), ha]

theorem close_sound (h : Holds ρ F) {Lu Ld : T} (hc : close F Lu Ld = true) :
    (Lu.den ρ).toNat < (Ld.den ρ).toNat ∧ (Ld.den ρ).toNat < (Lu.den ρ).toNat + 32 ∧ (Lu.den ρ).toNat ≤ 63 := by
  unfold close at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have h1 := ltu_one h h1
  have h2 := Nat.le_trans (UB_sound h Lu) h2
  refine ⟨h1, ?_, h2⟩
  rcases h3 with h3 | ⟨h3, h4⟩
  · have := Nat.lt_of_le_of_lt (UB_sound h (mkSub Ld Lu)) h3
    rw [den_mkSub, sub_le_toNat rfl (Nat.le_of_lt h1)] at this
    omega
  · have h3 := ltu_one h h3
    have h4 := Nat.le_trans (UB_sound h Ld) h4
    rw [den_mkSub, den_mkSub] at h3
    simp only [T.den] at h3
    rw [sub_le_toNat (n := 64) rfl (by omega), sub_le_toNat (n := 96) rfl (by omega)] at h3
    omega

/-- The divisor is not zero, if the function divides. -/
def Good (div : Bool) (ρ : Nat → UInt64) : Prop := div = true → nat2 (ρ 4) (ρ 5) ≠ 0

theorem nonzero_sound {div : Bool} (hg : Good div ρ) (h : Holds ρ F) {a : T} (hn : nonzero div F a = true) : a.den ρ ≠ 0 := by
  unfold nonzero at hn
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hn
  rcases hn with hn | ⟨hd, hn⟩
  · exact eqz_zero h hn
  have hg := hg hd
  rcases hn with (⟨rfl, hn⟩ | rfl) | hn
  · have : ρ 5 = 0 := of_decide_eq_true (isZero_sound h hn)
    intro h0
    have h0 : ρ 4 = 0 := h0
    rw [this, h0] at hg; exact hg rfl
  · rw [den_comm (f := .or) (fun x y => UInt64.or_comm x y)]
    intro h0
    have h0 : ρ 4 ||| ρ 5 = 0 := h0
    have := congrArg UInt64.toNat h0
    rw [UInt64.toNat_or] at this
    have h2 := Nat.or_eq_zero_iff.mp this
    apply hg; unfold nat2; rw [h2.1, h2.2]
  · split at hn
    · rename_i x y s _ Ld hL
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
      obtain ⟨⟨rfl, rfl⟩, hc⟩ := hn
      have hz := lzT_sound h hL
      obtain ⟨c1, c2, c3⟩ := close_sound h hc
      rw [den_mkSub] at c1 c2 c3
      simp only [T.den] at c1 c2 c3
      have hs : (s.den ρ).toNat = 64 - (64 - s.den ρ).toNat := by
        have := (s.den ρ).toNat_lt
        rw [UInt64.toNat_sub, show (64 : UInt64).toNat = 64 from rfl] at c3 ⊢
        omega
      intro h0
      have h0 : Fn.shrLo.eval (ρ 4) (ρ 5) (s.den ρ) 0 = 0 := h0
      have h0 := congrArg UInt64.toNat h0
      rw [shrLo_toNat _ _ _ (by omega)] at h0
      obtain ⟨b1, b2⟩ := div_bounds hz (s := (s.den ρ).toNat) (by omega) (by omega)
      have b1 := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) b1
      have b2 := Nat.lt_of_lt_of_le b2 (Nat.pow_le_pow_right (by decide) (show _ ≤ 64 by omega))
      simp only [T.den] at b1 b2
      rw [Nat.mod_eq_of_lt b2] at h0
      have : (0 : UInt64).toNat = 0 := rfl
      omega
    · cases hn

/-! ## Arithmetic and conditions -/

theorem is_true (b : Bool) : (b == true) = b := by cases b <;> rfl
theorem is_false (b : Bool) : (b == false) = !b := by cases b <;> rfl


theorem aluT_sound {div : Bool} (hg : Good div ρ) (h : Holds ρ F) {ver : Version} {imm : Bool} {op : AluOp} {a b t : T}
    (hi : imm = true → ¬(op = .sub ∧ ver.swapSubImm = true ∨ (op = .div ∨ op = .mod) ∧ ver.enablePqr = true))
    (ht : aluT div F op a b = some t) : evalAlu64 ver op imm (a.den ρ) (b.den ρ) = some (t.den ρ) := by
  replace ht : aluT0 div F op a b = some t := (Option.filter_eq_some_iff.mp ht).1
  have flagF : ∀ {x : Bool}, ((op = .div ∨ op = .mod) → x = ver.enablePqr) → (op = .div ∨ op = .mod) → (imm && x) = false := by
    intro x hx ho
    cases imm
    · rfl
    · have := hi rfl
      cases hv : ver.enablePqr
      · rw [hx ho, hv]; rfl
      · exact absurd (Or.inr ⟨ho, hv⟩) this
  cases op <;> simp only [aluT0] at ht
  case add => cases ht; simp only [evalAlu64, den_mkAdd]
  case sub =>
    cases ht
    have : (imm && ver.swapSubImm) = false := by
      cases imm
      · rfl
      · cases hv : ver.swapSubImm
        · rfl
        · exact absurd (Or.inl ⟨rfl, hv⟩) (hi rfl)
    simp only [evalAlu64, den_mkSub, this, Bool.false_eq_true, ↓reduceIte]
  case mul => cases ht; simp only [evalAlu64, den_mkMul]
  case div =>
    split at ht
    · rename_i hn; cases ht
      have hz := nonzero_sound hg h hn
      simp only [evalAlu64, flagF (fun _ => rfl) (.inl rfl), Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hz, den_mkDiv]
    · cases ht
  case mod =>
    split at ht
    · rename_i hn; cases ht
      have hz := nonzero_sound hg h hn
      simp only [evalAlu64, flagF (fun _ => rfl) (.inr rfl), Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hz, den_mkMod]
    · cases ht
  case or => cases ht; simp only [evalAlu64, den_mkOr h]
  case and => cases ht; simp only [evalAlu64, den_mkAnd h]
  case lsh => cases ht; simp only [evalAlu64, den_mkShl]
  case rsh => cases ht; simp only [evalAlu64, den_mkShr h]
  case neg => cases ht; simp only [evalAlu64, den_mkNeg]
  case xor => cases ht; simp only [evalAlu64, den_mkXor]
  case mov => cases ht; rfl
  case arsh => simp only [evalAlu64, mkSar_den h ht]
  all_goals cases ht

theorem condT_sound {div : Bool} (hg : Good div ρ) (h : Holds ρ F) {c : JmpCond} {a b t : T} {pol : Bool}
    (ht : condT div F c a b = some (t, pol)) : evalJcc64 c (a.den ρ) (b.den ρ) = ((t.den ρ != 0) == pol) := by
  have zero : ∀ x : T, ((if nonzero div F x then T.k 0 else mkEqz F x).den ρ != 0) = decide (x.den ρ = 0) := by
    intro x
    split
    · rename_i hn; rw [decide_eq_false (nonzero_sound hg h hn)]; rfl
    · rw [den_mkEqz h, bit_ne]
  have subz : ∀ x y : UInt64, x - y = 0 ↔ x = y := fun x y => by constructor <;> intro h <;> grind
  unfold condT at ht
  dsimp only at ht
  split at ht <;> first | cases ht | skip
  · rw [zero, den_mkSub]; simp only [evalJcc64, subz, is_true]; rfl
  · rw [zero, den_mkSub]; simp only [evalJcc64, subz, is_false]
    rw [bne, Bool.beq_eq_decide_eq]
  · rw [den_mkLtu h, bit_ne]; simp only [evalJcc64, is_true]
  · rw [den_mkLtu h, bit_ne]; simp only [evalJcc64, is_false, ← decide_not, UInt64.not_lt, ge_iff_le]
  · rw [den_mkLtu h, bit_ne]; simp only [evalJcc64, is_true, gt_iff_lt]
  · rw [den_mkLtu h, bit_ne]; simp only [evalJcc64, is_false, ← decide_not, UInt64.not_lt]
  · rw [zero, den_mkAnd h]; simp only [evalJcc64, is_false]
    rw [bne, Bool.beq_eq_decide_eq]

end Trjitt.Decompile.Udiv128
