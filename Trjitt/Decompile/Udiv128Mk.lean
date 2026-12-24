-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Den

/-!
# The constructors that use facts mean what they say
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf

variable {ρ : Nat → UInt64} {F : Facts}

/-! ## Words -/

theorem low_toNat (a : UInt64) : (a &&& 0xFFFFFFFF).toNat = a.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32

theorem and63_toNat (a : UInt64) : (a &&& 63).toNat = a.toNat % 64 := by
  rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6

theorem and63_mod (a : UInt64) : (a &&& 63).toNat % 64 = a.toNat % 64 := by rw [and63_toNat]; omega

theorem shr_toNat (a s : UInt64) : (a >>> (s &&& 63)).toNat = a.toNat / 2 ^ (s.toNat % 64) := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, and63_mod]

theorem shl_toNat (a s : UInt64) : (a <<< (s &&& 63)).toNat = a.toNat * 2 ^ (s.toNat % 64) % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, and63_mod]

theorem shl_eq_mul (a c : UInt64) : a <<< (c &&& 63) = (1 <<< (c &&& 63)) * a := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, shl_toNat, shl_toNat, show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul,
    Nat.mod_mul_mod, Nat.mul_comm]

theorem shr32_mul (b : UInt64) : (4294967296 * b) >>> (32 &&& 63) = b &&& 0xFFFFFFFF := by
  apply UInt64.toNat_inj.mp
  rw [low_toNat, shr_toNat, UInt64.toNat_mul]
  simp only [show (4294967296 : UInt64).toNat = 2 ^ 32 from rfl, show (32 : UInt64).toNat % 64 = 32 from rfl]
  omega

theorem low_id {a : UInt64} (h : a.toNat < 2 ^ 32) : a &&& 0xFFFFFFFF = a := by
  apply UInt64.toNat_inj.mp; rw [low_toNat]; omega

theorem sar32_id {b : UInt64} (h : b.toNat < 2 ^ 31) : arsh64 (4294967296 * b) 32 = b := by
  have e : (4294967296 * b).toNat = 2 ^ 32 * b.toNat := by
    rw [UInt64.toNat_mul, show (4294967296 : UInt64).toNat = 2 ^ 32 from rfl]; omega
  have z : (4294967296 * b) &&& 0x8000000000000000 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : 63 = i
    · subst hi; rw [Nat.testBit_lt_two_pow (show (4294967296 * b).toNat < 2 ^ 63 by omega)]; rfl
    · simp [hi]
  unfold arsh64
  simp only [z, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hs := shr32_mul b
  rw [low_id (by omega)] at hs
  exact hs

/-- Words with no bit in common add as they join. -/
theorem or_add {a b : UInt64} (h : b.toNat < 2 ^ 32) : (4294967296 * a) ||| b = 4294967296 * a + b := by
  apply UInt64.toNat_inj.mp
  have e : (4294967296 * a).toNat = 2 ^ 32 * (a.toNat % 2 ^ 32) := by
    rw [UInt64.toNat_mul, show (4294967296 : UInt64).toNat = 2 ^ 32 from rfl]; omega
  rw [UInt64.toNat_or, UInt64.toNat_add, e, ← Nat.two_pow_add_eq_or_of_lt h]
  omega

/-! ## Constructors -/

theorem den_mkLow32 (h : Holds ρ F) (a : T) : (mkLow32 F a).den ρ = a.den ρ &&& 0xFFFFFFFF := by
  unfold mkLow32
  split
  · rfl
  · rename_i x _ _ _
    show x.den ρ &&& 0xFFFFFFFF = (x.den ρ &&& 0xFFFFFFFF) &&& 0xFFFFFFFF
    rw [UInt64.and_assoc]; rfl
  · split
    · rename_i hu; exact (low_id (Nat.lt_of_le_of_lt (UB_sound h a) hu)).symm
    · rfl

theorem den_count (s : T) : (count s).den ρ &&& 63 = s.den ρ &&& 63 := by
  unfold count
  split
  · split
    · rename_i hc; subst hc
      show _ = (_ &&& 63) &&& 63
      rw [UInt64.and_assoc]; rfl
    · rfl
  · rfl

theorem den_mkShl (a s : T) : (mkShl a s).den ρ = a.den ρ <<< (s.den ρ &&& 63) := by
  unfold mkShl
  split
  · rw [den_mkScale]; exact (shl_eq_mul _ _).symm
  · show _ <<< _ = _; rw [den_count]

theorem mkClz_den {t u : T} (h : mkClz t = some u) : u.den ρ = t.den ρ >>> (56 &&& 63) := by
  unfold mkClz at h
  split at h
  · split at h
    · rename_i hh; obtain ⟨rfl, rfl, rfl⟩ := hh; cases h
      simp only [T.den, Fn.eval, clzF, UInt64.add_zero]
    · cases h
  · cases h

theorem den_mkShr (h : Holds ρ F) (a s : T) : (mkShr F a s).den ρ = a.den ρ >>> (s.den ρ &&& 63) := by
  unfold mkShr
  split
  · split
    · rfl
    · split
      · rename_i hc; subst hc
        split
        · rename_i b hb; rw [den_mkLow32 h, ← den_div32 hb]; exact (shr32_mul _).symm
        · rfl
      · split
        · rename_i hc; subst hc
          cases hb : mkClz a with
          | none => rfl
          | some b => exact mkClz_den hb
        · rfl
  · show _ >>> _ = _; rw [den_count]

theorem mkSar_den (h : Holds ρ F) {a s t : T} (hs : mkSar F a s = some t) : t.den ρ = arsh64 (a.den ρ) (s.den ρ) := by
  unfold mkSar at hs
  split at hs
  · rename_i he; subst he
    cases hb : div32 a with
    | none => rw [hb] at hs; cases hs
    | some b =>
      rw [hb] at hs; cases hs
      rw [← den_div32 hb]
      dsimp only
      split
      · rename_i hu; exact (sar32_id (Nat.lt_of_le_of_lt (UB_sound h b) hu)).symm
      · rfl
  · cases hs

theorem den_comm {f : Fn} (hf : ∀ x y, f.eval x y 0 0 = f.eval y x 0 0) (a b : T) :
    (comm f a b).den ρ = f.eval (a.den ρ) (b.den ρ) 0 0 := by
  unfold comm; split
  · rfl
  · exact hf _ _

theorem smearStep_den {a b t : T} (h : smearStep a b = some t) : t.den ρ = a.den ρ ||| b.den ρ := by
  unfold smearStep at h
  split at h
  · split at h
    · rename_i hy; subst hy
      split at h
      · split at h
        · rename_i hs; subst hs; cases h; rfl
        · cases h
      · split at h
        · rename_i hs; subst hs; cases h; rfl
        · cases h
    · cases h
  · cases h

theorem or_add_den (h : Holds ρ F) {a b : T} (ha : (div32 a).isSome) (hb : UB F b < 2 ^ 32) :
    (mkAdd a b).den ρ = a.den ρ ||| b.den ρ := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ha
  rw [den_mkAdd, ← den_div32 hx, or_add (Nat.lt_of_le_of_lt (UB_sound h b) hb)]

theorem den_mkOr (h : Holds ρ F) (a b : T) : (mkOr F a b).den ρ = a.den ρ ||| b.den ρ := by
  unfold mkOr
  split
  · rfl
  · split
    · rename_i he; subst he; exact UInt64.zero_or.symm
    · split
      · rename_i he; subst he; exact UInt64.or_zero.symm
      · split
        · rename_i t ht
          cases hs : smearStep a b with
          | some u => rw [hs] at ht; cases ht; exact smearStep_den hs
          | none =>
            rw [hs] at ht
            have hu : smearStep b a = some t := ht
            rw [smearStep_den hu, UInt64.or_comm]
        · split
          · rename_i hd; exact or_add_den h hd.1 hd.2
          · split
            · rename_i hd
              rw [den_mkAdd, UInt64.add_comm, ← den_mkAdd, or_add_den h hd.1 hd.2, UInt64.or_comm]
            · exact den_comm (f := .or) (fun x y => UInt64.or_comm x y) a b

theorem pop3Half_den {a b u : T} (h : pop3Half a b = some u) : u.den ρ = (a.den ρ + b.den ρ) &&& m3 := by
  unfold pop3Half at h
  split at h
  · split at h
    · rename_i hh; obtain ⟨rfl, rfl⟩ := hh; cases h; rfl
    · cases h
  · cases h

theorem pop3Step_den {t u : T} (h : pop3Step t = some u) : u.den ρ = t.den ρ &&& m3 := by
  unfold pop3Step at h
  split at h
  · rename_i c a c' b z
    split at h
    · rename_i hh; obtain ⟨rfl, rfl, rfl⟩ := hh
      have e : (T.add 1 a (.add 1 b (.k 0))).den ρ = a.den ρ + b.den ρ := by simp only [T.den]; grind
      rw [e]
      cases hg : pop3Half a b with
      | some v => rw [hg] at h; cases h; exact pop3Half_den hg
      | none => rw [hg] at h; rw [UInt64.add_comm]; exact pop3Half_den h
    · cases h
  · cases h

theorem den_mkAndK (h : Holds ρ F) (a : T) (m : UInt64) : (mkAndK F a m).den ρ = a.den ρ &&& m := by
  unfold mkAndK
  split
  · rfl
  · split
    · rename_i he; subst he; exact den_mkLow32 h a
    · split
      · rename_i he; obtain ⟨rfl, hu⟩ := he
        have hl := Nat.lt_of_le_of_lt (UB_sound h a) hu
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_and, show (127 : UInt64).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega
      · split
        · rename_i he; subst he
          cases hp : pop3Step a with
          | none => rfl
          | some u => exact pop3Step_den hp
        · rfl

theorem den_mkAnd (h : Holds ρ F) (a b : T) : (mkAnd F a b).den ρ = a.den ρ &&& b.den ρ := by
  unfold mkAnd
  split
  · exact den_mkAndK h _ _
  · split
    · rw [den_mkAndK h]; exact UInt64.and_comm _ _
    · exact den_comm (f := .and) (fun x y => UInt64.and_comm x y) _ _

theorem den_mkXor (a b : T) : (mkXor a b).den ρ = a.den ρ ^^^ b.den ρ := by
  unfold mkXor
  split
  · rfl
  · split
    · rename_i he; subst he; rfl
    · exact den_comm (f := .xor) (fun x y => UInt64.xor_comm x y) _ _

theorem den_mkMul (a b : T) : (mkMul a b).den ρ = a.den ρ * b.den ρ := by
  unfold mkMul
  split
  · exact den_mkScale _ _
  · rw [den_mkScale]; exact UInt64.mul_comm _ _
  · exact den_comm (f := .mul) (fun x y => UInt64.mul_comm x y) _ _

theorem den_mkMulhi (a b : T) : (mkMulhi a b).den ρ = highW ((a.den ρ).toNat * (b.den ρ).toNat) := by
  unfold mkMulhi
  split
  · rename_i he
    rcases he with rfl | rfl <;> simp [T.den, highW]
  · exact den_comm (f := .mulhi) (fun x y => by simp only [Fn.eval, Nat.mul_comm]) _ _

theorem den_mkDiv (a b : T) : (mkDiv a b).den ρ = a.den ρ / b.den ρ := rfl

theorem den_mkMod (a b : T) : (mkMod a b).den ρ = a.den ρ % b.den ρ := by
  rw [mkMod, den_mkSub, den_mkMul, den_mkDiv]
  apply UInt64.toNat_inj.mp
  have hd := Nat.div_add_mod (a.den ρ).toNat (b.den ρ).toNat
  have hl := (a.den ρ).toNat_lt
  have hm : (a.den ρ / b.den ρ * b.den ρ).toNat = (a.den ρ).toNat / (b.den ρ).toNat * (b.den ρ).toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_div]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hl)
  have hle : (a.den ρ / b.den ρ * b.den ρ) ≤ a.den ρ := by
    rw [UInt64.le_iff_toNat_le, hm]; exact Nat.div_mul_le_self _ _
  rw [UInt64.toNat_sub_of_le _ _ hle, hm, UInt64.toNat_mod, Nat.mul_comm]
  omega

/-! ## Conditions -/

def bit (b : Bool) : UInt64 := if b then 1 else 0

theorem bit_ne (b : Bool) : (bit b != 0) = b := by cases b <;> rfl

theorem den_flag (b : Bool) : (flag b).den ρ = bit b := by cases b <;> rfl

theorem look_eqz (h : Holds ρ F) {a : T} {b : Bool} (hl : look F (.app1 .eqz a) = some b) : decide (a.den ρ = 0) = b := by
  rw [← look_sound h hl, eqz_den]

theorem look_ltu (h : Holds ρ F) {a c : T} {b : Bool} (hl : look F (.app2 .ltu a c) = some b) : decide (a.den ρ < c.den ρ) = b := by
  rw [← look_sound h hl, ltu_den]

theorem neg_zero_iff (x : UInt64) : 0 - x = 0 ↔ x = 0 := by constructor <;> intro h <;> grind

theorem den_mkEqz (h : Holds ρ F) (a : T) : (mkEqz F a).den ρ = bit (decide (a.den ρ = 0)) := by
  unfold mkEqz
  split
  · rename_i he; subst he; rfl
  · split
    · rename_i hl
      have hn : a.den ρ ≠ 0 := by
        intro h0
        rcases hl with hl | hl
        · have := Nat.le_trans hl (LB_sound h a); rw [h0] at this; exact absurd this (by decide)
        · have := Nat.le_trans hl (LB_sound h (mkNeg a)); rw [den_mkNeg, h0] at this; exact absurd this (by decide)
      rw [decide_eq_false hn]; rfl
    · split
      · rename_i b hb; rw [den_flag, look_eqz h hb]
      · split
        · rename_i b hb
          have := look_eqz h hb
          rw [den_mkNeg] at this
          rw [den_flag, ← this]
          simp only [neg_zero_iff]
        · show (if a.den ρ = 0 then (1 : UInt64) else 0) = _
          unfold bit; simp only [decide_eq_true_eq]

theorem den_ltuLook (h : Holds ρ F) (a b : T) : (ltuLook F a b).den ρ = bit (decide (a.den ρ < b.den ρ)) := by
  unfold ltuLook
  split
  · rename_i r hr; rw [den_flag, look_ltu h hr]
  · split
    · rename_i he; subst he
      rw [den_mkEqz h]
      congr 1
      rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
      simp only [T.den, show (1 : UInt64).toNat = 1 from rfl, show (0 : UInt64).toNat = 0 from rfl]
      omega
    · split
      · rename_i he
        have e : a.den ρ = b.den ρ := by
          rcases he with he | he <;> have := look_eqz h he <;> rw [den_mkSub, decide_eq_true_eq] at this <;> grind
        rw [e, decide_eq_false (UInt64.lt_irrefl _)]; rfl
      · show (if a.den ρ < b.den ρ then (1 : UInt64) else 0) = _
        unfold bit; simp only [decide_eq_true_eq]

/-- A sum carries exactly when it is less than either part. -/
theorem lt_sub_iff (a b : UInt64) : a < a - b ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
  have := a.toNat_lt; have := b.toNat_lt
  omega

theorem bit_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : bit (decide p) = bit (decide q) := by
  rw [decide_eq_decide.mpr h]

theorem den_ltuShift (h : Holds ρ F) (a b : T) : (ltuShift F a b).den ρ = bit (decide (a.den ρ < b.den ρ)) := by
  unfold ltuShift
  split
  · rename_i b c
    split
    · rename_i hc
      rw [den_ltuLook h, den_dropL]
      refine bit_congr ?_
      have h1 := UInt64.le_iff_toNat_le.mp hc.1
      have h2 := Nat.le_trans hc.2 (lb_sound h _)
      simp only [T.den, UInt64.lt_iff_toNat_lt]
      rw [UInt64.toNat_sub_of_le _ _ hc.1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h2)]
      omega
    · exact den_ltuLook h _ _
  · rename_i a _ c _
    split
    · rename_i hc
      rw [den_ltuLook h, den_dropL]
      refine bit_congr ?_
      have h1 := UInt64.le_iff_toNat_le.mp hc.1
      have h2 := Nat.le_trans hc.2 (lb_sound h _)
      simp only [T.den, UInt64.lt_iff_toNat_lt]
      rw [UInt64.toNat_sub_of_le _ _ hc.1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h2)]
      omega
    · exact den_ltuLook h _ _
  · exact den_ltuLook h _ _

theorem den_mkLtu (h : Holds ρ F) (a b : T) : (mkLtu F a b).den ρ = bit (decide (a.den ρ < b.den ρ)) := by
  unfold mkLtu
  split
  · rename_i hl
    have := UB_sound h a; have := LB_sound h b
    rw [decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by omega))]; rfl
  · split
    · rename_i hl
      have := UB_sound h b; have := LB_sound h a
      rw [decide_eq_false (by rw [UInt64.lt_iff_toNat_lt]; omega)]; rfl
    · have h1 := den_ltuShift h a b
      have h2 := den_ltuLook h a (mkSub a b)
      rw [den_mkSub, bit_congr (lt_sub_iff _ _)] at h2
      split
      · rename_i e; rw [e] at h1; exact h1
      · rename_i e _; rw [e] at h2; exact h2
      · exact h1

end Trjitt.Decompile.Udiv128
