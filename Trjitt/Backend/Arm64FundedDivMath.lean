-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64FundedLayouts
import Trjitt.Decompile.Udiv128Den

/-! # Arithmetic used to choose the exact zero-high path -/
set_option autoImplicit false
namespace Trjitt.Backend.Arm64FundedUdiv128
open Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Summary
open Trjitt.Decompile.Udiv128

def lz (x : UInt64) := clzF x + 64

theorem lzNat (x : UInt64) : (lz x).toNat = (clzF x).toNat + 64 := by
  have := (clzF_spec x).1
  rw [lz,UInt64.toNat_add,show (64 : UInt64).toNat = 64 from rfl]
  omega

theorem lz_low (x : UInt64) : (lz x <<< (32 &&& 63)) >>> (32 &&& 63) = lz x := by
  rw [shl_eq_mul, show (1 : UInt64) <<< (32 &&& 63) = 4294967296 by decide, shr32_mul]
  apply low_id
  rw [lzNat]
  have := (clzF_spec x).1
  omega

theorem smear_bounds (b : UInt64) (h : b ≠ 0) :
    (smearF 6 b).toNat + 1 = 2 ^ (64 - (clzF b).toNat) ∧
    (smearF 6 b).toNat < 2 * b.toNat := by
  have ⟨_,hi,lo⟩ := clzF_spec b
  obtain ⟨hc,hl⟩ := lo h
  have he : 64 - (clzF b).toNat = 63 - (clzF b).toNat + 1 := by omega
  rw [he] at hi ⊢
  have hu : 2 ^ (63 - (clzF b).toNat + 1) ≤ (2:Nat)^64 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [smear6 hl hi, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [Nat.pow_succ] at hi ⊢
  omega

theorem wide_iff (n b : UInt64) (h : b ≠ 0) :
    (n > smearF 6 b) ↔ ¬lz b ≤ lz n := by
  obtain ⟨_,hn,hl⟩ := clzF_spec n
  have hb := ((clzF_spec b).2.2 h).1
  have he := (smear_bounds b h).1
  change smearF 6 b < n ↔ _
  rw [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,lzNat,lzNat]
  constructor
  · intro a k
    have e : 2 ^ (64 - (clzF n).toNat) ≤ (2:Nat) ^ (64 - (clzF b).toNat) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro a
    by_cases hz : n = 0
    · rw [hz,clzF_zero,show (64:UInt64).toNat = 64 from rfl] at a
      omega
    obtain ⟨_,l⟩ := hl hz
    have e : 2 ^ (64 - (clzF b).toNat) ≤ (2:Nat) ^ (63 - (clzF n).toNat) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem quo_eq (n b : UInt64) (hb : b ≠ 0) : quo n b = n / b := by
  have e : b.toBitVec ≠ 0#64 := fun h => hb (congrArg UInt64.ofBitVec h)
  rw [quo,ite_eq_right e]
  rfl

theorem div_small (n b : UInt64) (hb : b ≠ 0) (lt : n < b) :
    quo n b = 0 ∧ rest n b = n := by
  have e : quo n b = 0 := by
    rw [quo_eq _ _ hb]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div,Nat.div_eq_of_lt (UInt64.lt_iff_toNat_lt.mp lt)]
    rfl
  exact ⟨e,by simp [rest,e]⟩

theorem div_one (n b : UInt64) (hb : b ≠ 0) (ge : ¬ n < b) (hw : ¬ n > smearF 6 b) :
    quo n b = 1 ∧ rest n b = n-b := by
  have hi := (smear_bounds b hb).2
  have e : quo n b = 1 := by
    rw [quo_eq _ _ hb]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div]
    change n.toNat / b.toNat = 1
    rw [UInt64.lt_iff_toNat_lt] at ge
    change ¬smearF 6 b < n at hw
    rw [UInt64.lt_iff_toNat_lt] at hw
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  exact ⟨e,by simp [rest,e]⟩

#trjitt_verify_axioms lzNat
#trjitt_verify_axioms lz_low
#trjitt_verify_axioms smear_bounds
#trjitt_verify_axioms wide_iff
#trjitt_verify_axioms quo_eq
#trjitt_verify_axioms div_small
#trjitt_verify_axioms div_one
end Trjitt.Backend.Arm64FundedUdiv128
