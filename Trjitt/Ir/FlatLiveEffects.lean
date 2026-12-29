-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveOps

/-!
# The table of effects, and what a step asks for
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.IrOpView (byte0 byte1 byte2 byte3)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

/-! ## The bytes of a word -/

theorem nat_shr (n k : Nat) : (n >>> k) = n / 2 ^ k := Nat.shiftRight_eq_div_pow n k
theorem byte_nat (w : UInt64) : (byte0 w).toNat = w.toNat % 256 ∧ (byte1 w).toNat = w.toNat / 256 % 256 ∧ (byte2 w).toNat = w.toNat / 65536 % 256 ∧ (byte3 w).toNat = w.toNat / 16777216 % 256 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact UInt64.toNat_toUInt8 w
  · show ((w >>> (8 : UInt64)).toUInt8).toNat = _
    rw [UInt64.toNat_toUInt8]; show (w.toNat >>> 8) % 256 = _; rw [nat_shr]
  · show ((w >>> (16 : UInt64)).toUInt8).toNat = _
    rw [UInt64.toNat_toUInt8]; show (w.toNat >>> 16) % 256 = _; rw [nat_shr]
  · show ((w >>> (24 : UInt64)).toUInt8).toNat = _
    rw [UInt64.toNat_toUInt8]; show (w.toNat >>> 24) % 256 = _; rw [nat_shr]
theorem and_ff (x : UInt32) : (x &&& 0xFF).toNat = x.toNat % 256 := by rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
theorem dst_eq (w : UInt64) : dstOf w = (byte2 w).toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt8.toNat_toUInt32, (byte_nat w).2.2.1]; unfold dstOf
  rw [and_ff]; show (w.toUInt32.toNat >>> 16) % 256 = _; rw [UInt64.toNat_toUInt32, nat_shr]; omega
theorem src_eq (w : UInt64) : srcOf w = (byte3 w).toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt8.toNat_toUInt32, (byte_nat w).2.2.2]
  show w.toUInt32.toNat >>> 24 = _; rw [UInt64.toNat_toUInt32, nat_shr]; omega

/-! ## The table -/

theorem and_992 (n : Nat) : n &&& 992 = 32 * (n / 32 % 32) := by
  have key : ∀ m : Fin 1024, m.val &&& 992 = 32 * (m.val / 32) := by decide +kernel
  have e : n &&& 992 = n % 1024 &&& 992 := by
    rw [← Nat.and_two_pow_sub_one_eq_mod n 10, Nat.and_assoc]; rfl
  rw [e, key ⟨n % 1024, by omega⟩]; show 32 * (n % 1024 / 32) = _; omega
theorem index_nat (lo : UInt64) : (((lo.toUInt32 >>> 3) &&& 0x3E0) ||| (lo.toUInt32 &&& 31)).toNat = 32 * ((byte1 lo).toNat % 32) + (byte0 lo).toNat % 32 := by
  have h1 : (lo.toUInt32 >>> 3).toNat = lo.toUInt32.toNat / 8 := by
    show (HShiftRight.hShiftRight lo.toUInt32 (3 : UInt32)).toNat = _
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have h2 : (lo.toUInt32 &&& 31).toNat = lo.toUInt32.toNat % 32 := by rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
  have h3 : ((lo.toUInt32 >>> 3) &&& 0x3E0).toNat = 32 * (lo.toUInt32.toNat / 256 % 32) := by
    rw [UInt32.toNat_and, h1]; show _ &&& 992 = _; rw [and_992]; omega
  rw [UInt32.toNat_or, h3, h2, Nat.mul_comm 32, ← Nat.shiftLeft_eq _ 5, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq,
    (byte_nat lo).1, (byte_nat lo).2.1, UInt64.toNat_toUInt32]; omega

theorem get_push_lt (t : ByteArray) (x : UInt8) (i : Nat) (h : i < t.size) : (t.push x).get! i = t.get! i := by
  show (t.data.push x)[i]! = t.data[i]!
  have h : i < t.data.size := h
  rw [getElem!_pos (t.data.push x) i (by rw [Array.size_push]; omega), getElem!_pos t.data i h, Array.getElem_push_lt]
theorem get_push_eq (t : ByteArray) (x : UInt8) (i : Nat) (h : i = t.size) : (t.push x).get! i = x := by
  show (t.data.push x)[i]! = _
  have h : i = t.data.size := h
  rw [getElem!_pos _ _ (by rw [Array.size_push]; omega), Array.getElem_push, dite_eq_right (by omega)]
theorem size_effects : effects.size = 1024 := by rw [effects_eq]; exact Array.size_ofFn
theorem get_effects (i : Nat) (h : i < 1024) : effects.get! i = effectOf (i % 32) (i / 32) := by
  rw [effects_eq]
  show (Array.ofFn (n := 1024) fun i => effectOf (i.val % 32) (i.val / 32))[i]! = _
  rw [getElem!_pos _ _ (by rw [Array.size_ofFn]; exact h), Array.getElem_ofFn]
theorem eff_eq (x : UInt8) (lo : UInt64) : eff (effects.push x) lo = effectOf ((byte0 lo).toNat % 32) ((byte1 lo).toNat % 32) := by
  unfold eff
  rw [r8_get, index_nat, get_push_lt _ _ _ (by rw [size_effects]; omega), get_effects _ (by omega)]
  congr 1 <;> omega
theorem exit_eq (x : UInt8) : r8 (effects.push x) 1024 = x := by rw [r8_get]; exact get_push_eq _ _ _ (by rw [size_effects]; rfl)

/-- An effect says that the walk has to look exactly at branches, calls and exits. -/
theorem effect_end : ∀ t : Fin 28, ∀ o : Fin 32, (effectOf t.val o.val < 32) = ¬ (10 ≤ t.val ∧ t.val ≤ 18) := by decide +kernel
/-- Tag of a slot below 28. -/
theorem eff_end (x : UInt8) (lo : UInt64) (h : tagOf lo ≤ 27) : eff (effects.push x) lo < 32 ↔ ¬ (10 ≤ (tagOf lo).toNat ∧ (tagOf lo).toNat ≤ 18) := by
  have h : (tagOf lo).toNat ≤ 27 := UInt32.le_iff_toNat_le.mp h
  rw [tag_nat] at h ⊢
  rw [eff_eq, Nat.mod_eq_of_lt (show (byte0 lo).toNat < 32 by omega)]
  exact Iff.of_eq (effect_end ⟨(byte0 lo).toNat, by omega⟩ ⟨(byte1 lo).toNat % 32, by omega⟩)

/-! ## What a step asks for -/

theorem tag_lit {lo : UInt64} (k : UInt32) : (tagOf lo == k) = decide ((tagOf lo).toNat = k.toNat) := by
  by_cases h : tagOf lo = k
  · rw [h, decide_eq_true rfl, beq_self_eq_true]
  · rw [decide_eq_false fun e => h (UInt32.toNat_inj.mp e), beq_eq_false_iff_ne.mpr h]
/-- `t - a < k` for a tag: from `a` on, `k` of them. -/
theorem tag_range {lo : UInt64} (a k : UInt32) (ha : a.toNat < 256) (hk : k.toNat < 256) : (tagOf lo - a < k) ↔ (a.toNat ≤ (tagOf lo).toNat ∧ (tagOf lo).toNat < a.toNat + k.toNat) := by
  have h : (tagOf lo).toNat < 256 := by rw [tag_nat]; exact (byte0 lo).toNat_lt
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub]; omega

/-- Where a slot goes on to the next one. -/
def Falls (lo : UInt64) : Prop := (tagOf lo).toNat < 10 ∨ (11 ≤ (tagOf lo).toNat ∧ (tagOf lo).toNat < 15) ∨ 18 < (tagOf lo).toNat
/-- Where a slot has a target. -/
def Jumps (lo : UInt64) : Prop := 10 ≤ (tagOf lo).toNat ∧ (tagOf lo).toNat < 15

theorem stepF_congr (s : ByteArray) (x : UInt8) {f g : UInt32 → UInt32} (pc : UInt32) (ht : tagOf (r64 s (pc <<< 4)) ≤ 27)
    (h1 : Falls (r64 s (pc <<< 4)) → f (pc + 1) = g (pc + 1)) (h2 : Jumps (r64 s (pc <<< 4)) → f (target pc (r64 s (pc <<< 4))) = g (target pc (r64 s (pc <<< 4))))
    (h3 : (tagOf (r64 s (pc <<< 4))).toNat = 15 → noCallee s (calleeOf s pc) = false → f (calleeOf s pc) = g (calleeOf s pc)) :
    stepF s (effects.push x) f pc = stepF s (effects.push x) g pc := by
  unfold stepF; dsimp only
  unfold Falls at h1; unfold Jumps at h2
  generalize r64 s (pc <<< 4) = lo at ht h1 h2 h3 ⊢
  have he := eff_end x lo ht
  have e10 : (10 : UInt32).toNat = 10 := rfl
  have e15 : (15 : UInt32).toNat = 15 := rfl
  split
  · rename_i h; rw [h1 (by have := he.mp h; omega)]
  · rename_i h
    unfold endF
    rw [tag_lit 10, tag_lit 15]
    simp only [tag_range 11 4 (by decide) (by decide), show (11 : UInt32).toNat = 11 from rfl, show (4 : UInt32).toNat = 4 from rfl, e10, e15, decide_eq_true_eq]
    split
    · exact h2 (by omega)
    split
    · rw [h2 (by omega), h1 (by omega)]
    split
    · rename_i h15
      split
      · rfl
      · rename_i hc; rw [h3 h15 (by simpa using hc)]
    rfl
/-- A slot inside a block asks only behind it. -/
theorem stepF_inside (s : ByteArray) (x : UInt8) (f : UInt32 → UInt32) (pc : UInt32) (ht : tagOf (r64 s (pc <<< 4)) ≤ 27)
    (hi : ¬ (10 ≤ (tagOf (r64 s (pc <<< 4))).toNat ∧ (tagOf (r64 s (pc <<< 4))).toNat ≤ 18)) :
    stepF s (effects.push x) f pc = inside (eff (effects.push x) (r64 s (pc <<< 4))) (r64 s (pc <<< 4)) (f (pc + 1)) := by
  unfold stepF; dsimp only; rw [ite_eq_left ((eff_end x _ ht).mpr hi)]

end Trjitt.Ir.FlatOptimizer.Live
