-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroPick2
import Trjitt.Ir.FlatMacroPick4
import Trjitt.Ir.FlatMacroPick6

/-! # What `pick` returns is a rule of main -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab Trjitt.Ir.IrOpView

/-- The first slots each arm is for. -/
def Arm (k t o : Nat) : Prop :=
  (k = 3 ∧ t = 2 ∧ o = 11) ∨ (k = 14 ∧ t = 11) ∨ (k = 13 ∧ t = 12) ∨ (k = 12 ∧ (t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) ∧ (o = 0 ∨ o = 1 ∨ o = 4 ∨ o = 5 ∨ o = 10)) ∨
  (k = 5 ∧ (t = 1 ∨ t = 3) ∧ o = 11) ∨ (k = 1 ∧ t = 25) ∨ (k = 2 ∧ t = 26) ∨ (k = 6 ∧ t = 2 ∧ o = 0) ∨ (k = 7 ∧ t = 2 ∧ o = 1) ∨ (k = 8 ∧ t = 1 ∧ o = 6) ∨ (k = 9 ∧ t = 1 ∧ o = 7) ∨
  (k = 4 ∧ t = 4 ∧ o = 11) ∨ (k = 10 ∧ t = 1 ∧ (o = 3 ∨ o = 9)) ∨ (k = 11 ∧ t = 3 ∧ (o = 3 ∨ o = 9))
instance (k t o : Nat) : Decidable (Arm k t o) := by unfold Arm; exact inferInstance

theorem arm_spec : ∀ t : Fin 28, ∀ o : Fin 32, armOf t.val o.val = 0 ∨ Arm (armOf t.val o.val).toNat t.val o.val := by decide +kernel

theorem arms_at {i : UInt32} (h : i.toNat < 1024) : r8 arms i = armOf (i.toNat % 32) (i.toNat / 32) := by
  have ea : arms = ByteArray.mk (Array.ofFn (n := 1024) fun i => armOf (i.val % 32) (i.val / 32)) := by first | exact arms_eq | rfl
  have hs : arms.size = 1024 := by rw [ea]; show (Array.ofFn _).size = _; simp
  unfold r8
  rw [dite_eq_left (by rw [hs]; exact h), SlabCursor.uget_eq_get!, SlabCursor.u32_toUSize_toNat, ea]
  show (Array.ofFn (n := 1024) fun i => armOf (i.val % 32) (i.val / 32))[i.toNat]! = _
  simp [h]

theorem arm_index (a : UInt64) : ((ShiftRight.shiftRight a.toUInt32 (3 : UInt32) &&& 0x3E0) ||| (a.toUInt32 &&& 31)).toNat = (byte0 a).toNat % 32 + 32 * ((byte1 a).toNat % 32) := by
  have e1 : (a.toUInt32 &&& 31).toNat = a.toNat % 32 := by
    rw [UInt32.toNat_and, show (31 : UInt32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_toUInt32]; omega
  have e2 : (ShiftRight.shiftRight a.toUInt32 (3 : UInt32) &&& 0x3E0).toNat = a.toNat / 256 % 32 * 2 ^ 5 := by
    show ((a.toUInt32 >>> (3 : UInt32)) &&& 0x3E0).toNat = _
    rw [UInt32.toNat_and, shr_nat _ _ (by decide), UInt64.toNat_toUInt32, show (0x3E0 : UInt32).toNat = 31 * 2 ^ 5 from rfl, show 2 ^ (3 : UInt32).toNat = 8 from rfl]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
    by_cases c : 5 ≤ i
    · have : ((a.toNat % 2 ^ 32 / 8).testBit i && Nat.testBit 31 (i - 5)) = (a.toNat / 256 % 32).testBit (i - 5) := by
        rw [show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_mod_two_pow, show (8 : Nat) = 2 ^ 3 from rfl, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
          Nat.testBit_mod_two_pow, show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.testBit_two_pow_sub_one, show i - 5 + 8 = i + 3 by omega]
        by_cases d : i - 5 < 5
        · simp [d, show i + 3 < 32 by omega]
        · simp [d]
      simp only [c, decide_true, Bool.true_and]
      exact this
    · simp [c]
  rw [UInt32.toNat_or, e1, e2, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq, byte0_nat, byte1_nat]
  omega

section
variable {p : PackedIrProg} {L : ByteArray} {E : Env} {s : ByteArray} {pc : UInt32} {a b m : UInt64}

/-- The arm says what the first slot is. -/
theorem arm_of (S : Slot p pc.toNat a (immOf s pc)) (ht : tagOf a ≤ 27) {i : UInt32} (hi : i = (ShiftRight.shiftRight a.toUInt32 (3 : UInt32) &&& 0x3E0) ||| (a.toUInt32 &&& 31))
    (h0 : r8 arms i ≠ 0) : Arm (r8 arms i).toNat (byte0 a).toNat (byte1 a).toNat := by
  have ht' : (byte0 a).toNat ≤ 27 := by have := UInt32.le_iff_toNat_le.mp ht; rwa [tagOf_eq, u32_toNat_u8] at this
  have e := arm_index a
  rw [← hi] at e
  have e0 : (byte0 a).toNat % 32 = (byte0 a).toNat := Nat.mod_eq_of_lt (by omega)
  have e1 := arms_at (i := i) (by omega)
  rw [e, show ((byte0 a).toNat % 32 + 32 * ((byte1 a).toNat % 32)) % 32 = (byte0 a).toNat by omega, show ((byte0 a).toNat % 32 + 32 * ((byte1 a).toNat % 32)) / 32 = (byte1 a).toNat % 32 by omega] at e1
  have q := (arm_spec ⟨(byte0 a).toNat, by omega⟩ ⟨(byte1 a).toNat % 32, by omega⟩).resolve_left (fun e => h0 (e1.trans e))
  dsimp only at q
  rw [← e1] at q
  have low : (byte0 a = 1 ∨ byte0 a = 2 ∨ byte0 a = 3 ∨ byte0 a = 4) → (byte1 a).toNat % 32 = (byte1 a).toNat := fun h => by
    have c := S.alu h
    have : (byte1 a).toNat < 32 := by rw [← c]; generalize aluOpOfU8 (byte1 a) = o; cases o <;> decide
    exact Nat.mod_eq_of_lt this
  by_cases hs : (byte0 a).toNat = 1 ∨ (byte0 a).toNat = 2 ∨ (byte0 a).toNat = 3 ∨ (byte0 a).toNat = 4
  · have hs : byte0 a = 1 ∨ byte0 a = 2 ∨ byte0 a = 3 ∨ byte0 a = 4 := hs.imp (fun h => UInt8.toNat_inj.mp (show (byte0 a).toNat = (1 : UInt8).toNat from h)) (.imp (fun h => UInt8.toNat_inj.mp (show (byte0 a).toNat = (2 : UInt8).toNat from h)) (.imp (fun h => UInt8.toNat_inj.mp (show (byte0 a).toNat = (3 : UInt8).toNat from h)) (fun h => UInt8.toNat_inj.mp (show (byte0 a).toNat = (4 : UInt8).toNat from h))))
    rwa [low hs] at q
  · rcases q with ⟨_, t, _⟩ | ⟨e, t⟩ | ⟨e, t⟩ | ⟨_, t, _⟩ | ⟨_, t, _⟩ | ⟨e, t⟩ | ⟨e, t⟩ | ⟨_, t, _⟩ | ⟨_, t, _⟩ | ⟨_, t, _⟩ | ⟨_, t, _⟩ | ⟨_, t, _⟩ | ⟨_, t, _⟩ | ⟨_, t, _⟩ <;>
      first
      | exact absurd (by omega) hs
      | exact .inr (.inl ⟨e, t⟩)
      | exact .inr (.inr (.inl ⟨e, t⟩))
      | exact .inr (.inr (.inr (.inr (.inr (.inl ⟨e, t⟩)))))
      | exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨e, t⟩))))))

theorem key_of {t o : UInt8} (h0 : (byte0 a).toNat = t.toNat) (h1 : (byte1 a).toNat = o.toNat) {k : UInt32} (hk : k.toNat = t.toNat + 256 * o.toNat) : keyOf a = k :=
  UInt32.toNat_inj.mp (by rw [keyOf_nat, h0, h1, hk])
theorem tag_of {t : UInt8} (h0 : (byte0 a).toNat = t.toNat) : tagOf a = t.toUInt32 := tag8.mpr (UInt8.toNat_inj.mp h0)

theorem ite_or {c : Bool} {x y m : UInt64} (h : (if c then x else y) = m) : (c = true ∧ x = m) ∨ (c = false ∧ y = m) := by
  cases c
  · exact .inr ⟨rfl, h⟩
  · exact .inl ⟨rfl, h⟩

theorem pick_ok (h : At p L E s pc) (ea : a = slot s pc) (eb : b = slot s (pc + 1)) {k : UInt8} (hk : Arm k.toNat (byte0 a).toNat (byte1 a).toNat)
    (hm : pick E s pc k.toUInt32 a b = m) (h0 : m ≠ 0) :
    (m = 0xFF ∧ KeyWord E (macro_ 16 16 0 (opOf a &&& 1) (opOf b &&& 1) (if opOf (slot s (pc + 15)) == 4 then 1 else 0) 0) ∧ Fires p L E pc.toNat (macro_ 16 16 0 (opOf a &&& 1) (opOf b &&& 1) (if opOf (slot s (pc + 15)) == 4 then 1 else 0) 0)
      (two ((ShiftRight.shiftRight a (48 : UInt64)).toUInt32 ||| (ShiftLeft.shiftLeft (ShiftRight.shiftRight b (48 : UInt64)).toUInt32 (16 : UInt32))) (off16 (slot s (pc + 15))))) ∨
    Fires p L E pc.toNat m (high E s pc a m) := by
  rcases hk with ⟨e, t, o⟩ | ⟨e, t⟩ | ⟨e, t⟩ | ⟨e, t, o⟩ | ⟨e, t, o⟩ | ⟨e, t⟩ | ⟨e, t⟩ | ⟨e, t, o⟩ | ⟨e, t, o⟩ | ⟨e, t, o⟩ | ⟨e, t, o⟩ | ⟨e, t, o⟩ | ⟨e, t, o⟩ | ⟨e, t, o⟩
  · obtain rfl : k = 3 := UInt8.toNat_inj.mp e
    have ka : keyOf a = 0x0B02 := key_of (t := 2) (o := 11) t o rfl
    have hm : (if tagOf b == 1 then movThenImm E s pc a b else if tagOf b == 2 then satMov E s pc a b else if tagOf b == 3 then rot E s pc a b 2
      else if tagOf b - 11 < 2 then movBranch E s pc a b else 0) = m := hm
    right
    split at hm
    · exact movThenImm_ok h ea eb ka hm h0
    split at hm
    · exact satMov_ok h ea eb ka hm h0
    split at hm
    · exact rot32_ok h ea eb hm h0
    split at hm
    · exact movBranch_ok h ea eb ka hm h0
    · exact absurd hm.symm h0
  · obtain rfl : k = 14 := UInt8.toNat_inj.mp e
    have hm : (if tagOf b - 1 < 3 then branch E s pc a b else 0) = m := hm
    split at hm
    · exact .inr (branch_ok h ea eb (.inl (tag_of (t := 11) t)) hm h0)
    · exact absurd hm.symm h0
  · obtain rfl : k = 13 := UInt8.toNat_inj.mp e
    have hm : (if tagOf b - 1 < 3 then branch E s pc a b else 0) = m := hm
    split at hm
    · exact .inr (branch_ok h ea eb (.inr (tag_of (t := 12) t)) hm h0)
    · exact absurd hm.symm h0
  · obtain rfl : k = 12 := UInt8.toNat_inj.mp e
    have hm : (if tagOf b == 11 || tagOf b == 13 then flagBranch E s pc a b else 0) = m := hm
    split at hm
    · exact .inr (flagBranch_ok h ea eb (t.imp (UInt8.toNat_inj.mp ·) (.imp (UInt8.toNat_inj.mp ·) (.imp (UInt8.toNat_inj.mp ·) (UInt8.toNat_inj.mp ·))))
        (o.imp (UInt8.toNat_inj.mp ·) (.imp (UInt8.toNat_inj.mp ·) (.imp (UInt8.toNat_inj.mp ·) (.imp (UInt8.toNat_inj.mp ·) (UInt8.toNat_inj.mp ·))))) hm h0)
    · exact absurd hm.symm h0
  · obtain rfl : k = 5 := UInt8.toNat_inj.mp e
    have hm : (if tagOf b - 11 < 2 then constBranch E s pc a b else 0) = m := hm
    split at hm
    · exact .inr (constBranch_ok h ea eb (t.imp (fun t => key_of (t := 1) (o := 11) t o rfl) fun t => key_of (t := 3) (o := 11) t o rfl) hm h0)
    · exact absurd hm.symm h0
  · obtain rfl : k = 1 := UInt8.toNat_inj.mp e
    have hm : (if tagOf b == 25 then (if key E s pc a b != 0 then key E s pc a b else pair E pc a b true) else 0) = m := hm
    split at hm
    · rename_i tb
      rcases first_or hm with hm | hm
      · exact .inl (key_ok h ea eb (tag_of (t := 25) t) (beq_iff_eq.mp tb) hm h0)
      · exact .inr (pair_ok h ea eb (ld := true) (tag_of (t := 25) t) (beq_iff_eq.mp tb) hm h0)
    · exact absurd hm.symm h0
  · obtain rfl : k = 2 := UInt8.toNat_inj.mp e
    have hm : (if tagOf b == 26 then pair E pc a b false else 0) = m := hm
    split at hm
    · rename_i tb
      exact .inr (pair_ok h ea eb (ld := false) (tag_of (t := 26) t) (beq_iff_eq.mp tb) hm h0)
    · exact absurd hm.symm h0
  · obtain rfl : k = 6 := UInt8.toNat_inj.mp e
    have hm : (if tagOf b == 11 || tagOf b == 13 then flagBranch E s pc a b else if tagOf b == 12 || tagOf b == 2 then addCarry E s pc a b else 0) = m := hm
    split at hm
    · exact .inr (flagBranch_ok h ea eb (.inr (.inl (UInt8.toNat_inj.mp t))) (.inl (UInt8.toNat_inj.mp o)) hm h0)
    split at hm
    · exact .inr (addCarry_ok h ea eb (key_of (t := 2) (o := 0) t o rfl) hm h0)
    · exact absurd hm.symm h0
  · obtain rfl : k = 7 := UInt8.toNat_inj.mp e
    have hm : (if tagOf b == 11 || tagOf b == 13 then flagBranch E s pc a b else if tagOf b == 12 then subBorrow E s pc a b else 0) = m := hm
    split at hm
    · exact .inr (flagBranch_ok h ea eb (.inr (.inl (UInt8.toNat_inj.mp t))) (.inr (.inl (UInt8.toNat_inj.mp o))) hm h0)
    split at hm
    · exact .inr (subBorrow_ok h ea eb (key_of (t := 2) (o := 1) t o rfl) hm h0)
    · exact absurd hm.symm h0
  · obtain rfl : k = 8 := UInt8.toNat_inj.mp e
    have hm : (if tagOf b - 1 < 2 then shl E s pc a b else 0) = m := hm
    split at hm
    · exact .inr (shl_ok h ea eb (key_of (t := 1) (o := 6) t o rfl) hm h0)
    · exact absurd hm.symm h0
  · obtain rfl : k = 9 := UInt8.toNat_inj.mp e
    have hm : (if tagOf b == 1 then shr E s pc a b else 0) = m := hm
    split at hm
    · exact .inr (shr_ok h ea eb (key_of (t := 1) (o := 7) t o rfl) hm h0)
    · exact absurd hm.symm h0
  · obtain rfl : k = 4 := UInt8.toNat_inj.mp e
    have hm : (if tagOf b == 3 then rot E s pc a b 2 else 0) = m := hm
    split at hm
    · exact .inr (rot32_ok h ea eb hm h0)
    · exact absurd hm.symm h0
  · obtain rfl : k = 10 := UInt8.toNat_inj.mp e
    exact .inr (quot_ok h ea (arm := 10) (.inl ⟨rfl, o.imp (fun o => key_of (t := 1) (o := 3) t o rfl) fun o => key_of (t := 1) (o := 9) t o rfl⟩) hm h0)
  · obtain rfl : k = 11 := UInt8.toNat_inj.mp e
    exact .inr (quot_ok h ea (arm := 11) (.inr ⟨rfl, o.imp (fun o => key_of (t := 3) (o := 3) t o rfl) fun o => key_of (t := 3) (o := 9) t o rfl⟩) hm h0)
end

#trjitt_verify_axioms pick_ok

end Trjitt.Ir.FlatOptimizer
