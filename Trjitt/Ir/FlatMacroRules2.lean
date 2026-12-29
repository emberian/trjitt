-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroFire

/-! # Rotations by a constant -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.Ir.IrOpView
variable {p : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {pc : Nat}

theorem hit_rot64out {a a' b : AluOp} {t r d : Reg} {i j : Int32} (hn : pc + 5 ≤ p.numSlots) (hi : noInteriorLeaders p pc 4 = true) (h0 : p.getSlot pc = .alu64Reg .mov t r)
    (h1 : p.getSlot (pc + 1) = .alu64Imm a t i) (h2 : p.getSlot (pc + 2) = .alu64Reg .mov d r) (h3 : p.getSlot (pc + 3) = .alu64Imm a' d j) (h4 : p.getSlot (pc + 4) = .alu64Reg b d t)
    (hd : d.toNat < 10) (hr : r.toNat < 11) (ht : t.toNat < 10) (n1 : t ≠ r) (n2 : t ≠ d) (hs : (a = .lsh ∧ a' = .rsh) ∨ (a = .rsh ∧ a' = .lsh)) (hb : b = .or ∨ b = .xor)
    (i1 : 1 ≤ i.toInt ∧ i.toInt < 64) (i2 : 1 ≤ j.toInt ∧ j.toInt < 64) (i3 : i.toInt + j.toInt = 64) (hk : isRegDeadAt live p.numSlots (pc + 5) t = true) :
    Hit (matchRot64Imm p fl m live pc) (.macroOp .rot64Imm 5 5 5 d r 0 0 (if a == .lsh then i.toInt.toNat else j.toInt.toNat).toUInt32 0) 5 false := by
  obtain ⟨i1, i1'⟩ := i1; obtain ⟨i2, i2'⟩ := i2
  unfold matchRot64Imm
  refine .first ?_
  hits

theorem hit_rot64in {a a' b : AluOp} {t d : Reg} {i j : Int32} (hn : pc + 4 ≤ p.numSlots) (hi : noInteriorLeaders p pc 3 = true) (h0 : p.getSlot pc = .alu64Reg .mov t d)
    (h1 : p.getSlot (pc + 1) = .alu64Imm a t i) (h2 : p.getSlot (pc + 2) = .alu64Imm a' d j) (h3 : p.getSlot (pc + 3) = .alu64Reg b d t)
    (hd : d.toNat < 10) (ht : t.toNat < 10) (n1 : t ≠ d) (hs : (a = .lsh ∧ a' = .rsh) ∨ (a = .rsh ∧ a' = .lsh)) (hb : b = .or ∨ b = .xor)
    (i1 : 1 ≤ i.toInt ∧ i.toInt < 64) (i2 : 1 ≤ j.toInt ∧ j.toInt < 64) (i3 : i.toInt + j.toInt = 64) (hk : isRegDeadAt live p.numSlots (pc + 4) t = true) :
    Hit (matchRot64Imm p fl m live pc) (.macroOp .rot64Imm 4 4 4 d d 0 0 (if a == .lsh then i.toInt.toNat else j.toInt.toNat).toUInt32 0) 4 false := by
  obtain ⟨i1, i1'⟩ := i1; obtain ⟨i2, i2'⟩ := i2
  unfold matchRot64Imm
  refine .second (fun r h => ?_) ?_
  · peel
    all_goals first | same | (rename_i h2 _ _ _ _ _; rcases h2 with h2 | h2 <;> same)
  hits

theorem hit_rot32out {a a' b : AluOp} {t r d : Reg} {i j : Int32} (hn : pc + 5 ≤ p.numSlots) (hi : noInteriorLeaders p pc 4 = true) (h0 : p.getSlot pc = .alu64Reg .mov t r ∨ p.getSlot pc = .alu32Reg .mov t r)
    (h1 : p.getSlot (pc + 1) = .alu32Imm a t i) (h2 : p.getSlot (pc + 2) = .alu64Reg .mov d r ∨ p.getSlot (pc + 2) = .alu32Reg .mov d r) (h3 : p.getSlot (pc + 3) = .alu32Imm a' d j) (h4 : p.getSlot (pc + 4) = .alu32Reg b d t)
    (hd : d.toNat < 10) (hr : r.toNat < 11) (ht : t.toNat < 10) (n1 : t ≠ r) (n2 : t ≠ d) (hs : (a = .lsh ∧ a' = .rsh) ∨ (a = .rsh ∧ a' = .lsh)) (hb : b = .or ∨ b = .xor)
    (i1 : 1 ≤ i.toInt ∧ i.toInt < 32) (i2 : 1 ≤ j.toInt ∧ j.toInt < 32) (i3 : i.toInt + j.toInt = 32) (hk : isRegDeadAt live p.numSlots (pc + 5) t = true) :
    Hit (matchRot32Imm p fl m live pc) (.macroOp .rot32Imm 5 5 5 d r 0 0 (if a == .lsh then i.toInt.toNat else j.toInt.toNat).toUInt32 0) 5 false := by
  obtain ⟨i1, i1'⟩ := i1; obtain ⟨i2, i2'⟩ := i2
  unfold matchRot32Imm
  refine .first ?_
  hits

theorem hit_rot32in {a a' b : AluOp} {t d : Reg} {i j : Int32} (hn : pc + 4 ≤ p.numSlots) (hi : noInteriorLeaders p pc 3 = true) (h0 : p.getSlot pc = .alu64Reg .mov t d ∨ p.getSlot pc = .alu32Reg .mov t d)
    (h1 : p.getSlot (pc + 1) = .alu32Imm a t i) (h2 : p.getSlot (pc + 2) = .alu32Imm a' d j) (h3 : p.getSlot (pc + 3) = .alu32Reg b d t)
    (hd : d.toNat < 10) (ht : t.toNat < 10) (n1 : t ≠ d) (hs : (a = .lsh ∧ a' = .rsh) ∨ (a = .rsh ∧ a' = .lsh)) (hb : b = .or ∨ b = .xor)
    (i1 : 1 ≤ i.toInt ∧ i.toInt < 32) (i2 : 1 ≤ j.toInt ∧ j.toInt < 32) (i3 : i.toInt + j.toInt = 32) (hk : isRegDeadAt live p.numSlots (pc + 4) t = true) :
    Hit (matchRot32Imm p fl m live pc) (.macroOp .rot32Imm 4 4 4 d d 0 0 (if a == .lsh then i.toInt.toNat else j.toInt.toNat).toUInt32 0) 4 false := by
  obtain ⟨i1, i1'⟩ := i1; obtain ⟨i2, i2'⟩ := i2
  unfold matchRot32Imm
  refine .second (fun r h => ?_) ?_
  · peel
    all_goals first | same | (rename_i h2 _ _ _ _ _; rcases h2 with h2 | h2 <;> same)
  hits

end Trjitt.Ir.FlatOptimizer
