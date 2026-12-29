-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroFire
import Trjitt.Tactics.OpenPrivate

/-! # Rules with a branch inside: carries, borrows, saturating subtraction, minimum, maximum -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.Ir.IrOpView

open_private Trjitt.Ir.following Trjitt.Ir.Following.branchReg64 from Trjitt.Ir.MacroRules

variable {p : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {pc : Nat} {flow : ExactFlow}

theorem hit_addA {x y h s : Reg} (hn : pc + 4 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 4 3 = true) (h0 : p.getSlot pc = .alu64Reg .add x y)
    (h1 : p.getSlot (pc + 1) = .jcc64Reg .ge x y 1) (h2 : p.getSlot (pc + 2) = .alu64Imm .add h 1) (h3 : p.getSlot (pc + 3) = .alu64Reg .add h s)
    (r0 : x.toNat < 10) (r1 : h.toNat < 10) (r2 : y.toNat < 11) (r3 : s.toNat < 11) (n1 : x ≠ h) (n2 : x ≠ y) (n3 : x ≠ s) (n4 : h ≠ s) :
    Hit (matchU128Add p fl m live flow pc) (.macroOp .u128Add 4 3 4 x h y s 0 0) 4 (!fl.hasCallReg) := by
  unfold matchU128Add
  hits
  refine .first ?_
  hits

theorem hit_addB {x y h s : Reg} (hn : pc + 4 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 4 0 = true) (h0 : p.getSlot pc = .alu64Reg .add x y)
    (h1 : p.getSlot (pc + 1) = .alu64Reg .add h s) (h2 : p.getSlot (pc + 2) = .jcc64Reg .ge x y 1) (h3 : p.getSlot (pc + 3) = .alu64Imm .add h 1)
    (r0 : x.toNat < 10) (r1 : h.toNat < 10) (r2 : y.toNat < 11) (r3 : s.toNat < 11) (n1 : x ≠ h) (n2 : x ≠ y) (n3 : x ≠ s) (n4 : h ≠ y) :
    Hit (matchU128Add p fl m live flow pc) (.macroOp .u128Add 4 3 4 x h y s 0 0) 4 (!fl.hasCallReg) := by
  unfold matchU128Add
  hits
  refine .second (fun r h => ?_) ?_
  · peel
    all_goals same
  hits

theorem hit_subA {x y h s : Reg} (hn : pc + 4 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 4 3 = true) (h0 : p.getSlot pc = .alu64Reg .sub h s)
    (h1 : p.getSlot (pc + 1) = .jcc64Reg .ge x y 1) (h2 : p.getSlot (pc + 2) = .alu64Imm .add h (-1) ∨ (p.version.swapSubImm = false ∧ p.getSlot (pc + 2) = .alu64Imm .sub h 1))
    (h3 : p.getSlot (pc + 3) = .alu64Reg .sub x y) (r0 : x.toNat < 10) (r1 : h.toNat < 10) (r2 : y.toNat < 11) (r3 : s.toNat < 11) (n1 : x ≠ h) (n4 : h ≠ y) :
    Hit (matchU128Sub p fl m live flow pc) (.macroOp .u128Sub 4 3 4 x h y s 0 0) 4 (!fl.hasCallReg) := by
  unfold matchU128Sub
  hits
  refine .first ?_
  hits

theorem hit_subB {x y h s : Reg} (hn : pc + 4 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 4 2 = true) (h0 : p.getSlot pc = .jcc64Reg .ge x y 1)
    (h1 : p.getSlot (pc + 1) = .alu64Imm .add h (-1) ∨ (p.version.swapSubImm = false ∧ p.getSlot (pc + 1) = .alu64Imm .sub h 1)) (h2 : p.getSlot (pc + 2) = .alu64Reg .sub x y)
    (h3 : p.getSlot (pc + 3) = .alu64Reg .sub h s) (r0 : x.toNat < 10) (r1 : h.toNat < 10) (r2 : y.toNat < 11) (r3 : s.toNat < 11) (n1 : x ≠ h) (n2 : x ≠ s) (n3 : h ≠ y) (n4 : h ≠ s) :
    Hit (matchU128Sub p fl m live flow pc) (.macroOp .u128Sub 4 3 4 x h y s 0 0) 4 (!fl.hasCallReg) := by
  unfold matchU128Sub
  hits
  refine .second (fun r h => ?_) ?_
  · peel
    all_goals same
  hits

theorem hit_satA {a b : Reg} (hn : pc + 4 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 4 0 = true) (h0 : p.getSlot pc = .jcc64Reg .ge a b 2)
    (h1 : p.getSlot (pc + 1) = .alu64Imm .mov a 0 ∨ p.getSlot (pc + 1) = .alu32Imm .mov a 0) (h2 : p.getSlot (pc + 2) = .ja 1) (h3 : p.getSlot (pc + 3) = .alu64Reg .sub a b)
    (r0 : a.toNat < 10) (r1 : b.toNat < 11) : Hit (matchSatSub64 p fl m live flow pc) (.macroOp .satSub64 4 2 3 a a b 0 0 0) 4 (!fl.hasCallReg) := by
  unfold matchSatSub64
  hits
  refine .first ?_
  hits

theorem hit_satB {a b d : Reg} (hn : pc + 4 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 4 0 = true)
    (h0 : p.getSlot pc = .alu64Imm .mov d 0 ∨ p.getSlot pc = .alu32Imm .mov d 0) (h1 : p.getSlot (pc + 1) = .jcc64Reg .lt a b 2) (h2 : p.getSlot (pc + 2) = .alu64Reg .mov d a)
    (h3 : p.getSlot (pc + 3) = .alu64Reg .sub d b) (r0 : d.toNat < 10) (r1 : a.toNat < 11) (r2 : b.toNat < 11) (n1 : d ≠ a) (n2 : d ≠ b) :
    Hit (matchSatSub64 p fl m live flow pc) (.macroOp .satSub64 4 4 2 d a b 0 0 0) 4 (!fl.hasCallReg) := by
  unfold matchSatSub64
  hits
  refine .second (fun r h => ?_) (.first ?_)
  · peel
    all_goals (rcases h0 with h0 | h0 <;> same)
  hits

theorem hit_satC {a b d : Reg} (hn : pc + 4 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 4 0 = true)
    (h0 : p.getSlot pc = .alu64Reg .mov d a) (h1 : p.getSlot (pc + 1) = .alu64Reg .sub d b) (h2 : p.getSlot (pc + 2) = .jcc64Reg .ge a b 1)
    (h3 : p.getSlot (pc + 3) = .alu64Imm .mov d 0 ∨ p.getSlot (pc + 3) = .alu32Imm .mov d 0) (r0 : d.toNat < 10) (r1 : a.toNat < 11) (r2 : b.toNat < 11) (n1 : d ≠ a) (n2 : d ≠ b) :
    Hit (matchSatSub64 p fl m live flow pc) (.macroOp .satSub64 4 3 4 d a b 0 0 0) 4 (!fl.hasCallReg) := by
  unfold matchSatSub64
  hits
  refine .second (fun r h => ?_) (.second (fun r h => ?_) ?_)
  · peel
    all_goals same
  · peel
    all_goals same
  hits

theorem hit_uMin644 {a b d : Reg} (hn : pc + 4 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 4 0 = true) (h0 : p.getSlot pc = .jcc64Reg .lt a b 2 ∨ p.getSlot pc = .jcc64Reg .gt b a 2)
    (h1 : p.getSlot (pc + 1) = .alu64Reg .mov d b) (h2 : p.getSlot (pc + 2) = .ja 1) (h3 : p.getSlot (pc + 3) = .alu64Reg .mov d a)
    (r0 : d.toNat < 10) (r1 : a.toNat < 11) (r2 : b.toNat < 11) : Hit (matchUMin64 p fl m live flow pc) (.macroOp .uMin64 4 2 3 d a b 0 0 0) 4 (!fl.hasCallReg) := by
  unfold matchUMin64
  refine .first ?_
  hits

theorem hit_uMin643 {a b d : Reg} (hn : pc + 3 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 3 0 = true) (h0 : p.getSlot pc = .alu64Reg .mov d a)
    (h1 : p.getSlot (pc + 1) = .jcc64Reg .lt a b 1 ∨ p.getSlot (pc + 1) = .jcc64Reg .gt b a 1) (h2 : p.getSlot (pc + 2) = .alu64Reg .mov d b)
    (r0 : d.toNat < 10) (r1 : a.toNat < 11) (r2 : b.toNat < 11) (n1 : d ≠ b) : Hit (matchUMin64 p fl m live flow pc) (.macroOp .uMin64 3 2 3 d a b 0 0 0) 3 (!fl.hasCallReg) := by
  have hw : (following p pc == branchReg64) = true := by
    rcases h1 with h | h <;> rw [follow h] <;> rfl
  unfold matchUMin64
  refine .second (fun r h => ?_) (.first ?_)
  · peel
    all_goals (rcases h1 with h1 | h1 <;> same)
  hits

theorem hit_uMin642 {b d : Reg} (hn : pc + 2 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 2 0 = true) (h0 : p.getSlot pc = .jcc64Reg .lt d b 1 ∨ p.getSlot pc = .jcc64Reg .gt b d 1)
    (h1 : p.getSlot (pc + 1) = .alu64Reg .mov d b)
    (r0 : d.toNat < 10) (r1 : b.toNat < 11) : Hit (matchUMin64 p fl m live flow pc) (.macroOp .uMin64 2 1 2 d d b 0 0 0) 2 (!fl.hasCallReg) := by
  unfold matchUMin64
  refine .second (fun r h => ?_) (.second (fun r h => ?_) ?_)
  · peel
    rename_i k _
    all_goals (rcases h0 with h0 | h0 <;> rcases k with k | k <;> same)
  · peel
    all_goals (rcases h0 with h0 | h0 <;> same)
  hits

theorem hit_uMax644 {a b d : Reg} (hn : pc + 4 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 4 0 = true) (h0 : p.getSlot pc = .jcc64Reg .gt a b 2 ∨ p.getSlot pc = .jcc64Reg .lt b a 2)
    (h1 : p.getSlot (pc + 1) = .alu64Reg .mov d b) (h2 : p.getSlot (pc + 2) = .ja 1) (h3 : p.getSlot (pc + 3) = .alu64Reg .mov d a)
    (r0 : d.toNat < 10) (r1 : a.toNat < 11) (r2 : b.toNat < 11) : Hit (matchUMax64 p fl m live flow pc) (.macroOp .uMax64 4 2 3 d a b 0 0 0) 4 (!fl.hasCallReg) := by
  unfold matchUMax64
  refine .first ?_
  hits

theorem hit_uMax643 {a b d : Reg} (hn : pc + 3 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 3 0 = true) (h0 : p.getSlot pc = .alu64Reg .mov d a)
    (h1 : p.getSlot (pc + 1) = .jcc64Reg .gt a b 1 ∨ p.getSlot (pc + 1) = .jcc64Reg .lt b a 1) (h2 : p.getSlot (pc + 2) = .alu64Reg .mov d b)
    (r0 : d.toNat < 10) (r1 : a.toNat < 11) (r2 : b.toNat < 11) (n1 : d ≠ b) : Hit (matchUMax64 p fl m live flow pc) (.macroOp .uMax64 3 2 3 d a b 0 0 0) 3 (!fl.hasCallReg) := by
  have hw : (following p pc == branchReg64) = true := by
    rcases h1 with h | h <;> rw [follow h] <;> rfl
  unfold matchUMax64
  refine .second (fun r h => ?_) (.first ?_)
  · peel
    all_goals (rcases h1 with h1 | h1 <;> same)
  hits

theorem hit_uMax642 {b d : Reg} (hn : pc + 2 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 2 0 = true) (h0 : p.getSlot pc = .jcc64Reg .gt d b 1 ∨ p.getSlot pc = .jcc64Reg .lt b d 1)
    (h1 : p.getSlot (pc + 1) = .alu64Reg .mov d b)
    (r0 : d.toNat < 10) (r1 : b.toNat < 11) : Hit (matchUMax64 p fl m live flow pc) (.macroOp .uMax64 2 1 2 d d b 0 0 0) 2 (!fl.hasCallReg) := by
  unfold matchUMax64
  refine .second (fun r h => ?_) (.second (fun r h => ?_) ?_)
  · peel
    rename_i k _
    all_goals (rcases h0 with h0 | h0 <;> rcases k with k | k <;> same)
  · peel
    all_goals (rcases h0 with h0 | h0 <;> same)
  hits

end Trjitt.Ir.FlatOptimizer
