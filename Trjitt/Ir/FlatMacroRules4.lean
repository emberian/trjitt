-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroFire
import Trjitt.Tactics.OpenPrivate

/-! # A select and a truth value -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.Ir.IrOpView

open_private Trjitt.Ir.following Trjitt.Ir.Following.branchImm64 Trjitt.Ir.Following.branchReg64 Trjitt.Ir.Following.imm64 Trjitt.Ir.Following.imm32 from Trjitt.Ir.MacroRules

variable {p : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {pc : Nat} {flow : ExactFlow}

theorem view_at_imm {x : IrOpView} {c : JmpCond} {a : Reg} {o : Int16} {i : Int32} (h : x = .jcc64Imm c a o i) : viewJcc64At x o = some ⟨c, true, a, 0, i, ⟨h⟩⟩ := by
  subst h; exact dite_eq_left (rfl : o = o)
theorem view_at_reg {x : IrOpView} {c : JmpCond} {a b : Reg} {o : Int16} (h : x = .jcc64Reg c a b o) : viewJcc64At x o = some ⟨c, false, a, b, 0, ⟨h⟩⟩ := by
  subst h; exact dite_eq_left (rfl : o = o)

/-- A comparison of `a` with the register `b`, or with the constant `i` if `isImm`. -/
def jccBy (isImm : Bool) (c : JmpCond) (a b : Reg) (o : Int16) (i : Int32) : IrOpView := if isImm then .jcc64Imm c a o i else .jcc64Reg c a b o

theorem view_at {x : IrOpView} {t : Bool} {c : JmpCond} {a b : Reg} {o : Int16} {i : Int32} (h : x = jccBy t c a b o i) (hz : if t then b = 0 else i = 0) :
    ∃ e, viewJcc64At x o = some ⟨c, t, a, b, i, e⟩ := by
  cases t
  · obtain rfl : i = 0 := hz
    exact ⟨_, view_at_reg h⟩
  · obtain rfl : b = 0 := hz
    exact ⟨_, view_at_imm h⟩

theorem follow_at {t : Bool} {c : JmpCond} {a b : Reg} {o : Int16} {i : Int32} (h : p.getSlot (pc + 1) = jccBy t c a b o i) :
    (following p pc == branchImm64 || following p pc == branchReg64) = true := by
  rw [follow h]; cases t <;> rfl

/-- The code of the comparison in a macro. -/
def cselArg (t : Bool) (c : JmpCond) (b : Reg) : UInt32 := (jmpCondToU8 c).toUInt32 ||| ((if t then (1 : UInt32) else 0) <<< 8) ||| (b.toUInt32 <<< 16)
def csetArg (t : Bool) (c : JmpCond) (yes : Bool) : UInt32 := (jmpCondToU8 c).toUInt32 ||| ((if t then (1 : UInt32) else 0) <<< 8) ||| ((if !yes then (1 : UInt32) else 0) <<< 16)

theorem hit_csel4 {t : Bool} {c : JmpCond} {a b d x y : Reg} {i : Int32} (hn : pc + 4 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 4 0 = true)
    (h0 : p.getSlot pc = jccBy t c a b 2 i) (hz : if t then b = 0 else i = 0) (h1 : p.getSlot (pc + 1) = .alu64Reg .mov d y) (h2 : p.getSlot (pc + 2) = .ja 1)
    (h3 : p.getSlot (pc + 3) = .alu64Reg .mov d x) (r0 : d.toNat < 10) (r1 : a.toNat < 11) (r2 : b.toNat < 11) (r3 : x.toNat < 11) (r4 : y.toNat < 11) :
    Hit (matchCsel64 p fl m live flow pc) (.macroOp .csel64 4 2 3 d a x y (cselArg t c b) i.toUInt32) 4 (!fl.hasCallReg) := by
  obtain ⟨e, hv⟩ := view_at h0 hz
  unfold matchCsel64
  refine .first ?_
  hits
  refine Hit.view hv ?_
  hits

theorem hit_csel3 {t : Bool} {c : JmpCond} {a b d x y : Reg} {i : Int32} (hn : pc + 3 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 3 0 = true)
    (h0 : p.getSlot pc = .alu64Reg .mov d x) (h1 : p.getSlot (pc + 1) = jccBy t c a b 1 i) (hz : if t then b = 0 else i = 0)
    (h2 : p.getSlot (pc + 2) = .alu64Reg .mov d y) (r0 : d.toNat < 10) (r1 : a.toNat < 11) (r2 : b.toNat < 11) (r3 : x.toNat < 11) (r4 : y.toNat < 11)
    (ne : d = x ∨ (d ≠ a ∧ (t = true ∨ d ≠ b) ∧ d ≠ y)) :
    Hit (matchCsel64 p fl m live flow pc) (.macroOp .csel64 3 2 3 d a x y (cselArg t c b) i.toUInt32) 3 (!fl.hasCallReg) := by
  obtain ⟨e, hv⟩ := view_at h1 hz
  have hw := follow_at h1
  unfold matchCsel64
  refine .second (fun r h => ?_) (.first ?_)
  · clear hv
    cases t <;> simp only [jccBy, ↓reduceIte, Bool.false_eq_true] at h1 <;> misses
  hits
  refine Hit.view hv ?_
  hits

theorem hit_csel2 {t : Bool} {c : JmpCond} {a b d y : Reg} {i : Int32} (hn : pc + 2 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 2 0 = true)
    (h0 : p.getSlot pc = jccBy t c a b 1 i) (hz : if t then b = 0 else i = 0) (h1 : p.getSlot (pc + 1) = .alu64Reg .mov d y)
    (r0 : d.toNat < 10) (r1 : a.toNat < 11) (r2 : b.toNat < 11) (r4 : y.toNat < 11) :
    Hit (matchCsel64 p fl m live flow pc) (.macroOp .csel64 2 1 2 d a d y (cselArg t c b) i.toUInt32) 2 (!fl.hasCallReg) := by
  obtain ⟨e, hv⟩ := view_at h0 hz
  unfold matchCsel64
  refine .second (fun r h => ?_) (.second (fun r h => ?_) ?_)
  · clear hv
    cases t <;> simp only [jccBy, ↓reduceIte, Bool.false_eq_true] at h0 <;> misses
  · clear hv
    cases t <;> simp only [jccBy, ↓reduceIte, Bool.false_eq_true] at h0 <;> misses
  hits
  refine Hit.view hv ?_
  hits

theorem hit_cset4 {t : Bool} {c : JmpCond} {a b d : Reg} {i : Int32} (yes : Bool) (hn : pc + 4 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 4 0 = true)
    (h0 : p.getSlot pc = jccBy t c a b 2 i) (hz : if t then b = 0 else i = 0)
    (h1 : p.getSlot (pc + 1) = .alu64Imm .mov d (if !yes then 1 else 0) ∨ p.getSlot (pc + 1) = .alu32Imm .mov d (if !yes then 1 else 0)) (h2 : p.getSlot (pc + 2) = .ja 1)
    (h3 : p.getSlot (pc + 3) = .alu64Imm .mov d (if yes then 1 else 0) ∨ p.getSlot (pc + 3) = .alu32Imm .mov d (if yes then 1 else 0))
    (r0 : d.toNat < 10) (r1 : a.toNat < 11) (r2 : b.toNat < 11) :
    Hit (matchBoolCset64 p fl m live flow pc) (.macroOp .boolCset64 4 2 3 d a b 0 (csetArg t c yes) i.toUInt32) 4 (!fl.hasCallReg) := by
  obtain ⟨e, hv⟩ := view_at h0 hz
  have hw : (following p pc == imm64 || following p pc == imm32) = true := by
    rcases h1 with h | h <;> rw [follow h] <;> rfl
  unfold matchBoolCset64
  refine .first ?_
  hits
  refine Hit.view hv ?_
  have h1' := h1
  rcases h1' with h1' | h1' <;> hits
  all_goals
    refine Hit.view (view_bool (!yes) h1) ?_
    refine Hit.view (view_bool yes h3) ?_
    refine Hit.guard ⟨r0, r1, r2, by simp⟩ ?_
    hits

theorem hit_cset3 {t : Bool} {c : JmpCond} {a b d : Reg} {i : Int32} (yes : Bool) (hn : pc + 3 ≤ p.numSlots) (hf : diamondInteriorSafe p flow pc 3 0 = true)
    (h0 : p.getSlot pc = .alu64Imm .mov d (if yes then 1 else 0) ∨ p.getSlot pc = .alu32Imm .mov d (if yes then 1 else 0))
    (h1 : p.getSlot (pc + 1) = jccBy t c a b 1 i) (hz : if t then b = 0 else i = 0)
    (h2 : p.getSlot (pc + 2) = .alu64Imm .mov d (if !yes then 1 else 0) ∨ p.getSlot (pc + 2) = .alu32Imm .mov d (if !yes then 1 else 0))
    (r0 : d.toNat < 10) (r1 : a.toNat < 11) (r2 : b.toNat < 11) (n1 : d ≠ a) (n2 : t = true ∨ d ≠ b) :
    Hit (matchBoolCset64 p fl m live flow pc) (.macroOp .boolCset64 3 2 3 d a b 0 (csetArg t c yes) i.toUInt32) 3 (!fl.hasCallReg) := by
  obtain ⟨e, hv⟩ := view_at h1 hz
  have hw := follow_at h1
  unfold matchBoolCset64
  refine .second (fun r h => ?_) ?_
  · clear hv hw
    cases t <;> simp only [jccBy, ↓reduceIte, Bool.false_eq_true] at h1 <;> misses
  hits
  refine Hit.view hv ?_
  have h0' := h0
  rcases h0' with h0' | h0' <;> hits
  all_goals
    refine Hit.view (view_bool yes h0) ?_
    refine Hit.view (view_bool (!yes) h2) ?_
    refine Hit.guard ⟨r0, r1, r2, rfl, n1, n2⟩ ?_
    hits

end Trjitt.Ir.FlatOptimizer
