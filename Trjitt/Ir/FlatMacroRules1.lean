-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroFire

/-! # Rules on straight code: shifts, sums, quotients by constants -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.Ir.IrOpView
open Trjitt.Backend.BitVecBridges (maskWidthOfInt32)
variable {p : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {pc : Nat}

theorem hit_lea_add {d r : Reg} {i : Int32} (hn : pc + 2 ≤ p.numSlots) (hi : noInteriorLeaders p pc 1 = true) (h0 : p.getSlot pc = .alu64Reg .mov d r)
    (h1 : p.getSlot (pc + 1) = .alu64Imm .add d i) (hd : d.toNat < 10) (hr : r.toNat < 11) (ne : d ≠ r) :
    Hit (matchLeaImm64 p fl m live pc) (.macroOp .leaImm64 2 2 2 d r 0 0 i.toUInt32 0) 2 false := by
  unfold matchLeaImm64
  hits

theorem hit_lea_sub {d r : Reg} {i : Int32} (hn : pc + 2 ≤ p.numSlots) (hi : noInteriorLeaders p pc 1 = true) (h0 : p.getSlot pc = .alu64Reg .mov d r)
    (h1 : p.getSlot (pc + 1) = .alu64Imm .sub d i) (hd : d.toNat < 10) (hr : r.toNat < 11) (ne : d ≠ r) (hv : p.version.swapSubImm = false) (hm : i.toInt > -2147483648) :
    Hit (matchLeaImm64 p fl m live pc) (.macroOp .leaImm64 2 2 2 d r 0 0 (-i).toUInt32 0) 2 false := by
  unfold matchLeaImm64
  hits

theorem hit_zext3 {d r : Reg} {i : Int32} (hn : pc + 3 ≤ p.numSlots) (hi : noInteriorLeaders p pc 2 = true) (h0 : p.getSlot pc = .alu64Reg .mov d r)
    (h1 : p.getSlot (pc + 1) = .alu64Imm .lsh d i) (h2 : p.getSlot (pc + 2) = .alu64Imm .rsh d i) (hd : d.toNat < 10) (hr : r.toNat < 11) (hw : i = 32 ∨ i = 48 ∨ i = 56) :
    Hit (matchZextShift64 p fl m live pc) (.macroOp .zextShift64 3 3 3 d r 0 0 (if i == 56 then 8 else if i == 48 then 16 else 32) 0) 3 false := by
  unfold matchZextShift64
  refine .first ?_
  hits

theorem hit_zext2 {d : Reg} {i : Int32} (hn : pc + 2 ≤ p.numSlots) (hi : noInteriorLeaders p pc 1 = true)
    (h0 : p.getSlot pc = .alu64Imm .lsh d i) (h1 : p.getSlot (pc + 1) = .alu64Imm .rsh d i) (hd : d.toNat < 10) (hw : i = 32 ∨ i = 48 ∨ i = 56) :
    Hit (matchZextShift64 p fl m live pc) (.macroOp .zextShift64 2 2 2 d d 0 0 (if i == 56 then 8 else if i == 48 then 16 else 32) 0) 2 false := by
  unfold matchZextShift64
  refine .second (fun r h => ?_) ?_
  · peel
    all_goals same
  hits

theorem hit_sext3 {d r : Reg} {i : Int32} (hn : pc + 3 ≤ p.numSlots) (hi : noInteriorLeaders p pc 2 = true) (h0 : p.getSlot pc = .alu64Reg .mov d r)
    (h1 : p.getSlot (pc + 1) = .alu64Imm .lsh d i) (h2 : p.getSlot (pc + 2) = .alu64Imm .arsh d i) (hd : d.toNat < 10) (hr : r.toNat < 11) (hw : i = 32 ∨ i = 48 ∨ i = 56) :
    Hit (matchSextShift64 p fl m live pc) (.macroOp .sextShift64 3 3 3 d r 0 0 (if i == 56 then 8 else if i == 48 then 16 else 32) 0) 3 false := by
  unfold matchSextShift64
  refine .first ?_
  hits

theorem hit_sext2 {d : Reg} {i : Int32} (hn : pc + 2 ≤ p.numSlots) (hi : noInteriorLeaders p pc 1 = true)
    (h0 : p.getSlot pc = .alu64Imm .lsh d i) (h1 : p.getSlot (pc + 1) = .alu64Imm .arsh d i) (hd : d.toNat < 10) (hw : i = 32 ∨ i = 48 ∨ i = 56) :
    Hit (matchSextShift64 p fl m live pc) (.macroOp .sextShift64 2 2 2 d d 0 0 (if i == 56 then 8 else if i == 48 then 16 else 32) 0) 2 false := by
  unfold matchSextShift64
  refine .second (fun r h => ?_) ?_
  · peel
    all_goals same
  hits

theorem hit_udiv64 {a : AluOp} {d : Reg} {i : Int32} (hn : pc + 1 ≤ p.numSlots) (h0 : p.getSlot pc = .alu64Imm a d i) (ha : a = .div ∨ a = .mod) (hd : d.toNat < 10) (hz : i.toUInt32 ≠ 0) :
    Hit (matchConstUdiv64 p fl m live pc) (.macroOp .constUdiv64 1 1 1 d 0 0 0 ((if a == .mod then 1 else 0) ||| (if p.version.enablePqr then 2 else 0)) i.toUInt32) 1 false := by
  unfold matchConstUdiv64
  hits

theorem hit_udiv32 {a : AluOp} {d : Reg} {i : Int32} (hn : pc + 1 ≤ p.numSlots) (h0 : p.getSlot pc = .alu32Imm a d i) (ha : a = .div ∨ a = .mod) (hd : d.toNat < 10) (hz : i.toUInt32 ≠ 0) :
    Hit (matchConstUdiv32 p fl m live pc) (.macroOp .constUdiv32 1 1 1 d 0 0 0 (if a == .mod then 1 else 0) i.toUInt32) 1 false := by
  unfold matchConstUdiv32
  hits

theorem view_width {i : Int32} {w : Nat} (h : maskWidthOfInt32 i = some w) : ∃ x, viewMaskWidth i = some ⟨w, x⟩ := by
  unfold viewMaskWidth
  split
  · rename_i e; rw [h] at e; cases e; exact ⟨_, rfl⟩
  · rename_i e; rw [h] at e; cases e

theorem hit_ubfx3 {d r : Reg} {i j : Int32} {w : Nat} (hn : pc + 3 ≤ p.numSlots) (hi : noInteriorLeaders p pc 2 = true) (h0 : p.getSlot pc = .alu64Reg .mov d r)
    (h1 : p.getSlot (pc + 1) = .alu64Imm .rsh d i) (h2 : p.getSlot (pc + 2) = .alu64Imm .and d j) (hd : d.toNat < 10) (hr : r.toNat < 11)
    (hw : maskWidthOfInt32 j = some w) (i1 : 1 ≤ i.toInt) (i2 : i.toInt < 64) (i3 : i.toInt.toNat + w ≤ 64) :
    Hit (matchUbfx64 p fl m live pc) (.macroOp .ubfx64 3 3 3 d r 0 0 i.toInt.toNat.toUInt32 w.toUInt32) 3 false := by
  unfold matchUbfx64
  refine .first ?_
  obtain ⟨x, hw⟩ := view_width hw
  iterate 4 hit1
  hits
  refine Hit.view hw ?_
  hits

theorem hit_ubfx2 {d : Reg} {i j : Int32} {w : Nat} (hn : pc + 2 ≤ p.numSlots) (hi : noInteriorLeaders p pc 1 = true)
    (h0 : p.getSlot pc = .alu64Imm .rsh d i) (h1 : p.getSlot (pc + 1) = .alu64Imm .and d j) (hd : d.toNat < 10)
    (hw : maskWidthOfInt32 j = some w) (i1 : 1 ≤ i.toInt) (i2 : i.toInt < 64) (i3 : i.toInt.toNat + w ≤ 64) :
    Hit (matchUbfx64 p fl m live pc) (.macroOp .ubfx64 2 2 2 d d 0 0 i.toInt.toNat.toUInt32 w.toUInt32) 2 false := by
  unfold matchUbfx64
  refine .second (fun r h => ?_) ?_
  · peel
    all_goals same
  obtain ⟨x, hw⟩ := view_width hw
  hits
  refine Hit.view hw ?_
  hits

/-- `mov t, x; t <<= i; d += t`, and `t` dies. -/
theorem hit_shiftAddA {d x t : Reg} {i : Int32} (hn : pc + 3 ≤ p.numSlots) (hi : noInteriorLeaders p pc 2 = true) (h0 : p.getSlot pc = .alu64Reg .mov t x)
    (h1 : p.getSlot (pc + 1) = .alu64Imm .lsh t i) (h2 : p.getSlot (pc + 2) = .alu64Reg .add d t) (hd : d.toNat < 10) (hx : x.toNat < 11) (ht : t.toNat < 10) (ne : t ≠ d)
    (i1 : 1 ≤ i.toInt) (i2 : i.toInt ≤ 3) (hk : isRegDeadAt live p.numSlots (pc + 3) t = true) :
    Hit (matchShiftAdd64 p fl m live pc) (.macroOp .shiftAdd64 3 3 3 d d x 0 i.toInt.toNat.toUInt32 0) 3 false := by
  unfold matchShiftAdd64
  refine .first ?_
  hits

theorem hit_shiftAddB {d x b : Reg} {i : Int32} (hn : pc + 3 ≤ p.numSlots) (hi : noInteriorLeaders p pc 2 = true) (h0 : p.getSlot pc = .alu64Reg .mov d x)
    (h1 : p.getSlot (pc + 1) = .alu64Imm .lsh d i) (h2 : p.getSlot (pc + 2) = .alu64Reg .add d b) (hd : d.toNat < 10) (hx : x.toNat < 11) (hb : b.toNat < 11) (ne : d ≠ b)
    (i1 : 1 ≤ i.toInt) (i2 : i.toInt ≤ 3) :
    Hit (matchShiftAdd64 p fl m live pc) (.macroOp .shiftAdd64 3 3 3 d b x 0 i.toInt.toNat.toUInt32 0) 3 false := by
  unfold matchShiftAdd64
  refine .second (fun r h => ?_) (.first ?_)
  · peel
    all_goals (same; split_ands; subst_vars; contradiction)
  hits

theorem hit_shiftAddC {d x : Reg} {i : Int32} (hn : pc + 2 ≤ p.numSlots) (hi : noInteriorLeaders p pc 1 = true)
    (h0 : p.getSlot pc = .alu64Imm .lsh x i) (h1 : p.getSlot (pc + 1) = .alu64Reg .add d x) (hd : d.toNat < 10) (hx : x.toNat < 10) (ne : x ≠ d)
    (i1 : 1 ≤ i.toInt) (i2 : i.toInt ≤ 3) (hk : isRegDeadAt live p.numSlots (pc + 2) x = true) :
    Hit (matchShiftAdd64 p fl m live pc) (.macroOp .shiftAdd64 2 2 2 d d x 0 i.toInt.toNat.toUInt32 0) 2 false := by
  unfold matchShiftAdd64
  refine .second (fun r h => ?_) (.second (fun r h => ?_) ?_)
  · peel
    all_goals same
  · peel
    all_goals same
  hits

end Trjitt.Ir.FlatOptimizer
