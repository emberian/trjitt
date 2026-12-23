import Trjitt.Ir.TargetIrWf
import Trjitt.Backend.X64Replay
import Trjitt.Backend.WindowEdges
import Trjitt.Backend.MachPlanSliceProofs

/-!
# Programs the optimizer has not touched
-/

namespace Trjitt.Backend.X64PlannerCover

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.ColdOp Trjitt.Backend.MachPlanSliceProofs

/-- **A program the optimizer has not touched**: every slot holds an instruction or is the second one of an `lddw`. -/
structure Plain (ir : PackedIrProg) : Prop where
  slots : ∀ pc, pc < ir.numSlots → ir.getSlot pc = .empty ∨ ∃ i, ir.getSlot pc = .ofInsn i
  /-- Whole operations lead from slot 0 to instructions only. -/
  walk  : ∀ pc, pc < ir.numSlots → Reach.Strides ir 0 pc → ir.getSlot pc ≠ .empty

theorem getSlot_ge {ir : PackedIrProg} (wf : PackedIrWf ir) {pc : Nat} (h : ir.numSlots ≤ pc) : ir.getSlot pc = .empty := by
  unfold PackedIrProg.getSlot
  rw [PackedIrProg.getSlotRaw_eq_fast]
  unfold PackedIrProg.getSlotRawFast
  have := wf.slotsSize
  dsimp only
  rw [ite_eq_right (by omega)]
  rfl

theorem Plain.slot {ir : PackedIrProg} (P : Plain ir) (wf : PackedIrWf ir) (pc : Nat) : ir.getSlot pc = .empty ∨ ∃ i, ir.getSlot pc = .ofInsn i := by
  by_cases h : pc < ir.numSlots
  · exact P.slots pc h
  · exact .inl (getSlot_ge wf (by omega))

theorem ofInsn_meta (i : Insn) : (IrOpView.ofInsn i).slotStride = (IrOpView.ofInsn i).slotSpan ∧ (IrOpView.ofInsn i).maxCu = 1 ∧
    unitSlot (.ofInsn i) = true ∧ IrOpView.ofInsn i ≠ .empty ∧ ∀ w d off, IrOpView.ofInsn i ≠ .fastFrameLoad w d off := by
  cases i <;> exact ⟨rfl, rfl, rfl, (fun h => nomatch h), (fun _ _ _ h => nomatch h)⟩

theorem edge_none {ir : PackedIrProg} {p c : MachBlock} {k : SliceKind} (h : (p.slices[0]!).kind = .plain) : WindowEdges.edge? ir p c k = none := by
  cases he : WindowEdges.edge? ir p c k with
  | none => rfl
  | some k' =>
    have := (WindowEdges.edge_coverage he).2.1
    rw [h] at this
    cases k' <;> cases this

/-- The tag of an instruction is below those of window operations and macros. -/
theorem Plain.tag {ir : PackedIrProg} (P : Plain ir) (wf : PackedIrWf ir) (pc : Nat) : ¬ 24 ≤ machSlotTag ir pc := by
  intro h
  have hs := P.slot wf pc
  unfold machSlotTag at h
  unfold PackedIrProg.getSlot at hs
  revert h hs
  generalize ir.getSlotRaw pc = r
  intro h hs
  dsimp only at hs
  unfold IrOpView.decodeSlot at hs
  split at hs
  all_goals first
    | (rename_i e; rw [e] at h; exact absurd h (by decide))
    | (rcases hs with hs | ⟨i, hs⟩
       · cases hs
       · cases i <;> cases hs)

end Trjitt.Backend.X64PlannerCover
