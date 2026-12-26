-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.GeneralMiddleend
import Trjitt.Ir.BaseOffsetFold

/-!
# The base-offset fold in front of a backend

`BaseOffsetFold.baseOffsetFoldPass` keeps what a program computes. A backend also asks for `TargetIrWf`, and the pass had no
theorem for it, so it could stand in no pipeline whose image is proved. It rewrites accesses to accesses, before anything is
fused: `offsets_wf` is what `VerifiedFrontend.Pipeline.prepend` asks for.
-/

set_option autoImplicit false

namespace Trjitt.Ir.GeneralMiddleend
open Sbpf Backend.Reach BaseOffsetFold

theorem offsets_slot {v : Version} {n pc : Nat} {u t : IrOpView} (h : BaseOffsetSlotRel u t) : Slot v n pc u t := by
  cases h with
  | refl => exact .refl
  | ldx _ _ _ _ _ b hb =>
    refine ⟨rfl, rfl, (fun c => by rcases c with c | c <;> cases c), (fun c => by cases c), (fun ok => ?_), fun _ => ⟨rfl, rfl, rfl⟩⟩
    simp only [IrOpView.operandOk, Bool.and_eq_true] at ok ⊢
    exact ⟨ok.1, decide_eq_true hb⟩
  | stx _ _ _ _ _ b hb =>
    refine ⟨rfl, rfl, (fun c => by rcases c with c | c <;> cases c), (fun c => by cases c), (fun ok => ?_), fun _ => ⟨rfl, rfl, rfl⟩⟩
    simp only [IrOpView.operandOk, Bool.and_eq_true] at ok ⊢
    exact ⟨decide_eq_true hb, ok.2⟩
  | stImm _ _ _ _ _ b hb =>
    refine ⟨rfl, rfl, (fun c => by rcases c with c | c <;> cases c), (fun c => by cases c), (fun ok => ?_), fun _ => ⟨rfl, rfl, rfl⟩⟩
    simp only [IrOpView.operandOk] at ok ⊢
    exact decide_eq_true hb

/-- **The fold keeps `TargetIrWf` of a program with nothing fused, and fuses nothing.** -/
theorem offsets_wf (p : PackedIrProg) (h : TargetIrWf p) (f : Fresh p) :
    TargetIrWf (baseOffsetFoldPass.run p) ∧ Fresh (baseOffsetFoldPass.run p) :=
  ⟨transport h (baseOffsetFoldPass_hdr p) (fun i _ => offsets_slot (baseOffsetFoldPass_slotRel p i)) fun i hi => .of_not (f i hi).1,
    baseOffsetFoldPass_fresh p f⟩

#trjitt_verify_axioms offsets_wf

end Trjitt.Ir.GeneralMiddleend
