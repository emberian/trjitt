import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.ColdPoolDict
import Trjitt.Backend.X64Replay

/-!
# Whether the shared stepper takes a block

`coldTakes` is what the pool says of a run. The x86-64 emitter offers it only a run the stepper replays as the guest runs it: `runTakes`. When
that fails the slice behind a failed guard is a native copy (`X64NativeSlots`).
-/

namespace Trjitt.Backend.X64ColdBroke

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.ColdOp

theorem go_takes (ir : PackedIrProg) (e cost : Nat) : ∀ (fuel : Nat) (p q : ColdPool) (pc count : Nat),
    (ColdPool.appendRun.go ir e cost p pc count fuel).2 = (ColdPool.appendRun.go ir e cost q pc count fuel).2 := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro p q pc count
    rw [ColdPool.appendRun.go, ColdPool.appendRun.go]
    split
    · split <;> rfl
    · simp only [inline]
      cases decodeColdIrSlot ir pc false with
      | error => rfl
      | ok r =>
        obtain ⟨stride, pair⟩ := r
        dsimp only
        split
        · split <;> rfl
        · cases pair with
          | none => rfl
          | some t => obtain ⟨w, lit⟩ := t; exact ih _ _ _ _

/-- What the pool holds has no say in whether it takes a run. -/
theorem takes_any (p : ColdPool) {ir : PackedIrProg} {s e cost : Nat} (h : coldTakes ir s e cost = true) :
    (p.appendRun ir s e cost).2 = true := (go_takes ir e cost _ p (ColdPool.init 0) s 0).trans h

theorem runTakes_yes {ir : PackedIrProg} {s e cost : Nat} (h : runTakes ir s e cost = true) :
    X64ColdMacro.replays ir s e = true ∧ coldTakes ir s e cost = true := Bool.and_eq_true_iff.mp h

theorem runTakes_no {ir : PackedIrProg} {s e cost : Nat} (h : X64ColdMacro.replays ir s e = true) (hn : runTakes ir s e cost = false) :
    coldTakes ir s e cost = false := by unfold runTakes at hn; rwa [h, Bool.true_and] at hn

end Trjitt.Backend.X64ColdBroke
