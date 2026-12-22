import Trjitt.Backend.ColdPoolDict

/-!
# Whether the shared stepper takes a block

`coldTakes` is the emitter's own test. When it fails the block's underfunded entry is a native copy (`X64NativeBlock`).
-/

namespace Trjitt.Backend.X64ColdBroke

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.ColdOp

/-- The pool takes the instructions of `[s, e)` as the run of a block that charges `cost`. -/
def coldTakes (ir : PackedIrProg) (s e cost : Nat) : Bool := ((ColdPool.init 0).appendRun ir s e cost).2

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

end Trjitt.Backend.X64ColdBroke
