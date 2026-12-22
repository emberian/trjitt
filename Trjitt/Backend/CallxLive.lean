import Trjitt.Backend.MachPlan
import Trjitt.Backend.ReachProofs

/-!
# Indirect calls that can run

A `callx` in dead code is compiled and never reached. The planner drops blocks no path leads to, unless its walk from the entry meets
a `callx`, whose target may be any block. So the table of indirect targets is complete exactly when an indirect call can run.
-/

namespace Trjitt.Backend

open Trjitt.Sbpf Trjitt.Ir

/-- **An indirect call can run**: the program has one, and the planner's walk from the entry met it. When all are dead code the planner
    prunes, and the call table has no entry for the blocks it drops. -/
def CallxLive (ir : PackedIrProg) (plan : MachPlan) : Prop :=
  plan.hasCallReg = true ∧ Reach.mask ir (FastFrontend.buildBlockBoundsCfg ir) = none

instance (ir : PackedIrProg) (plan : MachPlan) : Decidable (CallxLive ir plan) := inferInstanceAs (Decidable (_ ∧ _))

end Trjitt.Backend
