import Trjitt.Backend.X64PlanDefs
import Trjitt.Backend.MachPlan
import Trjitt.Backend.ReachProofs

/-!
# Indirect calls that can run

A `callx` in dead code is compiled and never reached. The planner drops blocks no path leads to, unless its walk from the entry meets
a `callx`, whose target may be any block. So the table of indirect targets is complete exactly when an indirect call can run.
-/

namespace Trjitt.Backend

open Trjitt.Sbpf Trjitt.Ir

end Trjitt.Backend
