import Trjitt.Backend.Arm64ColdCheck
import Trjitt.Backend.X64ColdMidWitness

/-!
# An ARM64 program with indirect calls and slots in the middle of a block

The program of `X64ColdMidWitness`: `callx r2; exit; mov64 r0, 1; ja +0; add64 r0, 2; div64 r0, r1; exit`, where slots 3, 5 and 6 are in the
middle of a block. `textOk`: what the ARM64 simulation asks of a program's text can be had. `served`: the stepper takes its underfunded
blocks, too. `refused`: without the leader behind the `callx`, a callee would return into the middle of a block, and the check says no.
-/

namespace Trjitt.Backend.Arm64ColdMidWitness

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.Arm64Cold Trjitt.Backend.Arm64CoverCheck
open Trjitt.Backend.X64ColdMidWitness (ir plan)

set_option maxRecDepth 8192

theorem planned : planB ir plan = true := by decide +kernel

theorem served : stepperB ir plan = true := by decide +kernel

/-- **What indirect calls ask of a program's text** holds of a planned one. -/
theorem textOk : TextOk ir plan := middleB_sound (Bool.and_eq_true_iff.mp served).2 ⟨X64ColdMidWitness.shape.2.1, by decide +kernel⟩

/-- The same slots without the leader at slot 1. -/
def ir' : PackedIrProg := { ir with leaders := ⟨7, ByteArray.mk #[0x15]⟩ }

theorem refused : middleB ir' (buildMachPlan ir' { (default : CfgSummary) with hasCallReg := true }) = false := by decide +kernel

#trjitt_verify_axioms textOk
#trjitt_verify_axioms refused

end Trjitt.Backend.Arm64ColdMidWitness
