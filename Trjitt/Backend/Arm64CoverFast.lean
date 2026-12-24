import Trjitt.Backend.Arm64Cover
import Trjitt.Backend.FastFinalize
import Trjitt.Backend.Arm64FastFinalize
import Trjitt.Backend.Arm64FastFinalize

/-!
# The ARM64 compiler, as it is run

`targetBytes` emits a program once and looks at the branches of that buffer. `targetBytes_eq`: it writes the bytes of `compileLaid`.
-/

set_option autoImplicit false

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp
open Trjitt.Backend.X64PlannerCover (planIn)

namespace Trjitt.Backend.Arm64TargetCompile

open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64Cold Trjitt.Backend.Arm64CoverCheck

/-- `compileLaid`, without the maps nobody asked for. The buffer whose branches are looked at is the one that is returned. -/
def targetBytes (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  let source := fun (_ : Unit) => match recover ir with
    | some b => FastFinalize.compileArm64BytesFast b (planIn order b)
    | none => FastFinalize.compileArm64BytesFast ir plan
  if keyFree ir then
    let out := compileArm64Body ir plan
    if outputOk ir plan out then FastFinalize.applyArm64FixupsFast out.1 out.2 else source ()
  else source ()

theorem targetBytes_eq (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : targetBytes order ir plan = (compileLaid order ir plan).code := by
  unfold targetBytes compileLaid outputB
  dsimp only
  cases keyFree ir <;> cases outputOk ir plan (compileArm64Body ir plan) <;>
    first
      | exact (FastFinalize.compileArm64Bytes_eq_fast ir plan).symm
      | (cases recover ir <;> exact (FastFinalize.compileArm64Bytes_eq_fast _ _).symm)

#trjitt_verify_axioms targetBytes_eq

end Trjitt.Backend.Arm64TargetCompile
