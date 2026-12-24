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

/-- `imageB` without the maps nobody asked for. The buffer whose branches are looked at is the one that is returned. -/
def imageBytes (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  let out := compileArm64Body ir plan
  if outputOk ir plan out then FastFinalize.applyArm64FixupsFast out.1 out.2 else ByteArray.empty

theorem imageBytes_eq (ir : PackedIrProg) (plan : MachPlan) : imageBytes ir plan = (imageB ir plan).code := by
  unfold imageBytes imageB outputB
  dsimp only
  cases outputOk ir plan (compileArm64Body ir plan)
  · rfl
  · exact (FastFinalize.compileArm64Bytes_eq_fast ir plan).symm

/-- The image of the program's text. -/
def sourceBytes (order : Array UInt32) (ir : PackedIrProg) : ByteArray := match recover ir with
  | some b => imageBytes b (planIn order b)
  | none => ByteArray.empty

theorem sourceBytes_eq (order : Array UInt32) (ir : PackedIrProg) : sourceBytes order ir = (match recover ir with
    | some b => imageB b (planIn order b)
    | none => refused : CompiledArtifact).code := by
  unfold sourceBytes
  cases recover ir with
  | none => rfl
  | some b => exact imageBytes_eq b _

/-- `compileLaid` in the same way. -/
def targetBytes (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  if keyFree ir then
    let out := compileArm64Body ir plan
    if outputOk ir plan out then FastFinalize.applyArm64FixupsFast out.1 out.2 else sourceBytes order ir
  else sourceBytes order ir

theorem targetBytes_eq (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : targetBytes order ir plan = (compileLaid order ir plan).code := by
  unfold targetBytes compileLaid outputB
  dsimp only
  cases keyFree ir with
  | false => exact sourceBytes_eq order ir
  | true =>
    cases outputOk ir plan (compileArm64Body ir plan) with
    | false => exact sourceBytes_eq order ir
    | true => exact (FastFinalize.compileArm64Bytes_eq_fast ir plan).symm

#trjitt_verify_axioms targetBytes_eq

end Trjitt.Backend.Arm64TargetCompile
