import Trjitt.Backend.Arm64Cover
import Trjitt.Backend.FastFinalize
import Trjitt.Backend.Arm64FastFinalize

/-!
# The ARM64 compiler, as it is run

`targetBytes` emits a program once and looks at the branches of that buffer. `targetBytes_eq`: it writes the bytes of `compileLaid`.
-/

set_option autoImplicit false

open Trjitt.Sbpf Trjitt.Ir Trjitt.Backend Trjitt.Backend.Arm64Emit Trjitt.Backend.ColdOp

namespace Trjitt.Backend.Arm64TargetCompile

open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64Cold Trjitt.Backend.Arm64CoverCheck

/-- `compileLaid` without the maps nobody asked for. The buffer whose branches are looked at is the one that is returned. -/
def targetBytes (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  let out := compileArm64Body ir plan
  if outputOk ir plan out then FastFinalize.applyArm64FixupsFast out.1 out.2 else ByteArray.empty

theorem targetBytes_eq (ir : PackedIrProg) (plan : MachPlan) : targetBytes ir plan = (compileLaid ir plan).code := by
  unfold targetBytes compileLaid outputB
  dsimp only
  cases outputOk ir plan (compileArm64Body ir plan)
  · rfl
  · exact (FastFinalize.compileArm64Bytes_eq_fast ir plan).symm

#trjitt_verify_axioms targetBytes_eq

end Trjitt.Backend.Arm64TargetCompile
