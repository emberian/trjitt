import Trjitt.Backend.X64Cover
import Trjitt.Backend.Arm64CoverFast
import Trjitt.Backend.FastFinalize

/-!
# The bytes of the proved compilers

`compileFor`: the compiler of each host architecture, the one its target theorem is about (`X64Safe.target`, `Arm64TargetCompile.pipeline_adequate`).
`compileForFast` writes the same bytes and leaves out the maps nobody asked for. Hot code is emitted by one thread: the emitters' split over several is
tested against this order and not proved equal to it, so nothing that is shipped uses it.
-/

set_option autoImplicit false

namespace Trjitt.Backend

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend.X64PlannerCover (planIn)

/-- The compiler for host architecture `arch`: `1` is ARMv8-A, `2` is x86-64. `order` holds start slots of blocks to place first; ARMv8-A keeps the
    program's own order. -/
def compileFor (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  if arch == 1 then Arm64TargetCompile.compileArm64Target ir plan
  else if arch == 2 then X64Safe.compileIn order ir plan
  else { code := ByteArray.empty, entryOffset := 0, pcOffsets := #[] }

theorem compileX64_code (ir : PackedIrProg) (plan : MachPlan) : (X64Emit.compileX64 ir plan).code = FastFinalize.compileX64BytesFast ir plan := by
  rw [← FastFinalize.compileX64Bytes_eq_fast]; rfl

/-- The x86-64 code for the planner's plan is the one for the plan laid out as the hint says. -/
theorem code_x64 (order : Array UInt32) (ir : PackedIrProg) :
    (compileFor 2 order ir (X64PlannerCover.planOf ir)).code = FastFinalize.compileX64BytesFast ir (planIn order ir) := by
  show (X64Safe.compileIn order ir _).code = _
  rw [X64Safe.compileIn_eq]; exact compileX64_code ir _

/-- The machine code alone. -/
def codeFor (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray := (compileFor arch order ir plan).code

def codeForFast (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  if arch == 1 then Arm64TargetCompile.targetBytes ir plan else if arch == 2 then FastFinalize.compileX64BytesFast ir (X64Safe.laid order ir plan) else ByteArray.empty

@[csimp] theorem codeFor_eq_fast : @codeFor = @codeForFast := by
  funext arch order ir plan
  unfold codeFor compileFor codeForFast
  split
  · exact (Arm64TargetCompile.targetBytes_eq _ _).symm
  · split
    · unfold X64Safe.compileIn; exact compileX64_code _ _
    · rfl

/-- `imageOf`, with the plan made by `workers` threads. -/
def imageFor (workers : Nat) (arch : UInt32) (order : Array UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) :
    Except VerifyError ByteArray := do
  let ir := preset.pass.run (← FastFrontend.verifyAndLiftPacked ver cfg code entryPc)
  let bounds := FastFrontend.buildBlockBoundsCfg ir
  if arch == 2 then return FastFinalize.compileX64BytesFast ir (buildMachPlanWithWorkers workers ir { bounds with rpoOrder := order })
  return codeFor arch order ir (buildMachPlanWithWorkers workers ir bounds)

/-- **What a host gets is the image the target theorems speak of**, for every number of threads. -/
theorem imageFor_eq (workers : Nat) (arch : UInt32) (order : Array UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) :
    imageFor workers arch order preset ver cfg code entryPc = imageOf (compileFor arch order) preset ver cfg code entryPc := by
  unfold imageFor imageOf
  simp only [buildMachPlanWithWorkers_eq]
  cases FastFrontend.verifyAndLiftPacked ver cfg code entryPc with
  | error e => rfl
  | ok p =>
    show (if arch == 2 then _ else _) = _
    split
    · rename_i h
      obtain rfl : arch = 2 := by simpa using h
      exact congrArg Except.ok (code_x64 order (preset.pass.run p)).symm
    · rfl

#trjitt_verify_axioms codeFor_eq_fast
#trjitt_verify_axioms imageFor_eq

end Trjitt.Backend
