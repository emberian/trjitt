import Trjitt.Backend.X64CoverFast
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
open Trjitt.Backend.X64PlannerCover (planOf)

/-- The compiler for host architecture `arch`: `1` is ARMv8-A, `2` is x86-64. -/
def compileFor (arch : UInt32) (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  if arch == 1 then Arm64TargetCompile.compileArm64Target ir plan
  else if arch == 2 then X64Safe.compileSafe ir plan
  else { code := ByteArray.empty, entryOffset := 0, pcOffsets := #[] }

/-- `X64Safe.compileSafe`, with one set of tables for the check. -/
def safeBytes (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  match X64Safe.rewriteFast ir plan with
  | none => FastFinalize.compileX64BytesFast ir plan
  | some ir => FastFinalize.compileX64BytesFast ir (planOf ir)

theorem compileX64_code (ir : PackedIrProg) (plan : MachPlan) : (X64Emit.compileX64 ir plan).code = FastFinalize.compileX64BytesFast ir plan := by
  rw [← FastFinalize.compileX64Bytes_eq_fast]; rfl

theorem safeBytes_eq (ir : PackedIrProg) (plan : MachPlan) : safeBytes ir plan = (X64Safe.compileSafe ir plan).code := by
  unfold safeBytes X64Safe.compileSafe
  rw [X64Safe.rewriteFast_eq]
  by_cases h : X64Safe.accepts ir plan = true
  · rw [ite_eq_left h, ite_eq_left h]; exact (compileX64_code ir plan).symm
  · rw [ite_eq_right h, ite_eq_right h]; exact (compileX64_code (X64Safe.safeIr ir plan) (planOf (X64Safe.safeIr ir plan))).symm

/-- The machine code alone. -/
def codeFor (arch : UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray := (compileFor arch ir plan).code

def codeForFast (arch : UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  if arch == 1 then Arm64TargetCompile.targetBytes ir plan else if arch == 2 then safeBytes ir plan else ByteArray.empty

@[csimp] theorem codeFor_eq_fast : @codeFor = @codeForFast := by
  funext arch ir plan
  unfold codeFor compileFor codeForFast
  split
  · exact (Arm64TargetCompile.targetBytes_eq _ _).symm
  · split
    · exact (safeBytes_eq _ _).symm
    · rfl

/-- `imageOf`, with the plan made by `workers` threads. -/
def imageFor (workers : Nat) (arch : UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) :
    Except VerifyError ByteArray := do
  let ir := preset.pass.run (← FastFrontend.verifyAndLiftPacked ver cfg code entryPc)
  return codeFor arch ir (buildMachPlanWithWorkers workers ir (FastFrontend.buildBlockBoundsCfg ir))

/-- **What a host gets is the image the target theorems speak of**, for every number of threads. -/
theorem imageFor_eq (workers : Nat) (arch : UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) :
    imageFor workers arch preset ver cfg code entryPc = imageOf (compileFor arch) preset ver cfg code entryPc := by
  unfold imageFor imageOf
  simp only [buildMachPlanWithWorkers_eq]
  rfl

#trjitt_verify_axioms safeBytes_eq
#trjitt_verify_axioms codeFor_eq_fast
#trjitt_verify_axioms imageFor_eq

end Trjitt.Backend
