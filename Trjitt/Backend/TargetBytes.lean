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
open Trjitt.Backend.X64PlannerCover (planIn)

/-- The compiler for host architecture `arch`: `1` is ARMv8-A, `2` is x86-64. `order` holds start slots of blocks to place first; ARMv8-A keeps the
    program's own order. -/
def compileFor (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  if arch == 1 then Arm64TargetCompile.compileArm64Target ir plan
  else if arch == 2 then X64Safe.compileSafe order ir plan
  else { code := ByteArray.empty, entryOffset := 0, pcOffsets := #[] }

/-- The x86-64 code for a plan that has its blocks in the order of the hint, with one set of tables for the check. -/
def laidBytes (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  match X64Safe.rewriteFast order ir plan with
  | none => FastFinalize.compileX64BytesFast ir plan
  | some ir => FastFinalize.compileX64BytesFast ir (planIn order ir)

/-- `X64Safe.compileSafe`, the code alone. -/
def safeBytes (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray := laidBytes order ir (X64Safe.laid order ir plan)

theorem compileX64_code (ir : PackedIrProg) (plan : MachPlan) : (X64Emit.compileX64 ir plan).code = FastFinalize.compileX64BytesFast ir plan := by
  rw [← FastFinalize.compileX64Bytes_eq_fast]; rfl

theorem safeBytes_eq (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : safeBytes order ir plan = (X64Safe.compileSafe order ir plan).code := by
  unfold safeBytes laidBytes X64Safe.compileSafe
  dsimp only
  generalize X64Safe.laid order ir plan = plan
  rw [X64Safe.rewriteFast_eq]
  by_cases h : X64Safe.accepts ir plan = true
  · rw [ite_eq_left h, ite_eq_left h]; exact (compileX64_code ir plan).symm
  · rw [ite_eq_right h, ite_eq_right h]; exact (compileX64_code (X64Safe.safeIr order ir plan) (planIn order (X64Safe.safeIr order ir plan))).symm

/-- The machine code alone. -/
def codeFor (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray := (compileFor arch order ir plan).code

def codeForFast (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  if arch == 1 then Arm64TargetCompile.targetBytes ir plan else if arch == 2 then safeBytes order ir plan else ByteArray.empty

@[csimp] theorem codeFor_eq_fast : @codeFor = @codeForFast := by
  funext arch order ir plan
  unfold codeFor compileFor codeForFast
  split
  · exact (Arm64TargetCompile.targetBytes_eq _ _).symm
  · split
    · exact (safeBytes_eq _ _ _).symm
    · rfl

/-- `imageOf`, with the plan made by `workers` threads. -/
def imageFor (workers : Nat) (arch : UInt32) (order : Array UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) :
    Except VerifyError ByteArray := do
  let ir := preset.pass.run (← FastFrontend.verifyAndLiftPacked ver cfg code entryPc)
  let bounds := FastFrontend.buildBlockBoundsCfg ir
  if arch == 2 then return laidBytes order ir (buildMachPlanWithWorkers workers ir { bounds with rpoOrder := order })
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
      show Except.ok (laidBytes order _ (planIn order _)) = _
      rw [← X64Safe.laid_eq]
      exact congrArg Except.ok (safeBytes_eq order _ _)
    · rfl

#trjitt_verify_axioms safeBytes_eq
#trjitt_verify_axioms codeFor_eq_fast
#trjitt_verify_axioms imageFor_eq

end Trjitt.Backend
