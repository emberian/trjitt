import Trjitt.Ir.FrontWalk
import Trjitt.Ir.QuickFrontProof
import Trjitt.Backend.X64Cover
import Trjitt.Backend.X64Laid
import Trjitt.Backend.Arm64CoverFast
import Trjitt.Backend.FastFinalize
import Trjitt.Backend.Arm64FastFinalize
import Trjitt.Backend.Arm64FastFinalize

/-!
# The bytes of the proved compilers

`compileFor`: the compiler of each host architecture, the one its target theorem is about (`X64Safe.target`, `Arm64TargetCompile.pipeline_adequate`).
`compileForFast` writes the same bytes and leaves out the maps nobody asked for. Hot code is emitted by one thread: the emitters' split over several is
tested against this order and not proved equal to it, so nothing that is shipped uses it.
-/

set_option autoImplicit false

namespace Trjitt.Backend

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend.X64PlannerCover (planOf planIn)

/-- The compiler for host architecture `arch`: `1` is ARMv8-A, `2` is x86-64. `order` holds start slots of blocks to place first. -/
def compileFor (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  if arch == 1 then Arm64TargetCompile.compileArm64Target order ir plan
  else if arch == 2 then X64Safe.compileIn order ir plan
  else { code := ByteArray.empty, entryOffset := 0, pcOffsets := #[] }

theorem compileX64_code (ir : PackedIrProg) (plan : MachPlan) : (X64Emit.compileX64 ir plan).code = FastFinalize.compileX64BytesFast ir plan := by
  rw [← FastFinalize.compileX64Bytes_eq_fast]; rfl

/-- The x86-64 code for the planner's plan is the one for the plan laid out as the hint says. -/
theorem code_x64 (order : Array UInt32) (ir : PackedIrProg) :
    (compileFor 2 order ir (X64PlannerCover.planOf ir)).code = FastFinalize.compileX64BytesFast ir (planIn order ir) := by
  show (X64Safe.compileIn order ir _).code = _
  rw [X64Safe.compileIn_eq]; exact compileX64_code ir _

theorem code_arm64 (order : Array UInt32) (ir : PackedIrProg) :
    (compileFor 1 order ir (planOf ir)).code = Arm64TargetCompile.targetBytes ir (planIn order ir) := by
  show (Arm64TargetCompile.compileArm64Target order ir _).code = _
  unfold Arm64TargetCompile.compileArm64Target
  rw [X64Safe.laid_eq]; exact (Arm64TargetCompile.targetBytes_eq _ _).symm

/-- The machine code alone. -/
def codeFor (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray := (compileFor arch order ir plan).code

def codeForFast (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  if arch == 1 then Arm64TargetCompile.targetBytes ir (X64Safe.laid order ir plan) else if arch == 2 then FastFinalize.compileX64BytesFast ir (X64Safe.laid order ir plan) else ByteArray.empty

@[csimp] theorem codeFor_eq_fast : @codeFor = @codeForFast := by
  funext arch order ir plan
  unfold codeFor compileFor codeForFast
  split
  · exact (Arm64TargetCompile.targetBytes_eq _ _).symm
  · split
    · unfold X64Safe.compileIn; exact compileX64_code _ _
    · rfl

/-! ## x86-64 without a stored plan

The emitter reads the planner's blocks three times (shared window checks, vector plan, code) and never the planner's fault table. So the blocks are made
once, with their headers, in the form in which the emitter reads them (`X64StreamWalk.buildRecs`), by one thread: a block that came from another costs the
emitter an atomic operation at every count. -/

/-- The image of the plan for `(ir, cfg)`. -/
def x64Bytes (ir : PackedIrProg) (cfg : CfgSummary) : ByteArray :=
  let (cb, offs) := (X64Laid.code ir cfg).1.1
  FastFinalize.finalizeX64BytesFast cb offs (X64Emit.mkFixedTargets ir.numSlots).pcTable

theorem x64Bytes_eq (ir : PackedIrProg) (cfg : CfgSummary) :
    x64Bytes ir cfg = FastFinalize.compileX64BytesFast ir (buildMachPlan ir cfg) := by
  unfold x64Bytes
  rw [X64Laid.code_eq, X64Stream.build_eq]
  rfl

/-- The x86-64 planner cuts the blocks itself and reads the flags and the order alone. -/
theorem X64Stream.build_flags (ir : PackedIrProg) (order : Array UInt32) :
    X64Stream.build ir { FastFrontend.buildCallFlagsCfg ir with rpoOrder := order } =
      X64Stream.build ir { FastFrontend.buildBlockBoundsCfg ir with rpoOrder := order } := by
  obtain ⟨h1, h2, h3⟩ := FastFrontend.buildCallFlagsCfg_flags ir
  unfold X64Stream.build directBounds Reach.mask
  dsimp only
  rw [h1, h2, h3]
  rfl

theorem x64Bytes_flags (ir : PackedIrProg) (order : Array UInt32) :
    x64Bytes ir { FastFrontend.buildCallFlagsCfg ir with rpoOrder := order } =
      x64Bytes ir { FastFrontend.buildBlockBoundsCfg ir with rpoOrder := order } := by
  unfold x64Bytes
  rw [X64Laid.code_eq, X64Laid.code_eq, X64Stream.build_flags]

/-- The image of a program behind the optimizer, with the plan made by `workers` threads. `flags` are those of `ir`. -/
@[inline] def imageBytes (workers : Nat) (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (flags : CfgSummary) : ByteArray :=
  if arch == 2 then x64Bytes ir { flags with rpoOrder := order }
  else if arch == 1 then
    let bounds := { FastFrontend.buildBlockBoundsCfg ir with rpoOrder := order }
    let plan := if workers ≤ 1 then buildMachPlan ir bounds else buildMachPlanWithWorkers workers ir bounds
    Arm64TargetCompile.targetBytes ir plan
  else ByteArray.empty

/-- `imageOf` for a text whose calls the host's two tables name (`none`: they are resolved). Quick goes from the text to the lowered slots in two walks
(`QuickFront.front`), Full by the verifier, the lift and its optimizer. -/
def imageForCalls (workers : Nat) (arch : UInt32) (order : Array UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (calls : Option (ByteArray × ByteArray))
    (code : ByteArray) (entryPc : Nat) : Except VerifyError ByteArray :=
  match preset with
  | .quick => do
    let (ir, flags) ← QuickFront.front ver cfg calls code entryPc
    return imageBytes workers arch order ir flags
  | .full => do
    let ir := FlatOptimizer.run (← FastFrontend.verifyAndLiftPacked ver cfg (QuickFront.callsOf ver calls code) entryPc)
    return imageBytes workers arch order ir (FastFrontend.buildCallFlagsCfg ir)

/-- `imageOf`, with the plan made by `workers` threads. -/
def imageFor (workers : Nat) (arch : UInt32) (order : Array UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) :
    Except VerifyError ByteArray := imageForCalls workers arch order preset ver cfg none code entryPc

theorem imageForCalls_eq (workers : Nat) (arch : UInt32) (order : Array UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (calls : Option (ByteArray × ByteArray))
    (code : ByteArray) (entryPc : Nat) :
    imageForCalls workers arch order preset ver cfg calls code entryPc = imageOf (compileFor arch order) preset ver cfg (QuickFront.callsOf ver calls code) entryPc := by
  have pass : imageForCalls workers arch order preset ver cfg calls code entryPc = (do
      let ir := preset.pass.run (← FastFrontend.verifyAndLiftPacked ver cfg (QuickFront.callsOf ver calls code) entryPc)
      return imageBytes workers arch order ir (FastFrontend.buildCallFlagsCfg ir)) := by
    unfold imageForCalls
    cases preset with
    | full => exact FlatOptimizer.bind_run (fun ir => imageBytes workers arch order ir (FastFrontend.buildCallFlagsCfg ir)) ver cfg (QuickFront.callsOf ver calls code) entryPc
    | quick =>
      dsimp only
      rw [QuickFront.front_eq]
      cases FastFrontend.verifyAndLiftPacked ver cfg (QuickFront.callsOf ver calls code) entryPc <;> rfl
  rw [pass]
  unfold imageBytes imageOf
  generalize QuickFront.callsOf ver calls code = code
  simp only [buildMachPlanWithWorkers_eq, ite_self, x64Bytes_flags]
  simp only [x64Bytes_eq]
  cases FastFrontend.verifyAndLiftPacked ver cfg code entryPc with
  | error e => rfl
  | ok p =>
    show Except.ok (if arch == 2 then _ else if arch == 1 then _ else _) = _
    split
    · rename_i h
      obtain rfl : arch = 2 := by simpa using h
      exact congrArg Except.ok (code_x64 order (preset.pass.run p)).symm
    split
    · rename_i h
      obtain rfl : arch = 1 := by simpa using h
      exact congrArg Except.ok (code_arm64 order (preset.pass.run p)).symm
    · rename_i h2 h1
      show _ = Except.ok (compileFor arch order _ _).code
      unfold compileFor
      rw [ite_eq_right h1, ite_eq_right h2]

/-- **What a host gets is the image the target theorems speak of**, for every number of threads. -/
theorem imageFor_eq (workers : Nat) (arch : UInt32) (order : Array UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) :
    imageFor workers arch order preset ver cfg code entryPc = imageOf (compileFor arch order) preset ver cfg code entryPc :=
  imageForCalls_eq workers arch order preset ver cfg none code entryPc

#trjitt_verify_axioms codeFor_eq_fast
#trjitt_verify_axioms X64Stream.build_flags
#trjitt_verify_axioms x64Bytes_eq
#trjitt_verify_axioms imageForCalls_eq
#trjitt_verify_axioms imageFor_eq

end Trjitt.Backend
