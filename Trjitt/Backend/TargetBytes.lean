import Trjitt.Backend.X64Cover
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
once, from their headers, in the form in which the emitter reads them. -/

/-- The emitter's input with its blocks in an array. One thread makes them. The emitter runs on one thread, and a block that came from
    another costs it an atomic operation at every count: with four threads a compile took as long and a fifth more processor time. -/
def stored (inp : X64Stream.Input) : X64Stream.Input :=
  let blocks := Array.ofFn (n := inp.headers.size) fun i => inp.block i.val
  { inp with block := fun i => blocks[i]?.getD default }

theorem stored_eq (ir : PackedIrProg) (cfg : CfgSummary) : stored (X64Stream.build ir cfg) = X64Stream.build ir cfg := by
  unfold stored
  dsimp only
  congr 1
  funext i
  by_cases h : i < (X64Stream.build ir cfg).headers.size
  · rw [Array.getElem?_ofFn, dite_eq_left h]; rfl
  · rw [Array.getElem?_ofFn, dite_eq_right h, Option.getD_none]
    show default = (Option.map _ (X64Stream.build ir cfg).headers[i]?).getD default
    rw [Array.getElem?_eq_none (by omega)]
    rfl

/-- The image of the plan for `(ir, cfg)`. -/
def x64Bytes (ir : PackedIrProg) (cfg : CfgSummary) : ByteArray :=
  let (cb, offs) := (X64Emit.layout 1 ir (stored (X64Stream.build ir cfg)) (invertNext := true)).1
  FastFinalize.finalizeX64BytesFast cb offs (X64Emit.mkFixedTargets ir.numSlots).pcTable

theorem x64Bytes_eq (ir : PackedIrProg) (cfg : CfgSummary) :
    x64Bytes ir cfg = FastFinalize.compileX64BytesFast ir (buildMachPlan ir cfg) := by
  unfold x64Bytes
  rw [stored_eq, X64Stream.build_eq]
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
  rw [X64Stream.build_flags]

/-- `imageOf`, with the plan made by `workers` threads. -/
def imageFor (workers : Nat) (arch : UInt32) (order : Array UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) :
    Except VerifyError ByteArray := do
  let ir := preset.pass.run (← FastFrontend.verifyAndLiftPacked ver cfg code entryPc)
  if arch == 2 then return x64Bytes ir { FastFrontend.buildCallFlagsCfg ir with rpoOrder := order }
  if arch == 1 then
    let bounds := { FastFrontend.buildBlockBoundsCfg ir with rpoOrder := order }
    let plan := if workers ≤ 1 then buildMachPlan ir bounds else buildMachPlanWithWorkers workers ir bounds
    return Arm64TargetCompile.targetBytes ir plan
  return ByteArray.empty

/-- **What a host gets is the image the target theorems speak of**, for every number of threads. -/
theorem imageFor_eq (workers : Nat) (arch : UInt32) (order : Array UInt32) (preset : OptPreset) (ver : Version) (cfg : AgaveConfig) (code : ByteArray) (entryPc : Nat) :
    imageFor workers arch order preset ver cfg code entryPc = imageOf (compileFor arch order) preset ver cfg code entryPc := by
  unfold imageFor imageOf
  simp only [buildMachPlanWithWorkers_eq, ite_self, x64Bytes_flags]
  simp only [x64Bytes_eq]
  cases FastFrontend.verifyAndLiftPacked ver cfg code entryPc with
  | error e => rfl
  | ok p =>
    show (if arch == 2 then _ else if arch == 1 then _ else _) = _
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
      rfl

#trjitt_verify_axioms codeFor_eq_fast
#trjitt_verify_axioms X64Stream.build_flags
#trjitt_verify_axioms x64Bytes_eq
#trjitt_verify_axioms imageFor_eq

end Trjitt.Backend
