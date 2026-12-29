-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FrontWalk
import Trjitt.Ir.QuickFront
import Trjitt.Ir.FlatOptimizer
import Trjitt.Backend.X64Cover
import Trjitt.Backend.X64Laid
import Trjitt.Backend.Arm64CoverFast
import Trjitt.Backend.FastFinalize
import Trjitt.Backend.Arm64FastFinalize

/-!
# The bytes of the proved compilers

`compileFor`: the compiler of each host architecture, the one its target theorem is about (`X64Safe.target`, `Arm64TargetCompile.pipeline_adequate`).
`codeForFast` writes the same bytes and leaves out the maps nobody asked for (`TargetBytesProofs` proves `imageFor_eq`).
-/

set_option autoImplicit false

namespace Trjitt.Backend

open Trjitt.Sbpf Trjitt.Ir

/-- The compiler for host architecture `arch`: `1` is ARMv8-A, `2` is x86-64. `order` holds start slots of blocks to place first. -/
def compileFor (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  if arch == 1 then Arm64TargetCompile.compileArm64Target order ir plan
  else if arch == 2 then X64Safe.compileIn order ir plan
  else { code := ByteArray.empty, entryOffset := 0, pcOffsets := #[] }

theorem compileX64_code (ir : PackedIrProg) (plan : MachPlan) : (X64Emit.compileX64 ir plan).code = FastFinalize.compileX64BytesFast ir plan := by
  rw [← FastFinalize.compileX64Bytes_eq_fast]; rfl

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

#trjitt_verify_axioms codeFor_eq_fast

/-! ## x86-64 without a stored plan -/

/-- The image of the plan for `(ir, cfg)`. -/
def x64Bytes (ir : PackedIrProg) (cfg : CfgSummary) : ByteArray :=
  let (cb, offs) := (X64Laid.code ir cfg).1.1
  FastFinalize.finalizeX64BytesFast cb offs (X64Emit.mkFixedTargets ir.numSlots).pcTable

/-- The image of a program behind the optimizer, with the plan made by `workers` threads. `flags` are those of `ir`. -/
@[inline] def imageBytes (workers : Nat) (arch : UInt32) (order : Array UInt32) (ir : PackedIrProg) (flags : CfgSummary) : ByteArray :=
  if arch == 2 then x64Bytes ir { flags with rpoOrder := order }
  else if arch == 1 then
    let bounds := { FastFrontend.buildBlockBoundsCfg ir with rpoOrder := order }
    let plan := if workers ≤ 1 then buildMachPlan ir bounds else buildMachPlanWithWorkers workers ir bounds
    Arm64TargetCompile.targetBytes ir plan
  else ByteArray.empty

/-- `imageOf` for a text whose calls the host's two tables name (`none`: they are resolved). -/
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

end Trjitt.Backend
