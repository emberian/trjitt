-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.TargetBytes
import Trjitt.Backend.TextImage
import Trjitt.Ir.QuickFrontProof

/-!
# Equivalence of `TargetBytes` to the target compilers (`compileFor` / `imageOf`)
-/

set_option autoImplicit false

namespace Trjitt.Backend

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend.X64PlannerCover (planOf planIn)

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

#trjitt_verify_axioms X64Stream.build_flags
#trjitt_verify_axioms x64Bytes_eq
#trjitt_verify_axioms imageForCalls_eq
#trjitt_verify_axioms imageFor_eq

end Trjitt.Backend
