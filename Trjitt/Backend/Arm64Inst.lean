-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.Arm64TargetCompile
import Trjitt.Backend.VerifiedTarget

/-!
# The ARM64 backend is a verified target

`targetIn`: `compileArm64`, on the plan in the order of a layout hint, for every program in the contract. `codeFits` says that the branches of the image reach, which every image below 1 MiB satisfies.
`compileArm64Target`, which the C interface calls, answers with this image or with none (`target_image`).
-/

set_option autoImplicit false

namespace Trjitt.Backend.Arm64Safe

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64AdequacyBundle Trjitt.Backend.Arm64TargetCompile Trjitt.Backend.Arm64CoverCheck

/-- The plan as the compiler lays it out. -/
theorem laidIn (order : Array UInt32) {ir : PackedIrProg} {plan : MachPlan} (h : TargetIrWf ir) (hp : CanonicalPlanWf packedSemantics ir plan) :
    LaidPlanWf packedSemantics ir (X64Safe.laid order ir plan) := laid_wf order h hp.laid

/-- **Every program has an adequate image**, whatever the layout hint, once its branches reach. -/
def adequateIn (s : Arm64Site) (order : Array UInt32) {ir : PackedIrProg} {plan : MachPlan} (h : TargetIrWf ir) (hp : CanonicalPlanWf packedSemantics ir plan)
    (hcode : codeFits s (compileArm64 ir (X64Safe.laid order ir plan)))
    (policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop := by table_policy) :
    AdequateFor ir (X64Safe.laid order ir plan) policy :=
  laidAdequate h (laidIn order h hp) (hcode.2.elim (outputB_of_small h (laidIn order h hp)) fun k => k _ _ rfl)

/-- **The ARM64 backend with layout hints**, which may come from anywhere: `order` is any function of the program. -/
@[instance_reducible] def targetIn (order : PackedIrProg → Array UInt32) : VerifiedTarget Arm64Site ArmHostedState packedSemantics where
  Host := fun s art ver cfg sys => Arm64Host s art ver cfg sys X64HostOracle.TableOk
  hostMachine := fun h => h.machine
  codeLoaded := codeLoaded
  codeFits := codeFits
  compile := fun _ ir plan => compileArm64 ir (X64Safe.laid (order ir) ir plan)
  compile_sim := fun s _ _ _ host hir hp hsys hf => (adequateIn (policy := X64HostOracle.TableOk) s _ hir hp hf).sim s host hsys
  adequacy := {
    archWf := Arm64SiteWf
    archWf_inhabited := ⟨_, siteWf_inhabited 0⟩
    abiEntryRel := fun h vm m => Entered h vm m
    atCleanReturn := atCleanReturn
    readExitCode := readExitCode
    readRemCu := readRemCu
    readHaltPc := readHaltPc
    readRetR0 := readRetR0
    codeFits_of_small := fun s art _ h => codeFits_of_small s art h
    abi_entry_nonvacuous := fun _ _ _ _ _ hs hir _ hsys _ _ hm hr hS hsz =>
      host_entered hs hsz hsys hm hr hir.noGaps hir.callDepth_pos hir.callDepth_lt hir.frameSize_lt hS
    abi_entry_loads_code := fun _ _ _ e => e.at'.1
    sim_accepts_abi_entry := fun s _ _ _ host hir hp hsys hf _ _ he e => (adequateIn (policy := X64HostOracle.TableOk) s _ hir hp hf).accepts s host hsys he e
    entry_loads_code := fun s _ _ _ host hir hp hsys hf _ _ h => (adequateIn (policy := X64HostOracle.TableOk) s _ hir hp hf).loads s host hsys h
    sim_observes_halt := fun s _ _ _ host hir hp hsys hf _ _ _ h =>
      have ⟨h1, h2, h3, h4, h5, h6⟩ := observed_reads host.ctx ((adequateIn (policy := X64HostOracle.TableOk) s _ hir hp hf).holds s host hsys h).1
      ⟨h1, h2, h3, h4, fun _ => h5, h6⟩ }

/-- **The ARM64 backend.** -/
@[instance_reducible] instance target : VerifiedTarget Arm64Site ArmHostedState packedSemantics := targetIn fun _ => #[]

/-- **What the C interface returns is the image of this backend**, if it returns one, and that image fits. -/
theorem target_image (s : Arm64Site) (order : PackedIrProg → Array UInt32) {ir : PackedIrProg} {plan : MachPlan} (h : (compileArm64Target (order ir) ir plan).code.size ≠ 0) :
    compileArm64Target (order ir) ir plan = (targetIn order).compile s ir plan ∧ outputB ir (X64Safe.laid (order ir) ir plan) = true :=
  have k := compiled_reach h
  ⟨compile_fast k, k⟩

#trjitt_verify_axioms targetIn
#trjitt_verify_axioms target
#trjitt_verify_axioms target_image

end Trjitt.Backend.Arm64Safe
