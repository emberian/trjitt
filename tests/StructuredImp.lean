-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Frontend.StructuredImp
import Trjitt.Backend.X64LoopWitness

/-!
# Native executions of the StructuredImp doubling loop

Evaluate the input-specific bounds in the kernel. The backend's general
size and relocation proofs then cover the shared helpers and finalization.
Both witnesses include the loaded code, an ABI call and a nonempty native
execution returning sixteen with ninety-one units left.
-/

set_option autoImplicit false

namespace Trjitt.StructuredImp.Doubling
open Sbpf Ir Backend
open X64DriverTotal (sHot drvInp)
open X64EntryLive (callAbi callAbi_call)
open X64HostOracle (registerHost registerHost_serves)
open X64OpSimCall (oracleEnv)
open X64AdequacyBundle (Site HostedState Host)
open Arm64AdequacyBundle (Arm64Site ArmHostedState Arm64Host)

private abbrev plan := ExportsProved.planFor optimized
private def hot := sHot optimized (drvInp plan)

private theorem wf : TargetIrWf optimized :=
  frontend.optimized (p := source) .quick lowered_ok

private theorem header : optimized.version = .v0 ∧ optimized.cfg = config := by
  decide +kernel

private theorem start : 11 ≤ input.regs.size := by decide +kernel

private theorem stack : (input.vm 0).mem =
    canonicalStackGuestMem optimized.version (optimized.cfg.maxCallDepth * optimized.cfg.stackFrameSize) := by
  rw [header.1, header.2]; rfl

private theorem fp : (input.vm 0).getReg 10 = 0x200000000 + optimized.cfg.stackFrameSize.toUInt64 := by
  rw [header.2]; decide +kernel

private theorem stack_size : optimized.cfg.maxCallDepth * optimized.cfg.stackFrameSize ≤ 2 ^ 20 := by
  rw [header.2]; decide +kernel

private theorem units : UnitsOk (input.vm 0) := by unfold UnitsOk; decide +kernel

private theorem x64_host {art : CompiledArtifact} (size : 3 * art.code.size < 2 ^ 31) :
    ∃ (site : Site) (host : Host site art optimized.version optimized.cfg defaultSyscallHandler)
      (m : HostedState), X64AdequacyBundle.Entered host (input.vm 0) m := by
  let arch := X64Target.arch
  let abi := callAbi optimized.cfg.maxCallDepth
  have hcall := callAbi_call (prof := arch.profile) (cfg := optimized.cfg) (img := art.code)
    wf.callDepth_lt (Nat.le_trans stack_size (by decide +kernel)) stack (by omega)
  have st := X64AdequacyBundle.stackOk_canonical wf.noGaps wf.callDepth_pos wf.frameSize_lt
    stack_size stack fp
  exact ⟨⟨arch, abi⟩,
    ⟨registerHost _ _ (oracleEnv abi) defaultSyscallHandler_registerSyscalls,
      registerHost_serves _ _ _ defaultSyscallHandler_registerSyscalls, hcall.wf, hcall.room,
      hcall.pre.env.imgFits, fun h => nomatch h⟩,
    ((X64Adequacy.abiEntry abi art.code 0 (input.vm 0), 0), .of (input.vm 0)),
    hcall, rfl, st, units⟩

private theorem arm64_host {art : CompiledArtifact} (size : art.code.size < 2 ^ 20) :
    ∃ (site : Arm64Site) (host : Arm64Host site art optimized.version optimized.cfg defaultSyscallHandler)
      (m : ArmHostedState), Arm64AdequacyBundle.Entered host (input.vm 0) m :=
  ⟨_, Arm64AdequacyBundle.host_entered (Arm64AdequacyBundle.siteWf_inhabited 0) size
    defaultSyscallHandler_registerSyscalls stack fp wf.noGaps wf.callDepth_pos wf.callDepth_lt
    wf.frameSize_lt stack_size⟩

private theorem x64_fit_of {ir : PackedIrProg}
    (h : X64ColdFits.ColdFront (OptPreset.quick.pass.run ir) (ExportsProved.planFor (OptPreset.quick.pass.run ir))) :
    3 * (VerifiedFrontend.image 2 .quick 1 #[] ir).code.size < 2 ^ 31 := by
  let optimized := OptPreset.quick.pass.run ir
  change 3 * (X64Safe.compileIn #[] optimized (VerifiedFrontend.plan 1 optimized)).code.size < 2 ^ 31
  rw [VerifiedFrontend.plan_eq]
  change 3 * (X64Safe.compileIn #[] optimized (X64PlannerCover.planOf optimized)).code.size < 2 ^ 31
  rw [X64Safe.compileIn_eq, X64PlannerCover.planIn_empty]
  exact X64ProgramWitness.Spin.small_of h

private theorem arm64_fit_of {ir : PackedIrProg}
    (w : TargetIrWf (OptPreset.quick.pass.run ir))
    (h : let i := OptPreset.quick.pass.run ir
         0 < (Arm64Driver.fin i (ExportsProved.planFor i)).1.bytes.size ∧
           (Arm64Driver.fin i (ExportsProved.planFor i)).1.bytes.size < 2 ^ 20) :
    0 < (VerifiedFrontend.image 1 .quick 1 #[] ir).code.size ∧
      (VerifiedFrontend.image 1 .quick 1 #[] ir).code.size < 2 ^ 20 := by
  dsimp only at h
  rw [← Arm64CoverCheck.code_size] at h
  have hp := buildMachPlan_canonicalWf _ w.toPackedIrWf w.numSlots_lt
  have fit := Arm64CoverCheck.outputB_of_small w hp.laid h.2
  have laid (i : PackedIrProg) (m : MachPlan) : X64Safe.laid #[] i m = m := rfl
  simp only [VerifiedFrontend.image, VerifiedFrontend.Pipeline.quick,
    VerifiedFrontend.Pipeline.preset, ExportsProved.compileFor_arm64,
    Arm64TargetCompile.compileArm64Target, laid, VerifiedFrontend.plan_eq, ExportsProved.planFor,
    Arm64TargetCompile.compile_fast fit]
  exact h

def X64Run : Prop :=
  ∃ (site : Site) (host : Host site x64 optimized.version optimized.cfg defaultSyscallHandler)
    (m : HostedState) (k : Nat) (m' : HostedState),
    X64AdequacyBundle.Entered host (input.vm 0) m ∧ X64AdequacyBundle.codeLoaded site m x64 ∧
    1 ≤ k ∧ StepN host.machine k m m' ∧ X64Adequacy.atCleanReturn site.abi m'.1.1 ∧
    X64Adequacy.readExitCode site.abi m'.1.1 = ExitCode.ok.toUInt32 ∧
    X64Adequacy.readRetR0 site.abi m'.1.1 = 16 ∧ X64Adequacy.readRemCu site.abi m'.1.1 = 91

def Arm64Run : Prop :=
  ∃ (site : Arm64Site) (host : Arm64Host site arm64 optimized.version optimized.cfg defaultSyscallHandler)
    (m : ArmHostedState) (k : Nat) (m' : ArmHostedState),
    Arm64AdequacyBundle.Entered host (input.vm 0) m ∧ Arm64AdequacyBundle.codeLoaded site m arm64 ∧
    1 ≤ k ∧ StepN host.machine k m m' ∧ Arm64AdequacyBundle.atCleanReturn site m' ∧
    Arm64AdequacyBundle.readExitCode site m' = ExitCode.ok.toUInt32 ∧
    Arm64AdequacyBundle.readRetR0 site m' = 16 ∧ Arm64AdequacyBundle.readRemCu site m' = 91

private theorem x64_run_of (fit : 3 * (VerifiedFrontend.image 2 .quick 1 #[] packed).code.size < 2 ^ 31) : X64Run := by
  obtain ⟨site, host, m, hm⟩ := x64_host fit
  obtain ⟨t, run, ret, cu⟩ := source_run
  obtain ⟨loc, endRun⟩ := structuredImp_x64_machine_sound .quick 1 #[] lowered_ok fit
    defaultSyscallHandler_targetWf default_independent host start hm run
  rcases endRun with ⟨k, m', hk, steps, clean, obs, _⟩ | ⟨bad, -⟩
  · exact ⟨site, host, m, k, m', hm, hm.loaded, hk, steps, clean,
      obs.exit (by decide +kernel), (obs.r0 rfl).trans ret, obs.cu.trans cu⟩
  · cases bad

private theorem arm64_run_of
    (fit : 0 < (VerifiedFrontend.image 1 .quick 1 #[] packed).code.size ∧
      (VerifiedFrontend.image 1 .quick 1 #[] packed).code.size < 2 ^ 20) : Arm64Run := by
  obtain ⟨site, host, m, hm⟩ := arm64_host fit.2
  obtain ⟨t, run, ret, cu⟩ := source_run
  obtain ⟨loc, endRun⟩ := structuredImp_arm64_machine_sound .quick 1 #[] lowered_ok
    (Nat.ne_of_gt fit.1) defaultSyscallHandler_targetWf default_independent host start hm run
  rcases endRun with ⟨k, m', hk, steps, clean, obs, _⟩ | ⟨bad, -⟩
  · exact ⟨site, host, m, k, m', hm, hm.at'.1, hk, steps, clean,
      obs.exit (by decide +kernel), (obs.r0 rfl).trans ret, obs.cu.trans cu⟩
  · cases bad

section Bounds
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- The kernel computes just the program-specific part of the x86 emitter.
There are no replay tasks. The bound on shared code is uniform. -/
private theorem hot_facts : plan.hasCallReg = false ∧ hot.cb.bytes.size ≤ 2 ^ 19 ∧
    hot.sharedStubs.size ≤ 2 ^ 8 ∧
    (hot.exitStubs.size ≤ 2 ^ 16 ∧ hot.faultStubs.size ≤ 2 ^ 16 ∧ hot.faultDescs.size ≤ 2 ^ 16) ∧
    (hot.coldRawPool.words.size ≤ 2 ^ 19 ∧ hot.coldRawPool.refs.size ≤ 2 ^ 19) ∧
    hot.coldDeopts.toList = [] ∧ optimized.numSlots + 2 * plan.blocks.size < 2 ^ 30 := by
  decide +kernel

private theorem arm_size : 0 < (Arm64Driver.fin optimized plan).1.bytes.size ∧
    (Arm64Driver.fin optimized plan).1.bytes.size < 2 ^ 20 := by
  decide +kernel

end Bounds

theorem x64_run : X64Run := by
  obtain ⟨a, b, c, d, e, f, g⟩ := hot_facts
  have front : X64ColdFits.ColdFront optimized plan :=
    X64ProgramWitness.Spin.front_of_plain a b c d e f g
  exact x64_run_of (x64_fit_of (ir := packed) front)

theorem arm64_run : Arm64Run := arm64_run_of (arm64_fit_of (ir := packed) wf arm_size)

#trjitt_verify_axioms x64_run
#trjitt_verify_axioms arm64_run

end Trjitt.StructuredImp.Doubling

namespace Trjitt.StructuredImp.Tests
open Sbpf Ir Backend

private def initial : State :=
  { regs := #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000008], cu := 100,
    mem := canonicalStackGuestMem .v0 8 }

/-- Store (1 + 2) * (1 + 3), load it back and sum the integers 1 through 12. -/
private def triangular : Stmt :=
  .seq (.assign 1 (.bin .mul (.bin .add (.var 0) (.lit 2)) (.bin .add (.var 0) (.lit 3))))
  (.seq (.act (.store .b8 10 1 (-8)))
  (.seq (.act (.load .b8 2 10 (-8)))
  (.seq (.act (.update .mov 0 (.lit 0)))
  (.seq (.whileDo (.nonzero 2)
          (.seq (.act (.update .add 0 (.reg 2))) (.act (.update .sub 2 (.lit 1)))))
        (.ifThenElse ⟨.ne, 0, .lit 78⟩ (.act .ret) (.act (.callSyscall 0)))))))

private def result (p : Stmt) (s : State := initial) : Option (ExitCode × UInt64) :=
  match eval p (handler defaultSyscallHandler) 32 s with
  | .stop c t => some (c, t.read 0)
  | _ => none

example : (lower triangular).toOption.isSome = true ∧
    result triangular = some (.ok, 78) := by decide +kernel

example : result (.act (.update .div 0 (.lit 0))) = some (.divByZeroOrOverflow, 1) ∧
    result (.act (.load .b8 0 10 0)) = some (.accessViolation, 1) ∧
    result (.act (.callSyscall 0)) = some (.syscallAbort, 1) ∧
    result triangular { initial with cu := 0 } = some (.outOfCompute, 1) := by decide +kernel

private def rightDeep : Nat → Expr
  | 0 => .lit 0
  | n + 1 => .bin .add (.lit 1) (rightDeep n)

/-- Exactly five temporary registers are available. -/
example : (lower (.assign 0 (rightDeep 4))).toOption.isSome = true ∧
    (lower (.assign 0 (rightDeep 5))).toOption.isSome = false := by decide +kernel

end Trjitt.StructuredImp.Tests

/-- Everything above is checked when this file is elaborated. `--run` needs an entry point. -/
def main : IO Unit := IO.println "StructuredImp: PASS"
