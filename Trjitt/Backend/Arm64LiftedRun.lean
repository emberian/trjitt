import Trjitt.Backend.Arm64ProgramWitness
import Trjitt.Backend.X64ProgramWitness
import Trjitt.Backend.Arm64PlainCover
import Trjitt.Backend.Arm64ImageFits
import Trjitt.Backend.X64LiftedRun

/-!
# Every verified program without the optimizer, on ARM64

`lifted_run`: a verified program compiled as lifted, once `arm64CoverB` and `stepperB` accept it, runs as the guest does, for every meter.
Both are evaluations; mainnet's SPL Token passes them, all 3,546 blocks and the text behind its `callx`.

`lifted_universal_run` evaluates no instruction any more: of every verified program, of every version, the planner's blocks, the stepper and
the text pass (`lifted_checks`). `arm64FitsB` is what is left: the program is entered at an instruction, and every branch of the emitted image
reaches its target. An image below 1 MiB needs no such check (`lifted_fits`).
-/

namespace Trjitt.Backend.Arm64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64CoverCheck
open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64Cold (stepperB)
open Trjitt.Backend.Arm64PlainCover (planB_of_plain stepperB_of_plain one_slice edges_plain)
open Trjitt.Backend.X64PlannerCover (planOf lifted_plain midOk_of_plan)
open Trjitt.Backend.X64ProgramWitness (lifted_frameSafe)

/-- What is left to evaluate of an unoptimized program. -/
def arm64FitsB (ir : PackedIrProg) : Bool :=
  !(ir.getSlot ir.entryPc == .empty) && outputB ir (planOf ir)

/-- No block of an unoptimized program shares a window check. -/
theorem lifted_noShare {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23) :
    NoShare (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) := fun i hi => by
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  rw [edges_plain _ _ (fun j hj => one_slice (lifted_plain verified) wf.toPackedIrWf _ (by rw [getElem!_pos _ j hj]; exact Array.getElem_mem_toList hj)) hi]

/-- **An image below 1 MiB fits.** -/
theorem lifted_fits {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (h : (compileArm64 (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text))).code.size < 2 ^ 20) :
    outputB (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) = true :=
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  outputB_of_small wf (buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt) (lifted_noShare verified hsz) h

/-- The image of a program that passes is small. -/
theorem image_fits {ir : PackedIrProg} {plan : MachPlan} (hC : Covered ir plan) (h : arm64CoverB ir plan = true) : (compileArm64 ir plan).code.size < 2 ^ 31 := by
  simp only [arm64CoverB, Bool.and_eq_true] at h
  have ho := h.2
  rw [output_eq hC.share] at ho
  simp only [outputOk, Bool.and_eq_true, decide_eq_true_eq] at ho
  rw [compiled_image hC.share]
  unfold image
  rw [applyArm64Fixups_size]
  exact ho.1.1.1.1

/-- **Every verified program passes the checks** of its blocks, of the cold stepper and of its text. -/
theorem lifted_checks {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hfits : arm64FitsB (liftVerifiedProgramWithRaw prog text) = true) :
    arm64CoverB (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) = true ∧
      stepperB (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) = true := by
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have P := lifted_plain verified
  generalize liftVerifiedProgramWithRaw prog text = ir at *
  simp only [arm64FitsB, Bool.and_eq_true, Bool.not_eq_true'] at hfits
  obtain ⟨f1, f4⟩ := hfits
  have mid : CallxLive ir (planOf ir) → X64ReturnSites.MidOk ir (planOf ir) := fun hc =>
    midOk_of_plan wf (buildBlockBoundsCfg_callFlagsWf _) f1 hc fun pc _ _ => P.certs wf.toPackedIrWf _ _
  refine ⟨?_, stepperB_of_plain wf P f1 mid⟩
  unfold arm64CoverB
  rw [planB_of_plain wf P f1 (fun hc => (mid hc).targets), f4]; rfl

/-- **A verified program without the optimizer.** -/
theorem lifted_run {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    {plan : MachPlan}
    (hp : plan = buildMachPlan (liftVerifiedProgramWithRaw prog text) (FastFrontend.buildBlockBoundsCfg (liftVerifiedProgramWithRaw prog text)))
    (checked : arm64CoverB (liftVerifiedProgramWithRaw prog text) plan = true) (served : stepperB (liftVerifiedProgramWithRaw prog text) plan = true)
    {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) (ra : BitVec 64) {vm vmF : VmState} {code : ExitCode} (S : Begins (liftVerifiedProgramWithRaw prog text) vm)
    (r10 : vm.getReg 10 = 0x200000000 + (liftVerifiedProgramWithRaw prog text).cfg.stackFrameSize.toUInt64)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    Runs (liftVerifiedProgramWithRaw prog text) plan hsys ra vm code vmF := by
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have canon : CanonicalPlanWf packedSemantics (liftVerifiedProgramWithRaw prog text) plan := by
    rw [hp]; exact buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have e1 : (liftVerifiedProgramWithRaw prog text).cfg = .forVersion ver := h2
  have e2 : (liftVerifiedProgramWithRaw prog text).version = ver := h1
  have f2 : (liftVerifiedProgramWithRaw prog text).cfg.maxCallDepth = 64 := by rw [e1]; rfl
  have f3 : (liftVerifiedProgramWithRaw prog text).cfg.stackFrameSize = 4096 := by rw [e1]; rfl
  have fixed : HasFrames (liftVerifiedProgramWithRaw prog text) → ver.manualStackFrameBump = false := fun h => e2 ▸ h.fixed wf
  have f4 : ver.manualStackFrameBump = false → callFrameBump (liftVerifiedProgramWithRaw prog text).version (liftVerifiedProgramWithRaw prog text).cfg = 4096 := fun hv => by
    rw [e1, e2]; unfold callFrameBump; rw [hv]; rfl
  have f5 : maxFrameIdx (liftVerifiedProgramWithRaw prog text).cfg = 63 := by rw [e1]; rfl
  have h10 : (vm.getReg 10).toNat = 0x200001000 := by rw [r10, f3]; decide
  have hst : vm.mem.stack.data.size = 262144 := by rw [S.mem, canonicalStackGuestMem_stack_size, f2, f3]
  have hC := covered_of_check wf canon (fun h => lifted_frameSafe verified wf (fixed h)) checked
  refine checked_run hC served (image_fits hC checked) (by rw [f2, f3]; decide) hsys hwf fuel ra S (fun h => ⟨by rw [S.mem]; rfl, ?_⟩) hrun
  have eb : FrameGuest.stackBase.toNat = 0x200000000 := by decide
  constructor <;> rw [eb] <;> first
    | (rw [h10, f3]; decide)
    | (rw [h10, f4 (fixed h), f5, hst]; decide)
    | (rw [hst]; decide)

/-- **Every verified program without the optimizer**, for register-only syscalls. -/
theorem lifted_universal_run {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hfits : arm64FitsB (liftVerifiedProgramWithRaw prog text) = true)
    {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) (ra : BitVec 64) {vm vmF : VmState} {code : ExitCode} (S : Begins (liftVerifiedProgramWithRaw prog text) vm)
    (r10 : vm.getReg 10 = 0x200000000 + (liftVerifiedProgramWithRaw prog text).cfg.stackFrameSize.toUInt64)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    Runs (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) hsys ra vm code vmF :=
  have h := lifted_checks verified hsz hfits
  lifted_run verified hsz rfl h.1 h.2 hsys hwf fuel ra S r10 hrun

#trjitt_verify_axioms lifted_fits
#trjitt_verify_axioms lifted_checks
#trjitt_verify_axioms lifted_run
#trjitt_verify_axioms lifted_universal_run

end Trjitt.Backend.Arm64ProgramWitness
