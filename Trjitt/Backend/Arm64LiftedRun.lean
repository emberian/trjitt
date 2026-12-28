import Trjitt.Backend.Arm64ProgramWitness
import Trjitt.Backend.X64ProgramWitness
import Trjitt.Backend.Arm64PlannedCover
import Trjitt.Backend.Arm64ImageFits
import Trjitt.Backend.X64LiftedRun
import Trjitt.Backend.X64LiftedText

/-!
# Every verified program without the optimizer, on ARM64

`lifted_universal_run`: a verified program compiled as lifted, of any version, runs as the guest does, for every meter. No instruction and no block is looked at. `arm64FitsB` is about the image: the program is
entered at an instruction, and every branch reaches its target. An image below 1 MiB needs no such check (`lifted_fits`).
-/

namespace Trjitt.Backend.Arm64ProgramWitness
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64CoverCheck
open Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64PlannedCover
open Trjitt.Backend.X64PlannerCover (planOf lifted_plain)
open Trjitt.Backend.X64ProgramWitness (lifted_frameSafe)

/-- What is left to evaluate of an unoptimized program. -/
def arm64FitsB (ir : PackedIrProg) : Bool :=
  !(ir.getSlot ir.entryPc == .empty) && outputB ir (planOf ir)

/-- **An image below 1 MiB fits.** -/
theorem lifted_fits {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (h : (compileArm64 (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text))).code.size < 2 ^ 20) :
    outputB (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) = true :=
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  outputB_of_small wf (buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt) h

/-- The image is small. -/
theorem image_fits {ir : PackedIrProg} {plan : MachPlan} (h : outputB ir plan = true) : (compileArm64 ir plan).code.size < 2 ^ 31 := by
  rw [compiled_image]
  unfold image
  rw [applyArm64Fixups_size]
  exact (output_fits h).1

/-- **Every verified program is covered.** -/
theorem lifted_covered {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hfits : arm64FitsB (liftVerifiedProgramWithRaw prog text) = true) : Covered (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) := by
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  simp only [arm64FitsB, Bool.and_eq_true, Bool.not_eq_true'] at hfits
  exact covered_of_laid wf (buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt).laid hfits.1 hfits.2

/-- **Every verified program without the optimizer**, for register-only syscalls. -/
theorem lifted_universal_run {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hfits : arm64FitsB (liftVerifiedProgramWithRaw prog text) = true)
    {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) (ra : BitVec 64) {vm vmF : VmState} {code : ExitCode} (S : Begins (liftVerifiedProgramWithRaw prog text) vm)
    (r10 : vm.getReg 10 = 0x200000000 + (liftVerifiedProgramWithRaw prog text).cfg.stackFrameSize.toUInt64)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    Runs (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) hsys ra vm code vmF := by
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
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
  have hC := lifted_covered verified hsz hfits
  refine checked_run hC (image_fits (by unfold arm64FitsB at hfits; exact (Bool.and_eq_true_iff.mp hfits).2)) (by rw [f2, f3]; decide) hsys hwf fuel ra S (fun h => ⟨by rw [S.mem]; rfl, ?_⟩) hrun
  have eb : FrameGuest.stackBase.toNat = 0x200000000 := by decide
  constructor <;> rw [eb] <;> first
    | (rw [h10, f3]; decide)
    | (rw [h10, f4 (fixed h), f5, hst]; decide)
    | (rw [hst]; decide)

#trjitt_verify_axioms lifted_fits
#trjitt_verify_axioms lifted_covered
#trjitt_verify_axioms lifted_universal_run

end Trjitt.Backend.Arm64ProgramWitness
