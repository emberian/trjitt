import Trjitt.Backend.X64LiftedText
import Trjitt.Backend.X64TxRun

/-!
# Every verified program, compiled without the optimizer

`lifted_universal_run` and `lifted_universal_tx_run`: the image `compileX64` writes for a verified program runs as the guest does. Nothing is
evaluated block by block. Three facts about the program are left, each a computation (`Fits`): it is entered at an instruction, it has no
short arithmetic loop onto itself, and its indirect calls, if any, are not dead code. The image has to be smaller than 2 GiB / 3.
-/

namespace Trjitt.Backend.X64PlannerCover

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ProgramWitness Trjitt.Backend.X64ColdBroke
open Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.X64OpSimCall (SyscallKeeps)

/-- The plan of the production compiler. -/
abbrev planOf (ir : PackedIrProg) : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

/-- What is left to evaluate of an unoptimized program. -/
def fitsB (ir : PackedIrProg) : Bool :=
  !(ir.getSlot ir.entryPc == .empty) && (noSpinB ir (planOf ir) &&
    (!(planOf ir).hasCallReg || (Reach.mask ir (FastFrontend.buildBlockBoundsCfg ir)).isNone))

section
variable {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}

/-- **Every verified program is covered.** -/
theorem lifted_covered (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false) (hfits : fitsB (liftVerifiedProgramWithRaw prog text) = true)
    (hcode : 3 * (compileX64 (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text))).code.size < 2 ^ 31) :
    X64ProgramSim.Covered (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) true ∧
      ∀ i, i < (planOf (liftVerifiedProgramWithRaw prog text)).blocks.size → ColdOk (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) i := by
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have P := lifted_plain verified
  have safe := lifted_frameSafe verified wf hv
  have T : ((liftVerifiedProgramWithRaw prog text).getSlot (liftVerifiedProgramWithRaw prog text).entryPc == .empty) = false →
      TextWf (liftVerifiedProgramWithRaw prog text) := lifted_text verified hsz
  generalize liftVerifiedProgramWithRaw prog text = ir at *
  simp only [fitsB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Option.isNone_iff_eq_none] at hfits
  obtain ⟨f1, f2, f3⟩ := hfits
  have hn := wf.slots_lt
  refine covered_of_plain wf (buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt) P f1
    (.of_planned_code _ _ wf.toPackedIrWf (by omega) hcode) safe f2 (fun hc => ?_) true
  exact midOk_of_plan wf (buildBlockBoundsCfg_callFlagsWf _) (T f1) hc (f3.resolve_left (by rw [hc]; decide)) fun pc _ _ => P.certs wf.toPackedIrWf _ _

theorem lifted_stack (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hv : ver.manualStackFrameBump = false) :
    StackFacts (liftVerifiedProgramWithRaw prog text) := by
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have e1 : (liftVerifiedProgramWithRaw prog text).cfg = .forVersion ver := h2
  have e2 : (liftVerifiedProgramWithRaw prog text).version = ver := h1
  unfold StackFacts
  rw [e1, e2]
  refine ⟨rfl, rfl, ?_, rfl⟩
  unfold callFrameBump
  rw [hv]; rfl

/-- **Every verified program without the optimizer**, for register-only syscalls, on every x86-64 machine of the model. -/
theorem lifted_universal_run (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false) (hfits : fitsB (liftVerifiedProgramWithRaw prog text) = true)
    (hcode : 3 * (compileX64 (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text))).code.size < 2 ^ 31)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys) (hk : SyscallKeeps sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : Begins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    Runs arch (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) hsys vm code vmF pos :=
  checked_run (lifted_covered verified hsz hv hfits hcode) (by omega) (lifted_stack verified hv) arch hsys hwf (fun _ => hk) fuel S pos hrun

/-- **The same on a transaction**: accounts, heap, input and syscalls that write them. -/
theorem lifted_universal_tx_run (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false) (hfits : fitsB (liftVerifiedProgramWithRaw prog text) = true)
    (hcode : 3 * (compileX64 (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text))).code.size < 2 ^ 31)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys) (hk : SyscallKeeps sys)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    TxRuns arch (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) hsys cow vm code vmF pos :=
  checked_tx_run (lifted_covered verified hsz hv hfits hcode) (by omega) (lifted_stack verified hv) arch hsys hwf (fun _ => hk) cow fuel S pos hrun

end

#trjitt_verify_axioms lifted_covered
#trjitt_verify_axioms lifted_universal_run
#trjitt_verify_axioms lifted_universal_tx_run

end Trjitt.Backend.X64PlannerCover
