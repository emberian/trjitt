import Trjitt.Backend.X64LiftedText
import Trjitt.Backend.X64EmptyEntry

/-!
# Every verified program, compiled without the optimizer

`lifted_universal_run` and `lifted_universal_tx_run_mem`: the image `compileX64` writes for a verified program runs as the guest does, for
every version and every entry. Nothing about the program is evaluated. The image has to be smaller than 2 GiB / 3.

Programs of the versions with fixed frames may read the frame unchecked. The others move `r10` themselves, and their frame accesses are
checked like any other. A program entered at the second slot of an `lddw` halts at once (`X64EmptyEntry`).
-/

namespace Trjitt.Backend.X64PlannerCover

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64HostOracle Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ProgramWitness Trjitt.Backend.X64ColdBroke
open Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64AdequacyBundle Trjitt.Backend.X64EmptyEntry
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64OpSimCall Trjitt.Backend.X64EntryLive

/-- The plan of the production compiler. -/
abbrev planOf (ir : PackedIrProg) : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

/-! ## Entry at an empty slot, on the hosts that exist -/

section
variable {ir : PackedIrProg} {plan : MachPlan}

theorem empty_checked_run (W : EmptyWf ir plan) (hsize : (compileX64 ir plan).code.size < 2 ^ 31 - 4096) (F : StackFacts ir)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : Begins ir vm) (pos : Nat) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : Runs arch ir plan hsys vm code vmF pos := by
  obtain ⟨he, hm, -⟩ := S
  obtain ⟨f2, f3, -, -⟩ := F
  have hA := callAbi_call (prof := arch.profile) (cfg := ir.cfg) (by rw [f2]; decide) (by rw [f2, f3]; decide) hm hsize
  let host : Host ⟨arch, callAbi ir.cfg.maxCallDepth⟩ (compileX64 ir plan) ir.version ir.cfg sys :=
    ⟨registerHost ir.version arch.profile (oracleEnv (callAbi ir.cfg.maxCallDepth)) hsys, registerHost_serves _ _ _ hsys, hA.wf, hA.room,
      hA.pre.env.imgFits⟩
  exact (packedSegmentSim_whole_run (emptySim W host) fuel vm ((_, pos), .of vm) ⟨he.pc, he.regsWf, he.frames, rfl, hA⟩ hrun).imp_left
    fun ⟨k, m', h1, h2, h3⟩ => ⟨k, m', h1, h2, h3.1⟩

theorem empty_checked_tx_run_mem (W : EmptyWf ir plan) (hsize : (compileX64 ir plan).code.size < 2 ^ 31 - 4096) (F : StackFacts ir)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : TxBegins ir vm) (pos : Nat) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    TxRunsMem arch ir plan hsys cow vm code vmF pos := by
  obtain ⟨he, hm, -, -, -⟩ := S
  obtain ⟨f2, -, -, -⟩ := F
  have hA := txEntry_call (prof := arch.profile) (cfg := ir.cfg) (cow := cow) (by rw [f2]; decide) hm hsize
  let host : Host ⟨arch, txAbi ir.cfg.maxCallDepth vm.mem.extRegions.size⟩ (compileX64 ir plan) ir.version ir.cfg sys :=
    ⟨memoryHost ir.version arch.profile (oracleEnv (txAbi ir.cfg.maxCallDepth vm.mem.extRegions.size)) hsys, memoryHost_serves _ _ _ hsys,
      hA.wf, hA.room, hA.pre.env.imgFits⟩
  exact packedSegmentSim_whole_run (emptySim W host) fuel vm ((_, pos), .of vm) ⟨he.pc, he.regsWf, he.frames, rfl, hA⟩ hrun

end

/-! ## Verified programs -/

section
variable {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}

/-- **Every verified program entered at an instruction is covered.** -/
theorem lifted_covered (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hentry : ((liftVerifiedProgramWithRaw prog text).getSlot (liftVerifiedProgramWithRaw prog text).entryPc == .empty) = false)
    (hcode : 3 * (compileX64 (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text))).code.size < 2 ^ 31) :
    X64ProgramSim.Covered (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) (!ver.manualStackFrameBump) ∧
      ∀ i, i < (planOf (liftVerifiedProgramWithRaw prog text)).blocks.size → ColdOk (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) i := by
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have P := lifted_plain verified
  have safe : (!ver.manualStackFrameBump) = true → Trjitt.Ir.FrameSafe (liftVerifiedProgramWithRaw prog text) := fun hv =>
    lifted_frameSafe verified wf (by simpa using hv)
  generalize liftVerifiedProgramWithRaw prog text = ir at *
  have hn := wf.slots_lt
  refine covered_of_plain wf (buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt) P hentry
    (.of_planned_code _ _ wf.toPackedIrWf (by omega) hcode) safe fun hc => ?_
  exact midOk_of_plan wf (buildBlockBoundsCfg_callFlagsWf _) hentry hc fun pc _ _ => P.certs wf.toPackedIrWf _ _

/-- What the others bring to `X64EmptyEntry`. -/
theorem lifted_empty (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hentry : ((liftVerifiedProgramWithRaw prog text).getSlot (liftVerifiedProgramWithRaw prog text).entryPc == .empty) = true)
    (hcode : 3 * (compileX64 (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text))).code.size < 2 ^ 31) :
    EmptyWf (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) := by
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  generalize liftVerifiedProgramWithRaw prog text = ir at *
  have hn := wf.slots_lt
  exact ⟨wf, buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt, .of_planned_code _ _ wf.toPackedIrWf (by omega) hcode, hentry⟩

theorem lifted_stack (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) :
    StackFacts (liftVerifiedProgramWithRaw prog text) := by
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have e1 : (liftVerifiedProgramWithRaw prog text).cfg = .forVersion ver := h2
  have e2 : (liftVerifiedProgramWithRaw prog text).version = ver := h1
  exact stackFacts_forVersion e1 e2

/-- **Every verified program without the optimizer**, for register-only syscalls, on every x86-64 machine of the model. -/
theorem lifted_universal_run (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hcode : 3 * (compileX64 (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text))).code.size < 2 ^ 31)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : Begins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    Runs arch (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) hsys vm code vmF pos := by
  cases hentry : (liftVerifiedProgramWithRaw prog text).getSlot (liftVerifiedProgramWithRaw prog text).entryPc == .empty with
  | false => exact checked_run (lifted_covered verified hsz hentry hcode) (by omega) (lifted_stack verified) arch hsys hwf fuel S pos hrun
  | true => exact empty_checked_run (lifted_empty verified hsz hentry hcode) (by omega) (lifted_stack verified) arch hsys fuel S pos hrun

/-- **The same on a transaction**: accounts, heap, input and syscalls that write them. -/
theorem lifted_universal_tx_run_mem (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hcode : 3 * (compileX64 (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text))).code.size < 2 ^ 31)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : MemorySyscalls sys) (hwf : TargetSyscallWf sys)
    (cow : Nat → Bool) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : TxBegins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    TxRunsMem arch (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) hsys cow vm code vmF pos := by
  cases hentry : (liftVerifiedProgramWithRaw prog text).getSlot (liftVerifiedProgramWithRaw prog text).entryPc == .empty with
  | false => exact checked_tx_run_mem (lifted_covered verified hsz hentry hcode) (by omega) (lifted_stack verified) arch hsys hwf cow fuel S pos hrun
  | true => exact empty_checked_tx_run_mem (lifted_empty verified hsz hentry hcode) (by omega) (lifted_stack verified) arch hsys cow fuel S pos hrun

/-- **Every verified program without the optimizer is adequate.** -/
def lifted_adequate (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23) {s : Site}
    (hcode : codeFits s (compileX64 (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)))) :
    AdequateFor (liftVerifiedProgramWithRaw prog text) (planOf (liftVerifiedProgramWithRaw prog text)) :=
  if hentry : ((liftVerifiedProgramWithRaw prog text).getSlot (liftVerifiedProgramWithRaw prog text).entryPc == .empty) = true then
    have W := lifted_empty verified hsz hentry hcode
    emptyEntry_adequate W.wf W.canon W.fits W.empty
  else adequateFor (lifted_covered verified hsz (Bool.eq_false_iff.mpr hentry) hcode)

end

#trjitt_verify_axioms empty_checked_run
#trjitt_verify_axioms empty_checked_tx_run_mem
#trjitt_verify_axioms lifted_covered
#trjitt_verify_axioms lifted_universal_run
#trjitt_verify_axioms lifted_universal_tx_run_mem
#trjitt_verify_axioms lifted_adequate

end Trjitt.Backend.X64PlannerCover
