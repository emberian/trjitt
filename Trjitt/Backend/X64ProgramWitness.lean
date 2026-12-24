import Trjitt.Backend.X64PlannedCover
import Trjitt.Backend.TargetAdequacy
import Trjitt.Backend.X64AbiCall
import Trjitt.Backend.X64OracleHost
import Trjitt.Ir.TargetIrWfPasses

/-!
# Compiled programs on an existing host

`checked_run`: any covered program runs as the guest does, on a host that exists
(`registerHost`), from a C call that exists (`callAbi_call`), for every register-only syscall handler.

* `lifted_run`: the same for a verified program compiled without the optimizer, with everything else proved.
* `quick_run`, `full_checked_run`: the same through the optimizer pipelines. The run is that of the program as verified.
* `small_run`: the program of `X64DriverInstance`, `mov64 r0, 7; add64 r0, r1; ja +1; exit; exit`. Nothing is
  assumed.
* `witness_run`: a function call, a store and a load in the callee's frame, a syscall and `exit`:

      0: mov64 r1, 21     2: mov64 r1, r0     5: stxdw [r10-8], r1
      1: call 5           3: syscall 0xabcd   6: ldxdw r0, [r10-8]
                          4: exit             7: exit

  Its two hypotheses say that the image is small. The emitter keys its shared stubs and cold words by a hash
  map, whose index is a machine word of unknown width, so the kernel cannot compute the size.

Every meter is allowed. Low ones run through the cold stepper.
-/

namespace Trjitt.Backend.X64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64EntryLive Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64CoverCheck

/-! ## Any checked program -/

/-- The stack `canonicalStackGuestMem` gives a program: 64 frames of 4 KiB, laid out one after the other unless the
    program moves the frame pointer itself. -/
abbrev StackFacts (ir : PackedIrProg) : Prop :=
  ir.cfg.maxCallDepth = 64 ∧ ir.cfg.stackFrameSize = 4096 ∧ (callFrameBump ir.version ir.cfg).toNat ≤ 4096 ∧ maxFrameIdx ir.cfg = 63

/-- The default configuration has them, in every version. -/
theorem stackFacts_forVersion {ir : PackedIrProg} {ver : Version} (e1 : ir.cfg = .forVersion ver) (e2 : ir.version = ver) : StackFacts ir := by
  unfold StackFacts
  rw [e1, e2]
  exact ⟨rfl, rfl, by cases ver <;> decide, rfl⟩

/-- The start states: a zeroed stack of the configured size, `r10` on top of the first frame. -/
structure Begins (ir : PackedIrProg) (vm : VmState) : Prop where
  entry : EntryState ir vm
  mem   : vm.mem = canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize)
  r10   : vm.getReg 10 = 0x200000000 + ir.cfg.stackFrameSize.toUInt64

/-- **The image runs as the guest does.** `abiEntry` is a C call of the image. It returns to the C caller with the exit
    code, meter, halt pc and result of the guest's run, or the guest's fuel ran out first. -/
def Runs (arch : X64Arch) (ir : PackedIrProg) (plan : MachPlan) {sys : SyscallHandler} (hsys : RegisterSyscalls sys)
    (vm : VmState) (code : ExitCode) (vmF : VmState) (pos : Nat) : Prop :=
  (∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧
    StepN (arch.oracleMachine (registerHost ir.version arch.profile (oracleEnv (callAbi ir.cfg.maxCallDepth)) hsys)) k
      ((abiEntry (callAbi ir.cfg.maxCallDepth) (compileX64 ir plan).code 0 vm, pos), .of vm) m' ∧
    Observed (callAbi ir.cfg.maxCallDepth) code vmF m'.1.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0)

/-- **Every checked program with a small image**, on every x86-64 machine of the model. -/
theorem checked_run {ir : PackedIrProg} {plan : MachPlan} {fast : Bool}
    (hC : X64ProgramSim.Covered ir plan fast ∧ ∀ i, i < plan.blocks.size → ColdOk ir plan i)
    (hsize : (compileX64 ir plan).code.size < 2 ^ 31 - 4096) (F : StackFacts ir)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode}
    (S : Begins ir vm) (pos : Nat) (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    Runs arch ir plan hsys vm code vmF pos := by
  obtain ⟨he, hm, hr10⟩ := S
  obtain ⟨f2, f3, f4, f5⟩ := F
  have hA := callAbi_call (prof := arch.profile) (cfg := ir.cfg) (by rw [f2]; decide) (by rw [f2, f3]; decide) hm hsize
  have X : Setting arch (callAbi ir.cfg.maxCallDepth) ir plan fast
      (registerHost ir.version arch.profile (oracleEnv (callAbi ir.cfg.maxCallDepth)) hsys) :=
    ⟨hC.1, registerHost_serves _ _ _ hsys, hwf, hA.wf, hA.room, hA.pre.env.imgFits, fun h => nomatch h⟩
  have h10 : (vm.getReg 10).toNat = 0x200001000 := by rw [hr10, f3]; decide
  have hsz : vm.mem.stack.data.size = 262144 := by rw [hm, canonicalStackGuestMem_stack_size, f2, f3]
  exact program_whole_run X (brokes X hC.2) (ridesAll X (brokes X hC.2)) fuel (m := ((_, pos), .of vm)) he
    (fun _ => ⟨by rw [hm]; rfl, by rw [hsz]; decide, by
      have eb : FrameGuest.stackBase.toNat = 0x200000000 := by decide
      constructor <;> rw [eb] <;> first
        | (rw [h10, f3]; decide)
        | (rw [h10, f5, hsz]; omega)
        | (rw [hsz]; decide)⟩) rfl hA hrun

/-- The plan of a program with fixed frames, entered at an instruction, is covered. -/
theorem planned {ir : PackedIrProg} (wf : TargetIrWf ir) {plan : MachPlan} (hp : plan = buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir))
    (hv : ir.version.manualStackFrameBump = false) (entered : (ir.getSlot ir.entryPc == .empty) = false) (fits : DriverFits ir plan) :
    X64ProgramSim.Covered ir plan true ∧ ∀ i, i < plan.blocks.size → ColdOk ir plan i := by
  subst hp
  have := X64PlannedCover.covered_of_planned wf (buildBlockBoundsCfg_callFlagsWf ir) (buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt).laid entered fits
  rwa [show X64Safe.fastOf ir = true by show (!ir.version.manualStackFrameBump) = true; rw [hv]; rfl] at this

/-- A lifted program keeps its frame accesses in the frame, unless its version moves the frame pointer by hand. -/
theorem lifted_frameSafe {ver : Version} {text : ByteArray} {entry : Nat} {cfg : AgaveConfig} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry cfg = .ok prog) (wf : TargetIrWf (liftVerifiedProgramWithRaw prog text))
    (hv : ver.manualStackFrameBump = false) : Trjitt.Ir.FrameSafe (liftVerifiedProgramWithRaw prog text) := by
  obtain ⟨h1, h2, h3, hraw⟩ := verifyProgramWithConfig_raw_operandOk verified
  have e1 : (liftVerifiedProgramWithRaw prog text).version = prog.version := rfl
  have e2 : (liftVerifiedProgramWithRaw prog text).numSlots = prog.numSlots := rfl
  exact {
    fixed := by rw [e1, h1]; exact hv
    operands := wf.operands
    frameOps := wf.frames
    raw := fun _ q insn hq hd => by
      rw [e1, h1, e2, h3]
      rw [e1, h1] at hd
      exact hraw q insn (by rw [← h3, ← e2]; exact hq) hd }

/-- **A verified program without the optimizer**, entered at an instruction, whose image is small, runs as the guest does. -/
theorem lifted_run {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false) {plan : MachPlan}
    (hp : plan = buildMachPlan (liftVerifiedProgramWithRaw prog text) (FastFrontend.buildBlockBoundsCfg (liftVerifiedProgramWithRaw prog text)))
    (entered : ((liftVerifiedProgramWithRaw prog text).getSlot (liftVerifiedProgramWithRaw prog text).entryPc == .empty) = false)
    (hcode : 3 * (compileX64 (liftVerifiedProgramWithRaw prog text) plan).code.size < 2 ^ 31)
    (hids : (compileX64CodeBuf (liftVerifiedProgramWithRaw prog text) plan).2.size < 2 ^ 32)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : Begins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    Runs arch (liftVerifiedProgramWithRaw prog text) plan hsys vm code vmF pos := by
  have wf := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have canon : CanonicalPlanWf packedSemantics (liftVerifiedProgramWithRaw prog text) plan := by
    rw [hp]; exact buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have F : StackFacts (liftVerifiedProgramWithRaw prog text) := by
    have e1 : (liftVerifiedProgramWithRaw prog text).cfg = .forVersion ver := h2
    have e2 : (liftVerifiedProgramWithRaw prog text).version = ver := h1
    exact stackFacts_forVersion e1 e2
  exact checked_run (planned wf hp (by obtain ⟨h1, -⟩ := verifyProgramWithConfig_raw_operandOk verified; exact (congrArg _ h1).trans hv) entered (.of_code hcode hids)) (by omega) F arch hsys hwf
    fuel S pos hrun

/-- What the C caller sees depends on the exit code, the meter, the halt pc and, on success, `r0`. -/
theorem runs_congr {arch : X64Arch} {ir : PackedIrProg} {plan : MachPlan} {sys : SyscallHandler} {hsys : RegisterSyscalls sys}
    {vm vmF vmF' : VmState} {code : ExitCode} {pos : Nat} (h : Runs arch ir plan hsys vm code vmF pos) (hpc : vmF'.pc = vmF.pc)
    (hcu : vmF'.cu = vmF.cu) (hr : code = .ok → vmF'.getReg 0 = vmF.getReg 0) : Runs arch ir plan hsys vm code vmF' pos := by
  rcases h with ⟨k, m', h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact .inl ⟨k, m', h1, h2, h3.clean, h3.exit, h3.abort, by rw [hcu]; exact h3.cu, by rw [hpc]; exact h3.haltPc, fun e => by rw [hr e]; exact h3.r0 e⟩
  · exact .inr ⟨h1, by rw [hcu]; exact h2⟩

/-- What a covered optimized program brings to a run, for a pass that keeps the target contract, the program's header and its frame
    accesses. -/
theorem pass_covered (opt : VerifiedPackedPass packedSemantics.runFuel) {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog)
    (hv : ver.manualStackFrameBump = false)
    (wf : TargetIrWf (opt.run (liftVerifiedProgramWithRaw prog text)))
    (safe : Trjitt.Ir.FrameSafe (opt.run (liftVerifiedProgramWithRaw prog text)))
    (hver : (opt.run (liftVerifiedProgramWithRaw prog text)).version = (liftVerifiedProgramWithRaw prog text).version)
    (hcfg : (opt.run (liftVerifiedProgramWithRaw prog text)).cfg = (liftVerifiedProgramWithRaw prog text).cfg) {plan : MachPlan}
    (hp : plan = buildMachPlan (opt.run (liftVerifiedProgramWithRaw prog text))
      (FastFrontend.buildBlockBoundsCfg (opt.run (liftVerifiedProgramWithRaw prog text))))
    (entered : ((opt.run (liftVerifiedProgramWithRaw prog text)).getSlot (opt.run (liftVerifiedProgramWithRaw prog text)).entryPc == .empty) = false)
    (hcode : 3 * (compileX64 (opt.run (liftVerifiedProgramWithRaw prog text)) plan).code.size < 2 ^ 31)
    (hids : (compileX64CodeBuf (opt.run (liftVerifiedProgramWithRaw prog text)) plan).2.size < 2 ^ 32) :
    (X64ProgramSim.Covered (opt.run (liftVerifiedProgramWithRaw prog text)) plan true ∧
      ∀ i, i < plan.blocks.size → ColdOk (opt.run (liftVerifiedProgramWithRaw prog text)) plan i) ∧
    StackFacts (opt.run (liftVerifiedProgramWithRaw prog text)) := by
  have canon : CanonicalPlanWf packedSemantics (opt.run (liftVerifiedProgramWithRaw prog text)) plan := by
    rw [hp]; exact buildMachPlan_canonicalWf _ wf.toPackedIrWf wf.numSlots_lt
  obtain ⟨h1, h2, -⟩ := verifyProgramWithConfig_raw_operandOk verified
  have e1 : (opt.run (liftVerifiedProgramWithRaw prog text)).cfg = .forVersion ver := hcfg.trans h2
  have e2 : (opt.run (liftVerifiedProgramWithRaw prog text)).version = ver := hver.trans h1
  refine ⟨planned wf hp (by rw [e2]; exact hv) entered (.of_code hcode hids), stackFacts_forVersion e1 e2⟩

/-- **A verified program through an optimizer pass.** If its image is small, a C call of
    the image returns what the run of the program as verified returns. The pass has to keep the target contract, the program's
    header and its frame accesses. -/
theorem pass_run (opt : VerifiedPackedPass packedSemantics.runFuel) {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false)
    (wf : TargetIrWf (opt.run (liftVerifiedProgramWithRaw prog text)))
    (safe : Trjitt.Ir.FrameSafe (opt.run (liftVerifiedProgramWithRaw prog text)))
    (hver : (opt.run (liftVerifiedProgramWithRaw prog text)).version = (liftVerifiedProgramWithRaw prog text).version)
    (hcfg : (opt.run (liftVerifiedProgramWithRaw prog text)).cfg = (liftVerifiedProgramWithRaw prog text).cfg) {plan : MachPlan}
    (hp : plan = buildMachPlan (opt.run (liftVerifiedProgramWithRaw prog text))
      (FastFrontend.buildBlockBoundsCfg (opt.run (liftVerifiedProgramWithRaw prog text))))
    (entered : ((opt.run (liftVerifiedProgramWithRaw prog text)).getSlot (opt.run (liftVerifiedProgramWithRaw prog text)).entryPc == .empty) = false)
    (hcode : 3 * (compileX64 (opt.run (liftVerifiedProgramWithRaw prog text)) plan).code.size < 2 ^ 31)
    (hids : (compileX64CodeBuf (opt.run (liftVerifiedProgramWithRaw prog text)) plan).2.size < 2 ^ 32)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : Begins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    Runs arch (opt.run (liftVerifiedProgramWithRaw prog text)) plan hsys vm code vmF pos := by
  obtain ⟨hC, F⟩ := pass_covered opt verified hv wf safe hver hcfg hp entered hcode hids
  obtain ⟨he, hm, hr⟩ := S
  have S' : Begins (opt.run (liftVerifiedProgramWithRaw prog text)) vm :=
    ⟨⟨he.regsWf, he.pc.trans (opt.entryPc_eq _).symm, he.frames⟩, by rw [hver, hcfg]; exact hm, by rw [hcfg]; exact hr⟩
  have hs := opt.sound (liftVerifiedProgramWithRaw prog text) sys hwf.pcWf fuel vm he
  rw [hrun] at hs
  revert hs
  cases ho : packedSemantics.runFuel (opt.run (liftVerifiedProgramWithRaw prog text)) sys fuel vm with
  | cont => intro hs; exact hs.elim
  | halt code' vmF' =>
    intro hs
    obtain ⟨rfl, q1, q2, q3, q4, q5⟩ := hs
    exact runs_congr (checked_run hC (by omega) F arch hsys hwf fuel S' pos ho) q1.symm q2.symm fun e => (q5 e).symm

/-- **The Quick pipeline.** -/
theorem quick_run {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false) {ir : PackedIrProg} (hir : ir = FusedPipeline.optimizePackedQuick.run (liftVerifiedProgramWithRaw prog text))
    {plan : MachPlan} (hp : plan = buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)) (entered : (ir.getSlot ir.entryPc == .empty) = false)
    (hcode : 3 * (compileX64 ir plan).code.size < 2 ^ 31) (hids : (compileX64CodeBuf ir plan).2.size < 2 ^ 32)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : Begins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    Runs arch ir plan hsys vm code vmF pos := by
  subst hir
  have wf0 := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have hh := SameHeader.of_hdr (FusedPipeline.optimizePackedQuick_hdr (liftVerifiedProgramWithRaw prog text))
  exact pass_run _ verified hsz hv (optimizePackedQuick_targetIrWf _ wf0 (fresh_lifted prog text)) (optimizedQuick_frameSafe verified hv) hh.1 hh.2.1 hp entered hcode hids
    arch hsys hwf fuel S pos hrun

/-- **The full pipeline**, for the programs whose blocks are all covered. -/
theorem full_checked_run {ver : Version} {text : ByteArray} {entry : Nat} {prog : VerifiedProgram}
    (verified : verifyProgramWithConfig ver text entry (.forVersion ver) = .ok prog) (hsz : text.size / 8 < 2 ^ 23)
    (hv : ver.manualStackFrameBump = false) {ir : PackedIrProg}
    (hir : ir = FusedPipeline.optimizePackedFusedFull.run (liftVerifiedProgramWithRaw prog text))
    {plan : MachPlan} (hp : plan = buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)) (entered : (ir.getSlot ir.entryPc == .empty) = false)
    (hcode : 3 * (compileX64 ir plan).code.size < 2 ^ 31) (hids : (compileX64CodeBuf ir plan).2.size < 2 ^ 32)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : Begins (liftVerifiedProgramWithRaw prog text) vm) (pos : Nat)
    (hrun : packedSemantics.runFuel (liftVerifiedProgramWithRaw prog text) sys fuel vm = .halt code vmF) :
    Runs arch ir plan hsys vm code vmF pos := by
  have wf0 := verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion ver) _ verified hsz
  have h1 := optimizePackedFusedFull_targetIrWf _ wf0 (fresh_lifted prog text)
  have h2 := optimizedFull_frameSafe verified hv
  obtain ⟨h3, h4, -⟩ := optimizePackedFusedFull_header (liftVerifiedProgramWithRaw prog text)
  generalize FusedPipeline.optimizePackedFusedFull = opt at *
  subst hir
  exact pass_run opt verified hsz hv h1 h2 h3 h4 hp entered hcode hids arch hsys hwf fuel S pos hrun

/-! ## A small program, nothing assumed -/

namespace Small

open Trjitt.Backend.X64DriverTotal.Covered (ir plan cfg fits verified shape front)

theorem wf : TargetIrWf ir :=
  optimizePackedFusedFull_targetIrWf _ (verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion .v3) _
    verified (by decide +kernel)) (fresh_lifted _ _)

theorem canon : CanonicalPlanWf packedSemantics ir plan := buildMachPlan_canonicalWf ir wf.toPackedIrWf wf.numSlots_lt

theorem covered : X64ProgramSim.Covered ir plan (X64Safe.fastOf ir) ∧ ∀ i, i < plan.blocks.size → ColdOk ir plan i :=
  X64PlannedCover.covered_of_planned wf (buildBlockBoundsCfg_callFlagsWf ir) (buildMachPlan_canonicalWf ir wf.toPackedIrWf wf.numSlots_lt).laid (by decide +kernel) fits

theorem image_small : (compileX64 ir plan).code.size < 2 ^ 31 - 4096 := by
  obtain ⟨_, _, _, _, _, h1, h2, _⟩ := shape
  obtain ⟨a, b, c, d, e, f, g⟩ := front
  have h := (size_of_small ir plan h1 h2 a b c d e f g).1
  rw [Trjitt.Backend.X64LayoutProofs.compileX64_code]
  have h' := finalize_size_le (wf_compiled fits) (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
  omega

theorem small_run (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : Begins ir vm) (pos : Nat)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : Runs arch ir plan hsys vm code vmF pos :=
  checked_run covered image_small (by decide +kernel) arch hsys hwf fuel S pos hrun

end Small

/-! ## Calls, memory and a syscall -/

def text : ByteArray := ByteArray.mk #[
  0xb7, 0x01, 0x00, 0x00, 0x15, 0x00, 0x00, 0x00,
  0x85, 0x10, 0x00, 0x00, 0x03, 0x00, 0x00, 0x00,
  0xbf, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x85, 0x00, 0x00, 0x00, 0xcd, 0xab, 0x00, 0x00,
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x7b, 0x1a, 0xf8, 0xff, 0x00, 0x00, 0x00, 0x00,
  0x79, 0xa0, 0xf8, 0xff, 0x00, 0x00, 0x00, 0x00,
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

theorem accepted : (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel

def prog : VerifiedProgram := (verifyProgramWithConfig .v0 text 0 (.forVersion .v0)).toOption.get accepted

theorem verified : verifyProgramWithConfig .v0 text 0 (.forVersion .v0) = .ok prog := by
  have key : ∀ (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h) := by
    intro x h; cases x with
    | ok p => rfl
    | error e => cases h
  exact key _ accepted

def ir : PackedIrProg := liftVerifiedProgramWithRaw prog text
def plan : MachPlan := buildMachPlan ir (FastFrontend.buildBlockBoundsCfg ir)

/-- Four blocks; the call, the accesses and the syscall are where the comment says. -/
theorem shape : plan.blocks.map (fun b => (b.startPc, b.endPc)) = #[(0, 2), (2, 4), (4, 5), (5, 8)] ∧
    ir.getSlot 1 = .callImm 5 ∧ ir.getSlot 3 = .callSyscall 0xabcd ∧ ir.getSlot 5 = .stx .b8 10 1 (-8) ∧
    ir.getSlot 6 = .ldx .b8 0 10 (-8) ∧ plan.hasInternalCalls = true ∧ plan.hasSyscalls = true := by decide +kernel

theorem wf : TargetIrWf ir :=
  verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion .v0) _ verified (by decide +kernel)

theorem canon : CanonicalPlanWf packedSemantics ir plan := buildMachPlan_canonicalWf ir wf.toPackedIrWf wf.numSlots_lt

theorem facts : ir.version = .v0 ∧ StackFacts ir := ⟨by decide +kernel, by decide +kernel⟩

theorem frameSafe : Trjitt.Ir.FrameSafe ir := lifted_frameSafe verified wf rfl

/-- **The program is covered**, blocks the guest cannot pay for included. -/
theorem covered (fits : DriverFits ir plan) :
    X64ProgramSim.Covered ir plan (X64Safe.fastOf ir) ∧ ∀ i, i < plan.blocks.size → ColdOk ir plan i :=
  X64PlannedCover.covered_of_planned wf (buildBlockBoundsCfg_callFlagsWf ir) (buildMachPlan_canonicalWf ir wf.toPackedIrWf wf.numSlots_lt).laid (by decide +kernel) fits

/-- **Calls, memory, a syscall and `exit`, compiled and run.** -/
theorem witness_run (hcode : 3 * (compileX64 ir plan).code.size < 2 ^ 31) (hids : (compileX64CodeBuf ir plan).2.size < 2 ^ 32)
    (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : Begins ir vm) (pos : Nat)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) : Runs arch ir plan hsys vm code vmF pos :=
  checked_run (covered (.of_code hcode hids)) (by omega) facts.2 arch hsys hwf fuel S pos hrun

/-! ## A handler -/

/-- A syscall that costs 100 units and goes on. It can leave the meter below zero. -/
def charge : SyscallHandler := fun _ vm => .cont { vm with cu := vm.cu - 100 }

theorem charge_register : RegisterSyscalls charge where
  quiet := fun _ _ => ⟨rfl, rfl, rfl⟩
  visible := fun _ _ _ h hc => ⟨h, congrArg (· - 100) hc⟩

theorem charge_wf : TargetSyscallWf charge where
  pcWf := by
    intro hash vm vm' hr h
    cases h
    exact ⟨hr, rfl, rfl⟩
  fp := fun h => by cases h; rfl
  haltFp := fun _ h => nomatch h
  rodata := fun _ h => by cases h; rfl
  stack := fun h => by cases h; exact ⟨rfl, rfl, rfl⟩

/-- `witness_run` with that handler. -/
theorem charged_run (hcode : 3 * (compileX64 ir plan).code.size < 2 ^ 31) (hids : (compileX64CodeBuf ir plan).2.size < 2 ^ 32)
    (arch : X64Arch) (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : Begins ir vm) (pos : Nat)
    (hrun : packedSemantics.runFuel ir charge fuel vm = .halt code vmF) : Runs arch ir plan charge_register vm code vmF pos :=
  witness_run hcode hids arch charge_register charge_wf fuel S pos hrun

#trjitt_verify_axioms checked_run
#trjitt_verify_axioms lifted_run
#trjitt_verify_axioms pass_covered
#trjitt_verify_axioms quick_run
#trjitt_verify_axioms full_checked_run
#trjitt_verify_axioms Small.small_run
#trjitt_verify_axioms charged_run
#trjitt_verify_axioms covered
#trjitt_verify_axioms witness_run

end Trjitt.Backend.X64ProgramWitness
