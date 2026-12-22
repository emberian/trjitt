import Trjitt.Backend.X64ColdFits
import Trjitt.Backend.X64ProgramWitness

/-!
# A compiled division, end to end

`mov64 r0, 7; div64 r0, r1; add64 r0, r1; exit` is one block that is not pure, so its out-of-compute descriptor goes through the
shared cold stepper. `fits`: `DriverFits` holds for it. `div_witness_run`: the compiled image runs as the guest does, for every meter and
every register value. `funded`, `underfunded` and `underfunded_trap` are three runs without hypotheses: every premise of
`cold_block_ooc` and `programSim` holds of this program at once.
-/

namespace Trjitt.Backend.X64ColdFitsWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.CAbiExports
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64EntryLive Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ColdOoc Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.ColdOp
open Trjitt.Backend.X64ColdFits Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64CoverCheck

set_option maxRecDepth 8192

/-- `mov64 r0, 7; div64 r0, r1; add64 r0, r1; exit`. -/
def text : ByteArray := ByteArray.mk #[
  0xb7, 0x00, 0x00, 0x00, 0x07, 0x00, 0x00, 0x00, -- 0: mov64 r0, 7
  0x3f, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 1: div64 r0, r1
  0x0f, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, -- 2: add64 r0, r1
  0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] -- 3: exit

theorem accepted : (verifyProgramWithConfig .v3 text 0 (.forVersion .v3)).toOption.isSome = true := by decide +kernel

def prog : VerifiedProgram := (verifyProgramWithConfig .v3 text 0 (.forVersion .v3)).toOption.get accepted

theorem verified : verifyProgramWithConfig .v3 text 0 (.forVersion .v3) = .ok prog := by
  have key : ∀ (x : Except VerifyError VerifiedProgram) (h : x.toOption.isSome = true), x = .ok (x.toOption.get h) := by
    intro x h; cases x with
    | ok p => rfl
    | error e => cases h
  exact key _ accepted

def ir : PackedIrProg := cabiOptPass.run (liftVerifiedProgramWithRaw prog text)
def cfg : CfgSummary := FastFrontend.buildBlockBoundsCfg ir
def plan : MachPlan := buildMachPlan ir cfg

theorem shape : plan.blocks.size = 1 ∧ plan.blocks[0]!.startPc.toNat = 0 ∧ plan.blocks[0]!.endPc.toNat = 4 ∧
    plan.blocks[0]!.blockMaxCu.toNat = 4 ∧ ir.numSlots = 4 ∧ plan.hasCallReg = false ∧ plan.hasSyscalls = false ∧
    ir.getSlot 0 = .alu64Imm .mov 0 7 ∧ ir.getSlot 1 = .alu64Reg .div 0 1 ∧ ir.getSlot 2 = .alu64Reg .add 0 1 ∧
    ir.getSlot 3 = .exit ∧ ir.entryPc = 0 ∧ plan.hasInternalCalls = false ∧ plan.coldOocDescs.size = 1 := by decide +kernel

theorem front1 : (sDeopt ir (drvInp plan)).cb.bytes.size ≤ 2 ^ 20 := by decide +kernel
theorem front2 : (sDeopt ir (drvInp plan)).hasWinExtLoad = false ∧ (sDeopt ir (drvInp plan)).hasWinExtStore = false := by decide +kernel
theorem front3 : (sDeopt ir (drvInp plan)).sharedStubs.isEmpty = true := by decide +kernel
theorem front4 : (sDeopt ir (drvInp plan)).exitStubs.size ≤ 2 ^ 16 ∧ (sDeopt ir (drvInp plan)).faultStubs.size ≤ 2 ^ 16 ∧
    (sDeopt ir (drvInp plan)).faultDescs.size ≤ 2 ^ 16 := by decide +kernel
theorem front5 : (sDeopt ir (drvInp plan)).coldRawPool.words.size ≤ 2 ^ 20 ∧ (sDeopt ir (drvInp plan)).coldRawPool.refs.size ≤ 2 ^ 20 := by decide +kernel
theorem front6 : descOk ir plan.coldOocDescs[0]! = true ∧ descSpan plan.coldOocDescs plan.coldOocDescs.size ≤ 2 ^ 20 := by decide +kernel
theorem takes : coldTakes ir 0 4 4 = true ∧ isPureFixedSlotOocBlock ir 0 4 = false := by decide +kernel

theorem front : ColdFront ir plan := by
  obtain ⟨n, -, -, -, s, a, b, -, -, -, -, -, -, d⟩ := shape
  refine ⟨a, b, front1, front2.1, front2.2, front3, front4.1, front4.2.1, front4.2.2, front5.1, front5.2, fun j hj => ?_, front6.2,
    by rw [d]; decide, by rw [n, s, d]; decide⟩
  rw [d] at hj
  obtain rfl : j = 0 := by omega
  exact front6.1

/-- **`DriverFits` holds for a program with a cold run.** -/
theorem fits : DriverFits ir plan := fits_of_cold front

/-! ## The program is covered -/

theorem targetWf : TargetIrWf ir :=
  optimizePackedFusedFull_targetIrWf _ (verifyProgramWithConfig_targetIrWf _ _ _ _
    (targetConfigWf_forVersion .v3) _ verified (by decide +kernel))

theorem checked : coverB ir plan false = true := by decide +kernel

/-- **Covered**, with the underfunded entry of a block that divides. -/
theorem covered : X64ProgramSim.Covered ir plan false ∧ ∀ i, i < plan.blocks.size → ColdOk ir plan i :=
  covered_of_check targetWf (buildMachPlan_canonicalWf ir targetWf.toPackedIrWf targetWf.numSlots_lt) fits (fun h => by
    rcases h with h | h
    · cases h
    · rw [shape.2.2.2.2.2.2.1] at h; cases h) checked

/-! ## The image runs it -/

theorem image_small : (compileX64 ir plan).code.size < 2 ^ 31 - 4096 := by
  have h := size_of_cold front
  rw [Trjitt.Backend.X64LayoutProofs.compileX64_code]
  have h' := finalize_size_le (wf_compiled fits) (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
  omega

/-- **The compiled division runs as the guest does**, funded or not. On every x86-64 machine of the model, for every meter and every
    value of `r0..r9`: `abiEntry` is a C call of the image, and it returns to the C caller with the exit code, meter, halt pc and
    result of the guest's run, or the guest's fuel ran out first. -/
theorem div_witness_run (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (hwf : TargetSyscallWf sys)
    (fuel : Nat) {vm vmF : VmState} {code : ExitCode} (S : X64ProgramWitness.Begins ir vm) (pos : Nat)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    X64ProgramWitness.Runs arch ir plan hsys vm code vmF pos :=
  X64ProgramWitness.checked_run covered image_small (by decide +kernel) arch hsys hwf
    (fun h => by rw [shape.2.2.2.2.2.2.1] at h; cases h) fuel S pos hrun

/-! ## Three runs with nothing left to assume -/

/-- The state a program is entered in, with `cu` units and `x` in `r1`. -/
def entry (cu : Int64) (x : UInt64) : VmState where
  regs := #[0, x, 0, 0, 0, 0, 0, 0, 0, 0, 0x200000000 + ir.cfg.stackFrameSize.toUInt64]
  pc := 0
  cu := cu
  frames := #[]
  mem := canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize)

/-- The guest halts with this code, meter, halt pc and `r0`. -/
def haltsAt (code : ExitCode) (cu : Int64) (pc : Nat) (r0 : UInt64) : StepOutcome → Bool
  | .halt c vm => decide (c = code) && decide (vm.cu = cu) && decide (vm.pc = pc) && decide (vm.getReg 0 = r0)
  | _ => false

/-- On every machine of the model, a C call of the image entered in `entry cu x` returns with the guest's outcome, which is this one. -/
def Runs (arch : X64Arch) (cu : Int64) (x : UInt64) (code : ExitCode) (cu' : Int64) (pc : Nat) (r0 : UInt64) : Prop :=
  ∃ vmF, vmF.cu = cu' ∧ vmF.pc = pc ∧ vmF.getReg 0 = r0 ∧ packedSemantics.runFuel ir defaultSyscallHandler 10 (entry cu x) = .halt code vmF ∧
    ∀ pos : Nat, ∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧
      StepN (arch.oracleMachine (registerHost ir.version arch.profile (oracleEnv (callAbi ir.cfg.maxCallDepth))
        defaultSyscallHandler_registerSyscalls)) k
        ((abiEntry (callAbi ir.cfg.maxCallDepth) (compileX64 ir plan).code 0 (entry cu x), pos), .of (entry cu x)) m' ∧
      Observed (callAbi ir.cfg.maxCallDepth) code vmF m'.1.1

theorem runs_of {cu : Int64} {x : UInt64} {code : ExitCode} {cu' : Int64} {pc : Nat} {r0 : UInt64} (arch : X64Arch)
    (h : haltsAt code cu' pc r0 (packedSemantics.runFuel ir defaultSyscallHandler 10 (entry cu x)) = true)
    (hout : code = .outOfCompute → cu' ≤ 0) : Runs arch cu x code cu' pc r0 := by
  cases hr : packedSemantics.runFuel ir defaultSyscallHandler 10 (entry cu x) with
  | halt c vmF =>
    rw [hr] at h
    simp only [haltsAt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := h
    refine ⟨vmF, h2, h3, h4, hr, fun pos => ?_⟩
    rcases div_witness_run arch defaultSyscallHandler_registerSyscalls defaultSyscallHandler_targetWf 10 (vm := entry cu x) (vmF := vmF) (code := c)
      ⟨⟨by unfold RegsWf entry; simp, shape.2.2.2.2.2.2.2.2.2.2.2.1.symm, rfl⟩, rfl, rfl⟩ pos hr with h | ⟨h5, h6⟩
    · exact h
    · exact absurd (by rw [h2]; exact hout h5) h6
  | cont => rw [hr] at h; cases h

/-- `7 / 3 + 3`, paid for: the hot code. -/
theorem funded (arch : X64Arch) : Runs arch 10 3 .ok 6 3 5 := runs_of arch (by decide +kernel) (by decide)

/-- Two units for a block of four: the stepper divides, and runs out in front of the addition. -/
theorem underfunded (arch : X64Arch) : Runs arch 2 3 .outOfCompute 0 2 2 := runs_of arch (by decide +kernel) (by decide)

/-- Three units and a zero divisor: the stepper reports the trap with the unit the block did not use. -/
theorem underfunded_trap (arch : X64Arch) : Runs arch 3 0 .divByZeroOrOverflow 1 1 7 := runs_of arch (by decide +kernel) (by decide)

#trjitt_verify_axioms funded
#trjitt_verify_axioms underfunded
#trjitt_verify_axioms underfunded_trap
#trjitt_verify_axioms fits
#trjitt_verify_axioms covered
#trjitt_verify_axioms div_witness_run

end Trjitt.Backend.X64ColdFitsWitness
