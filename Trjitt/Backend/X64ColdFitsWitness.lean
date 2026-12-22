import Trjitt.Backend.X64ColdFits
import Trjitt.Backend.X64ProgramWitness
import Trjitt.Backend.X64ColdSliceWords

/-!
# A compiled division, end to end

`mov64 r0, 7; div64 r0, r1; add64 r0, r1; exit` is one block that is not pure, so its out-of-compute descriptor goes through the
shared cold stepper. `fits`: `DriverFits` holds for it. `div_witness_run`: the compiled image runs as the guest does, for every meter and
every register value. `funded`, `underfunded` and `underfunded_trap` are three runs without hypotheses: every premise of
`cold_block_ooc` and `coveredSim` holds of this program at once.
-/

namespace Trjitt.Backend.X64ColdFitsWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.CAbiExports
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64EntryLive Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ColdOoc Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.ColdOp
open Trjitt.Backend.X64ColdFits Trjitt.Backend.X64ColdBroke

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

theorem block0 : clearAt ir (drvInp plan) 0 = 0 ∧
    (LoopSuperblock.select? ir ((drvInp plan).block 0) (kindAt ir (drvInp plan) 0)
      (if childOocAt ir (drvInp plan) 0 == 0xffffffff then none else childAt (drvInp plan) 0)).isNone = true ∧
    ((drvInp plan).block 0).slices.isEmpty = true ∧ blockEndsUnconditional ir ((drvInp plan).block 0) = true := by decide +kernel

theorem strides0 : Strides ir 0 4 := by
  obtain ⟨-, -, -, -, -, -, -, h0, h1, h2, h3, -⟩ := shape
  exact .one (by rw [h0]; rfl) (.one (by rw [h1]; rfl) (.one (by rw [h2]; rfl) (.one (by rw [h3]; rfl) (.refl 4))))

theorem targetWf : TargetIrWf ir :=
  optimizePackedFusedFull_targetIrWf _ (verifyProgramWithConfig_targetIrWf _ _ _ _
    (targetConfigWf_forVersion .v3) _ verified (by decide +kernel))

theorem slotOk {F : Nat} (xmm : X64Xmm.Plan) (q : Nat) (hq : q < 4) : SlotOk false F xmm q (ir.getSlot q) := by
  obtain ⟨-, -, -, -, -, -, -, h0, h1, h2, h3, -⟩ := shape
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
  · rw [h0]; exact .inl (.run (.alu (.imm64 .mov 0 7 trivial) (fun _ h => by cases h)) trivial)
  · rw [h1]; exact .inl (.run (.div (.reg64 false true 0 1) (fun src h => by cases h; decide)) trivial)
  · rw [h2]; exact .inl (.run (.alu (.reg64 .add 0 1 trivial) (fun src h => by cases h; decide)) trivial)
  · exact .inr h3

theorem blockOk : BlockOk ir plan false 0 := by
  obtain ⟨-, s0, e0, -, -, -, -, h0, h1, h2, h3, -⟩ := shape
  obtain ⟨b1, b2, b3, b4⟩ := block0
  refine ⟨b1, Option.isNone_iff_eq_none.mp b2, b3, by rw [s0, e0]; exact strides0, ?_, ?_, fun h => absurd (b4.symm.trans h) (by decide)⟩
  · rw [s0, e0]; exact fun q _ hq => slotOk _ q hq
  · rw [s0, e0]
    intro q tgt _ hq hb
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
    · rw [h0] at hb; exact hb.elim
    · rw [h1] at hb; exact hb.elim
    · rw [h2] at hb; exact hb.elim
    · rw [h3] at hb; exact hb.elim

theorem covered : X64ProgramSim.Covered ir plan false where
  wf := targetWf
  canon := ⟨cfg, rfl⟩
  fits := fits
  leaf := shape.2.2.2.2.2.2.2.2.2.2.2.2.1
  blocks := fun i hi => by
    rw [shape.1] at hi
    obtain rfl : i = 0 := by omega
    exact blockOk
  entry := ⟨0, by rw [shape.1]; decide, by rw [shape.2.1, shape.2.2.2.2.2.2.2.2.2.2.2.1]⟩

theorem noWin (q : Nat) : readsWin (ir.getSlot q) = false := by
  by_cases hq : q < 4
  · obtain ⟨-, -, -, -, -, -, -, h0, h1, h2, h3, -⟩ := shape
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl
    · rw [h0]; rfl
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rw [h3]; rfl
  · by_cases he : ir.getSlot q = .empty
    · rw [he]; rfl
    · have := X64ColdSlice.getSlot_lt targetWf.toPackedIrWf he
      rw [shape.2.2.2.2.1] at this
      omega

/-- **The underfunded entry of a block with a division**, through the shared cold stepper. -/
theorem broke {arch : X64Arch} {a : X64Abi} {sys : SyscallHandler}
    {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} (X : Setting arch a ir plan false H) :
    ∀ i, i < plan.blocks.size → Broke arch a ir plan false H i := by
  intro i hi
  have hi' := hi
  obtain ⟨n1, s0, e0, c0, -, -, -, h0, h1, h2, h3, -⟩ := shape
  rw [n1] at hi'
  obtain rfl : i = 0 := by omega
  refine broke_cold X hi ?_ ?_ noWin (by rw [s0, e0, c0]; exact takes.1)
  · rintro (h | h)
    · have h' : plan.blocks[0]!.blockMaxCu.toNat ≤ 1 := h
      rw [c0] at h'; exact absurd h' (by decide)
    · have h' : isPureFixedSlotOocBlock ir plan.blocks[0]!.startPc.toNat plan.blocks[0]!.endPc.toNat = true := h
      rw [s0, e0, takes.2] at h'; cases h'
  · rw [s0, e0]
    intro pc _ hq
    rcases (by omega : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3) with rfl | rfl | rfl | rfl
    · rw [h0]; rfl
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rw [h3]; rfl

/-! ## The image runs it -/

theorem image_small : (compileX64 ir plan).code.size < 2 ^ 31 - 4096 := by
  have h := size_of_cold front
  rw [Trjitt.Backend.X64LayoutProofs.compileX64_code]
  have h' := finalize_size_le (wf_compiled fits) (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
  omega

/-- **The compiled division runs as the guest does**, funded or not. On every x86-64 machine of the model, for every meter and every
    value of `r0..r9`: `abiEntry` is a C call of the image, and it returns to the C caller with the exit code, meter, halt pc and
    result of the guest's run, or the guest's fuel ran out first. -/
theorem div_witness_run (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (fuel : Nat)
    {vm vmF : VmState} {code : ExitCode} (he : EntryState ir vm)
    (hm : vm.mem = canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize))
    (hr10 : vm.getReg 10 = 0x200000000 + ir.cfg.stackFrameSize.toUInt64) (pos : Nat) (g : HostSide)
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    (∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧
      StepN (arch.oracleMachine (registerHost ir.version arch.profile (oracleEnv (callAbi ir.cfg.maxCallDepth)) hsys)) k
        ((abiEntry (callAbi ir.cfg.maxCallDepth) (compileX64 ir plan).code 0 vm, pos), g) m' ∧
      Observed (callAbi ir.cfg.maxCallDepth) code vmF m'.1.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) := by
  have hcfg : ir.cfg.maxCallDepth = 64 ∧ ir.cfg.stackFrameSize = 4096 := by decide +kernel
  have hC := callAbi_call (prof := arch.profile) (cfg := ir.cfg) (by rw [hcfg.1]; decide)
    (by rw [hcfg.1, hcfg.2]; decide) hm image_small
  have X : Setting arch (callAbi ir.cfg.maxCallDepth) ir plan false
      (registerHost ir.version arch.profile (oracleEnv (callAbi ir.cfg.maxCallDepth)) hsys) :=
    ⟨covered, registerHost_serves _ _ _ hsys, hC.wf, hC.room, hC.pre.env.imgFits⟩
  exact covered_whole_run X (broke X) fuel (m := ((_, pos), g)) he (by
    unfold R10InStackBand; rw [hr10, hcfg.2]; decide) (fun h => nomatch h) hC hrun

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
    ∀ (pos : Nat) (g : HostSide), ∃ (k : Nat) (m' : X64Arch.MachineState × HostSide), 1 ≤ k ∧
      StepN (arch.oracleMachine (registerHost ir.version arch.profile (oracleEnv (callAbi ir.cfg.maxCallDepth))
        defaultSyscallHandler_registerSyscalls)) k
        ((abiEntry (callAbi ir.cfg.maxCallDepth) (compileX64 ir plan).code 0 (entry cu x), pos), g) m' ∧
      Observed (callAbi ir.cfg.maxCallDepth) code vmF m'.1.1

theorem runs_of {cu : Int64} {x : UInt64} {code : ExitCode} {cu' : Int64} {pc : Nat} {r0 : UInt64} (arch : X64Arch)
    (h : haltsAt code cu' pc r0 (packedSemantics.runFuel ir defaultSyscallHandler 10 (entry cu x)) = true)
    (hout : code = .outOfCompute → cu' ≤ 0) : Runs arch cu x code cu' pc r0 := by
  cases hr : packedSemantics.runFuel ir defaultSyscallHandler 10 (entry cu x) with
  | halt c vmF =>
    rw [hr] at h
    simp only [haltsAt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩ := h
    refine ⟨vmF, h2, h3, h4, hr, fun pos g => ?_⟩
    rcases div_witness_run arch defaultSyscallHandler_registerSyscalls 10 (vm := entry cu x) (vmF := vmF) (code := c)
      ⟨by unfold RegsWf entry; simp, shape.2.2.2.2.2.2.2.2.2.2.2.1.symm, rfl⟩ rfl rfl pos g hr with h | ⟨h5, h6⟩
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
#trjitt_verify_axioms broke
#trjitt_verify_axioms div_witness_run

end Trjitt.Backend.X64ColdFitsWitness
