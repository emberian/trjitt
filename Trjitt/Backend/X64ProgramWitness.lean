import Trjitt.Backend.X64ProgramSim
import Trjitt.Backend.X64AbiCall
import Trjitt.Backend.X64BlockWitness
import Trjitt.Backend.X64OracleHost
import Trjitt.Ir.TargetIrWfPasses

/-!
# A compiled program with nothing left to assume

The verified program of `X64DriverInstance` (`mov64 r0, 7; add64 r0, r1; ja +1; exit; exit`) is `Covered`,
its underfunded blocks are `Broke`, a host that serves store faults exists, and so does the C call. So
`witness_run` has no hypothesis about the machine: the image `compileX64` writes for this program, called on
the state `abiEntry` builds, returns to its caller with the guest's exit code, meter, halt pc and result.
-/

namespace Trjitt.Backend.X64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.X64Emit Trjitt.Backend.X64SliceSim Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64Adequacy Trjitt.Backend.X64HostOracle Trjitt.Backend.X64OpSimCall
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64RunSlots Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64EntryLive Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64WholeSim
open Trjitt.Backend.X64ColdOoc Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64DriverTotal.Covered (ir plan cfg)

/-! ## The program is covered -/

theorem shape1 : plan.blocks[1]!.startPc.toNat = 4 ∧ plan.blocks[1]!.endPc.toNat = 5 ∧
    plan.blocks[1]!.blockMaxCu.toNat = 1 ∧ ir.getSlot 4 = .exit ∧ ir.entryPc = 0 ∧
    plan.hasInternalCalls = false := by decide +kernel

theorem block1 : clearAt ir (drvInp plan) 1 = 0 ∧
    (LoopSuperblock.select? ir ((drvInp plan).block 1) (kindAt ir (drvInp plan) 1)
      (if childOocAt ir (drvInp plan) 1 == 0xffffffff then none
        else childAt (drvInp plan) 1)).isNone = true ∧
    ((drvInp plan).block 1).slices.isEmpty = true ∧
    blockEndsUnconditional ir ((drvInp plan).block 0) = true ∧
    blockEndsUnconditional ir ((drvInp plan).block 1) = true := by decide +kernel

theorem strides1 : Strides ir 4 5 := by
  exact .one (by rw [shape1.2.2.2.1]; rfl) (.refl 5)

theorem start4 : IsStart plan 4 := ⟨1, by rw [Covered.shape.1]; decide, shape1.1⟩
theorem start0 : IsStart plan 0 := ⟨0, by rw [Covered.shape.1]; decide, Covered.shape.2.1⟩

theorem targetWf : TargetIrWf ir :=
  optimizePackedFusedFull_targetIrWf _ (verifyProgramWithConfig_targetIrWf _ _ _ _
    (targetConfigWf_forVersion .v3) _ Covered.verified (by decide +kernel))

theorem blockOk0 : BlockOk ir plan false 0 := by
  obtain ⟨_, h1, h2, h3, h4, _, h6⟩ := Covered.ready0
  obtain ⟨_, s0, e0, _, _, _, _, op0, op1, op2⟩ := Covered.shape
  rw [s0, e0] at h6
  refine ⟨h1, h2, h3, by rw [s0, e0]; exact Covered.strides0, ?_, ?_, fun h => absurd (block1.2.2.2.1.symm.trans h) (by decide)⟩
  · rw [s0, e0]; exact fun q _ hq => .inl (Covered.covered0 _ q hq)
  · rw [s0, e0]
    intro q tgt _ hq hb
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
    · rw [op0] at hb; exact hb.elim
    · rw [op1] at hb; exact hb.elim
    · rw [op2] at hb
      have e : tgt = 4 := hb
      rw [e]; exact start4

theorem blockOk1 : BlockOk ir plan false 1 := by
  obtain ⟨s1, e1, c1, op4, _, _⟩ := shape1
  obtain ⟨b1, b2, b3, _, b5⟩ := block1
  refine ⟨b1, Option.isNone_iff_eq_none.mp b2, b3, by rw [s1, e1]; exact strides1, ?_, ?_, fun h => absurd (b5.symm.trans h) (by decide)⟩
  · rw [s1, e1]
    intro q hs hq
    have := hs.le
    have e : q = 4 := by omega
    subst e
    exact .inr op4
  · rw [s1, e1]
    intro q tgt hs hq hb
    have := hs.le
    have e : q = 4 := by omega
    subst e
    rw [op4] at hb; exact hb.elim

/-- **The program is covered.** -/
theorem covered : X64ProgramSim.Covered ir plan false where
  wf := targetWf
  canon := ⟨cfg, rfl⟩
  fits := Covered.fits
  leaf := shape1.2.2.2.2.2
  blocks := fun i hi => by
    rw [Covered.shape.1] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact blockOk0
    · exact blockOk1
  entry := by rw [shape1.2.2.2.2.1]; exact start0

theorem pure0 : isPureFixedSlotOocBlock ir 0 3 = true := by decide +kernel

/-- Neither block needs the cold stepper. -/
theorem broke {arch : X64Arch} {a : X64Abi} {sys : SyscallHandler}
    {H : HostCallContract ir.version arch.profile (oracleEnv a) sys} (X : Setting arch a ir plan false H) :
    ∀ i, i < plan.blocks.size → Broke arch a ir plan false H i := by
  intro i hi
  have hi' := hi
  obtain ⟨n2, s0, e0, c0, _, _, _, op0, op1, op2⟩ := Covered.shape
  rw [n2] at hi'
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have hops : ∀ pc, pc < 2 → (ir.getSlot pc = .alu64Imm .mov 0 7 ∨ ir.getSlot pc = .alu64Reg .add 0 1) := by
      intro pc h
      rcases (by omega : pc = 0 ∨ pc = 1) with rfl | rfl
      · exact .inl op0
      · exact .inr op1
    refine broke_pure X hi (by rw [s0, e0]; exact pure0) (by rw [s0, e0, c0]) ?_ ?_ (fun h => nomatch h)
    · rw [s0, e0]
      intro pc _ h
      rcases hops pc (by omega) with e | e <;> rw [e]
      · exact (by decide : AluOp.mov ≠ .div ∧ AluOp.mov ≠ .mod ∧ AluOp.mov ≠ .sdiv ∧ AluOp.mov ≠ .smod)
      · exact (by decide : AluOp.add ≠ .div ∧ AluOp.add ≠ .mod ∧ AluOp.add ≠ .sdiv ∧ AluOp.add ≠ .smod)
    · rw [s0, e0]
      intro _ pc _ h w d o
      rcases hops pc (by omega) with e | e <;> rw [e] <;> exact fun h => nomatch h
  · exact broke_unit X hi shape1.2.2.1

/-! ## The image runs it -/

/-- The image fits the placement's code span. -/
theorem image_small : (compileX64 ir plan).code.size < 2 ^ 31 - 4096 := by
  obtain ⟨_, _, _, _, _, h1, h2, _⟩ := Covered.shape
  obtain ⟨a, b, c, d, e, f, g⟩ := Covered.front
  have h := (size_of_small ir plan h1 h2 a b c d e f g).1
  rw [Trjitt.Backend.X64LayoutProofs.compileX64_code]
  have h' := finalize_size_le (wf_compiled Covered.fits) (compileX64CodeBuf ir plan).2 (mkFixedTargets ir.numSlots).pcTable
  omega

/-- **The compiled program runs as the guest does.** On every x86-64 machine of the model, for every meter and
    every value of `r0..r9`: `abiEntry` is a C call of the image, and it returns to the C caller with the exit
    code, meter, halt pc and result of the guest's run, or the guest's fuel ran out first. -/
theorem witness_run (arch : X64Arch) {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (fuel : Nat)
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

#trjitt_verify_axioms covered
#trjitt_verify_axioms broke
#trjitt_verify_axioms witness_run

end Trjitt.Backend.X64ProgramWitness
