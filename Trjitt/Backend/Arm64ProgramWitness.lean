import Trjitt.Backend.Arm64AbiCall
import Trjitt.Backend.Arm64PureOoc
import Trjitt.Backend.Arm64OracleHost
import Trjitt.Backend.Arm64WitnessProgram
import Trjitt.Ir.TargetIrWfPasses

/-!
# A compiled ARM64 program with nothing left to assume

The verified program `mov64 r0, 7; add64 r0, r1; jeq r2, 0, +1; ldxdw r0, [r1]; exit` is `Covered`, its underfunded
blocks are `Broke`, `registerHost` serves store faults, and `callState` is a C call. So `arm64_witness_run` has
no hypothesis about the machine: the image `compileArm64` writes for this program, entered on `callState`,
returns to its caller with the guest's exit code, meter, halt pc and result, for every register value. That
includes the runs on which the load faults and those which run out of budget.
-/

namespace Trjitt.Backend.Arm64ProgramWitness

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation
open Trjitt.Backend.Arm64ProgramSim Trjitt.Backend.Arm64HostOracle Trjitt.Backend.Arm64SlowMem
open Trjitt.Backend.Arm64MemCallProofs (AtWord)
open Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64HostOracle (HostSide)

/-! ## The program is covered -/

theorem targetWf : TargetIrWf ir :=
  verifyProgramWithConfig_targetIrWf _ _ _ _ (targetConfigWf_forVersion .v0) _ verified (by decide +kernel)

theorem slice_of {i : Nat} (h : plainAt i = true) :
    (∃ c, plan.blocks[i]!.slices = #[⟨plan.blocks[i]!.startPc, plan.blocks[i]!.endPc, 0, c, .plain⟩]) ∧
    (WindowEdges.plan ir plan.blocks)[i]!.kind = .plain ∧ (WindowEdges.plan ir plan.blocks)[i]!.reuseNext = false := by
  unfold plainAt at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨⟨plan.blocks[i]!.slices[0]!.sliceCu, ?_⟩, by revert h6; cases (WindowEdges.plan ir plan.blocks)[i]!.kind <;> first | (intro _; rfl) | exact fun h => absurd h (by simp [BEq.beq, instBEqSliceKind.beq]) | (intro h; cases h), h7⟩
  have h2 : plan.blocks[i]!.slices[0]!.kind = .plain := by revert h2; cases plan.blocks[i]!.slices[0]!.kind <;> first | (intro _; rfl) | exact fun h => absurd h (by simp [BEq.beq, instBEqSliceKind.beq]) | (intro h; cases h)
  generalize plan.blocks[i]!.slices = xs at *
  rw [← h3, ← h4, ← h5, ← h2]
  refine Array.ext (by rw [h1]; rfl) fun j hj _ => ?_
  have : j = 0 := by omega
  subst this
  rw [getElem!_pos xs 0 hj]; rfl

theorem three {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, i < plan.blocks.size → P i := by
  intro i hi
  rw [shape.1] at hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

theorem plain : Plain ir plan where
  slice := three (slice_of plain012.1).1 (slice_of plain012.2.1).1 (slice_of plain012.2.2).1
  edge := three (slice_of plain012.1).2 (slice_of plain012.2.1).2 (slice_of plain012.2.2).2
  pair := by
    obtain ⟨_, o0, o1, o2, o3, o4, _⟩ := ops
    obtain ⟨_, _, _, e0, _, _, e1, _, _, e2, _⟩ := shape
    have key : ∀ stop pc, pc < 5 → selectPair64 ir (fixedFrame4K plan.version plan.cfg) pc stop (ir.getSlot pc) = none := by
      intro stop pc h
      unfold selectPair64
      split
      · rfl
      rcases (by omega : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4) with rfl | rfl | rfl | rfl | rfl
      · rw [o0]
      · rw [o1]
      · rw [o2]
      · rw [o3]
      · rw [o4]
    exact three (fun pc h => key _ _ (by rw [e0] at h; exact Nat.lt_trans h (by decide))) (fun pc h => key _ _ (by rw [e1] at h; exact Nat.lt_trans h (by decide)))
      (fun pc h => key _ _ (by rw [e2] at h; exact h))
  callx := shape.2.1

theorem fits : Fits ir plan := ⟨Nat.lt_trans output.1 (by decide), Nat.lt_trans output.2 (by decide)⟩

/-- One block's facts from the operations of its slots. -/
theorem blockOk {i a b : Nat} (hs : plan.blocks[i]!.startPc.toNat = a) (he : plan.blocks[i]!.endPc.toNat = b) (hc : plan.blocks[i]!.blockMaxCu.toNat < 65536)
    (hr : Strides ir a b) (hok : ∀ q, a ≤ q → q < b → SlotOk (ir.getSlot q))
    (hj : ∀ q, a ≤ q → q < b → Arm64OpSimBranch.branchSlot (ir.getSlot q) = true → q + (ir.getSlot q).slotSpan = b ∧ IsStart plan (Arm64OpSimBranch.takenPc q (ir.getSlot q)))
    (hx : ∀ q, a ≤ q → q < b → ir.getSlot q = .exit → q + (ir.getSlot q).slotSpan = b)
    (hn : (∀ q, a ≤ q → q < b → q + (ir.getSlot q).slotSpan = b → fallsThrough (ir.getSlot q) = true → i + 1 < plan.blocks.size ∧ plan.blocks[i + 1]!.startPc = plan.blocks[i]!.endPc)) :
    BlockOk ir plan i := by
  refine ⟨by rw [hs, he]; exact hr, ?_, ?_, ?_, ?_, hc⟩
  · rw [hs, he]; exact fun q s h => hok q s.le h
  · rw [hs, he]; exact fun q s h => hj q s.le h
  · rw [hs, he]; exact fun q s h => hx q s.le h
  · rw [hs]
    intro q s h
    have hp := Trjitt.Backend.X64LayoutProofs.slotSpan_pos (ir.getSlot q)
    exact hn q s.le (by omega) (by omega)

theorem start4 : IsStart plan 4 := ⟨2, by rw [shape.1]; decide, by obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := shape; rw [h]; rfl⟩

theorem blocks : ∀ i, i < plan.blocks.size → BlockOk ir plan i := by
  obtain ⟨_, o0, o1, o2, o3, o4, _⟩ := ops
  obtain ⟨n, _, a0, b0, c0, a1, b1, c1, a2, b2, c2⟩ := shape
  refine three ?_ ?_ ?_
  · refine blockOk (a := 0) (b := 3) (by rw [a0]; rfl) (by rw [b0]; rfl) (by rw [c0]; decide)
      (.one (by rw [o0]; rfl) (.one (by rw [o1]; rfl) (.one (by rw [o2]; rfl) (.refl 3)))) ?_ ?_ ?_ ?_
    all_goals
      intro q _ hq
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
      · rw [o0]; first | exact .inl rfl | (intro h; cases h; done) | exact fun h => absurd h (by decide)
      · rw [o1]; first | exact .inl rfl | (intro h; cases h; done) | exact fun h => absurd h (by decide)
      · rw [o2]; first | exact .inr (.inr (.inl rfl)) | (intro h; cases h; done) | exact fun _ => ⟨rfl, start4⟩ | exact fun _ _ => ⟨by rw [n]; decide, by rw [a1, b0]⟩
  · refine blockOk (a := 3) (b := 4) (by rw [a1]; rfl) (by rw [b1]; rfl) (by rw [c1]; decide) (.one (by rw [o3]; rfl) (.refl 4)) ?_ ?_ ?_ ?_
    all_goals
      intro q _ hq
      obtain rfl : q = 3 := by omega
      rw [o3]
      first | exact .inr (.inr (.inr (.inl rfl))) | (intro h; cases h; done) | exact fun _ _ => ⟨by rw [n]; decide, by rw [a2, b1]⟩
  · refine blockOk (a := 4) (b := 5) (by rw [a2]; rfl) (by rw [b2]; rfl) (by rw [c2]; decide) (.one (by rw [o4]; rfl) (.refl 5)) ?_ ?_ ?_ ?_
    all_goals
      intro q _ hq
      obtain rfl : q = 4 := by omega
      rw [o4]
      first | exact .inr (.inr (.inr (.inr rfl))) | (intro h; cases h; done) | exact fun _ => rfl | exact fun _ h => nomatch h

/-- **The program is covered.** -/
theorem covered : Covered ir plan where
  wf := targetWf
  canon := ⟨cfg, rfl⟩
  plain := plain
  fits := fits
  reloc := reloc
  blocks := blocks
  entry := ⟨0, by rw [shape.1]; decide, by obtain ⟨_, _, h, _⟩ := shape; rw [h, ops.2.2.2.2.2.2]; rfl, by rw [entryAt]; rfl⟩

theorem pure0 : isPureSingleSlotBlock ir 0 3 = true := by decide +kernel

/-- No block needs the cold stepper. -/
theorem broke {env : HostEnv} {base sp ra fb : BitVec 64} {sys : SyscallHandler} {H : HostCallContract ir.version env sys} (X : Setting ir plan H base fb) :
    ∀ i, i < plan.blocks.size → Broke ir plan H base sp ra fb i := by
  obtain ⟨_, o0, o1, o2, o3, o4, _⟩ := ops
  obtain ⟨n, _, a0, b0, c0, a1, b1, c1, a2, b2, c2⟩ := shape
  refine three ?_ (broke_unit X (by rw [n]; decide) (by rw [c1]; rfl)) (broke_unit X (by rw [n]; decide) (by rw [c2]; rfl))
  refine broke_pure X (by rw [n]; decide) ⟨by rw [a0, b0]; exact pure0, by rw [a0, b0, c0]; rfl, ?_, ?_⟩ (by rw [c0]; decide)
  · rw [b0]
    intro pc _ h
    have h : pc + 1 < 3 := h
    rcases (by omega : pc = 0 ∨ pc = 1) with rfl | rfl
    · rw [o0]; exact (by decide : AluOp.mov ≠ .div ∧ AluOp.mov ≠ .mod ∧ AluOp.mov ≠ .sdiv ∧ AluOp.mov ≠ .smod)
    · rw [o1]; exact (by decide : AluOp.add ≠ .div ∧ AluOp.add ≠ .mod ∧ AluOp.add ≠ .sdiv ∧ AluOp.add ≠ .smod)
  · rw [b0]
    intro pc _ h w d o
    have h : pc < 2 := h
    rcases (by omega : pc = 0 ∨ pc = 1) with rfl | rfl
    · rw [o0]; exact fun h => nomatch h
    · rw [o1]; exact fun h => nomatch h

/-! ## The image runs it -/

/-- The image of the theorems is the compiler's output. -/
theorem compiled_image : (compileArm64 ir plan).code = image ir plan := by
  have e := body_phases plain
  show applyArm64Fixups (compileArm64Full ir plan).1 (compileArm64Full ir plan).2 = _
  unfold compileArm64Full
  rw [e]
  rfl

theorem image_small : (compileArm64 ir plan).code.size < 2 ^ 31 := by
  rw [compiled_image]
  unfold image
  rw [applyArm64Fixups_size]
  exact Nat.lt_trans output.1 (by decide)

/-- **The compiled program runs as the guest does.** For every meter and every value of `r0..r9`, every return
    address and every handler that computes on registers: the image `compileArm64` writes, entered on the C call
    `callState`, returns to the C caller with the exit code, meter, halt pc and result of the guest's run, or
    the guest's fuel ran out first. -/
theorem arm64_witness_run {sys : SyscallHandler} (hsys : RegisterSyscalls sys) (fuel : Nat) (ra : BitVec 64) (g : HostSide) {vm vmF : VmState} {code : ExitCode}
    (he : EntryState ir vm) (hz : vm.regs.size = 11) (hm : vm.mem = canonicalStackGuestMem ir.version (ir.cfg.maxCallDepth * ir.cfg.stackFrameSize))
    (hrun : packedSemantics.runFuel ir sys fuel vm = .halt code vmF) :
    let img := (compileArm64 ir plan).code
    let D := ir.cfg.maxCallDepth
    ∃ hw : EnvWf (callEnv D img), (∃ (k : Nat) (m' : ArmState × HostSide), 1 ≤ k ∧
      StepN (oracleMachine (registerHost ir.version (callEnv D img) hw hsys)) k (callState D img ra vm, g) m' ∧
      Observed ctxAt (frameBase D + 192#64) ra code vmF m'.1) ∨ (code = .outOfCompute ∧ ¬ vmF.cu ≤ 0) := by
  intro img D
  have hcfg : ir.cfg.maxCallDepth = 64 ∧ ir.cfg.stackFrameSize = 4096 := by decide +kernel
  have hD : D < 2 ^ 31 := by show ir.cfg.maxCallDepth < _; rw [hcfg.1]; decide
  have hs : img.size < 2 ^ 31 := image_small
  have hw : EnvWf (callEnv D img) := call_wf hD hs
  refine ⟨hw, ?_⟩
  have C := callState_call (ra := ra) hD hs (by rw [hcfg.1, hcfg.2]; decide) hm
  have X : Setting ir plan (registerHost ir.version (callEnv D img) hw hsys) codeAt (frameBase D) :=
    ⟨covered, registerHost_serves _ _ _ hsys, by rw [← compiled_image]; exact call_image hs, hw, C.room.2⟩
  exact covered_whole_run (sp := frameBase D + 192#64) (ra := ra) X (broke X) fuel (m := (callState D img ra vm, g)) he hz C.sp
    (by rw [← compiled_image]; exact call_at hs) C hrun

#trjitt_verify_axioms covered
#trjitt_verify_axioms broke
#trjitt_verify_axioms arm64_witness_run

end Trjitt.Backend.Arm64ProgramWitness
