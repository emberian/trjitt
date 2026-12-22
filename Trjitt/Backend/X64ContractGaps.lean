import Trjitt.Backend.X64LiftedRun

/-!
# What the backend contract does not say

`VerifiedTarget X64Arch` asks for a simulation of every `TargetIrWf` program under every `RegisterSyscalls` handler. The x86-64 simulation
needs more than these two say, or covers less. Each theorem here is a witness:

* `keeps_gap`: a register-only handler that halts may change `r10`.
* `text_gap`: a program with an indirect call whose return slot is no leader.
* `depth_gap`: a configuration of call depth 0 has no stack for its first frame.
* `spin_uncovered`, `dead_callx_uncovered`: verified programs that no `Covered` describes, for an unrolled loop and for an indirect call
  in dead code.

`witness_fits` is a program the universal theorem does apply to.
-/

namespace Trjitt.Backend.X64ContractGaps

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.X64SliceSim Trjitt.Backend.X64DriverTotal
open Trjitt.Backend.X64OpSimCall (SyscallKeeps)
open Trjitt.Backend.X64BlockRun Trjitt.Backend.X64ReturnSites Trjitt.Backend.X64CoverCheck Trjitt.Backend.X64PlannerCover

/-! ## 1. Handlers -/

/-- A syscall that aborts and leaves 1 in `r10`. -/
def scribble : SyscallHandler := fun _ vm => .halt .syscallAbort { vm with regs := (Array.range 11).map fun i => if i = 10 then 1 else vm.regs[i]! }

/-- **`RegisterSyscalls` and `TargetSyscallWf` do not give `SyscallKeeps`.** -/
theorem keeps_gap : RegisterSyscalls scribble ∧ TargetSyscallWf scribble ∧ ¬ SyscallKeeps scribble := by
  refine ⟨⟨fun _ _ => ⟨by decide, rfl⟩, fun _ vm1 vm2 hr hc => ⟨rfl, fun i hi => ?_, hc⟩⟩,
    ⟨(fun _ _ _ _ h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩, fun h => ?_⟩
  · have key : ∀ vm : VmState, ((Array.range 11).map fun j => if j = 10 then (1 : UInt64) else vm.regs[j]!)[i]! = if i = 10 then 1 else vm.regs[i]! := fun vm => by
      rw [getElem!_pos _ i (by simpa using hi), Array.getElem_map, Array.getElem_range]
    rw [key, key]
    split
    · rfl
    · exact hr i hi
  · have := h.halt (hash := 0) (vm := { (default : VmState) with regs := Array.replicate 11 0 }) (by simp [RegsWf]) rfl
    revert this
    decide +kernel

/-! ## 2. Programs -/

/-- `callx r1; exit`, v3, with slot 0 as the only leader. -/
def gapped : PackedIrProg :=
  let ops : List IrOpView := [.callReg 1, .exit]
  { version := .v3, cfg := .forVersion .v3, entryPc := 0, numSlots := 2
    slots := ops.foldl (fun b op => writeU64LE (writeU64LE (b ++ zeroByteArray 16) b.size op.encodeSlot.1) (b.size + 8) op.encodeSlot.2) .empty
    leaders := (BitSet.empty 2).set 0
    rawText := ⟨#[0x8d, 0x01, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩ }

theorem gapped_facts : (gapped.slots.size = 32 ∧ gapped.rawText.size = 16 ∧ gapped.isLeader 0 = true ∧ gapped.isLeader 1 = false) ∧
    gapped.getSlot 0 = .callReg 1 ∧ gapped.getSlot 1 = .exit ∧ operandWfBool gapped = true ∧
    ((List.range 2).all fun q => match decodeAtWithMode gapped.version gapped.rawText q gapped.version.staticSyscalls with
      | .ok i => (IrOpView.ofInsn i).operandOk gapped.version gapped.numSlots q
      | .error _ => true) = true := by decide +kernel

theorem gapped_wf : TargetIrWf gapped := by
  obtain ⟨⟨f1, f2, f3, f4⟩, f5, f6, f7, f8⟩ := gapped_facts
  exact {
    slotsSize := f1, rawSize := f2, entryLt := by decide, entryLead := f3
    operands := (operandWfBool_iff _).mp f7
    frames := fun pc hpc => by
      have hpc : pc < 2 := hpc
      rcases (by omega : pc = 0 ∨ pc = 1) with rfl | rfl
      · rw [f5]; trivial
      · rw [f6]; trivial
    rawOps := fun _ q i hq hi => by
      have := List.all_eq_true.mp f8 q (List.mem_range.mpr hq)
      rw [hi] at this; exact this
    heads := fun _ => ⟨by decide +kernel, fun pc hpc _ => by
      have hpc : pc < 2 := hpc
      rcases (by omega : pc = 0 ∨ pc = 1) with rfl | rfl
      · exact .refl _
      · exact .step (by rw [f5]; exact .refl _)⟩
    slots_lt := by decide, noGaps := rfl, callDepth_lt := by decide, frameSize_lt := by decide }

/-- **`TargetIrWf` does not give the check of indirect calls**: the callee returns to slot 1, which is no leader. -/
theorem text_gap : TargetIrWf gapped ∧ CanonicalPlanWf packedSemantics gapped (planOf gapped) ∧
    midB gapped (planOf gapped) (certTable gapped (planOf gapped)) = false ∧ ∀ fast, ¬ X64ProgramSim.Covered gapped (planOf gapped) fast := by
  have canon := buildMachPlan_canonicalWf gapped gapped_wf.toPackedIrWf gapped_wf.numSlots_lt
  have hcr : (planOf gapped).hasCallReg = true := (buildBlockBoundsCfg_callFlagsWf gapped).callReg_iff.mpr ⟨0, by decide, 1, gapped_facts.2.1⟩
  have no : ¬ MidOk gapped (planOf gapped) := fun M => by
    have h := M.calls 0 (by decide) (.inr ⟨1, gapped_facts.2.1⟩)
    unfold backB afterB at h
    rw [show gapped.isLeader (0 + 1) = false from gapped_facts.1.2.2.2, show decide (0 + 1 = gapped.numSlots) = false by decide] at h
    cases h
  refine ⟨gapped_wf, canon, ?_, fun fast C => no (C.mid hcr)⟩
  cases h : midB gapped (planOf gapped) (certTable gapped (planOf gapped)) with
  | false => rfl
  | true => exact absurd (midB_sound h hcr) no

/-- **A configuration without call depth has no stack for its first frame.** -/
theorem depth_gap (ver : Version) (cfg : AgaveConfig) (h0 : cfg.maxCallDepth = 0) (hF : 0 < cfg.stackFrameSize) (hS : cfg.stackFrameSize < 2 ^ 31) :
    ¬ StackCovers ver cfg 0x200000000 (cfg.maxCallDepth * cfg.stackFrameSize) (0x200000000 + cfg.stackFrameSize.toUInt64) := fun h => by
  have h1 := h.low
  have h2 := h.high
  rw [h0, Nat.zero_mul] at h2
  omega

/-! ## 3. Verified programs -/

theorem toOption_some {α ε : Type} (x : Except ε α) (h : x.toOption.isSome = true) : x = .ok (x.toOption.get h) := by
  cases x with
  | ok p => rfl
  | error e => cases h

/-- `0: add64 r1, -1; 1: jne r1, 0, 0; 2: exit`. -/
def spinText : ByteArray := ⟨#[0x07, 0x01, 0, 0, 0xff, 0xff, 0xff, 0xff, 0x55, 0x01, 0xfe, 0xff, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩

theorem spin_ok : (verifyProgramWithConfig .v0 spinText 0 (.forVersion .v0)).toOption.isSome = true := by decide +kernel
def spinProg : VerifiedProgram := (verifyProgramWithConfig .v0 spinText 0 (.forVersion .v0)).toOption.get spin_ok
def spin : PackedIrProg := liftVerifiedProgramWithRaw spinProg spinText

theorem spin_selected : 0 < (planOf spin).blocks.size ∧ (LoopSuperblock.select? spin ((drvInp (planOf spin)).block 0) (kindAt spin (drvInp (planOf spin)) 0)
    (if childOocAt spin (drvInp (planOf spin)) 0 == 0xffffffff then none else childAt (drvInp (planOf spin)) 0)).isSome = true := by decide +kernel

/-- **A verified loop of two instructions is emitted unrolled**, which `Covered` leaves out. -/
theorem spin_uncovered : verifyProgramWithConfig .v0 spinText 0 (.forVersion .v0) = .ok spinProg ∧ ∀ fast, ¬ X64ProgramSim.Covered spin (planOf spin) fast :=
  ⟨toOption_some _ spin_ok, fun fast C => by
    have h := (C.blocks 0 spin_selected.1).loop
    have h' := spin_selected.2
    rw [h] at h'; cases h'⟩

/-- `0: exit; 1: callx r1; 2: exit`, entered at slot 0. -/
def deadText : ByteArray := ⟨#[0x95, 0, 0, 0, 0, 0, 0, 0, 0x8d, 0x01, 0, 0, 0, 0, 0, 0, 0x95, 0, 0, 0, 0, 0, 0, 0]⟩

theorem dead_ok : (verifyProgramWithConfig .v3 deadText 0 (.forVersion .v3)).toOption.isSome = true := by decide +kernel
def deadProg : VerifiedProgram := (verifyProgramWithConfig .v3 deadText 0 (.forVersion .v3)).toOption.get dead_ok
def dead : PackedIrProg := liftVerifiedProgramWithRaw deadProg deadText

theorem dead_facts : (planOf dead).hasCallReg = true ∧ dead.numSlots = 3 ∧ dead.isLeader 1 = true ∧
    ((List.range (planOf dead).blocks.size).all fun i => (planOf dead).blocks[i]!.startPc.toNat != 1) = true := by decide +kernel

/-- **An indirect call in dead code**: the planner drops the unreachable blocks, and the call table has no entry for their leaders. -/
theorem dead_callx_uncovered : verifyProgramWithConfig .v3 deadText 0 (.forVersion .v3) = .ok deadProg ∧ ∀ fast, ¬ X64ProgramSim.Covered dead (planOf dead) fast :=
  ⟨toOption_some _ dead_ok, fun fast C => by
    obtain ⟨h1, h2, h3, h4⟩ := dead_facts
    obtain ⟨id, hid, -, -, hs, -⟩ := (C.mid h1).targets.leader 1 (by rw [h2]; decide) h3
    have hid : id < (planOf dead).blocks.size := by rw [MachPlanSliceProofs.ofPlan_headers_size] at hid; exact hid
    rw [MachPlanSliceProofs.ofPlan_block _ id hid, MachPlanSliceProofs.localBlock_startPc] at hs
    have := List.all_eq_true.mp h4 id (List.mem_range.mpr hid)
    rw [hs] at this; cases this⟩

/-- The program of `X64ProgramWitness` (a call, a store, a load, a syscall) passes what is left to evaluate. -/
theorem witness_fits : fitsB X64ProgramWitness.ir = true := by decide +kernel

#trjitt_verify_axioms keeps_gap
#trjitt_verify_axioms text_gap
#trjitt_verify_axioms depth_gap
#trjitt_verify_axioms spin_uncovered
#trjitt_verify_axioms dead_callx_uncovered
#trjitt_verify_axioms witness_fits

end Trjitt.Backend.X64ContractGaps
