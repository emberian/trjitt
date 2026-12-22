import Trjitt.Backend.Arm64PureOoc
import Trjitt.Backend.X64CoverCheck

/-!
# Which programs the ARM64 simulation covers, as a computation

`arm64CoverB` decides, from the program, its plan and the compiler's output, everything `Covered` asks beyond
well-formedness: `planB` is the part about the program and its plan, block by block, and `outputB` the part
about the image. `covered_of_check` is its soundness. `brokeB` decides which blocks `Arm64PureOoc` serves when
the guest cannot pay.
-/

namespace Trjitt.Backend.Arm64CoverCheck

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.PlanFlow Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64Driver Trjitt.Backend.Arm64Relocation Trjitt.Backend.Arm64ProgramSim
open Trjitt.Backend.Arm64OpSimAlu Trjitt.Backend.Arm64OpSimBranch Trjitt.Backend.Arm64OpSimDiv
open Trjitt.Backend.X64CoverCheck (walkAll walkAll_sound rangeAll rangeAll_sound)
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.X64ColdOoc
open Trjitt.Backend.Arm64OpSimFrame (frameSlot bumpOf)
open Trjitt.Backend.Arm64OpSimMacro (macroSlot condSlot wideSlot)

/-! ## Slots -/

def slotB (F : Nat) (op : IrOpView) : Bool :=
  aluSlot op || divSlot op || branchSlot op || memSlot op || frameSlot F op || macroSlot op || condSlot op || wideSlot op || (bumpOf op).isSome ||
    match op with
    | .exit | .empty | .callImm _ | .callSyscall _ | .callReg _ => true
    | _ => false

theorem slotB_sound {F : Nat} {op : IrOpView} (h : slotB F op = true) : SlotOk F op := by
  simp only [slotB, Bool.or_eq_true] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (Option.isSome_iff_exists.mp h)))))))))))))
  · cases op <;> simp only [Bool.false_eq_true] at h
    · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))))))
    · exact .inr (.inr (.inr (.inr (.inl rfl))))

/-- The emitter does not pair the access at `pc` with the next one. -/
def pairFree (ir : PackedIrProg) (fixed : Bool) (pc : Nat) : Bool := (selectPair64 ir fixed pc (pc + 2) (ir.getSlot pc)).isNone

theorem pairFree_sound {ir : PackedIrProg} {fixed : Bool} {pc stop : Nat} (h : pairFree ir fixed pc = true) :
    selectPair64 ir fixed pc stop (ir.getSlot pc) = none := by
  have h := Option.isNone_iff_eq_none.mp h
  unfold selectPair64 at h ⊢
  rw [ite_eq_right (by omega)] at h
  split
  · rfl
  · exact h

/-! ## Blocks -/

/-- Block `i` is one plain slice of slots the simulation has, and no window crosses its end. -/
def blockB (ir : PackedIrProg) (plan : MachPlan) (edges : Array WindowEdges.Entry) (i : Nat) : Bool :=
  let b := plan.blocks[i]!
  let s := b.slices[0]!
  b.slices.size == 1 && s.kind == .plain && s.startPc == b.startPc && s.endPc == b.endPc && s.cuConsumedBefore == 0 &&
  edges[i]!.kind == .plain && !edges[i]!.reuseNext &&
  walkAll ir (fun _ => slotB ir.cfg.stackFrameSize) b.endPc.toNat (b.endPc.toNat - b.startPc.toNat + 1) b.startPc.toNat

/-- The planner's table has the block of every leader. -/
def tableB (ir : PackedIrProg) (plan : MachPlan) : Bool :=
  (List.range ir.numSlots).all fun pc => !ir.isLeader pc || (decide (pc < plan.callxTable.size) &&
    match plan.callxTable[pc]! with
    | .directLeader bid => decide (bid.toNat < plan.blocks.size) && plan.blocks[bid.toNat]!.startPc.toNat == pc
    | _ => false)

theorem tableB_sound {ir : PackedIrProg} {plan : MachPlan} (h : tableB ir plan = true) (hs : (fin ir plan).1.bytes.size < 2 ^ 31) : TableOk ir plan := by
  refine ⟨fun pc hpc hl => ?_, hs⟩
  have h := List.all_eq_true.mp h pc (List.mem_range.mpr hpc)
  rw [hl] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  revert h
  cases plan.callxTable[pc]! with
  | directLeader bid => exact fun h => by simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact ⟨bid, rfl, h.2⟩
  | _ => exact fun h => absurd h.2 Bool.false_ne_true

/-- The check of the program and its plan. -/
def planB (ir : PackedIrProg) (plan : MachPlan) : Bool :=
  !(ir.getSlot ir.entryPc == .empty) && (!decide (CallxLive ir plan) || tableB ir plan) && (List.range ir.numSlots).all (pairFree ir (fixedFrame4K plan.version plan.cfg)) &&
  (let edges := WindowEdges.plan ir plan.blocks
   (List.range plan.blocks.size).all (blockB ir plan edges))

/-- The check of the compiler's output, over the buffer and target table `out`. -/
def outputOk (ir : PackedIrProg) (plan : MachPlan) (out : CodeBuf × Array UInt32) : Bool :=
  let e := plan.entryBlockId.toNat
  decide (out.1.bytes.size < 2 ^ 31) && decide (out.2.size < 2 ^ 32) && relocOk out.1 out.2 &&
  decide (e < plan.blocks.size) && plan.blocks[e]!.startPc.toNat == ir.entryPc

def outputB (ir : PackedIrProg) (plan : MachPlan) : Bool := outputOk ir plan (compileArm64Body ir plan)

/-- **The check.** -/
def arm64CoverB (ir : PackedIrProg) (plan : MachPlan) : Bool := planB ir plan && outputB ir plan

theorem kind_plain {k : SliceKind} (h : (k == .plain) = true) : k = .plain := by
  revert h
  cases k <;> first | (intro _; rfl) | exact fun h => absurd h (by simp [BEq.beq, instBEqSliceKind.beq])

theorem blockB_sound {ir : PackedIrProg} {plan : MachPlan} {i : Nat} (h : blockB ir plan (WindowEdges.plan ir plan.blocks) i = true) :
    (∃ c, plan.blocks[i]!.slices = #[⟨plan.blocks[i]!.startPc, plan.blocks[i]!.endPc, 0, c, .plain⟩]) ∧
    ((WindowEdges.plan ir plan.blocks)[i]!.kind = .plain ∧ (WindowEdges.plan ir plan.blocks)[i]!.reuseNext = false) ∧
    ∀ q, Strides ir plan.blocks[i]!.startPc.toNat q → q < plan.blocks[i]!.endPc.toNat → SlotOk ir.cfg.stackFrameSize (ir.getSlot q) := by
  simp only [blockB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h9⟩ := h
  have h2 := kind_plain h2
  refine ⟨⟨plan.blocks[i]!.slices[0]!.sliceCu, ?_⟩, ⟨kind_plain h6, h7⟩, fun q hq hlt => slotB_sound (walkAll_sound _ _ h9 q hq hlt)⟩
  generalize plan.blocks[i]!.slices = xs at *
  rw [← h3, ← h4, ← h5, ← h2]
  refine Array.ext (by rw [h1]; rfl) fun j hj _ => ?_
  have : j = 0 := by omega
  subst this
  rw [getElem!_pos xs 0 hj]; rfl

theorem planB_plain {ir : PackedIrProg} {plan : MachPlan} (canon : CanonicalPlanWf packedSemantics ir plan) (h : planB ir plan = true) : Plain ir plan := by
  simp only [planB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  obtain ⟨⟨-, h3⟩, h4⟩ := h
  have B := fun i hi => blockB_sound (h4 i hi)
  exact ⟨fun i hi => (B i hi).1, fun i hi => (B i hi).2.1, fun i hi pc hpc => pairFree_sound (h3 pc (by
    have hc := canon.toMachPlanWf.blocks_cov _ (Array.getElem_mem_toList hi)
    rw [← getElem!_pos _ i hi] at hc
    omega))⟩

/-- What the production driver writes is what the phases write. -/
theorem output_eq {ir : PackedIrProg} {plan : MachPlan} (P : Plain ir plan) : outputB ir plan = outputOk ir plan (fin ir plan) := by
  unfold outputB
  rw [body_phases P.noShare]

theorem covered_of_output {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir plan)
    (frames : HasFrames ir → Trjitt.Ir.FrameSafe ir) (hp : planB ir plan = true) (ho : outputOk ir plan (fin ir plan) = true) : Covered ir plan := by
  have P := planB_plain canon hp
  simp only [planB, outputOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_true] at hp ho
  obtain ⟨⟨⟨h1, h2⟩, -⟩, h4⟩ := hp
  obtain ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩ := ho
  have B := fun i hi => blockB_sound (h4 i hi)
  exact {
    wf, canon, frames
    start := h1
    plain := P
    fits := ⟨Nat.lt_trans h5 (by decide), h6⟩
    table := fun hc => tableB_sound (h2.resolve_left (by rw [decide_eq_true hc]; decide)) h5
    reloc := h7
    slots := fun i hi => (B i hi).2.2
    entry := ⟨_, h8, h9, by unfold entryTgt; rw [ite_eq_right (by rw [h1]; decide), ite_eq_left h8]; exact (UInt32.ofNat_toNat ..).symm⟩ }

/-- **A program that passes the check is covered.** -/
theorem covered_of_check {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir plan)
    (frames : HasFrames ir → Trjitt.Ir.FrameSafe ir) (h : arm64CoverB ir plan = true) : Covered ir plan := by
  simp only [arm64CoverB, Bool.and_eq_true] at h
  exact covered_of_output wf canon frames h.1 (output_eq (planB_plain canon h.1) ▸ h.2)

/-- No slot is an unchecked frame access. -/
def framelessB (ir : PackedIrProg) : Bool := rangeAll ir (fun op => !frameSlot ir.cfg.stackFrameSize op) ir.numSlots 0

theorem framelessB_sound {ir : PackedIrProg} (h : framelessB ir = true) : ¬ HasFrames ir := fun ⟨pc, hpc, hf⟩ => by
  have := rangeAll_sound _ _ h pc (Nat.zero_le _) (by omega)
  rw [hf] at this
  cases this

/-! ## Underfunded entries -/

/-- The slots in front of a pure block's last fall through and touch no memory. -/
def innerB : IrOpView → Bool
  | .alu64Imm op _ _ | .alu64Reg op _ _ => !(op == .div || op == .mod || op == .sdiv || op == .smod)
  | .alu32Imm op _ _ | .alu32Reg op _ _ => !(op == .div || op == .mod || op == .sdiv || op == .smod || op == .uhmul || op == .shmul || op == .hor64)
  | .endian .. => true
  | _ => false

theorem innerB_sound {op : IrOpView} (h : innerB op = true) : Inner op ∧ ∀ w dst off, op ≠ .fastFrameLoad w dst off := by
  cases op <;> simp only [innerB, Bool.false_eq_true] at h <;> refine ⟨?_, fun _ _ _ h => nomatch h⟩
  all_goals first
    | exact trivial
    | (rename_i aop _ _; revert h; cases aop <;> first | exact fun h => absurd h (by decide) | exact fun _ => by simp [Inner])

/-- The guest's halt in block `i`, if it cannot pay, is one `Arm64PureOoc` serves: the block costs one unit, or
    it touches no memory. -/
def brokeB (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Bool :=
  let s := plan.blocks[i]!.startPc.toNat
  let e := plan.blocks[i]!.endPc.toNat
  let c := plan.blocks[i]!.blockMaxCu.toNat
  c == 1 || (isPureSingleSlotBlock ir s e && c == e - s && rangeAll ir innerB (e - s - 1) s && decide (1 < c))

section
variable {ir : PackedIrProg} {plan : MachPlan} {env : HostEnv} {sys : SyscallHandler} {base sp ra fb : BitVec 64} {H : HostCallContract ir.version env sys}

theorem failed_of_check (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) (h : brokeB ir plan i = true) : BrokeTo (Failed env sp ra) ir plan H base sp ra fb i := by
  simp only [brokeB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact failed_unit X hi h
  · have I := fun pc (a : plan.blocks[i]!.startPc.toNat ≤ pc) (b : pc + 1 < plan.blocks[i]!.endPc.toNat) =>
      innerB_sound (rangeAll_sound _ _ h3 pc a (by omega))
    exact failed_pure X hi ⟨h1, h2, fun pc a b => (I pc a b).1, fun pc a b => (I pc a (by omega)).2⟩ h4

theorem broke_of_check (X : Setting ir plan H base fb) {i : Nat} (hi : i < plan.blocks.size) (h : brokeB ir plan i = true) : Broke ir plan H base sp ra fb i :=
  (failed_of_check X hi h).mono fun h => h.2

end

#trjitt_verify_axioms covered_of_check
#trjitt_verify_axioms failed_of_check

end Trjitt.Backend.Arm64CoverCheck
