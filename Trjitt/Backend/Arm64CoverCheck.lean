import Trjitt.Backend.Arm64Cover
import Trjitt.Backend.Arm64PureOoc
import Trjitt.Backend.X64CoverCheck
import Trjitt.Backend.X64ColdSliceGuest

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
open Trjitt.Backend.X64CoverCheck (walkAll walkAll_sound rangeAll rangeAll_sound wholeAll wholeAll_sound)
open Trjitt.Backend.X64ColdBroke (coldTakes)
open Trjitt.Backend.Reach (Strides)
open Trjitt.Backend.Arm64HostOracle Trjitt.Backend.X64ColdOoc
open Trjitt.Backend.Arm64OpSimFrame (frameSlot bumpOf)
open Trjitt.Backend.Arm64OpSimMacro (macroSlot condSlot wideSlot)

/-! ## Slots -/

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

/-! ## Blocks -/

theorem heldB_sound {F : Nat} {gs : List WindowGuardPlan} {z q : Nat} {op : IrOpView} (h : heldB F gs z q op = true) : HeldOk F gs q z op := by
  simp only [heldB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1, fun hlt g hg => h.2.resolve_left (by omega) g hg⟩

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

/-- **A slice that passes** has all the simulation asks of it. -/
theorem sliceB_sound {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) {i k : Nat} (hz : stopAt ir plan i k ≤ ir.numSlots) (h : sliceB ir (sliceAt ir plan i k) = true) : SliceFit ir plan i k := by
  unfold sliceB at h
  dsimp only at h
  by_cases hc : (guardsOf (sliceAt ir plan i k).kind).isEmpty = true
  · rw [ite_eq_left hc] at h
    have he : checks ir plan i k = [] := List.isEmpty_iff.mp hc
    exact ⟨fun _ q hq hlt => slotB_sound (walkAll_sound _ _ h q hq hlt), fun hn => absurd he hn, fun g hg => (by rw [he] at hg; cases hg), fun g h' e => (by rw [he] at e; cases e), fun hn => absurd he hn⟩
  · rw [ite_eq_right hc] at h
    have hne : checks ir plan i k ≠ [] := fun e => hc (List.isEmpty_iff.mpr e)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨fun e => absurd e hne, fun _ q hq hlt => heldB_sound (walkAll_sound _ _ h1 q hq hlt), fun g hg => h2 g hg, fun g h' e => ?_, fun _ => ⟨h4, h5, fun q a b => ?_⟩⟩
    · rw [show guardsOf (sliceAt ir plan i k).kind = [g, h'] from e] at h3
      exact bne_iff_ne.mp h3
    · exact wholeAll_sound wf.toPackedIrWf wf.operands hz _ _ h6 q a (by show q < startAt ir plan i k + (stopAt ir plan i k - startAt ir plan i k); omega) b

theorem planB_share {ir : PackedIrProg} {plan : MachPlan} (h : planB ir plan = true) : NoShare ir plan := by
  simp only [planB, blockB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  exact fun i hi => (h.2 i hi).1

theorem planB_slices {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir plan) (h : planB ir plan = true) :
    ∀ i, i < plan.blocks.size → ∀ k, k < plan.blocks[i]!.slices.size → SliceFit ir plan i k := fun i hi k hk => by
  simp only [planB, blockB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  have hb := canon.toMachPlanWf.blocks_cov _ (Array.getElem_mem_toList hi)
  rw [← getElem!_pos _ i hi] at hb
  refine sliceB_sound wf ?_ ((h.2 i hi).2 k hk)
  obtain ⟨cfgS, -, hp⟩ := canon.canonical_eq
  have hm := Array.getElem_mem_toList hi
  rw [← getElem!_pos _ i hi] at hm
  have S : BlockSlices ir plan.blocks[i]! := by subst hp; exact buildMachPlan_blockSlices ir cfgS _ hm
  obtain ⟨-, e2, -⟩ := sliceAt_fields (ir := ir) (plan := plan) i k
  obtain ⟨j, N, n, F⟩ := S.slice k hk
  have := hb.2.1
  rw [stopAt, e2]
  have : plan.blocks[i]!.slices[k]!.endPc.toNat ≤ plan.blocks[i]!.endPc.toNat := by
    rw [F.endPc_eq]
    by_cases hj : j < plan.blocks[i]!.endPc.toNat
    · rw [sliceEnd_toNat_lt hj]; omega
    · rw [sliceEnd_ge (by omega)]; exact Nat.le_refl _
  omega

/-- What the production driver writes is what the phases write. -/
theorem output_eq {ir : PackedIrProg} {plan : MachPlan} (P : NoShare ir plan) : outputB ir plan = outputOk ir plan (fin ir plan) := by
  unfold outputB
  rw [body_phases P]

theorem covered_of_output {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir plan)
    (frames : HasFrames ir → Trjitt.Ir.FrameSafe ir) (hp : planB ir plan = true) (ho : outputOk ir plan (fin ir plan) = true) : Covered ir plan := by
  have P := planB_share hp
  have Fs := planB_slices wf canon hp
  simp only [planB, outputOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_true] at hp ho
  obtain ⟨⟨h1, h2⟩, h4⟩ := hp
  obtain ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩ := ho
  exact {
    wf, canon, frames
    start := h1
    share := P
    fits := ⟨Nat.lt_trans h5 (by decide), h6⟩
    table := fun hc => tableB_sound (h2.resolve_left (by rw [decide_eq_true hc]; decide)) h5
    reloc := h7
    slices := Fs
    entry := ⟨_, h8, h9, by unfold entryTgt; rw [ite_eq_right (by rw [h1]; decide), ite_eq_left h8]; exact (UInt32.ofNat_toNat ..).symm⟩ }

/-- **A program that passes the check is covered.** -/
theorem covered_of_check {ir : PackedIrProg} {plan : MachPlan} (wf : TargetIrWf ir) (canon : CanonicalPlanWf packedSemantics ir plan)
    (frames : HasFrames ir → Trjitt.Ir.FrameSafe ir) (h : arm64CoverB ir plan = true) : Covered ir plan := by
  simp only [arm64CoverB, Bool.and_eq_true] at h
  exact covered_of_output wf canon frames h.1 (output_eq (planB_share h.1) ▸ h.2)

/-- No slot is an unchecked frame access. -/
def framelessB (ir : PackedIrProg) : Bool := rangeAll ir (fun op => !frameSlot ir.cfg.stackFrameSize op) ir.numSlots 0

theorem framelessB_sound {ir : PackedIrProg} (h : framelessB ir = true) : ¬ HasFrames ir := fun ⟨pc, hpc, hf⟩ => by
  have := rangeAll_sound _ _ h pc (Nat.zero_le _) (by omega)
  rw [hf] at this
  cases this

/-! ## Underfunded entries -/

theorem innerB_sound {F : Nat} {op : IrOpView} (h : innerB F op = true) : Inner op ∧ ∀ w dst off, op = .fastFrameLoad w dst off → frameSlot F op = true := by
  cases op <;> simp only [innerB, Bool.false_eq_true] at h
  case fastFrameLoad => exact ⟨trivial, fun _ _ _ _ => h⟩
  case nop c => exact ⟨show c ≤ 1 from of_decide_eq_true h, fun _ _ _ e => nomatch e⟩
  all_goals refine ⟨?_, fun _ _ _ h => nomatch h⟩
  all_goals first
    | exact trivial
    | (rename_i aop _ _; revert h; cases aop <;> first | exact fun h => absurd h (by decide) | exact fun _ => by simp [Inner])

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
