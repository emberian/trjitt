import Trjitt.Backend.Arm64DriverLayout
import Trjitt.Backend.X64PlannerCover

/-!
# The slices of a block, in the plan and in the code

`sliceIn k` is the driver in front of slice `k` of a block. What a slice emits and queues is still there behind the block (`slots_rest`, `slice_rest`). `slice_shape` says
how the slices of any planned block follow one another: each covers whole operations, starts where the one in front of it ended, and
records what the block has charged up to there.
-/

namespace Trjitt.Backend.Arm64ProgramSim
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend.Arm64Emit Trjitt.Backend.TargetCfgSim Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.Arm64Driver

set_option autoImplicit false

variable {ir : PackedIrProg} {plan : MachPlan}

/-- Slice `k` of block `i` starts at `startAt` and ends at `stopAt`; `checks` are the windows it asks for. -/
abbrev startAt (ir : PackedIrProg) (plan : MachPlan) (i k : Nat) : Nat := (sliceAt ir plan i k).startPc.toNat
abbrev stopAt (ir : PackedIrProg) (plan : MachPlan) (i k : Nat) : Nat := (sliceAt ir plan i k).endPc.toNat
abbrev checks (ir : PackedIrProg) (plan : MachPlan) (i k : Nat) : List WindowGuardPlan := guardsOf (sliceAt ir plan i k).kind

/-! ## In the code -/

/-- The driver in front of slice `k`. -/
def sliceIn (ir : PackedIrProg) (plan : MachPlan) (isl : UInt32) (i : Nat) (t : HotSt) (k : Nat) : SlotSt := loop (sliceNext ir plan isl i) 0 k (blockHead plan i t)

/-- Behind its last slot. -/
abbrev sliceOut (ir : PackedIrProg) (plan : MachPlan) (isl : UInt32) (i : Nat) (t : HotSt) (k : Nat) : SlotSt := sliceSlots ir plan isl i k (sliceIn ir plan isl i t k)

section
variable (isl : UInt32) (i : Nat) (t : HotSt)

theorem sliceIn_succ (k : Nat) : sliceIn ir plan isl i t (k + 1) = sliceNext ir plan isl i k (sliceIn ir plan isl i t k) := by
  unfold sliceIn
  rw [loop_split, Nat.zero_add]
  rfl

/-- Behind the slots and the way into the next block, if there is one, the next slice starts. -/
theorem sliceIn_buf (k : Nat) : (sliceIn ir plan isl i t (k + 1)).buf = (sliceEdge ir plan isl i k (sliceOut ir plan isl i t k)).buf := by rw [sliceIn_succ]; rfl

theorem sliceIn_all : sliceIn ir plan isl i t plan.blocks[i]!.slices.size = blockSlots ir plan isl i t := rfl

/-- The code and the queues behind slice `k` are part of the block's. -/
theorem slice_rest {k : Nat} (hk : k ≤ plan.blocks[i]!.slices.size) (X : Nat) (hX : k = 0 → bodyAt plan i ≠ X) :
    Keeps X ((sliceIn ir plan isl i t k).buf, (sliceIn ir plan isl i t k).offs) ((blockSlots ir plan isl i t).buf, (blockSlots ir plan isl i t).offs) ∧
    Queues (sliceIn ir plan isl i t k) (blockSlots ir plan isl i t) := by
  have e : blockSlots ir plan isl i t = loop (sliceNext ir plan isl i) k (plan.blocks[i]!.slices.size - k) (sliceIn ir plan isl i t k) := by
    unfold blockSlots sliceIn
    rw [show plan.blocks[i]!.slices.size - 0 = k + (plan.blocks[i]!.slices.size - k) by omega, loop_split, Nat.zero_add]
  rw [e]
  refine ⟨keeps_slices ir plan isl i _ _ _ hX, ?_⟩
  generalize plan.blocks[i]!.slices.size - k = n
  generalize sliceIn ir plan isl i t k = u
  clear e hk hX
  induction n generalizing k u with
  | zero => exact .refl _
  | succ n ih => exact (queues_slice ir plan isl i k u).trans (ih _)

/-- So are those of its slots. -/
theorem slots_rest {k : Nat} (hk : k < plan.blocks[i]!.slices.size) :
    Grew (sliceOut ir plan isl i t k).buf (blockSlots ir plan isl i t).buf ∧
    (∀ x ∈ (sliceOut ir plan isl i t k).faults.toList, x ∈ (blockSlots ir plan isl i t).faults.toList) ∧
    (∀ x ∈ (sliceOut ir plan isl i t k).misses.toList, x ∈ (blockSlots ir plan isl i t).misses.toList) ∧
    (∀ x ∈ (sliceOut ir plan isl i t k).deopts.toList, x ∈ (blockSlots ir plan isl i t).deopts.toList) := by
  obtain ⟨a, b⟩ := slice_rest (ir := ir) (plan := plan) isl i t (k := k + 1) hk 0 (fun h => absurd h (Nat.succ_ne_zero _))
  rw [sliceIn_succ] at a b
  obtain ⟨g, -, r1, r2, r3, -, -⟩ := edge_rest ir plan isl i k (sliceOut ir plan isl i t k)
  exact ⟨g.trans a.buf, fun x hx => b.faults x (by show x ∈ (sliceEdge ir plan isl i k _).faults.toList; rw [r1]; exact hx),
    fun x hx => b.misses x (by show x ∈ (sliceEdge ir plan isl i k _).misses.toList; rw [r2]; exact hx),
    fun x hx => b.deopts x (by show x ∈ (sliceEdge ir plan isl i k _).deopts.toList; rw [r3]; exact hx)⟩

/-- A slice that hands nothing on is complete behind its slots. -/
theorem slots_next {k : Nat} (h : shares ir plan isl i k = false) : (sliceIn ir plan isl i t (k + 1)).buf = (sliceOut ir plan isl i t k).buf := by
  rw [sliceIn_buf]; unfold sliceEdge; rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]

/-- Behind the last slice the block's code is complete. -/
theorem slots_last {k : Nat} (hk : k + 1 = plan.blocks[i]!.slices.size) : (sliceIn ir plan isl i t (k + 1)).buf = (blockSlots ir plan isl i t).buf := by
  rw [← sliceIn_all, ← hk]

theorem grew_in (k : Nat) : Grew (blockHead plan i t).buf (sliceIn ir plan isl i t k).buf := (keeps_slices ir plan (X := 0) isl i k 0 (blockHead plan i t) (fun _ => by unfold bodyAt; omega)).buf

end

/-! ## In the plan -/

/-- Where slice `k` lies in block `i`. -/
structure SliceShape (ir : PackedIrProg) (plan : MachPlan) (i k : Nat) : Prop where
  lead : Strides ir plan.blocks[i]!.startPc.toNat (startAt ir plan i k)
  run  : Strides ir (startAt ir plan i k) (stopAt ir plan i k)
  lt   : startAt ir plan i k < stopAt ir plan i k
  le   : stopAt ir plan i k ≤ plan.blocks[i]!.endPc.toNat
  /-- What the block has charged up to the slice, and what the rest of it costs. -/
  cu   : (sliceAt ir plan i k).cuConsumedBefore.toNat + blockCuSum ir (startAt ir plan i k) plan.blocks[i]!.endPc.toNat = plan.blocks[i]!.blockMaxCu.toNat
  next : (k + 1 < plan.blocks[i]!.slices.size ∧ stopAt ir plan i k < plan.blocks[i]!.endPc.toNat ∧ startAt ir plan i (k + 1) = stopAt ir plan i k) ∨
    (k + 1 = plan.blocks[i]!.slices.size ∧ stopAt ir plan i k = plan.blocks[i]!.endPc.toNat)

/-- The edge plan changes no more than the checks of a slice. -/
theorem sliceAt_fields (i k : Nat) : (sliceAt ir plan i k).startPc = plan.blocks[i]!.slices[k]!.startPc ∧ (sliceAt ir plan i k).endPc = plan.blocks[i]!.slices[k]!.endPc ∧
    (sliceAt ir plan i k).cuConsumedBefore = plan.blocks[i]!.slices[k]!.cuConsumedBefore := by
  unfold sliceAt; split <;> exact ⟨rfl, rfl, rfl⟩

/-- **The slices of a planned block** follow one another. -/
theorem slice_shape {i k : Nat} (S : BlockSlices ir plan.blocks[i]!) (hs : Strides ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat)
    (hc : plan.blocks[i]!.blockMaxCu.toNat = blockCuSum ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat) (hk : k < plan.blocks[i]!.slices.size) : SliceShape ir plan i k := by
  obtain ⟨e1, e2, e3⟩ := sliceAt_fields (ir := ir) (plan := plan) i k
  obtain ⟨j, N, n, F⟩ := S.slice k hk
  have hN := X64PlannerCover.curun_sum F.before
  have hlt := F.start_lt
  have hsp := X64BlockRun.blockCuSum_split hs F.before.strides (Nat.le_of_lt hlt)
  have hM := plan.blocks[i]!.blockMaxCu.toNat_lt
  have hcu : (sliceAt ir plan i k).cuConsumedBefore.toNat = N := by rw [e3, F.cuBefore]; exact PlannedIr.toUInt32_small (by omega)
  have cu : (sliceAt ir plan i k).cuConsumedBefore.toNat + blockCuSum ir (startAt ir plan i k) plan.blocks[i]!.endPc.toNat = plan.blocks[i]!.blockMaxCu.toNat := by
    rw [hcu, startAt, e1]; omega
  have hj := F.run.end_le (F.before.strides.tail hs (Nat.le_of_lt hlt))
  have hne := F.nonempty
  by_cases hl : k + 1 < plan.blocks[i]!.slices.size
  · have hs1 := S.aligned_inner k hl
    have hn : plan.blocks[i]!.slices[k + 1]? = some plan.blocks[i]!.slices[k + 1]! := by rw [getElem!_pos _ (k + 1) hl]; simp [hl]
    have hjl := (F.next_start _ hn).1
    have he : plan.blocks[i]!.slices[k]!.endPc.toNat = j := by rw [F.endPc_eq]; exact sliceEnd_toNat_lt hjl
    refine ⟨by rw [startAt, e1]; exact F.before.strides, by rw [startAt, stopAt, e1, e2]; exact hs1, by rw [startAt, stopAt, e1, e2]; omega, by rw [stopAt, e2]; omega, cu, .inl ⟨hl, by rw [stopAt, e2]; omega, ?_⟩⟩
    rw [startAt, stopAt, (sliceAt_fields (ir := ir) (plan := plan) i (k + 1)).1, e2]
    exact congrArg UInt32.toNat (S.chained k hl).symm
  · have hk1 : k = plan.blocks[i]!.slices.size - 1 := by omega
    have he : plan.blocks[i]!.slices[k]!.endPc = plan.blocks[i]!.endPc := by rw [hk1]; exact S.last_end
    exact ⟨by rw [startAt, e1]; exact F.before.strides, by rw [startAt, stopAt, e1, e2, he]; exact F.before.strides.tail hs (Nat.le_of_lt hlt), by rw [startAt, stopAt, e1, e2, he]; exact hlt,
      by rw [stopAt, e2, he]; exact Nat.le_refl _, cu, .inr ⟨by omega, by rw [stopAt, e2, he]⟩⟩

/-- The first slice starts with the block. -/
theorem slice_first {i : Nat} (S : BlockSlices ir plan.blocks[i]!) : 0 < plan.blocks[i]!.slices.size ∧ startAt ir plan i 0 = plan.blocks[i]!.startPc.toNat :=
  ⟨S.size_pos, by rw [startAt, (sliceAt_fields (ir := ir) (plan := plan) i 0).1, S.first]⟩

#trjitt_verify_axioms slice_rest
#trjitt_verify_axioms slots_rest
#trjitt_verify_axioms slice_shape

end Trjitt.Backend.Arm64ProgramSim
