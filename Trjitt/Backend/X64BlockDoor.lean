import Trjitt.Backend.X64DriverPlan

/-!
# The door of a block

A block whose windows may come in from the block in front of it clears them behind its label, and the block in front jumps over the
clear. Both ways meet in front of the block's debit, at its door. `doorSt` is the emission up to there, and `doorAt` its place in
the image. A block that clears nothing has its door at its label (`door_label`).
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.CodeSep

/-- The state in front of the debit of block `i`. -/
def doorSt (ir : PackedIrProg) (inp : X64Stream.Input) (i : Nat) : EmitState :=
  blockOpen (est ir inp i) (clearAt ir inp i) (inp.block i).startPc

section
variable {ir : PackedIrProg} {plan : MachPlan}

/-- Where the door lands in the image. -/
def doorAt (ir : PackedIrProg) (plan : MachPlan) (i : Nat) : Nat :=
  x64RemapOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2 (doorSt ir (drvInp plan) i).cb.bytes.size

theorem walk_door (ir : PackedIrProg) (inp : X64Stream.Input) (i : Nat) :
    Walk (fixedIds ir inp) ((labelSt ir inp i).markTargetHere (inp.block i).startPc) (doorSt ir inp i) := by
  have h := hot_ok ir inp i
  have w1 : Walk (fixedIds ir inp) (hot ir inp i).1 (est ir inp i) := walk_blockIn ir inp _ i _
  have hT : (est ir inp i).targets = drvTargets ir inp := w1.targets.trans h.targets
  unfold doorSt blockOpen
  dsimp only
  cases hc : clearAt ir inp i == 0 with
  | true => simp only [↓reduceIte, labelSt]; infer_instance
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hd : DynAt (fixedIds ir inp) ((labelSt ir inp i).markTargetHere (inp.block i).startPc) (est ir inp i).allocTarget.2 := by
      refine ⟨fun hS _ => ?_⟩
      refine dynId_alloc ir inp hT (Nat.le_trans h.base w1.size) ?_ hS
      rw [mark_size]
      unfold labelSt blockHead
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [withCb_tasks, alloc_size]; omega
    haveI := hd.all
    change Walk _ _ ((clearWindows (((labelSt ir inp i).markTargetHere _).withCb _) _).markTargetHere _)
    infer_instance

/-- A block without a loop superblock is its door, the ordinary block, and a jump to the lexical successor if that is not next. -/
theorem hot_door {i : Nat}
    (hord : LoopSuperblock.select? ir ((drvInp plan).block i) (kindAt ir (drvInp plan) i)
      (if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i) = none) :
    let X := emitOrdinaryBlock ir (hotPlan (drvInp plan)) (doorSt ir (drvInp plan) i) ((drvInp plan).block i) (oocTgtAt ir (drvInp plan) i)
      (kindAt ir (drvInp plan) i) (hot ir (drvInp plan) i).2 (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan))
    (hot ir (drvInp plan) (i + 1)).1 =
      if (nextPcAt (drvInp plan) i == some ((drvInp plan).block i).endPc.toNat || blockEndsUnconditional ir ((drvInp plan).block i)) = true
      then X else X.withCb fun b => emitLocalBranch b none (resolveJumpTarget X.targets ((drvInp plan).block i).endPc.toNat)
        (boundOffset X (resolveJumpTarget X.targets ((drvInp plan).block i).endPc.toNat)) := by
  intro X
  change (hotNext ir (drvInp plan) i (hot ir (drvInp plan) i)).1 = _
  unfold hotNext
  dsimp only
  rw [emitX64Block_split]
  change blockRest ir (hotPlan (drvInp plan)) (doorSt ir (drvInp plan) i) _ _ _ _ _ _ _ _ _ = _
  unfold blockRest
  have e : (if ((hot ir (drvInp plan) i).2.isSome || (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1).isSome) = true then X
      else match oocTgtAt ir (drvInp plan) i with
        | some ooc => match LoopSuperblock.select? ir ((drvInp plan).block i) (kindAt ir (drvInp plan) i)
            (if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i) with
          | some loop => emitLoop ir (hotPlan (drvInp plan)) (doorSt ir (drvInp plan) i) ((drvInp plan).block i) (kindAt ir (drvInp plan) i) loop ooc
              ((if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i).map (·, childOocAt ir (drvInp plan) i))
          | none => X
        | none => X) = X := by
    split
    · rfl
    · split
      · rw [hord]
      · rfl
  exact congrArg (fun X : EmitState => if (nextPcAt (drvInp plan) i == some ((drvInp plan).block i).endPc.toNat ||
    blockEndsUnconditional ir ((drvInp plan).block i)) = true then X else X.withCb fun b => emitLocalBranch b none
      (resolveJumpTarget X.targets ((drvInp plan).block i).endPc.toNat) (boundOffset X (resolveJumpTarget X.targets ((drvInp plan).block i).endPc.toNat))) e

theorem door_cb (ir : PackedIrProg) (inp : X64Stream.Input) {i : Nat} (h : clearAt ir inp i = 0) :
    (doorSt ir inp i).cb.bytes = (labelSt ir inp i).cb.bytes := by
  unfold doorSt blockOpen labelSt
  dsimp only
  rw [h]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [withCb_cb, markTargetHere_cb, markPc_bytes]

/-- **A block that clears nothing has its door at its label.** -/
theorem door_label (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) {i : Nat} (hi : i < (drvInp plan).headers.size)
    (hc : clearAt ir (drvInp plan) i = 0) : doorAt ir plan i = finalAt ir plan ((drvInp plan).block i).startPc.toNat := by
  unfold doorAt finalAt
  rw [door_cb ir (drvInp plan) hc, (compiled_block h hs hi).offset]

/-- The door is in the final buffer, with its fixups in order. -/
theorem door_good (h : DriverFits ir plan) {i : Nat} (hi : i < (drvInp plan).headers.size)
    (g : Walk (fixedIds ir (drvInp plan)) (doorSt ir (drvInp plan) i) (hot ir (drvInp plan) (i + 1)).1) :
    Good (fixedIds ir (drvInp plan)) (doorSt ir (drvInp plan) i) := by
  have hw1 : Walk (fixedIds ir (drvInp plan)) (hot ir (drvInp plan) i).1 (labelSt ir (drvInp plan) i) :=
    (walk_blockIn ir _ _ i _).trans (walk_blockHead _ _)
  have hS := small_hot h (i := i + 1) hi
  have hSd := g.small hS
  have hSm := (walk_door ir (drvInp plan) i).small hSd
  exact (walk_door ir (drvInp plan) i).good hSd ((hw1.good (small_mark hSm) (good_hot h (Nat.le_of_lt hi))).mark (small_mark hSm).2
    ((drvInp plan).block i).startPc)

end

#trjitt_verify_axioms walk_door
#trjitt_verify_axioms hot_door
#trjitt_verify_axioms door_label

end Trjitt.Backend.X64DriverTotal
