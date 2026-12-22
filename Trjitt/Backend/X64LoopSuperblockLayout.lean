import Trjitt.Backend.X64GuardParts
import Trjitt.Backend.LoopSuperblockProofs

/-!
# The layout of an unrolled loop

A block of plain slots that jumps to its own start is emitted as four copies behind one check of the meter, and a copy that pays for
itself. `loopEnd` is that emission, and `hot_loop` says that `blockTail` closes the block behind it as behind an ordinary one. The
emission binds three labels: `backId` in front of the check, at the block's door, `scalarId` at the single copy, and `finishId` behind
everything. `loop_place` puts them in the image.
-/

namespace Trjitt.Backend.X64BlockRun

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64Proofs
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal Trjitt.Backend.X64ReturnSites
open Trjitt.Backend.MachPlanSliceProofs Trjitt.Backend.CodeSep

/-! ## The emission in pieces -/

section Pieces
variable (ir : PackedIrProg) (p : MachPlan) (blk : MachBlock) (t : LoopSuperblock.Tail) (ooc : UInt32) (D : EmitState)

/-- The label in front of the check. -/
abbrev backId : UInt32 := D.allocTarget.2
/-- The state at that label. -/
def headSt : EmitState := D.allocTarget.1.markTargetHere (backId D)
/-- The label of the copy that pays for itself. -/
abbrev scalarId : UInt32 := (headSt D).allocTarget.2
/-- The label behind the loop. -/
abbrev finishId : UInt32 := (headSt D).allocTarget.1.allocTarget.2
def armSt : EmitState := (headSt D).allocTarget.1.allocTarget.1
/-- Behind the check that the guest can pay for four rounds. -/
def gateSt : EmitState := (armSt D).withCb fun b =>
  emitJccRelaxFixup (emitAlu64ri32 b .cmp x64Cu (Int32.ofUInt32 (LoopSuperblock.threshold blk.blockMaxCu))) .l (scalarId D)
/-- Behind the debit of one copy. -/
def paidSt (s : EmitState) : EmitState := s.withCb fun b => emitAlu64ri32 b .sub x64Cu (Int32.ofUInt32 blk.blockMaxCu)
/-- Behind one copy, whose latch goes to `id`. -/
def copySt (id : UInt32) (inv : Bool) (s : EmitState) : EmitState := emitIteration ir p (paidSt blk s) blk t (some (id, inv))
def copy1 : EmitState := copySt ir p blk t (finishId D) true (gateSt blk D)
def copy2 : EmitState := copySt ir p blk t (finishId D) true (copy1 ir p blk t D)
def copy3 : EmitState := copySt ir p blk t (finishId D) true (copy2 ir p blk t D)
def copy4 : EmitState := copySt ir p blk t (backId D) false (copy3 ir p blk t D)
/-- Behind the way out of the last copy. The copy that pays for itself comes next. -/
def leaveSt : EmitState := (copy4 ir p blk t D).withCb fun b => emitJmpRelaxFixup b (finishId D)
def scalarSt : EmitState := (leaveSt ir p blk t D).markTargetHere (scalarId D)
def lastSt : EmitState := emitIteration ir p (debit (scalarSt ir p blk t D) blk.blockMaxCu ooc) blk t (some (scalarId D, false))
/-- **What the loop emits.** -/
def loopEnd : EmitState := (lastSt ir p blk t ooc D).markTargetHere (finishId D)

theorem emitLoop_plain (child : Option (MachBlock × UInt32)) :
    emitLoop ir p D blk .plain ⟨t, none, true⟩ ooc child = loopEnd ir p blk t ooc D := by
  unfold emitLoop loopGuards
  simp only [LoopSuperblock.guarded, LoopSuperblock.copies, List.foldl, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

variable {ir p blk t ooc D} {B : Nat} {L : List Nat} {s : EmitState}

instance walk_paid [Walk B s D] : Walk B s (paidSt blk D) := by unfold paidSt; infer_instance
instance tidy_paid [Tidy s D] : Tidy s (paidSt blk D) := by unfold paidSt; infer_instance
instance flags_paid [Flags s D] : Flags s (paidSt blk D) := by unfold paidSt; infer_instance
instance leaves_paid [Leaves L s D] : Leaves L s (paidSt blk D) := by unfold paidSt; infer_instance
instance walk_copy (id : UInt32) (inv : Bool) [Walk B s D] : Walk B s (copySt ir p blk t id inv D) := by unfold copySt; infer_instance
instance tidy_copy (id : UInt32) (inv : Bool) [Tidy s D] : Tidy s (copySt ir p blk t id inv D) := by unfold copySt; infer_instance
instance flags_copy (id : UInt32) (inv : Bool) [Flags s D] : Flags s (copySt ir p blk t id inv D) := by unfold copySt; infer_instance
instance leaves_copy (id : UInt32) (inv : Bool) [Leaves L s D] : Leaves L s (copySt ir p blk t id inv D) := by unfold copySt; infer_instance

theorem tidy_loopEnd : Tidy D (loopEnd ir p blk t ooc D) := by rw [← emitLoop_plain ir p blk t ooc D none]; exact tidy_loop_block ..
theorem flags_loopEnd : Flags D (loopEnd ir p blk t ooc D) := by rw [← emitLoop_plain ir p blk t ooc D none]; exact flags_loop_block ..
theorem leaves_loopEnd : Leaves L D (loopEnd ir p blk t ooc D) := by
  rw [← emitLoop_plain ir p blk t ooc D none]; exact leaves_loop_block ..
theorem walk_loopEnd : Walk B D (loopEnd ir p blk t ooc D) := by
  haveI : Walk B D D := .refl _ _
  rw [← emitLoop_plain ir p blk t ooc D none]; infer_instance

/-- From the armed state to the last copy nothing is bound. -/
instance walk_leave : Walk B (armSt D) (leaveSt ir p blk t D) := by
  unfold leaveSt copy4 copy3 copy2 copy1 gateSt; infer_instance
instance tidy_leave : Tidy (armSt D) (leaveSt ir p blk t D) := by
  unfold leaveSt copy4 copy3 copy2 copy1 gateSt; infer_instance
instance leaves_leave : Leaves L (armSt D) (leaveSt ir p blk t D) := by
  unfold leaveSt copy4 copy3 copy2 copy1 gateSt; infer_instance

/-- The numbers of the three labels. -/
theorem loop_ids (hk : D.targets.skip = 0) (hz : D.targetOffs.size + 3 < 2 ^ 32) :
    (backId D).toNat = D.targetOffs.size ∧ (scalarId D).toNat = D.targetOffs.size + 1 ∧ (finishId D).toNat = D.targetOffs.size + 2 ∧
      (headSt D).targetOffs.size = D.targetOffs.size + 1 ∧ (armSt D).targetOffs.size = D.targetOffs.size + 3 ∧
      (headSt D).targets.skip = 0 ∧ (armSt D).targets.skip = 0 ∧ (armSt D).cb = D.cb := by
  have z1 : (headSt D).targetOffs.size = D.targetOffs.size + 1 := by unfold headSt; rw [mark_size, alloc_size]
  have k1 : (headSt D).targets.skip = 0 := by unfold headSt; rw [markTargetHere_targets, (allocTarget_facts _).2.1]; exact hk
  have k2 : (headSt D).allocTarget.1.targets.skip = 0 := by rw [(allocTarget_facts _).2.1]; exact k1
  refine ⟨?_, ?_, ?_, z1, ?_, k1, ?_, ?_⟩
  · unfold backId; rw [(allocTarget_facts _).2.2.1, hk, alloc_id (by omega)]
  · unfold scalarId; rw [(allocTarget_facts _).2.2.1, k1, alloc_id (by omega), z1]
  · unfold finishId; rw [(allocTarget_facts _).2.2.1, k2, alloc_id (by rw [alloc_size]; omega), alloc_size, z1]
  · unfold armSt; rw [alloc_size, alloc_size, z1]
  · unfold armSt; rw [(allocTarget_facts _).2.1]; exact k2
  · unfold armSt headSt; rw [allocTarget_cb, allocTarget_cb, markTargetHere_cb, allocTarget_cb]

end Pieces

/-! ## In the compiled program -/

section Place
variable {ir : PackedIrProg} {plan : MachPlan} {i : Nat}

/-- **A block that is emitted as an unrolled loop** is its door, the loop, and what closes an ordinary block. -/
theorem hot_loop {t : LoopSuperblock.Tail} {ooc : UInt32}
    (hsel : LoopSuperblock.select? ir ((drvInp plan).block i) (kindAt ir (drvInp plan) i)
      (if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i) = some ⟨t, none, true⟩)
    (hk : kindAt ir (drvInp plan) i = .plain) (hooc : oocTgtAt ir (drvInp plan) i = some ooc)
    (hb : (hot ir (drvInp plan) i).2 = none) (hr : routedAt ir (drvInp plan) i = false) :
    (hot ir (drvInp plan) (i + 1)).1 =
      blockTail ir plan i (loopEnd ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t ooc (doorSt ir (drvInp plan) i)) := by
  change (hotNext ir (drvInp plan) i (hot ir (drvInp plan) i)).1 = _
  unfold hotNext
  dsimp only
  rw [emitX64Block_split]
  change blockRest ir (hotPlan (drvInp plan)) (doorSt ir (drvInp plan) i) _ _ _ _ _ _ _ _ _ = _
  have er : routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1 = none := by unfold routeAt; rw [hr]; rfl
  unfold blockRest
  have e : (if ((hot ir (drvInp plan) i).2.isSome || (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1).isSome) = true then
        emitOrdinaryBlock ir (hotPlan (drvInp plan)) (doorSt ir (drvInp plan) i) ((drvInp plan).block i) (oocTgtAt ir (drvInp plan) i)
          (kindAt ir (drvInp plan) i) (hot ir (drvInp plan) i).2 (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan))
      else match oocTgtAt ir (drvInp plan) i with
        | some ooc => match LoopSuperblock.select? ir ((drvInp plan).block i) (kindAt ir (drvInp plan) i)
            (if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i) with
          | some loop => emitLoop ir (hotPlan (drvInp plan)) (doorSt ir (drvInp plan) i) ((drvInp plan).block i) (kindAt ir (drvInp plan) i) loop ooc
              ((if childOocAt ir (drvInp plan) i == 0xffffffff then none else childAt (drvInp plan) i).map (·, childOocAt ir (drvInp plan) i))
          | none => emitOrdinaryBlock ir (hotPlan (drvInp plan)) (doorSt ir (drvInp plan) i) ((drvInp plan).block i) (oocTgtAt ir (drvInp plan) i)
              (kindAt ir (drvInp plan) i) (hot ir (drvInp plan) i).2 (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan))
        | none => emitOrdinaryBlock ir (hotPlan (drvInp plan)) (doorSt ir (drvInp plan) i) ((drvInp plan).block i) (oocTgtAt ir (drvInp plan) i)
            (kindAt ir (drvInp plan) i) (hot ir (drvInp plan) i).2 (routeAt ir (drvInp plan) i (hot ir (drvInp plan) i).1) (drvXmm ir (drvInp plan))) =
      loopEnd ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t ooc (doorSt ir (drvInp plan) i) := by
    rw [hb, er, hooc]
    simp only [Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hsel, hk]
    exact emitLoop_plain ..
  exact congrArg (fun X : EmitState => if (nextPcAt (drvInp plan) i == some ((drvInp plan).block i).endPc.toNat ||
    blockEndsUnconditional ir ((drvInp plan).block i)) = true then X else X.withCb fun b => emitLocalBranch b none
      (resolveJumpTarget X.targets ((drvInp plan).block i).endPc.toNat) (boundOffset X (resolveJumpTarget X.targets ((drvInp plan).block i).endPc.toNat))) e

/-- What follows the door of an unrolled loop. -/
theorem after_loop {t : LoopSuperblock.Tail} {ooc : UInt32} {D : EmitState}
    (ht : (hot ir (drvInp plan) (i + 1)).1 = blockTail ir plan i (loopEnd ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t ooc D)) :
    After ir plan i D := by
  have w : ∀ {R : EmitState → EmitState → Prop}, (∀ {x y z}, R x y → R y z → R x z) →
      R D (loopEnd ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t ooc D) →
      R (loopEnd ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t ooc D) (hot ir (drvInp plan) (i + 1)).1 → R D (hot ir (drvInp plan) (i + 1)).1 :=
    fun tr a b => tr a b
  exact ⟨w (fun a b => a.trans b) leaves_loopEnd (by rw [ht]; unfold blockTail; infer_instance),
    w (fun a b => a.trans b) tidy_loopEnd (by rw [ht]; unfold blockTail; infer_instance),
    w (fun a b => a.trans b) flags_loopEnd (by rw [ht]; unfold blockTail; infer_instance),
    w (fun a b => a.trans b) walk_loopEnd (by rw [ht]; unfold blockTail; infer_instance)⟩

/-- A label of the loop in the image: `x` is the state it is bound in. -/
structure LoopLabel (ir : PackedIrProg) (plan : MachPlan) (id : UInt32) (x : EmitState) : Prop where
  lt     : id.toNat < (compileX64CodeBuf ir plan).2.size
  valid  : ValidX64TargetOff (compileX64CodeBuf ir plan).1 (compileX64CodeBuf ir plan).2[id.toNat]!.toNat
  at_    : finalAt ir plan id.toNat = offAt ir plan x
  inside : finalAt ir plan id.toNat < (compileX64 ir plan).code.size

/-- **Where the loop of block `i` is.** `D` is the state at the block's door. -/
structure LoopPlace (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (t : LoopSuperblock.Tail) (ooc : UInt32) (D : EmitState) : Prop where
  back   : LoopLabel ir plan (backId D) D
  scalar : LoopLabel ir plan (scalarId D) (leaveSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t D)
  finish : LoopLabel ir plan (finishId D) (lastSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t ooc D)
  toArm  : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (armSt D)
  toEnd  : Walk (fixedIds ir (drvInp plan)) (leaveSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t D)
    (scalarSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t D)
  tail   : Walk (fixedIds ir (drvInp plan)) (lastSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t ooc D) (hot ir (drvInp plan) (i + 1)).1
  arm_cb : (armSt D).cb = D.cb

theorem loop_place (h : DriverFits ir plan) (hs : StartsWf ir (drvInp plan)) (hi : i < (drvInp plan).headers.size)
    {t : LoopSuperblock.Tail} {ooc : UInt32}
    (ht : (hot ir (drvInp plan) (i + 1)).1 =
      blockTail ir plan i (loopEnd ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t ooc (doorSt ir (drvInp plan) i))) :
    LoopPlace ir plan i t ooc (doorSt ir (drvInp plan) i) := by
  have w0 : Walk (fixedIds ir (drvInp plan)) (blockS0 ir plan i) (doorSt ir (drvInp plan) i) := walk_door ir (drvInp plan) i
  have wE : Walk (fixedIds ir (drvInp plan)) (doorSt ir (drvInp plan) i) (hot ir (drvInp plan) (i + 1)).1 :=
    (walk_loopEnd (ir := ir) (p := hotPlan (drvInp plan)) (blk := (drvInp plan).block i) (t := t) (ooc := ooc)).trans (by rw [ht]; unfold blockTail; infer_instance)
  have G := door_good h hi wE
  have hS1 : Small (hot ir (drvInp plan) (i + 1)).1 := small_hot h hi
  have eS0 : (est ir (drvInp plan) i).targetOffs.size ≤ (doorSt ir (drvInp plan) i).targetOffs.size :=
    (tidy_open _ _ _ : Tidy (est ir (drvInp plan) i) (doorSt ir (drvInp plan) i)).size
  generalize doorSt ir (drvInp plan) i = D at *
  generalize hblk : (drvInp plan).block i = blk at *
  generalize hp : hotPlan (drvInp plan) = p at *
  have hz : D.targetOffs.size + 3 ≤ (hot ir (drvInp plan) (i + 1)).1.targetOffs.size ∧
      (loopEnd ir p blk t ooc D).targetOffs.size ≤ (hot ir (drvInp plan) (i + 1)).1.targetOffs.size := by
    have a1 : (armSt D).targetOffs.size = D.targetOffs.size + 3 := by
      unfold armSt headSt; rw [alloc_size, alloc_size, mark_size, alloc_size]
    have a2 := (tidy_leave (ir := ir) (p := p) (blk := blk) (t := t) (D := D)).size
    have a3 : (leaveSt ir p blk t D).targetOffs.size ≤ (loopEnd ir p blk t ooc D).targetOffs.size := by
      unfold loopEnd lastSt; rw [mark_size]
      have : Tidy (scalarSt ir p blk t D) (emitIteration ir p (debit (scalarSt ir p blk t D) blk.blockMaxCu ooc) blk t (some (scalarId D, false))) := by
        unfold debit; infer_instance
      have := this.size
      unfold scalarSt at this; rw [mark_size] at this; exact this
    have a4 : Tidy (loopEnd ir p blk t ooc D) (hot ir (drvInp plan) (i + 1)).1 := by rw [ht]; unfold blockTail; infer_instance
    have := a4.size
    exact ⟨by omega, this⟩
  have hsm := hS1.1
  obtain ⟨n1, n2, n3, z1, z2, k1, k2, ec⟩ := loop_ids G.skip (show D.targetOffs.size + 3 < 2 ^ 32 by omega)
  have hbase := G.base
  -- behind the loop
  have A : After ir plan i (loopEnd ir p blk t ooc D) :=
    ⟨by rw [ht]; unfold blockTail; infer_instance, by rw [ht]; unfold blockTail; infer_instance,
      by rw [ht]; unfold blockTail; infer_instance, by rw [ht]; unfold blockTail; infer_instance⟩
  -- the three stretches
  have zL := (tidy_leave (ir := ir) (p := p) (blk := blk) (t := t) (D := D)).size
  have wArm : Walk (fixedIds ir (drvInp plan)) D (armSt D) := by unfold armSt headSt; infer_instance
  have wL : Walk (fixedIds ir (drvInp plan)) D (leaveSt ir p blk t D) := wArm.trans inferInstance
  have wS : Walk (fixedIds ir (drvInp plan)) (leaveSt ir p blk t D) (scalarSt ir p blk t D) := by
    haveI := (⟨fun _ _ => ⟨by rw [n2]; omega, by rw [n2]; omega⟩⟩ : DynAt (fixedIds ir (drvInp plan)) (leaveSt ir p blk t D) (scalarId D)).all
    unfold scalarSt; infer_instance
  have wT : Walk (fixedIds ir (drvInp plan)) (scalarSt ir p blk t D) (lastSt ir p blk t ooc D) := by unfold lastSt; infer_instance
  have zT := wT.size
  have zS := wS.size
  have wF : Walk (fixedIds ir (drvInp plan)) (lastSt ir p blk t ooc D) (loopEnd ir p blk t ooc D) := by
    haveI := (⟨fun _ _ => ⟨by rw [n3]; omega, by rw [n3]; omega⟩⟩ : DynAt (fixedIds ir (drvInp plan)) (lastSt ir p blk t ooc D) (finishId D)).all
    unfold loopEnd; infer_instance
  have hSE : Small (loopEnd ir p blk t ooc D) := A.walk.small hS1
  have GF := ((wL.trans wS).trans wT).good (wF.small hSE) G
  have GL := wL.good ((wS.trans (wT.trans wF)).small hSE) G
  have free : ∀ id : Nat, D.targetOffs.size ≤ id → id < D.targetOffs.size + 3 → ¬ Pending (loopEnd ir p blk t ooc D) id := by
    intro id l1 l2 hq
    have tA : Tidy (armSt D) (loopEnd ir p blk t ooc D) := by
      have : Tidy (armSt D) (scalarSt ir p blk t D) := by unfold scalarSt; infer_instance
      unfold loopEnd lastSt debit; infer_instance
    rcases tA.pend (by omega) k2 _ hq with hq | hq
    · have hq := (pending_alloc _ _).mp ((pending_alloc _ _).mp hq)
      have t0 : Tidy D (headSt D) := by unfold headSt; infer_instance
      have hq' : Pending D.allocTarget.1 id := by
        obtain ⟨m1, m2, m3, m4, -, -⟩ := mark_tasks D.allocTarget.1 (backId D)
        unfold headSt Pending StubId at hq
        rw [m1, m2, m3, m4] at hq
        exact hq
      have := pending_lt G ((pending_alloc _ _).mp hq'); omega
    · omega
  have lab : ∀ {id : UInt32} {x : EmitState}, (id.toNat < (compileX64CodeBuf ir plan).2.size ∧ finalAt ir plan id.toNat = offAt ir plan x ∧
      finalAt ir plan id.toNat < (compileX64 ir plan).code.size) → LoopLabel ir plan id x :=
    fun h' => ⟨h'.1, compiled_valid h _ h'.1, h'.2.1, h'.2.2⟩
  subst hblk hp
  refine ⟨?_, ?_, ?_, w0.trans wArm, wS, wF.trans A.walk, ec⟩
  · have L1 := label_lands h hs hi (x := D.allocTarget.1) (id := backId D) (L := []) (by omega) (by rw [alloc_size]; omega)
      (by rw [(allocTarget_facts _).2.1]; exact G.skip) (by rw [allocTarget_cb]; exact G.wf) List.not_mem_nil
      (by
        change Leaves [] (headSt D) _
        haveI : ∀ u, Binds [] (headSt D) u (finishId D) := fun _ => ⟨fun _ _ => .inr (by rw [n3]; omega)⟩
        haveI : ∀ u, Binds [] (headSt D) u (scalarId D) := fun _ => ⟨fun _ _ => .inr (by rw [n2]; omega)⟩
        unfold loopEnd lastSt debit scalarSt leaveSt copy4 copy3 copy2 copy1 gateSt armSt; infer_instance)
      (by rw [allocTarget_cb]; exact walk_loopEnd (B := 0).cb) (free _ (by omega) (by omega)) A
    exact lab ⟨L1.1, by rw [L1.2.1]; unfold offAt; rw [allocTarget_cb], L1.2.2⟩
  · have L1 := label_lands h hs hi (x := leaveSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t D) (id := scalarId D) (L := [(finishId D).toNat]) (by omega) (by omega)
      GL.skip GL.wf (by rw [List.mem_singleton]; omega) (by
        haveI : ∀ u, Binds [(finishId D).toNat] (scalarSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t D) u (finishId D) := fun _ => ⟨fun _ _ => .inl (List.mem_singleton_self _)⟩
        change Leaves _ (scalarSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t D) _
        unfold loopEnd lastSt debit; infer_instance) ((wS.trans (wT.trans wF)).cb) (free _ (by omega) (by omega)) A
    exact lab L1
  · have L1 := label_lands h hs hi (x := lastSt ir (hotPlan (drvInp plan)) ((drvInp plan).block i) t ooc D) (id := finishId D) (L := []) (by omega) (by omega)
      GF.skip GF.wf List.not_mem_nil (.refl _ _) wF.cb (free _ (by omega) (by omega)) A
    exact lab L1

end Place

#trjitt_verify_axioms hot_loop
#trjitt_verify_axioms after_loop
#trjitt_verify_axioms loop_place

end Trjitt.Backend.X64BlockRun
