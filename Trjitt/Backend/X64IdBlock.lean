import Trjitt.Backend.X64IdSlice

/-!
# Blocks and cold phases pay for their ids

A block allocates at most one id it does not pay for, the private body label it hands to the next block.
The deopt slices, the out-of-compute descriptors and the shared stubs pay for all of theirs.
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

/-! ## Blocks -/

theorem owes_ordinary (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blk : MachBlock) (ooc? : Option UInt32)
    (kind : SliceKind) (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan) :
    Owes 0 st (emitOrdinaryBlock ir plan st blk ooc? kind body route xmm) := by
  have fold : ∀ t, Owes 0 st t → Owes 0 st (blk.slices.foldl (fun acc sl =>
      if sl.startPc == blk.startPc then emitX64Slice ir plan acc blk { sl with kind } body route xmm
      else emitX64Slice ir plan acc blk sl (xmm := xmm)) t) := by
    intro t ht
    rw [← Array.foldl_toList]
    exact ht.after (owes_foldl _ (fun u sl => by
      split
      · exact owes_slice ..
      · exact owes_slice ..) _ _)
  unfold emitOrdinaryBlock
  cases ooc? with
  | none =>
    dsimp only
    split
    · infer_instance
    · exact fold _ (by infer_instance)
  | some ooc =>
    dsimp only
    split
    · infer_instance
    · exact fold _ (by infer_instance)

theorem owes_open (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (inc : UInt16)
    (pc : UInt32) (proId? : Option UInt32) :
    Owes 0 st (blockOpen ir plan st inc pc proId?) := by
  unfold blockOpen blockHead
  dsimp only
  cases proId? <;> split <;> infer_instance

/-- A block with a prologue in front of its label pays for one id more: the prologue's branch alone is five bytes. -/
theorem owes_open_pro (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (inc : UInt16)
    (pc pid : UInt32) :
    (blockOpen ir plan st inc pc (some pid)).targetOffs.size + st.cb.bytes.size + pend st + 1 ≤
      st.targetOffs.size + (blockOpen ir plan st inc pc (some pid)).cb.bytes.size +
        pend (blockOpen ir plan st inc pc (some pid)) := by
  unfold blockOpen blockHead
  dsimp only
  generalize hS : (if (inc == 0) = true then st else
    st.allocTarget.1.withCb fun b => emitJmpRelaxFixup b st.allocTarget.2) = S
  have h0 : Owes 0 st S := by rw [← hS]; split <;> infer_instance
  generalize hT : ((S.markTargetHere pid).withCb fun b =>
    emitX64CalleePrologue (FrameSaves.count (FrameSaves.codeAt S.targets.frameCodes pc.toNat)) ir.version plan.cfg S.targets.directDepthFault b) = T
  have h1 : T.targetOffs.size = S.targetOffs.size ∧ S.cb.bytes.size + 5 ≤ T.cb.bytes.size ∧ pend T = pend S := by
    rw [← hT]
    refine ⟨by rw [withCb_tasks, mark_size], ?_, ?_⟩
    · rw [withCb_cb, markTargetHere_cb]
      exact (by unfold emitX64CalleePrologue; dsimp only; infer_instance :
        Big S.cb (emitX64CalleePrologue (FrameSaves.count (FrameSaves.codeAt S.targets.frameCodes pc.toNat)) ir.version plan.cfg
          S.targets.directDepthFault S.cb)).le
    · unfold pend; rw [withCb_tasks, (mark_tasks _ _).2.1, (mark_tasks _ _).2.2.1]
  suffices h : ∀ E, Owes 0 T E → E.targetOffs.size + st.cb.bytes.size + pend st + 1 ≤
      st.targetOffs.size + E.cb.bytes.size + pend E from h _ (by split <;> infer_instance)
  intro E hE
  have a := h0.le
  have b := hE.le
  omega

theorem owes_block (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (i : Nat) (blk : MachBlock)
    (next? : Option Nat) (ooc? : Option UInt32) (kind : SliceKind) (body : Option UInt32)
    (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan) (proId? : Option UInt32) :
    Owes 0 st (emitX64Block ir plan st i blk next? ooc? kind body route xmm proId?) := by
  rw [emitX64Block_split]
  refine (owes_open ir plan st (X64Xmm.hint xmm blk.startPc.toNat).incoming blk.startPc proId?).after ?_
  generalize blockOpen ir plan st (X64Xmm.hint xmm blk.startPc.toNat).incoming blk.startPc proId? = t
  have ord := owes_ordinary ir plan t blk ooc? kind body route xmm
  unfold blockRest
  dsimp only
  haveI := ord
  infer_instance

theorem owes_block_pro (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (i : Nat) (blk : MachBlock)
    (next? : Option Nat) (ooc? : Option UInt32) (kind : SliceKind) (body : Option UInt32)
    (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan) (pid : UInt32) :
    (emitX64Block ir plan st i blk next? ooc? kind body route xmm (some pid)).targetOffs.size +
      st.cb.bytes.size + pend st + 1 ≤
      st.targetOffs.size +
      (emitX64Block ir plan st i blk next? ooc? kind body route xmm (some pid)).cb.bytes.size +
      pend (emitX64Block ir plan st i blk next? ooc? kind body route xmm (some pid)) := by
  rw [emitX64Block_split]
  have h1 := owes_open_pro ir plan st (X64Xmm.hint xmm blk.startPc.toNat).incoming blk.startPc pid
  generalize blockOpen ir plan st (X64Xmm.hint xmm blk.startPc.toNat).incoming blk.startPc (some pid) = t at h1 ⊢
  have ord := owes_ordinary ir plan t blk ooc? kind body route xmm
  have h2 : Owes 0 t (blockRest ir plan t blk next? ooc? kind body route xmm) := by
    unfold blockRest
    dsimp only
    haveI := ord
    infer_instance
  have h2l := h2.le
  omega

/-- The hot loop: one id for each block at most, and every prologue pays for the id reserved for it. -/
theorem owes_hot_pro (ir : PackedIrProg) (inp : X64Stream.Input) : ∀ i,
    (hot ir inp i).1.targetOffs.size + (hotStart ir inp).cb.bytes.size + pend (hotStart ir inp) +
      X64DirectPro.countProIds (drvPro ir inp).1 inp.headers i ≤
    (hotStart ir inp).targetOffs.size + (hot ir inp i).1.cb.bytes.size + pend (hot ir inp i).1 + i
  | 0 => Nat.le_refl ((hotStart ir inp).targetOffs.size + (hotStart ir inp).cb.bytes.size + pend (hotStart ir inp))
  | i + 1 => by
    have ih := owes_hot_pro ir inp i
    have h1 : Owes 1 (hot ir inp i).1 (blockIn ir inp i (hot ir inp i).1) := by
      unfold blockIn
      split
      · exact owes_alloc (k := 0) _
      · exact owes_refl 1 _
    have h1l := h1.le
    unfold X64DirectPro.countProIds
    change _ + (_ + (if (proIdAt ir inp i).isSome then 1 else 0)) ≤ _
    cases hp : proIdAt ir inp i with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h2 := (owes_block (i := i) ir (hotPlan inp) (blockIn ir inp i (hot ir inp i).1) (inp.block i)
        (nextPcAt ir inp i) (oocTgtAt ir inp i) (kindAt ir inp i) (hot ir inp i).2
        (routeAt ir inp i (hot ir inp i).1) (drvXmm ir inp) none).le
      have e : (hot ir inp (i + 1)).1 = emitX64Block ir (hotPlan inp) (blockIn ir inp i (hot ir inp i).1) i
          (inp.block i) (nextPcAt ir inp i) (oocTgtAt ir inp i) (kindAt ir inp i) (hot ir inp i).2
          (routeAt ir inp i (hot ir inp i).1) (drvXmm ir inp) none := by
        change (hotNext ir inp i (hot ir inp i)).1 = _; unfold hotNext; rw [hp]
      rw [e]; omega
    | some pid =>
      simp only [Option.isSome_some, ↓reduceIte]
      have h2 := owes_block_pro (i := i) ir (hotPlan inp) (blockIn ir inp i (hot ir inp i).1) (inp.block i)
        (nextPcAt ir inp i) (oocTgtAt ir inp i) (kindAt ir inp i) (hot ir inp i).2
        (routeAt ir inp i (hot ir inp i).1) (drvXmm ir inp) pid
      have e : (hot ir inp (i + 1)).1 = emitX64Block ir (hotPlan inp) (blockIn ir inp i (hot ir inp i).1) i
          (inp.block i) (nextPcAt ir inp i) (oocTgtAt ir inp i) (kindAt ir inp i) (hot ir inp i).2
          (routeAt ir inp i (hot ir inp i).1) (drvXmm ir inp) (some pid) := by
        change (hotNext ir inp i (hot ir inp i)).1 = _; unfold hotNext; rw [hp]
      rw [e]; omega

/-- The hot loop: one id for each block at most. -/
theorem owes_hot (ir : PackedIrProg) (inp : X64Stream.Input) (i : Nat) : Owes i (hotStart ir inp) (hot ir inp i).1 :=
  ⟨by have := owes_hot_pro ir inp i; omega⟩

/-! ## Cold phases -/

theorem owes_deoptNext (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) (st : EmitState) :
    Owes 0 st (deoptNext ir inp t st) := by
  unfold deoptNext
  have replay : ∀ {u : EmitState} (h : X64Xmm.Hint), Owes 0 st u → Owes 0 st (repairReplay u h) :=
    fun h hu => hu.after (owes_repairReplay _ h)
  simp only [Id.run_pure, Id.run_bind]
  (repeat' split) <;> (simp only [Id.run_pure]) <;>
    (refine Owes.after (replay _ ?_) (owes_code (h := owes_refl 0 _) _ _)
     infer_instance)

theorem owes_deopt (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) : Owes 0 st (deoptPhase ir inp st) := by
  unfold deoptPhase
  rw [← Array.foldl_toList]
  exact owes_foldl _ (fun u t => owes_deoptNext ir inp t u) _ _


instance big_emitRung (b : CodeBuf) (t : FixedTargets) (k : Nat) (pc next : UInt32) : Big b (emitRung b t k pc next) := by
  unfold emitRung; dsimp only; infer_instance

theorem owes_rungAt_self  (t : EmitState) (k pc : Nat) : Owes 0 t (t.rungAt k pc) := by
  unfold EmitState.rungAt; simp only [withTargets_eq]; infer_instance

theorem owes_rungs_self  (t : EmitState) (f : Nat → Nat) : ∀ n, Owes 0 t (t.rungs f n)
  | 0 => owes_refl 0 _
  | n + 1 => (owes_rungs_self t f n).after (owes_rungAt_self (t.rungs f n) (n + 1) (f (n + 1)))

theorem owes_ladder_self  (t : EmitState) (f : Nat → Nat) (n : Nat) : Owes 0 t (t.ladder f n) := by
  unfold EmitState.ladder
  split
  · rw [withTargets_eq]; infer_instance
  · exact owes_rungs_self t f n

instance owes_ladder {k : Nat} {s : EmitState} (t : EmitState) (f : Nat → Nat) (n : Nat) [h : Owes k s t] : Owes k s (t.ladder f n) := h.after (owes_ladder_self t f n)

instance owes_tick {k : Nat} {s : EmitState} (t : EmitState) (pc : Nat) [h : Owes k s t] : Owes k s (t.tick pc) := by unfold EmitState.tick; infer_instance

theorem owes_coldGo {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (ePc : Nat) (targets : FixedTargets) :
    ∀ (fuel pc : Nat) (st : EmitState), Owes 0 s st → Owes 0 s (emitX64ColdOocDesc.go ir plan ePc targets pc fuel st)
  | 0, pc, st, h => by rw [emitX64ColdOocDesc.go]; exact h
  | fuel + 1, pc, st, h => by
    haveI := h
    haveI ih : ∀ (pc' : Nat) (st' : EmitState) [Owes 0 s st'],
        Owes 0 s (emitX64ColdOocDesc.go ir plan ePc targets pc' fuel st') :=
      fun pc' st' h' => owes_coldGo ir plan ePc targets fuel pc' st' h'
    haveI : ∀ k, Owes k s st := fun k => ⟨by have := h.le; omega⟩
    rw [emitX64ColdOocDesc.go]
    dsimp only
    by_cases h1 : pc ≥ ePc
    · simp only [h1, ↓reduceIte]; exact h
    simp only [h1, ↓reduceIte]
    by_cases h2 : (ir.getSlot pc == IrOpView.empty) = true
    · simp only [h2, ↓reduceIte]; infer_instance
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : opCuMax (ir.getSlot pc) ≤ 1
    · simp only [h3, ↓reduceIte]; infer_instance
    simp only [h3, ↓reduceIte]
    generalize ir.getSlot pc = op
    simp only [Id.run_bind, Id.run_pure]
    cases op <;> (try dsimp only) <;> first
      | infer_instance
      | (repeat' split) <;> first
          | infer_instance
          | (generalize hX : (Id.run _ : EmitState) = X
             have hG : ∀ k, Owes k s X := by
               intro k
               rw [← hX]
               refine owes_loop _ _ _ inferInstance fun k t => ⟨?_⟩
               simp only [Id.run_pure, stepVal]
               split <;> infer_instance
             infer_instance)

theorem owes_desc (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (desc : ColdOocBlockDesc) (tgt : UInt32) :
    Owes 0 st (emitX64ColdOocDesc ir plan st desc tgt) := by
  unfold emitX64ColdOocDesc
  dsimp only
  split
  · infer_instance
  · split
    · infer_instance
    · haveI := owes_coldGo (s := st) ir plan desc.endPc.toNat st.targets (desc.endPc.toNat - desc.startPc.toNat + 1)
        desc.startPc.toNat _ (inferInstance : Owes 0 st (((st.markTargetHere tgt).appendColdRun ir desc.startPc.toNat
          desc.endPc.toNat desc.blockMaxCu.toNat).1.withCb fun b =>
            emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 desc.blockMaxCu)))
      exact owes_code _ _

theorem owes_ooc (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) : ∀ i, Owes 0 st (oocState ir inp st i)
  | 0 => owes_refl 0 _
  | i + 1 => (owes_ooc ir inp st i).after (owes_desc ..)

theorem owes_mid (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) : Owes 0 st (midPhase ir inp st).1 := by
  unfold midPhase
  split
  · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
    exact (owes_refl 0 _).quiet (n := 0) (Nat.le_refl _) rfl rfl rfl
  · exact owes_refl 0 _

theorem owes_sharedNext (key : SharedStub) (tid : UInt32) (st : EmitState) :
    Owes 0 st (sharedNext key tid st) := by
  unfold sharedNext
  cases key <;> dsimp only
  · exact (inferInstance : Owes 0 st (st.markTargetHere tid)).after (owes_singleton ..)
  · exact (inferInstance : Owes 0 st (st.markTargetHere tid)).after (owes_emitProbe ..)
  · infer_instance
  · infer_instance

theorem owes_shared (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) : Owes 0 st (sharedPhase ir inp st) := by
  unfold sharedPhase
  dsimp only
  haveI := owes_foldl (fun s (kt : SharedStub × UInt32) => sharedNext kt.1 kt.2 s)
    (fun t kt => owes_sharedNext kt.1 kt.2 t) (stubList st) st
  exact owes_code _ _

#trjitt_verify_axioms owes_hot
#trjitt_verify_axioms owes_deopt
#trjitt_verify_axioms owes_ooc
#trjitt_verify_axioms owes_shared

end Trjitt.Backend.X64DriverTotal
