import Trjitt.Backend.X64ColdDeoptIds
import Trjitt.Backend.X64ExitLabels

/-!
# Emission that keeps the labels bound before it

`Leaves L` is emission that rebinds no label that was there before, but those in `L`. The code of a deopt task binds its own
labels (`leaves_deoptNext`), and the phases behind it bind none of them (`leaves_desc`, `stubs_keep`).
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
set_option synthInstance.maxHeartbeats 8000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-! ## Emission that rebinds only the labels in a list -/

class Leaves (L : List Nat) (s t : EmitState) : Prop where
  size    : s.targetOffs.size ≤ t.targetOffs.size
  targets : t.targets = s.targets
  keep    : t.targetOffs.size < 2 ^ 32 → s.targets.skip = 0 → ∀ i, i < s.targetOffs.size → i ∉ L →
    t.targetOffs[i]! = s.targetOffs[i]!

/-- A label that may be bound: listed, or allocated since `s`. -/
class Binds (L : List Nat) (s t : EmitState) (id : UInt32) : Prop where
  ok : t.targetOffs.size < 2 ^ 32 → s.targets.skip = 0 → id.toNat ∈ L ∨ s.targetOffs.size ≤ id.toNat

instance Leaves.refl (L : List Nat) (s : EmitState) : Leaves L s s := ⟨Nat.le_refl _, rfl, fun _ _ _ _ _ => rfl⟩

theorem Leaves.trans {L : List Nat} {s t u : EmitState} (h1 : Leaves L s t) (h2 : Leaves L t u) : Leaves L s u where
  size := Nat.le_trans h1.size h2.size
  targets := h2.targets.trans h1.targets
  keep := fun hS hs i hi hL => by
    have := h2.size
    rw [h2.keep hS (by rw [h1.targets]; exact hs) i (Nat.lt_of_lt_of_le hi h1.size) hL, h1.keep (by omega) hs i hi hL]

theorem Leaves.mono {L M : List Nat} {s t : EmitState} (h : Leaves L s t) (hl : ∀ i ∈ L, i ∈ M) : Leaves M s t :=
  ⟨h.size, h.targets, fun hS hs i hi hM => h.keep hS hs i hi fun x => hM (hl i x)⟩

/-- A step that only adds entries to the table. -/
theorem Leaves.grow {L : List Nat} {s t u : EmitState} (h : Leaves L s t)
    (e : u.targetOffs = t.targetOffs ∨ u.targetOffs = t.targetOffs.push 0) (e2 : u.targets = t.targets) : Leaves L s u := by
  refine h.trans ⟨?_, e2, fun _ _ i hi _ => ?_⟩
  · rcases e with e | e <;> rw [e]
    · exact Nat.le_refl _
    · rw [Array.size_push]; omega
  · rcases e with e | e <;> rw [e]
    exact push_get!_of_lt hi

section
variable {L : List Nat} {s : EmitState}

instance (priority := low) leaves_code (t : EmitState) (f : CodeBuf → CodeBuf) [h : Leaves L s t] : Leaves L s (t.withCb f) := by
  rcases t with ⟨_, _⟩; exact h.grow (.inl rfl) rfl

instance (priority := low) leaves_withTargets (t : EmitState) (f : CodeBuf → FixedTargets → CodeBuf) [h : Leaves L s t] :
    Leaves L s (t.withTargets f) := by
  rcases t with ⟨_, _⟩; exact h.grow (.inl rfl) rfl

instance leaves_alloc (t : EmitState) [h : Leaves L s t] : Leaves L s t.allocTarget.1 :=
  h.grow (.inr (allocTarget_facts t).1) (allocTarget_facts t).2.1

instance binds_alloc {t : EmitState} (u : EmitState) [h : Leaves L s u] [w : Len u.allocTarget.1 t] : Binds L s t u.allocTarget.2 where
  ok := fun hS hs => by
    obtain ⟨h1, _, h3, _⟩ := allocTarget_facts u
    have := w.size
    rw [h1, Array.size_push] at this
    have := h.size
    rw [h3, h.targets, hs, alloc_id (by omega)]
    exact .inr (by omega)

instance leaves_mark (t : EmitState) (id : UInt32) [h : Leaves L s t] [n : Binds L s t id] : Leaves L s (t.markTargetHere id) := by
  refine ⟨by rw [mark_size]; exact h.size, by rw [markTargetHere_targets]; exact h.targets, fun hS hs i hi hL => ?_⟩
  rw [mark_size] at hS
  rw [mark_offs _ _ (by rw [h.targets]; exact hs), set!_get!_ne _ ?_]
  · exact h.keep hS hs i hi hL
  · rintro rfl
    rcases n.ok hS hs with h | h
    · exact hL h
    · omega

instance leaves_fault (t : EmitState) (pc : UInt32) (r : Nat) (e : ExitCode) (l q : UInt8) [h : Leaves L s t] :
    Leaves L s (t.allocFaultStub pc r e l q).1 := by
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.grow (.inr rfl) rfl

instance leaves_exit (t : EmitState) (pc : UInt32) (r : Nat) [h : Leaves L s t] : Leaves L s (t.allocExitStub pc r).1 := by
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.grow (.inr rfl) rfl

instance leaves_stubFor (t : EmitState) (key : SharedStub) [h : Leaves L s t] : Leaves L s (t.stubFor key).1 := by
  unfold EmitState.stubFor
  split
  · exact h
  · rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.grow (.inr rfl) rfl

instance leaves_run (t : EmitState) (ir : PackedIrProg) (sp ep c : Nat) [h : Leaves L s t] : Leaves L s (t.appendColdRun ir sp ep c).1 := by
  unfold EmitState.appendColdRun
  split
  case isFalse => exact h
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.grow (.inl rfl) rfl

instance leaves_ite {x y : EmitState} {c : Prop} [Decidable c] [h1 : Leaves L s x] [h2 : Leaves L s y] : Leaves L s (if c then x else y) := by
  split <;> assumption

instance leaves_fst_ite {α : Type} {c : Prop} [Decidable c] {p q : EmitState × α} [h1 : Leaves L s p.1] [h2 : Leaves L s q.1] :
    Leaves L s (if c then p else q).1 := by split <;> assumption

instance leaves_eta (t : EmitState) [h : Leaves L s t] : Leaves L s ⟨t.toEmitTasks, t.cb⟩ := h

theorem Leaves.of_tasks {t u : EmitState} (h : Leaves L s t) (e : u.toEmitTasks = t.toEmitTasks) : Leaves L s u :=
  h.grow (.inl (by rw [e])) (by rw [e])

end

class LeavesStep (L : List Nat) (t : EmitState) (m : Id (ForInStep EmitState)) : Prop where
  leaves : Leaves L t (stepVal m.run)

instance leavesStep_yield {L : List Nat} {t : EmitState} (u : EmitState) [h : Leaves L t u] : LeavesStep L t (pure (ForInStep.yield u)) := ⟨h⟩

theorem leaves_loop {L : List Nat} {s : EmitState} (r : Std.Legacy.Range) (init : EmitState) (f : Nat → EmitState → Id (ForInStep EmitState))
    (h : Leaves L s init) (hf : ∀ i t, LeavesStep L t (f i t)) : Leaves L s (forIn r init f : Id EmitState).run :=
  forIn_range_inv (fun t => Leaves L s t) r init f h fun i t ht => ht.trans (hf i t).leaves

instance leaves_forIn {L : List Nat} {s : EmitState} (r : Std.Legacy.Range) (init : EmitState) (f : Nat → EmitState → Id (ForInStep EmitState))
    [h : Leaves L s init] [hf : ∀ i t, LeavesStep L t (f i t)] : Leaves L s (forIn r init f : Id EmitState).run := leaves_loop r init f h hf

theorem leaves_foldl {L : List Nat} {α : Type} (f : EmitState → α → EmitState) (l : List α) (hf : ∀ t, ∀ a ∈ l, Leaves L t (f t a)) :
    ∀ t : EmitState, Leaves L t (l.foldl f t) := by
  induction l with
  | nil => exact fun t => .refl L t
  | cons a l ih => exact fun t => (hf t a List.mem_cons_self).trans (ih (fun t b hb => hf t b (List.mem_cons_of_mem _ hb)) _)

/-! ## The slot emitters -/

theorem leaves_aluAt (L : List Nat) (st : EmitState) (ver : Version) (pc : UInt32) (refund : Nat) (s0 s1 is32 isImm : Bool)
    (op : AluOp) (dst src : Reg) (imm : Int32) : Leaves L st (emitAluAt st ver pc refund s0 s1 is32 isImm op dst src imm) := by
  unfold emitAluAt
  cases op <;> dsimp only <;> infer_instance

instance leaves_emitAluAt {L : List Nat} {s : EmitState} (st : EmitState) (ver : Version) (pc : UInt32)
    (refund : Nat) (s0 s1 is32 isImm : Bool) (op : AluOp) (dst src : Reg) (imm : Int32) [h : Leaves L s st] :
    Leaves L s (emitAluAt st ver pc refund s0 s1 is32 isImm op dst src imm) := h.trans (leaves_aluAt ..)

theorem leaves_op (L : List Nat) (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat) (op : IrOpView) (bmax cuB : Nat)
    (w0 w1 slow : Bool) (redirect : Option (UInt32 × Bool)) :
    Leaves L st (emitX64Op ir plan st pc op bmax cuB w0 w1 slow redirect) := by
  unfold emitX64Op
  rcases redirect with _ | ⟨dest, inv⟩ <;> cases op <;> dsimp only <;> first
    | infer_instance
    | ((repeat' split) <;> first
        | infer_instance
        | (simp only [Id.run_bind, Id.run_pure]; infer_instance))

instance leaves_emitX64Op {L : List Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat)
    (op : IrOpView) (bmax cuB : Nat) (w0 w1 slow : Bool) (redirect : Option (UInt32 × Bool)) [h : Leaves L s st] :
    Leaves L s (emitX64Op ir plan st pc op bmax cuB w0 w1 slow redirect) := h.trans (leaves_op ..)

theorem leaves_sliceOp (L : List Nat) (ir : PackedIrProg) (env : SliceEnv) (pc cu : Nat) (tk : EmitTasks) (b : CodeBuf) :
    Leaves L ⟨tk, b⟩ (sliceOp ir env pc cu tk b) := by
  simp only [sliceOp, emitX64SliceBody.go]
  split
  · exact .refl L _
  · generalize ir.getSlot pc = op
    cases op with
    | fastFrameStoreReg w src off =>
      cases w <;> dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact Leaves.of_tasks (.refl L _) rfl
    | fastFrameLoad w dst off =>
      cases w <;> dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact Leaves.of_tasks (.refl L _) rfl
    | _ => dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact Leaves.of_tasks (.refl L _) rfl

theorem leaves_goE (L : List Nat) (ir : PackedIrProg) (env : SliceEnv) : ∀ (fuel pc cu : Nat) (tk : EmitTasks) (b : CodeBuf),
    Leaves L ⟨tk, b⟩ (goE ir env pc cu fuel tk b)
  | 0, pc, cu, tk, b => by simp only [goE, emitX64SliceBody.go]; exact .refl L _
  | fuel + 1, pc, cu, tk, b => by
    by_cases hlt : pc < env.endPc
    · rw [go_succ ir env pc cu fuel tk b hlt]
      exact (leaves_sliceOp L ir env pc cu tk b).trans (leaves_goE L ir env fuel _ _ _ _)
    · rw [go_done ir env pc cu (fuel + 1) tk b (by omega)]; exact .refl L _

instance leaves_body {L : List Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (sPc ePc bMax cuStart : Nat) (w0 w1 slow : Bool) (xmm : X64Xmm.Plan) [h : Leaves L s st] :
    Leaves L s (emitX64SliceBody ir plan st sPc ePc bMax cuStart w0 w1 slow xmm) := by
  rw [emitX64SliceBody_eq]
  exact h.trans (leaves_goE L ir ⟨plan, ePc, bMax, w0, w1, slow, xmm⟩ _ _ _ _ _)

instance leaves_debit {L : List Nat} {s : EmitState} (st : EmitState) (cost ooc : UInt32) [h : Leaves L s st] : Leaves L s (debit st cost ooc) := by
  unfold debit; infer_instance

instance leaves_clear {L : List Nat} {s : EmitState} (st : EmitState) (mask : UInt16) [h : Leaves L s st] : Leaves L s (clearWindows st mask) :=
  h.of_tasks (clearWindows_tasks st mask)

theorem repair_tasks (st : EmitState) (h : X64Xmm.Hint) : (repairReplay st h).toEmitTasks = st.toEmitTasks := by
  unfold repairReplay
  dsimp only
  rw [← clearWindows_tasks st h.invalidate]
  generalize clearWindows st h.invalidate = t
  generalize st.targets.frameBias = bias
  generalize h.repair = l
  revert t
  induction l with
  | nil => intro t; rfl
  | cons a l ih => intro t; exact (ih _).trans (withCb_tasks _ _)

instance leaves_repair {L : List Nat} {s : EmitState} (st : EmitState) (h : X64Xmm.Hint) [t : Leaves L s st] : Leaves L s (repairReplay st h) :=
  t.of_tasks (repair_tasks st h)

/-! ## The code of one task -/

/-- Behind the label the guards branch to. -/
def deoptTail (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) (s : EmitState) : EmitState :=
  let sp := t.startPc.toNat
  let ep := t.endPc.toNat
  let r := if linearDeoptEnd ir sp ep == ep then s.appendColdRun ir sp ep 0 else (s, 0, false)
  let s := if r.2.2 then
      let cost : UInt32 := if t.blockMaxCu.toNat ≥ t.cuConsumedBefore.toNat then
        UInt32.ofNat (t.blockMaxCu.toNat - t.cuConsumedBefore.toNat) else 0
      r.1.withCb fun b => emitColdTransfer (emitMov32ri b rax r.2.1) t.startPc cost
        (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore true
    else emitX64SliceBody ir inp.info r.1 sp ep t.blockMaxCu.toNat t.cuConsumedBefore.toNat false false true
  (repairReplay s (X64Xmm.hint (drvXmm ir inp) sp)).withCb fun b => emitJmpRelaxFixup b t.rejoinTgt

theorem deoptNext_split (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) (s : EmitState) :
    deoptNext ir inp t s = deoptTail ir inp t (s.markTargetHere t.targetId) := by
  unfold deoptNext deoptTail
  simp only [Id.run_pure, Id.run_bind]
  split <;> (try split) <;> rfl

theorem leaves_tail (L : List Nat) (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) (s : EmitState) :
    Leaves L s (deoptTail ir inp t s) := by
  unfold deoptTail; dsimp only; infer_instance

theorem grew_tail (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) (s : EmitState) : Grew s.cb (deoptTail ir inp t s).cb := by
  unfold deoptTail; dsimp only; infer_instance

theorem leaves_deoptNext (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) (s : EmitState) :
    Leaves (taskIds t) s (deoptNext ir inp t s) := by
  haveI h0 : ∀ u, Binds (taskIds t) s u t.targetId := fun u => ⟨fun _ _ => .inl List.mem_cons_self⟩
  unfold deoptNext
  simp only [Id.run_pure, Id.run_bind]
  (repeat' split) <;> (simp only [Id.run_pure]; infer_instance)

/-! ## Later phases -/


theorem leaves_rungAt_self {L : List Nat} (t : EmitState) (k pc : Nat) : Leaves L t (t.rungAt k pc) := by
  unfold EmitState.rungAt; simp only [withTargets_eq]; infer_instance

theorem leaves_rungs_self {L : List Nat} (t : EmitState) (f : Nat → Nat) : ∀ n, Leaves L t (t.rungs f n)
  | 0 => .refl _ _
  | n + 1 => (leaves_rungs_self t f n).trans (leaves_rungAt_self (t.rungs f n) (n + 1) (f (n + 1)))

theorem leaves_ladder_self {L : List Nat} (t : EmitState) (f : Nat → Nat) (n : Nat) : Leaves L t (t.ladder f n) := by
  unfold EmitState.ladder
  split
  · rw [withTargets_eq]; infer_instance
  · exact leaves_rungs_self t f n

instance leaves_ladder {L : List Nat} {s : EmitState} (t : EmitState) (f : Nat → Nat) (n : Nat) [h : Leaves L s t] : Leaves L s (t.ladder f n) := h.trans (leaves_ladder_self t f n)

instance leaves_tick {L : List Nat} {s : EmitState} (t : EmitState) (pc : Nat) [h : Leaves L s t] : Leaves L s (t.tick pc) := by unfold EmitState.tick; infer_instance

theorem leaves_coldGo {L : List Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (ePc : Nat) (targets : FixedTargets) :
    ∀ (fuel pc : Nat) (st : EmitState), Leaves L s st → Leaves L s (emitX64ColdOocDesc.go ir plan ePc targets pc fuel st)
  | 0, pc, st, h => by rw [emitX64ColdOocDesc.go]; exact h
  | fuel + 1, pc, st, h => by
    haveI := h
    haveI ih : ∀ (pc' : Nat) (st' : EmitState) [Leaves L s st'],
        Leaves L s (emitX64ColdOocDesc.go ir plan ePc targets pc' fuel st') :=
      fun pc' st' h' => leaves_coldGo ir plan ePc targets fuel pc' st' h'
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
             have hG : Leaves L s X := by
               rw [← hX]
               refine leaves_loop _ _ _ inferInstance fun k t => ⟨?_⟩
               simp only [Id.run_pure, stepVal]
               split <;> infer_instance
             infer_instance)

theorem leaves_desc (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (desc : ColdOocBlockDesc) (tgt : UInt32) :
    Leaves [tgt.toNat] st (emitX64ColdOocDesc ir plan st desc tgt) := by
  haveI : ∀ u, Binds [tgt.toNat] st u tgt := fun u => ⟨fun _ _ => .inl List.mem_cons_self⟩
  unfold emitX64ColdOocDesc
  dsimp only
  split
  · infer_instance
  · split
    · infer_instance
    · haveI := leaves_coldGo (L := [tgt.toNat]) (s := st) ir plan desc.endPc.toNat st.targets (desc.endPc.toNat - desc.startPc.toNat + 1)
        desc.startPc.toNat _ (inferInstance : Leaves _ st (((st.markTargetHere tgt).appendColdRun ir desc.startPc.toNat
          desc.endPc.toNat desc.blockMaxCu.toNat).1.withCb fun b =>
            emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 desc.blockMaxCu)))
      infer_instance

theorem tidy_tail (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) (st : EmitState) : Tidy st (deoptNext ir inp t st) := by
  unfold deoptNext
  simp only [Id.run_pure, Id.run_bind]
  (repeat' split) <;> (simp only [Id.run_pure]; infer_instance)


theorem tidy_rungAt_self  (t : EmitState) (k pc : Nat) : Tidy t (t.rungAt k pc) := by
  unfold EmitState.rungAt; simp only [withTargets_eq]; infer_instance

theorem tidy_rungs_self  (t : EmitState) (f : Nat → Nat) : ∀ n, Tidy t (t.rungs f n)
  | 0 => .refl _
  | n + 1 => (tidy_rungs_self t f n).trans (tidy_rungAt_self (t.rungs f n) (n + 1) (f (n + 1)))

theorem tidy_ladder_self  (t : EmitState) (f : Nat → Nat) (n : Nat) : Tidy t (t.ladder f n) := by
  unfold EmitState.ladder
  split
  · rw [withTargets_eq]; infer_instance
  · exact tidy_rungs_self t f n

instance tidy_ladder {s : EmitState} (t : EmitState) (f : Nat → Nat) (n : Nat) [h : Tidy s t] : Tidy s (t.ladder f n) := h.trans (tidy_ladder_self t f n)

instance tidy_tick {s : EmitState} (t : EmitState) (pc : Nat) [h : Tidy s t] : Tidy s (t.tick pc) := by unfold EmitState.tick; infer_instance

theorem tidy_coldGo {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (ePc : Nat) (targets : FixedTargets) :
    ∀ (fuel pc : Nat) (st : EmitState), Tidy s st → Tidy s (emitX64ColdOocDesc.go ir plan ePc targets pc fuel st)
  | 0, pc, st, h => by rw [emitX64ColdOocDesc.go]; exact h
  | fuel + 1, pc, st, h => by
    haveI := h
    haveI ih : ∀ (pc' : Nat) (st' : EmitState) [Tidy s st'],
        Tidy s (emitX64ColdOocDesc.go ir plan ePc targets pc' fuel st') :=
      fun pc' st' h' => tidy_coldGo ir plan ePc targets fuel pc' st' h'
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
             have hG : Tidy s X := by
               rw [← hX]
               refine tidy_loop _ _ _ inferInstance fun k t => ⟨?_⟩
               simp only [Id.run_pure, stepVal]
               split <;> infer_instance
             infer_instance)

theorem tidy_desc (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (desc : ColdOocBlockDesc) (tgt : UInt32) :
    Tidy st (emitX64ColdOocDesc ir plan st desc tgt) := by
  unfold emitX64ColdOocDesc
  dsimp only
  split
  · infer_instance
  · split
    · infer_instance
    · haveI := tidy_coldGo (s := st) ir plan desc.endPc.toNat st.targets (desc.endPc.toNat - desc.startPc.toNat + 1)
        desc.startPc.toNat _ (inferInstance : Tidy st (((st.markTargetHere tgt).appendColdRun ir desc.startPc.toNat
          desc.endPc.toNat desc.blockMaxCu.toNat).1.withCb fun b =>
            emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 desc.blockMaxCu)))
      infer_instance

theorem tidy_ooc (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) : ∀ i, Tidy st (oocState ir inp st i)
  | 0 => .refl _
  | i + 1 => (tidy_ooc ir inp st i).trans (tidy_desc ..)

theorem mid_tasks (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) : (midPhase ir inp st).1.targetOffs = st.targetOffs ∧
    ∀ i, StubId (midPhase ir inp st).1 i ↔ StubId st i := by
  unfold midPhase
  split
  · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact ⟨rfl, fun _ => Iff.rfl⟩
  · exact ⟨rfl, fun _ => Iff.rfl⟩

section Compiled
variable {ir : PackedIrProg} {plan : MachPlan} (h : DriverFits ir plan)
include h

omit h in
theorem stubId_dyn {B : Nat} {t : EmitState} (g : Good B t) {i : Nat} (hi : StubId t i) : i < t.targetOffs.size := by
  rcases hi with ⟨f, hf, rfl⟩ | ⟨e, he, rfl⟩ | ⟨k, v, hk, rfl⟩
  · exact (g.ids.fault f hf).2
  · exact (g.ids.exit e he).2
  · exact (g.ids.shared k v hk).2

/-- The stubs leave every id alone that is none of theirs. -/
theorem stubs_keep {i : Nat} (hB : fixedIds ir (drvInp plan) ≤ i) (hi : i < (sMid ir (drvInp plan)).1.targetOffs.size)
    (hn : ¬ StubId (sMid ir (drvInp plan)).1 i) : (sFault ir (drvInp plan)).targetOffs[i]! = (sMid ir (drvInp plan)).1.targetOffs[i]! := by
  have S := stub_stages h
  have H := shared_step ir (drvInp plan)
  have X := exit_step ir (drvInp plan)
  obtain ⟨_, zP, _, exP, faP, _⟩ := H.fold_facts (stubList (sMid ir (drvInp plan)).1) (sMid ir (drvInp plan)).1
  have k0 := H.fold_keep (i := i) (stubList (sMid ir (drvInp plan)).1) (sMid ir (drvInp plan)).1 S.sStubs.1 S.mid.skip hi
    fun b hb e => hn (.inr (.inr ⟨b.1, b.2, mem_stubList.mp hb, e⟩))
  have hsh : (sShared ir (drvInp plan)).targetOffs = ((sStubs ir (drvInp plan)).markTargetHere
      (drvTargets ir (drvInp plan)).directDepthFault).targetOffs := by rw [shared_eq, withCb_tasks]
  obtain ⟨_, m2, m3, _⟩ := mark_tasks (sStubs ir (drvInp plan)) (drvTargets ir (drvInp plan)).directDepthFault
  have hexS : (sShared ir (drvInp plan)).exitStubs = (sMid ir (drvInp plan)).1.exitStubs := by
    rw [shared_eq, withCb_tasks, m3]; exact exP
  have hfaS : (sShared ir (drvInp plan)).faultStubs = (sMid ir (drvInp plan)).1.faultStubs := by
    rw [shared_eq, withCb_tasks, m2]; exact faP
  have hP : i < (sStubs ir (drvInp plan)).targetOffs.size := Nat.lt_of_lt_of_le hi zP
  have iS : i < (sShared ir (drvInp plan)).targetOffs.size := by rw [hsh, mark_size]; exact hP
  have hdf : (drvTargets ir (drvInp plan)).directDepthFault.toNat = ir.numSlots + 15 :=
    fixed_toNat ir (drvInp plan) (fixedIds_lt h) (k := 15) (by decide)
  have k1 : (sShared ir (drvInp plan)).targetOffs[i]! = (sStubs ir (drvInp plan)).targetOffs[i]! := by
    rw [hsh, mark_offs _ _ S.stubs.skip, set!_get!_ne _ (by rw [hdf]; unfold fixedIds at hB; omega)]
  have hEsz := S.sExit.1
  have hEf := exit_fold ir (drvInp plan)
  rw [hEf] at hEsz
  obtain ⟨_, zE, _, _, faE, _⟩ := X.fold_facts (sShared ir (drvInp plan)).exitStubs.toList (sShared ir (drvInp plan))
  have k2 := X.fold_keep (i := i) _ _ hEsz S.shared.skip iS fun x hx e => hn (.inr (.inl ⟨x, by
    rw [← hexS]; exact Array.mem_toList_iff.mp hx, e⟩))
  rw [← hEf] at zE faE k2
  rw [fault_keep h (Nat.lt_of_lt_of_le iS zE) fun f hf e => hn (.inl ⟨f, by rw [← hfaS, ← faE]; exact hf, e⟩), k2, k1]
  exact k0

end Compiled

#trjitt_verify_axioms leaves_deoptNext
#trjitt_verify_axioms deoptNext_split
#trjitt_verify_axioms stubs_keep

end Trjitt.Backend.X64DriverTotal
