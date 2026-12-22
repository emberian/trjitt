import Trjitt.Backend.X64DriverTable

/-!
# Hot emission binds only its own ids

`Walk` for every emitter of a hot block: ops, the slice loop, window probes, slices, the loop
superblock and the block body. A block binds one id below `B`, its start pc
(`walk_emitX64Block`), and leaves every other fixed entry of the target table alone.
-/

namespace Trjitt.Backend.X64DriverTotal

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 8000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

instance walk_emitAluAt {B : Nat} {s : EmitState} (st : EmitState) (ver : Version) (pc : UInt32)
    (refund : Nat) (s0 s1 is32 isImm : Bool) (op : AluOp) (dst src : Reg) (imm : Int32)
    [Walk B s st] : Walk B s (emitAluAt st ver pc refund s0 s1 is32 isImm op dst src imm) := by
  unfold emitAluAt
  cases op <;> dsimp only <;> infer_instance

/-- Every arm of `emitX64Op` binds only ids it allocated. -/
instance walk_emitX64Op {B : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (pc : Nat) (op : IrOpView) (bmax cuB : Nat) (w0 w1 slow : Bool)
    (redirect : Option (UInt32 × Bool)) [Walk B s st] :
    Walk B s (emitX64Op ir plan st pc op bmax cuB w0 w1 slow redirect) := by
  unfold emitX64Op
  rcases redirect with _ | ⟨dest, inv⟩ <;> cases op <;> dsimp only <;> first
    | infer_instance
    | (split
       · split <;> infer_instance
       · split
         · split <;> infer_instance
         · split
           · split
             · split
               · generalize hX : Id.run _ = X
                 have hG : Walk B st.allocTarget.1 X := by
                   rw [← hX]
                   show Walk B _ (forIn _ _ _ : Id EmitState).run
                   refine forIn_range_inv (fun t : EmitState => Walk B _ t) _ _ _ ?_ ?_
                   · infer_instance
                   · intro k t ht
                     haveI := ht
                     simp only [Id.run_pure, stepVal]
                     infer_instance
                 haveI : Walk B s X := (walk_allocTarget (s := s) st).trans hG
                 haveI : Len st.allocTarget.1 X := hG.len
                 infer_instance
               · infer_instance
             · infer_instance
           · infer_instance)

instance len_emitX64Op {s : EmitState} (st : EmitState) (ir : PackedIrProg) (plan : MachPlan) (pc : Nat)
    (op : IrOpView) (bmax cuB : Nat) (w0 w1 slow : Bool) (redirect : Option (UInt32 × Bool)) [h : Len s st] :
    Len s (emitX64Op ir plan st pc op bmax cuB w0 w1 slow redirect) := h.walk (B := 0) inferInstance

/-! ## The slice loop -/

instance walk_eta {B : Nat} {s : EmitState} (st : EmitState) [h : Walk B s st] :
    Walk B s ⟨st.toEmitTasks, st.cb⟩ := h

instance walk_sliceOp {B : Nat} {s : EmitState} (ir : PackedIrProg) (env : SliceEnv)
    (pc cu : Nat) (tk : EmitTasks) (b : CodeBuf) [h : Walk B s ⟨tk, b⟩] :
    Walk B s (sliceOp ir env pc cu tk b) := by
  simp only [sliceOp, emitX64SliceBody.go]
  split
  · exact h
  · generalize ir.getSlot pc = op
    cases op with
    | fastFrameStoreReg w src off =>
      cases w <;> dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact h.trans (Walk.of_cb (by infer_instance) rfl)
    | fastFrameLoad w dst off =>
      cases w <;> dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact h.trans (Walk.of_cb (by infer_instance) rfl)
    | _ => dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact h.trans (Walk.of_cb (by infer_instance) rfl)

theorem walk_goE {B : Nat} {s : EmitState} (ir : PackedIrProg) (env : SliceEnv) :
    ∀ (fuel pc cu : Nat) (tk : EmitTasks) (b : CodeBuf), Walk B s ⟨tk, b⟩ →
      Walk B s (goE ir env pc cu fuel tk b)
  | 0, pc, cu, tk, b, h => by
    simpa only [goE, emitX64SliceBody.go] using h
  | fuel + 1, pc, cu, tk, b, h => by
    by_cases hlt : pc < env.endPc
    · rw [go_succ ir env pc cu fuel tk b hlt]
      exact walk_goE ir env fuel _ _ _ _ (walk_sliceOp (h := h) ir env pc cu tk b)
    · rw [go_done ir env pc cu (fuel + 1) tk b (by omega)]
      exact h

instance walk_emitX64SliceBody {B : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (sPc ePc bMax cuStart : Nat) (w0 w1 slow : Bool) (xmm : X64Xmm.Plan)
    [h : Walk B s st] :
    Walk B s (emitX64SliceBody ir plan st sPc ePc bMax cuStart w0 w1 slow xmm) := by
  rw [emitX64SliceBody_eq]
  exact walk_goE ir ⟨plan, ePc, bMax, w0, w1, slow, xmm⟩ _ _ _ _ _ h

instance len_emitX64SliceBody {s : EmitState} (st : EmitState) (ir : PackedIrProg) (plan : MachPlan)
    (sPc ePc bMax cuStart : Nat) (w0 w1 slow : Bool) (xmm : X64Xmm.Plan) [h : Len s st] :
    Len s (emitX64SliceBody ir plan st sPc ePc bMax cuStart w0 w1 slow xmm) := h.walk (B := 0) inferInstance

instance len_fst_ite {s : EmitState} {α : Type} {c : Prop} [Decidable c] {p q : EmitState × α}
    [h1 : Len s p.1] [h2 : Len s q.1] : Len s (if c then p else q).1 := by
  split <;> assumption

/-! ## Folds -/

theorem walk_list_foldl {B : Nat} {s : EmitState} {α : Type} (f : EmitState → α → EmitState)
    (hf : ∀ t a, Walk B s t → Walk B s (f t a)) (l : List α) (t : EmitState)
    (h : Walk B s t) : Walk B s (l.foldl f t) := by
  induction l generalizing t with
  | nil => exact h
  | cons a l ih => exact ih (f t a) (hf t a h)

theorem walk_array_foldl {B : Nat} {s : EmitState} {α : Type} (f : EmitState → α → EmitState)
    (hf : ∀ t a, Walk B s t → Walk B s (f t a)) (l : Array α) (t : EmitState)
    (h : Walk B s t) : Walk B s (l.foldl f t) := by
  rw [← Array.foldl_toList]
  exact walk_list_foldl f hf l.toList t h

/-! ## Window probes and slices -/

instance walk_emitProbeSite {B : Nat} {s : EmitState} (st : EmitState) (g : WindowGuardPlan)
    (spill : Bool) (deopt : UInt32) [Walk B s st] :
    Walk B s (emitProbeSite st g spill deopt) := by
  unfold emitProbeSite; dsimp only; infer_instance

instance len_emitProbeSite {s : EmitState} (st : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32) [h : Len s st] :
    Len s (emitProbeSite st g spill deopt) := h.walk (B := 0) inferInstance

instance walk_resolveExternal {B : Nat} {s : EmitState} (st : EmitState) (w other : X64Reg)
    (span resolver : UInt32) [Walk B s st] :
    Walk B s (resolveExternal st w other span resolver) := by
  unfold resolveExternal; dsimp only; infer_instance

instance walk_emitProbe {B : Nat} {s : EmitState} (st : EmitState) (slot : UInt8) (write : Bool)
    (span : UInt32) [Walk B s st] : Walk B s (emitProbe st slot write span) := by
  unfold emitProbe; dsimp only; infer_instance

instance walk_firstProbe {B : Nat} {s : EmitState} (st : EmitState) (g : WindowGuardPlan)
    (spill : Bool) (deopt : UInt32) [Walk B s st] :
    Walk B s (firstProbe st g spill deopt).1 := by
  unfold firstProbe; dsimp only; infer_instance

instance len_firstProbe {s : EmitState} (st : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32) [h : Len s st] :
    Len s ((firstProbe st g spill deopt).1) := h.walk (B := 0) inferInstance

/-- The miss label a first probe hands to its deopt task is an id it allocated. -/
theorem firstProbe_ext {B : Nat} {s : EmitState} (st : EmitState) (g : WindowGuardPlan)
    (spill : Bool) (deopt : UInt32) [h : Walk B s st] :
    DynExt B s (firstProbe st g spill deopt).1 (firstProbe st g spill deopt).2 := by
  unfold firstProbe
  split
  · infer_instance
  · dsimp only
    refine ⟨fun hS hs x hx => ?_⟩
    cases hx
    refine Dyn.dyn (s := s) (tid := st.allocTarget.2) hS hs

instance dynExt_firstProbe {B : Nat} {s t : EmitState} (st : EmitState) (g : WindowGuardPlan)
    (spill : Bool) (deopt : UInt32) [h : Walk B s st]
    [w : Len (firstProbe st g spill deopt).1 t] :
    DynExt B s t (firstProbe st g spill deopt).2 where
  dyn := fun hS hs x hx =>
    ((firstProbe_ext (s := s) st g spill deopt).dyn (w.small hS) hs x hx).mono w.size

instance walk_emitCoveredEdge {B : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (pc : Nat) (route : Option (UInt32 × UInt32 × UInt32)) [Walk B s st] :
    Walk B s (emitCoveredEdge ir plan st pc route) := by
  unfold emitCoveredEdge
  rcases route with _ | ⟨body, cu, ooc⟩ <;> dsimp only <;> infer_instance

instance len_emitCoveredEdge {s : EmitState} (st : EmitState) (ir : PackedIrProg) (plan : MachPlan) (pc : Nat)
    (route : Option (UInt32 × UInt32 × UInt32)) [h : Len s st] :
    Len s (emitCoveredEdge ir plan st pc route) := h.walk (B := 0) inferInstance

instance walk_emitSingleton {B : Nat} {s : EmitState} (st : EmitState) (write : Bool)
    (span : UInt32) [Walk B s st] : Walk B s (emitSingleton st write span) := by
  unfold emitSingleton; dsimp only; infer_instance

instance walk_restoreWindow {B : Nat} {s : EmitState} (st : EmitState) (g : WindowGuardPlan)
    (u : X64Xmm.Use) (spill : Bool) (miss : UInt32) [Walk B s st] :
    Walk B s (restoreWindow st g u spill miss) := by
  unfold restoreWindow; dsimp only; infer_instance

instance len_restoreWindow {s : EmitState} (st : EmitState) (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool)
    (miss : UInt32) [h : Len s st] :
    Len s (restoreWindow st g u spill miss) := h.walk (B := 0) inferInstance

instance walk_saveWindows {B : Nat} {s : EmitState} (st : EmitState) (h : X64Xmm.Hint)
    [Walk B s st] : Walk B s (saveWindows st h) := by
  unfold saveWindows; dsimp only; infer_instance

instance len_saveWindows {s : EmitState} (st : EmitState) (h : X64Xmm.Hint) [l : Len s st] :
    Len s (saveWindows st h) := l.walk (B := 0) inferInstance

theorem clearWindows_tasks (st : EmitState) (mask : UInt16) :
    (clearWindows st mask).toEmitTasks = st.toEmitTasks := by
  unfold clearWindows
  split
  · rfl
  · exact withCb_tasks _ _

instance walk_clearWindows {B : Nat} {s : EmitState} (st : EmitState) (mask : UInt16)
    [h : Walk B s st] : Walk B s (clearWindows st mask) :=
  h.trans (Walk.of_cb inferInstance (clearWindows_tasks st mask))

instance len_clearWindows {s : EmitState} (st : EmitState) (mask : UInt16) [h : Len s st] :
    Len s (clearWindows st mask) := h.walk (B := 0) inferInstance

instance walk_repairReplay {B : Nat} {s : EmitState} (st : EmitState) (h : X64Xmm.Hint)
    [Walk B s st] : Walk B s (repairReplay st h) := by
  unfold repairReplay
  exact walk_list_foldl _ (fun t f ht => by haveI := ht; (try dsimp only); infer_instance) _ _
    inferInstance

/-- The private body label the previous block branches to, if any, is dynamic. -/
def BodyAt (B : Nat) (s : EmitState) (body : Option UInt32) : Prop :=
  ∀ id, body = some id → Small s → Good B s → DynId B s id

/-- Every form of a slice. The private body label handed in by the previous block is bound here,
    so it has to be dynamic. -/
theorem walk_emitX64Slice {B : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (blk : MachBlock) (sl : MachSlice) (body : Option UInt32)
    (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan) (h : Walk B s st)
    (hb : BodyAt B s body) :
    Walk B s (emitX64Slice ir plan st blk sl body route xmm) := by
  unfold emitX64Slice
  cases body with
  | none =>
    dsimp only
    cases hx : ((X64Xmm.hint xmm sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> infer_instance
  | some id =>
    haveI : DynAt B s id := ⟨hb id rfl⟩
    dsimp only
    cases hx : ((X64Xmm.hint xmm sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> infer_instance

instance walk_debit {B : Nat} {s : EmitState} (st : EmitState) (cost ooc : UInt32)
    [Walk B s st] : Walk B s (debit st cost ooc) := by
  unfold debit; infer_instance

instance len_debit {s : EmitState} (st : EmitState) (cost ooc : UInt32) [h : Len s st] :
    Len s (debit st cost ooc) := h.walk (B := 0) inferInstance

instance walk_loopGuards {B : Nat} {s : EmitState} (st : EmitState) (blk : MachBlock)
    (kind : SliceKind) (ooc : UInt32) [Walk B s st] :
    Walk B s (loopGuards st blk kind ooc) := by
  unfold loopGuards
  cases kind <;> dsimp only <;> infer_instance

instance len_loopGuards {s : EmitState} (st : EmitState) (blk : MachBlock) (kind : SliceKind) (ooc : UInt32) [h : Len s st] :
    Len s (loopGuards st blk kind ooc) := h.walk (B := 0) inferInstance

instance walk_emitIteration {B : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (blk : MachBlock) (tail : LoopSuperblock.Tail)
    (redirect : Option (UInt32 × Bool)) [Walk B s st] :
    Walk B s (emitIteration ir plan st blk tail redirect) := by
  unfold emitIteration; dsimp only; infer_instance

instance len_emitIteration {s : EmitState} (st : EmitState) (ir : PackedIrProg) (plan : MachPlan) (blk : MachBlock)
    (tail : LoopSuperblock.Tail) (redirect : Option (UInt32 × Bool)) [h : Len s st] :
    Len s (emitIteration ir plan st blk tail redirect) := h.walk (B := 0) inferInstance

instance walk_emitLoop {B : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (blk : MachBlock) (kind : SliceKind) (loop : LoopSuperblock.Plan)
    (ooc : UInt32) (child : Option (MachBlock × UInt32)) [h : Walk B s st] :
    Walk B s (emitLoop ir plan st blk kind loop ooc child) := by
  refine h.trans ?_
  unfold emitLoop
  simp only [LoopSuperblock.copies, List.foldl]
  rcases child with _ | ⟨c, cold⟩ <;> dsimp only <;> split <;> infer_instance

theorem walk_emitOrdinaryBlock {B : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (blk : MachBlock) (ooc? : Option UInt32) (kind : SliceKind)
    (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan)
    (h : Walk B s st) (hb : BodyAt B s body) :
    Walk B s (emitOrdinaryBlock ir plan st blk ooc? kind body route xmm) := by
  have fold : ∀ t, Walk B s t → Walk B s (blk.slices.foldl (fun acc sl =>
      if sl.startPc == blk.startPc then emitX64Slice ir plan acc blk { sl with kind } body route xmm
      else emitX64Slice ir plan acc blk sl (xmm := xmm)) t) := by
    intro t ht
    refine walk_array_foldl _ (fun u sl hu => ?_) _ _ ht
    split
    · exact walk_emitX64Slice ir plan u blk _ body route xmm hu hb
    · exact walk_emitX64Slice ir plan u blk sl none none xmm hu (fun _ h => by cases h)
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

/-! ## One hot block -/

/-- The state in front of a block's label: with vector state to clear on entry, the jump over
    the clear is in front of it. -/
def blockHead (st : EmitState) (incoming : UInt16) : EmitState :=
  if incoming == 0 then st else
    st.allocTarget.1.withCb fun b => emitJmpRelaxFixup b st.allocTarget.2

/-- The state behind the block's label and its entry clear. -/
def blockOpen (st : EmitState) (incoming : UInt16) (startPc : UInt32) : EmitState :=
  let s := ((blockHead st incoming).markTargetHere startPc).withCb fun b => b.markPc startPc.toNat
  if incoming == 0 then s
  else (clearWindows s incoming).markTargetHere st.allocTarget.2

/-- The part of a block after its label. -/
def blockRest (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (blk : MachBlock) (next? : Option Nat) (ooc? : Option UInt32) (kind : SliceKind)
    (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (childOoc : UInt32)
    (xmm : X64Xmm.Plan) (nextBlock : Option MachBlock) : EmitState :=
  let st :=
    if body.isSome || route.isSome then emitOrdinaryBlock ir plan st blk ooc? kind body route xmm
    else match ooc? with
      | some ooc =>
        let child := if childOoc == 0xffffffff then none else nextBlock
        match LoopSuperblock.select? ir blk kind child with
        | some loop => emitLoop ir plan st blk kind loop ooc (child.map (·, childOoc))
        | none => emitOrdinaryBlock ir plan st blk ooc? kind body route xmm
      | none => emitOrdinaryBlock ir plan st blk ooc? kind body route xmm
  if next? == some blk.endPc.toNat || blockEndsUnconditional ir blk then st
  else st.withCb fun b => emitLocalBranch b none (resolveJumpTarget st.targets blk.endPc.toNat)
    (boundOffset st (resolveJumpTarget st.targets blk.endPc.toNat))

/-- `emitX64Block` is the label, the entry clear, and the rest. -/
theorem emitX64Block_split (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (i : Nat)
    (blk : MachBlock) (next? : Option Nat) (ooc? : Option UInt32) (kind : SliceKind)
    (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (childOoc : UInt32)
    (xmm : X64Xmm.Plan) (nextBlock : Option MachBlock) :
    emitX64Block ir plan st i blk next? ooc? kind body route childOoc xmm nextBlock =
      blockRest ir plan
        (blockOpen st (X64Xmm.hint xmm blk.startPc.toNat).incoming blk.startPc)
        blk next? ooc? kind body route childOoc xmm nextBlock := by
  unfold emitX64Block blockRest blockOpen blockHead
  cases hin : ((X64Xmm.hint xmm blk.startPc.toNat).incoming == 0) <;> cases ooc? <;>
    simp only [hin, Bool.false_eq_true, ↓reduceIte] <;> rfl

theorem walk_blockHead {B : Nat} (st : EmitState) (inc : UInt16) :
    Walk B st (blockHead st inc) := by
  unfold blockHead; infer_instance

theorem walk_blockRest {B : Nat} {s : EmitState} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (blk : MachBlock) (next? : Option Nat) (ooc? : Option UInt32)
    (kind : SliceKind) (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32))
    (childOoc : UInt32) (xmm : X64Xmm.Plan) (nextBlock : Option MachBlock) [h : Walk B s st]
    (hb : BodyAt B s body) :
    Walk B s (blockRest ir plan st blk next? ooc? kind body route childOoc xmm nextBlock) := by
  haveI ord := walk_emitOrdinaryBlock ir plan st blk ooc? kind body route xmm h hb
  unfold blockRest
  dsimp only
  generalize hX : (if (body.isSome || route.isSome) = true then _ else _ : EmitState) = X
  haveI : Walk B s X := by
    rw [← hX]
    split
    · exact ord
    · cases ooc? with
      | none => exact ord
      | some ooc =>
        dsimp only
        split
        · infer_instance
        · exact ord
  infer_instance

#trjitt_verify_axioms walk_emitX64Op
#trjitt_verify_axioms walk_emitX64SliceBody
#trjitt_verify_axioms walk_firstProbe
#trjitt_verify_axioms walk_emitX64Slice
#trjitt_verify_axioms walk_emitLoop
#trjitt_verify_axioms walk_emitOrdinaryBlock
#trjitt_verify_axioms emitX64Block_split
#trjitt_verify_axioms walk_blockRest

end Trjitt.Backend.X64DriverTotal
