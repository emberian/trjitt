import Trjitt.Backend.X64DriverWalk

/-!
# The growth law for emitter states: ops, slices and blocks

`Grows E` lifts `Grew` to a state transformer `E : EmitState → EmitState`. The instances walk
the state operations (`withCb`, the target and task allocators, `markTargetHere`) and the
emitters built from them: every arm of `emitX64Op`, the slice loop for an arbitrary slice,
`emitX64Slice` in its plain, singleton and guarded forms, the loop superblock, the ordinary
block and `emitX64Block`, then the cold emitters and runtime helpers: the translation helper,
the window resolver, the per-block out-of-compute stepper and the shared cold stepper.
-/

namespace Trjitt.Backend.X64DriverWalk

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend
open Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps
open Trjitt.Backend.X64Emit
open Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.CodeSep
open Trjitt.Backend.X64SliceSim
open Trjitt.Backend.X64BranchSites
open Trjitt.Backend.X64LayoutProofs

open Trjitt.Backend.X64ColdStepper

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 8000000
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-! ## Emitter states

`Grows E` is the growth law for a state transformer: the cursor of `E st` was reached from the
cursor of `st`. The instances below let resolution walk a nest of state operations down to the
state it started from. -/

/-- The growth law for an emitter: from every state, the cursor it returns was reached from the
    cursor it was given. Unfolded, `Grows E` is, for every `st`,
    `st.cb.bytes.size ≤ (E st).cb.bytes.size`, and when `(E st).cb.bytes.size < 2 ^ 32`:
    `CodeBufFixupsWf st.cb → X64Ext st.cb (E st).cb ∧ CodeBufFixupsWf (E st).cb` and
    `X64RelaxFixupsWf st.cb → X64RelaxFixupsWf (E st).cb`. -/
def Grows (E : EmitState → EmitState) : Prop := ∀ st, Grew st.cb (E st).cb

theorem Grows.id : Grows fun st => st := fun st => Grew.refl st.cb

theorem Grows.comp {E F : EmitState → EmitState} (hE : Grows E) (hF : Grows F) :
    Grows fun st => F (E st) := fun st => (hE st).trans (hF (E st))

theorem Grows.ite {E F : EmitState → EmitState} (c : EmitState → Prop) [DecidablePred c]
    (hE : Grows E) (hF : Grows F) : Grows fun st => if c st then E st else F st := by
  intro st
  dsimp only
  split
  · exact hE st
  · exact hF st

theorem Grows.foldl {α : Type} {E : EmitState → α → EmitState} (hE : ∀ a, Grows fun st => E st a)
    (l : List α) : Grows fun st => l.foldl E st := by
  induction l with
  | nil => exact Grows.id
  | cons a l ih => exact fun st => (hE a st).trans (ih (E st a))

theorem Grows.arrayFoldl {α : Type} {E : EmitState → α → EmitState}
    (hE : ∀ a, Grows fun st => E st a) (l : Array α) : Grows fun st => l.foldl E st := by
  intro st
  show Grew st.cb (l.foldl E st).cb
  rw [← Array.foldl_toList]
  exact Grows.foldl hE l.toList st

/-- A buffer transformer lifted by `withCb`. -/
theorem Grows.withCb {f : CodeBuf → CodeBuf} (hf : ∀ b, Grew b (f b)) :
    Grows fun st => st.withCb f := fun st => by
  rw [withCb_cb]; exact hf st.cb

instance grew_withCb {b₀ : CodeBuf} (st : EmitState) (f : CodeBuf → CodeBuf)
    [h : Grew b₀ (f st.cb)] : Grew b₀ (st.withCb f).cb := by
  rw [withCb_cb]; exact h

theorem setTargetOff_cb (st : EmitState) (tid : UInt32) (off : Nat) :
    (st.setTargetOff tid off).cb = st.cb := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  simp only [EmitState.setTargetOff]
  split <;> rfl

theorem allocTarget_cb (st : EmitState) : st.allocTarget.1.cb = st.cb := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl

theorem allocFaultStub_cb (st : EmitState) (pc : UInt32) (r : Nat) (e : ExitCode) (l k : UInt8) :
    (st.allocFaultStub pc r e l k).1.cb = st.cb := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl

theorem allocExitStub_cb (st : EmitState) (pc : UInt32) (r : Nat) :
    (st.allocExitStub pc r).1.cb = st.cb := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl

theorem pushColdDeopt_cb (st : EmitState) (t : ColdDeoptTask) : (st.pushColdDeopt t).cb = st.cb := by
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl

theorem appendColdRun_cb (st : EmitState) (ir : PackedIrProg) (sp ep cost : Nat) :
    (st.appendColdRun ir sp ep cost).1.cb = st.cb := by
  unfold EmitState.appendColdRun
  split
  case isFalse => rfl
  rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl

theorem stubFor_cb (st : EmitState) (key : SharedStub) : (st.stubFor key).1.cb = st.cb := by
  unfold EmitState.stubFor
  split
  · rfl
  · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; rfl

instance grew_markTargetHere {b₀ : CodeBuf} (st : EmitState) (tid : UInt32) [h : Grew b₀ st.cb] :
    Grew b₀ (st.markTargetHere tid).cb := by rw [markTargetHere_cb]; exact h

instance grew_allocTarget {b₀ : CodeBuf} (st : EmitState) [h : Grew b₀ st.cb] :
    Grew b₀ st.allocTarget.1.cb := by rw [allocTarget_cb]; exact h

instance grew_allocFaultStub {b₀ : CodeBuf} (st : EmitState) (pc : UInt32) (r : Nat)
    (e : ExitCode) (l k : UInt8) [h : Grew b₀ st.cb] :
    Grew b₀ (st.allocFaultStub pc r e l k).1.cb := by rw [allocFaultStub_cb]; exact h

instance grew_allocExitStub {b₀ : CodeBuf} (st : EmitState) (pc : UInt32) (r : Nat)
    [h : Grew b₀ st.cb] : Grew b₀ (st.allocExitStub pc r).1.cb := by
  rw [allocExitStub_cb]; exact h

instance grew_pushColdDeopt {b₀ : CodeBuf} (st : EmitState) (t : ColdDeoptTask)
    [h : Grew b₀ st.cb] : Grew b₀ (st.pushColdDeopt t).cb := by rw [pushColdDeopt_cb]; exact h

instance grew_appendColdRun {b₀ : CodeBuf} (st : EmitState) (ir : PackedIrProg) (sp ep cost : Nat)
    [h : Grew b₀ st.cb] : Grew b₀ (st.appendColdRun ir sp ep cost).1.cb := by
  rw [appendColdRun_cb]; exact h

instance grew_stubFor {b₀ : CodeBuf} (st : EmitState) (key : SharedStub) [h : Grew b₀ st.cb] :
    Grew b₀ (st.stubFor key).1.cb := by rw [stubFor_cb]; exact h

instance grew_cb_ite {b₀ : CodeBuf} {c : Prop} [Decidable c] {s t : EmitState}
    [h1 : Grew b₀ s.cb] [h2 : Grew b₀ t.cb] : Grew b₀ (if c then s else t).cb := by
  split <;> assumption

instance grew_emitAluAt {b₀ : CodeBuf} (st : EmitState) (ver : Version) (pc : UInt32) (refund : Nat)
    (s0 s1 is32 isImm : Bool) (op : AluOp) (dst src : Reg) (imm : Int32) [Grew b₀ st.cb] :
    Grew b₀ (emitAluAt st ver pc refund s0 s1 is32 isImm op dst src imm).cb := by
  unfold emitAluAt
  cases op <;> dsimp only <;> infer_instance

instance grew_unpackColdArgs {b₀ : CodeBuf} (st : EmitState) (short wide : UInt32)
    [Grew b₀ st.cb] : Grew b₀ (unpackColdArgs st short wide).cb := by
  unfold unpackColdArgs; dsimp only; infer_instance

/-! ## Loops -/

/-- The value a loop body hands to the next iteration or to the loop's exit. -/
def stepVal {β : Type} : ForInStep β → β
  | .yield b => b
  | .done b => b

theorem forIn_list_inv {α β : Type} (P : β → Prop) (l : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (h0 : P init)
    (hf : ∀ a s, P s → P (stepVal (f a s).run)) : P (forIn l init f : Id β).run := by
  induction l generalizing init with
  | nil => exact h0
  | cons a l ih =>
    rw [List.forIn_cons]
    have h1 := hf a init h0
    cases hstep : (f a init).run with
    | done b =>
      rw [hstep] at h1
      have : (f a init) = (pure (ForInStep.done b) : Id _) := hstep
      rw [this]
      exact h1
    | yield b =>
      rw [hstep] at h1
      have : (f a init) = (pure (ForInStep.yield b) : Id _) := hstep
      rw [this]
      exact ih b h1

/-- A loop over a range keeps an invariant its body keeps. -/
theorem forIn_range_inv {β : Type} (P : β → Prop) (r : Std.Legacy.Range) (init : β)
    (f : Nat → β → Id (ForInStep β)) (h0 : P init)
    (hf : ∀ k s, P s → P (stepVal (f k s).run)) : P (forIn r init f : Id β).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list_inv P _ init f h0 hf

/-- A loop over an array keeps an invariant its body keeps. -/
theorem forIn_array_inv {α β : Type} (P : β → Prop) (xs : Array α) (init : β)
    (f : α → β → Id (ForInStep β)) (h0 : P init)
    (hf : ∀ a s, P s → P (stepVal (f a s).run)) : P (forIn xs init f : Id β).run := by
  rw [← Array.forIn_toList]
  exact forIn_list_inv P _ init f h0 hf

/-- A loop over a hash map keeps an invariant its body keeps. -/
theorem forIn_hashMap_inv {α β γ : Type} [BEq α] [Hashable α] (P : γ → Prop)
    (m : Std.HashMap α β) (init : γ) (f : α × β → γ → Id (ForInStep γ)) (h0 : P init)
    (hf : ∀ a s, P s → P (stepVal (f a s).run)) : P (forIn m init f : Id γ).run := by
  rw [Std.HashMap.forIn_eq_forIn_toList]
  exact forIn_list_inv P _ init f h0 hf

/-- Close a goal about the cursor after a loop over emitter states: the start state and one
    iteration are walked by instance resolution. -/
macro "grew_loop" : tactic => `(tactic| (
  first
    | refine forIn_range_inv (fun s : EmitState => Grew _ s.cb) _ _ _ ?_ ?_
    | refine forIn_array_inv (fun s : EmitState => Grew _ s.cb) _ _ _ ?_ ?_
  · (try dsimp only); infer_instance
  · intro k s hs
    haveI := hs
    simp only [Id.run_pure, stepVal]
    infer_instance))

/-! ## One op -/

instance grew_emitX64FusedAndTest {b₀ : CodeBuf} (b : CodeBuf) (is32 isImm : Bool)
    (cond : JmpCond) (dst src : Reg) (aluImm cmpImm : Int32) [Grew b₀ b] :
    Grew b₀ (emitX64FusedAndTest b is32 isImm cond dst src aluImm cmpImm) := by
  unfold emitX64FusedAndTest; grew_auto

/-- Every arm of `emitX64Op` satisfies the growth law. -/
instance grew_emitX64Op {b₀ : CodeBuf} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (pc : Nat) (op : IrOpView) (bmax cuB : Nat) (w0 w1 slow : Bool)
    (redirect : Option (UInt32 × Bool)) [Grew b₀ st.cb] :
    Grew b₀ (emitX64Op ir plan st pc op bmax cuB w0 w1 slow redirect).cb := by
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
                 have hG : Grew b₀ X.cb := by
                   rw [← hX]
                   show Grew b₀ (forIn _ _ _ : Id EmitState).run.cb
                   grew_loop
                 infer_instance
               · infer_instance
             · infer_instance
           · infer_instance)

theorem grows_emitX64Op (ir : PackedIrProg) (plan : MachPlan) (pc : Nat) (op : IrOpView)
    (bmax cuB : Nat) (w0 w1 slow : Bool) (redirect : Option (UInt32 × Bool)) :
    Grows fun st => emitX64Op ir plan st pc op bmax cuB w0 w1 slow redirect :=
  fun _ => inferInstance

/-! ## The slice loop -/

/-- One iteration of the slice loop, for any op. -/
instance grew_sliceOp {b₀ : CodeBuf} (ir : PackedIrProg) (env : SliceEnv) (pc cu : Nat)
    (tk : EmitTasks) (b : CodeBuf) [h : Grew b₀ b] : Grew b₀ (sliceOp ir env pc cu tk b).cb := by
  simp only [sliceOp, emitX64SliceBody.go]
  split
  · exact h
  · generalize ir.getSlot pc = op
    cases op with
    | fastFrameStoreReg w src off => cases w <;> dsimp only <;> infer_instance
    | fastFrameLoad w dst off => cases w <;> dsimp only <;> infer_instance
    | _ => dsimp only <;> infer_instance

/-- The slice loop over any slice, with any fuel. -/
theorem grew_goE {b₀ : CodeBuf} (ir : PackedIrProg) (env : SliceEnv) :
    ∀ (fuel pc cu : Nat) (tk : EmitTasks) (b : CodeBuf), Grew b₀ b →
      Grew b₀ (goE ir env pc cu fuel tk b).cb
  | 0, pc, cu, tk, b, h => by
    simpa only [goE, emitX64SliceBody.go] using h
  | fuel + 1, pc, cu, tk, b, h => by
    by_cases hlt : pc < env.endPc
    · rw [go_succ ir env pc cu fuel tk b hlt]
      exact grew_goE ir env fuel _ _ _ _ (grew_sliceOp (h := h) ir env pc cu tk b)
    · rw [go_done ir env pc cu (fuel + 1) tk b (by omega)]
      exact h

instance grew_emitX64SliceBody {b₀ : CodeBuf} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (sPc ePc bMax cuStart : Nat) (w0 w1 slow : Bool) (xmm : X64Xmm.Plan)
    [h : Grew b₀ st.cb] :
    Grew b₀ (emitX64SliceBody ir plan st sPc ePc bMax cuStart w0 w1 slow xmm).cb := by
  rw [emitX64SliceBody_eq]
  exact grew_goE ir ⟨plan, ePc, bMax, w0, w1, slow, xmm⟩ _ _ _ _ _ h

theorem grows_emitX64SliceBody (ir : PackedIrProg) (plan : MachPlan) (sPc ePc bMax cuStart : Nat)
    (w0 w1 slow : Bool) (xmm : X64Xmm.Plan) :
    Grows fun st => emitX64SliceBody ir plan st sPc ePc bMax cuStart w0 w1 slow xmm :=
  fun _ => inferInstance

/-! ## Folds over emitter states -/

theorem grew_list_foldl {b₀ : CodeBuf} {α : Type} (f : EmitState → α → EmitState)
    (hf : ∀ s a, Grew b₀ s.cb → Grew b₀ (f s a).cb) (l : List α) (s : EmitState)
    (h : Grew b₀ s.cb) : Grew b₀ (l.foldl f s).cb := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih => exact ih (f s a) (hf s a h)

theorem grew_array_foldl {b₀ : CodeBuf} {α : Type} (f : EmitState → α → EmitState)
    (hf : ∀ s a, Grew b₀ s.cb → Grew b₀ (f s a).cb) (l : Array α) (s : EmitState)
    (h : Grew b₀ s.cb) : Grew b₀ (l.foldl f s).cb := by
  rw [← Array.foldl_toList]
  exact grew_list_foldl f hf l.toList s h

instance grew_cb_fst_ite {b₀ : CodeBuf} {α : Type} {c : Prop} [Decidable c] {p q : EmitState × α}
    [h1 : Grew b₀ p.1.cb] [h2 : Grew b₀ q.1.cb] : Grew b₀ (if c then p else q).1.cb := by
  split <;> assumption

/-! ## Window probes and slices -/

instance grew_emitProbeSite {b₀ : CodeBuf} (st : EmitState) (g : WindowGuardPlan) (spill : Bool)
    (deopt : UInt32) [Grew b₀ st.cb] : Grew b₀ (emitProbeSite st g spill deopt).cb := by
  unfold emitProbeSite; dsimp only; infer_instance

instance grew_resolveExternal {b₀ : CodeBuf} (st : EmitState) (w other : X64Reg)
    (span resolver : UInt32) [Grew b₀ st.cb] :
    Grew b₀ (resolveExternal st w other span resolver).cb := by
  unfold resolveExternal; dsimp only; infer_instance

instance grew_emitProbe {b₀ : CodeBuf} (st : EmitState) (slot : UInt8) (write : Bool)
    (span : UInt32) [Grew b₀ st.cb] : Grew b₀ (emitProbe st slot write span).cb := by
  unfold emitProbe; dsimp only; infer_instance

instance grew_firstProbe {b₀ : CodeBuf} (st : EmitState) (g : WindowGuardPlan) (spill : Bool)
    (deopt : UInt32) [Grew b₀ st.cb] : Grew b₀ (firstProbe st g spill deopt).1.cb := by
  unfold firstProbe; dsimp only; infer_instance

instance grew_emitCoveredEdge {b₀ : CodeBuf} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (pc : Nat) (route : Option (UInt32 × UInt32 × UInt32)) [Grew b₀ st.cb] :
    Grew b₀ (emitCoveredEdge ir plan st pc route).cb := by
  unfold emitCoveredEdge
  rcases route with _ | ⟨body, cu, ooc⟩ <;> dsimp only <;> infer_instance

instance grew_emitSingleton {b₀ : CodeBuf} (st : EmitState) (write : Bool) (span : UInt32)
    [Grew b₀ st.cb] : Grew b₀ (emitSingleton st write span).cb := by
  unfold emitSingleton; dsimp only; infer_instance

instance grew_restoreWindow {b₀ : CodeBuf} (st : EmitState) (g : WindowGuardPlan)
    (u : X64Xmm.Use) (spill : Bool) (miss : UInt32) [Grew b₀ st.cb] :
    Grew b₀ (restoreWindow st g u spill miss).cb := by
  unfold restoreWindow; dsimp only; infer_instance

instance grew_saveWindows {b₀ : CodeBuf} (st : EmitState) (h : X64Xmm.Hint) [Grew b₀ st.cb] :
    Grew b₀ (saveWindows st h).cb := by
  unfold saveWindows; dsimp only; infer_instance

instance grew_clearWindows {b₀ : CodeBuf} (st : EmitState) (mask : UInt16) [h : Grew b₀ st.cb] :
    Grew b₀ (clearWindows st mask).cb := by
  unfold clearWindows
  split
  · exact h
  · rw [withCb_cb]
    show Grew b₀ (forIn _ _ _ : Id CodeBuf).run
    refine forIn_range_inv (fun b : CodeBuf => Grew b₀ b) _ _ _ ?_ ?_
    · infer_instance
    · intro k s hs
      haveI := hs
      dsimp only
      split <;> (simp only [Id.run_pure, stepVal]; infer_instance)

instance grew_repairReplay {b₀ : CodeBuf} (st : EmitState) (h : X64Xmm.Hint) [Grew b₀ st.cb] :
    Grew b₀ (repairReplay st h).cb := by
  unfold repairReplay
  exact grew_list_foldl _ (fun s f hs => by haveI := hs; (try dsimp only); infer_instance) _ _
    inferInstance

/-- Every form of a slice: plain, singleton head, and one or two guards with their deopt
    task. -/
instance grew_emitX64Slice {b₀ : CodeBuf} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (blk : MachBlock) (sl : MachSlice) (body : Option UInt32)
    (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan) [Grew b₀ st.cb] :
    Grew b₀ (emitX64Slice ir plan st blk sl body route xmm).cb := by
  unfold emitX64Slice
  cases body <;> dsimp only <;> split <;> infer_instance

instance grew_debit {b₀ : CodeBuf} (st : EmitState) (cost ooc : UInt32) [Grew b₀ st.cb] :
    Grew b₀ (debit st cost ooc).cb := by
  unfold debit; infer_instance

instance grew_loopGuards {b₀ : CodeBuf} (st : EmitState) (blk : MachBlock) (kind : SliceKind)
    (ooc : UInt32) [Grew b₀ st.cb] : Grew b₀ (loopGuards st blk kind ooc).cb := by
  unfold loopGuards
  cases kind <;> dsimp only <;> infer_instance

instance grew_emitIteration {b₀ : CodeBuf} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (blk : MachBlock) (tail : LoopSuperblock.Tail) (redirect : Option (UInt32 × Bool))
    [Grew b₀ st.cb] : Grew b₀ (emitIteration ir plan st blk tail redirect).cb := by
  unfold emitIteration; dsimp only; infer_instance

instance grew_emitLoop {b₀ : CodeBuf} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (blk : MachBlock) (kind : SliceKind) (loop : LoopSuperblock.Plan) (ooc : UInt32)
    (child : Option (MachBlock × UInt32)) [Grew b₀ st.cb] :
    Grew b₀ (emitLoop ir plan st blk kind loop ooc child).cb := by
  unfold emitLoop
  rcases child with _ | ⟨c, cold⟩ <;> dsimp only <;> split <;> first
    | infer_instance
    | (generalize hX : List.foldl _ _ _ = X
       have hG : Grew b₀ X.cb := by
         rw [← hX]
         exact grew_list_foldl _ (fun s a hs => by haveI := hs; (try dsimp only); infer_instance) _ _
           inferInstance
       infer_instance)

instance grew_emitOrdinaryBlock {b₀ : CodeBuf} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (blk : MachBlock) (ooc? : Option UInt32) (kind : SliceKind)
    (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan)
    [Grew b₀ st.cb] : Grew b₀ (emitOrdinaryBlock ir plan st blk ooc? kind body route xmm).cb := by
  unfold emitOrdinaryBlock
  cases ooc? <;> dsimp only <;>
    (generalize hX : Array.foldl _ _ _ _ _ = X
     have hG : Grew b₀ X.cb := by
       rw [← hX]
       exact grew_array_foldl _ (fun s a hs => by haveI := hs; (try dsimp only); infer_instance) _ _
         inferInstance
     infer_instance)

/-! ## One hot block -/

/-- `emitX64Block` on every path: with or without an incoming vector clear, ordinary or loop
    superblock, with or without the jump to a non-adjacent successor. -/
instance grew_emitX64Block {b₀ : CodeBuf} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (i : Nat) (blk : MachBlock) (next? : Option Nat) (ooc? : Option UInt32) (kind : SliceKind)
    (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (childOoc : UInt32)
    (xmm : X64Xmm.Plan) (nextBlock : Option MachBlock) [Grew b₀ st.cb] :
    Grew b₀ (emitX64Block ir plan st i blk next? ooc? kind body route childOoc xmm nextBlock).cb := by
  unfold emitX64Block
  dsimp only
  by_cases hin : ((X64Xmm.hint xmm blk.startPc.toNat).incoming == 0) = true
  · simp only [hin, ↓reduceIte]
    cases ooc? <;> dsimp only <;> first
      | infer_instance
      | (generalize LoopSuperblock.select? ir blk kind _ = sel
         cases sel <;> dsimp only <;> infer_instance)
  · simp only [hin, Bool.false_eq_true, ↓reduceIte]
    cases ooc? <;> dsimp only <;> first
      | infer_instance
      | (generalize LoopSuperblock.select? ir blk kind _ = sel
         cases sel <;> dsimp only <;> infer_instance)

theorem grows_emitX64Block (ir : PackedIrProg) (plan : MachPlan) (i : Nat) (blk : MachBlock)
    (next? : Option Nat) (ooc? : Option UInt32) (kind : SliceKind) (body : Option UInt32)
    (route : Option (UInt32 × UInt32 × UInt32)) (childOoc : UInt32) (xmm : X64Xmm.Plan)
    (nextBlock : Option MachBlock) :
    Grows fun st => emitX64Block ir plan st i blk next? ooc? kind body route childOoc xmm nextBlock :=
  fun _ => inferInstance

#trjitt_verify_axioms Grows.comp
#trjitt_verify_axioms Grows.foldl
#trjitt_verify_axioms forIn_range_inv
#trjitt_verify_axioms forIn_array_inv
#trjitt_verify_axioms forIn_hashMap_inv
#trjitt_verify_axioms grew_emitAluAt
#trjitt_verify_axioms grows_emitX64Op
#trjitt_verify_axioms grew_sliceOp
#trjitt_verify_axioms grew_goE
#trjitt_verify_axioms grows_emitX64SliceBody
#trjitt_verify_axioms grew_emitProbe
#trjitt_verify_axioms grew_firstProbe
#trjitt_verify_axioms grew_emitSingleton
#trjitt_verify_axioms grew_clearWindows
#trjitt_verify_axioms grew_repairReplay
#trjitt_verify_axioms grew_emitX64Slice
#trjitt_verify_axioms grew_emitLoop
#trjitt_verify_axioms grew_emitOrdinaryBlock
#trjitt_verify_axioms grows_emitX64Block

/-! ## Runtime helpers that patch their own forward displacements -/

instance Patched.patchRel32At {b₀ : CodeBuf} {x y : ByteArray} (X : CodeBuf) (k : Nat) (t : Nat)
    [Grew b₀ X] [Patched b₀.bytes.size x y] :
    Patched b₀.bytes.size x (patchRel32At y (X.bytes.size + k) t) :=
  Patched.patchI32LE X k _

instance Patched.patchRel8At {b₀ : CodeBuf} {x y : ByteArray} (X : CodeBuf) (t : Nat)
    [Grew b₀ X] [Patched b₀.bytes.size x y] :
    Patched b₀.bytes.size x (patchRel8At y X.bytes.size t) := by
  unfold Trjitt.Backend.X64EmitOps.patchRel8At
  exact Patched.set X 1 _

set_option maxRecDepth 4096 in
/-- The fast path in front of a lookup helper: every forward displacement is patched once
    its landing is known. -/
instance grew_emitX64ExtFast {b₀ : CodeBuf} (wr : Bool) (b : CodeBuf) (ctxOff : Int32) [Grew b₀ b] :
    Grew b₀ (emitX64ExtFast wr b ctxOff) := by
  unfold emitX64ExtFast
  cases wr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

set_option maxRecDepth 4096 in
/-- The window resolver over the external region table. -/
instance grew_emitX64ResolveWindowExtHelper {b₀ : CodeBuf} (wr : Bool) (b : CodeBuf) [Grew b₀ b] :
    Grew b₀ (X64ColdStepper.emitX64ResolveWindowExtHelper wr b) := by
  unfold X64ColdStepper.emitX64ResolveWindowExtHelper
  cases wr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 4000000 in
set_option synthInstance.maxHeartbeats 8000000 in
set_option maxHeartbeats 8000000 in
/-- The shared translation helper: region tries, the external-region search and the
    copy-on-write redirect, with every forward displacement patched in place. -/
instance grew_emitX64TranslateHelper {b₀ : CodeBuf} (ver : Version) (cfg : AgaveConfig)
    (wr : Bool) (b : CodeBuf) (r? : Option UInt32) [Grew b₀ b] :
    Grew b₀ (emitX64TranslateHelper ver cfg wr b r?) := by
  unfold emitX64TranslateHelper
  cases wr <;> cases r? <;> by_cases hs : cfg.stackFrameSize > 0 <;>
    cases hg : cfg.enableStackFrameGaps <;>
    simp only [hs, Bool.and_true, Bool.and_false, decide_true,
      decide_false, Bool.false_eq_true, ↓reduceIte] <;>
    infer_instance


theorem stepVal_yield {β : Type} (b : β) : stepVal (ForInStep.yield b) = b := rfl

theorem stepVal_done {β : Type} (b : β) : stepVal (ForInStep.done b) = b := rfl

/-- Walk a state built from nested range loops over emitter states: the outermost loop's body
    is one walked step, and the state it starts from is walked by the next level. -/
macro "grew_loops1 " b:term : tactic => `(tactic| first
  | infer_instance
  | (generalize hX : (Id.run _ : EmitState) = X
     suffices hG : Grew $b (EmitState.cb X) by infer_instance
     subst hX
     (try simp only [Id.run_bind, Id.run_pure])
     refine forIn_range_inv (fun s : EmitState => Grew $b s.cb) _ _ _ ?_ ?_
     rotate_left
     · intro k s hs
       haveI := hs
       first
         | (simp only [Id.run_pure, Id.run_bind, stepVal_yield]; infer_instance)
         | ((repeat' split) <;> simp only [Id.run_pure, Id.run_bind, stepVal_yield] <;>
             infer_instance)
     infer_instance))

macro "grew_loops2 " b:term : tactic => `(tactic| first
  | infer_instance
  | (generalize hX : (Id.run _ : EmitState) = X
     suffices hG : Grew $b (EmitState.cb X) by infer_instance
     subst hX
     (try simp only [Id.run_bind, Id.run_pure])
     refine forIn_range_inv (fun s : EmitState => Grew $b s.cb) _ _ _ ?_ ?_
     rotate_left
     · intro k s hs
       haveI := hs
       first
         | (simp only [Id.run_pure, Id.run_bind, stepVal_yield]; infer_instance)
         | ((repeat' split) <;> simp only [Id.run_pure, Id.run_bind, stepVal_yield] <;>
             infer_instance)
     grew_loops1 $b))

macro "grew_loops3 " b:term : tactic => `(tactic| first
  | infer_instance
  | (generalize hX : (Id.run _ : EmitState) = X
     suffices hG : Grew $b (EmitState.cb X) by infer_instance
     subst hX
     (try simp only [Id.run_bind, Id.run_pure])
     refine forIn_range_inv (fun s : EmitState => Grew $b s.cb) _ _ _ ?_ ?_
     rotate_left
     · intro k s hs
       haveI := hs
       first
         | (simp only [Id.run_pure, Id.run_bind, stepVal_yield]; infer_instance)
         | ((repeat' split) <;> simp only [Id.run_pure, Id.run_bind, stepVal_yield] <;>
             infer_instance)
     grew_loops2 $b))

/-! ## The per-block out-of-compute stepper -/

theorem grew_coldOocGo {b₀ : CodeBuf} (ir : PackedIrProg) (plan : MachPlan) (ePc : Nat)
    (targets : FixedTargets) :
    ∀ (fuel pc : Nat) (st : EmitState), Grew b₀ st.cb →
      Grew b₀ (emitX64ColdOocDesc.go ir plan ePc targets pc fuel st).cb
  | 0, pc, st, h => by
    rw [emitX64ColdOocDesc.go]; exact h
  | fuel + 1, pc, st, h => by
    haveI := h
    haveI ih : ∀ (pc' : Nat) (st' : EmitState) [Grew b₀ st'.cb],
        Grew b₀ (emitX64ColdOocDesc.go ir plan ePc targets pc' fuel st').cb :=
      fun pc' st' h' => grew_coldOocGo ir plan ePc targets fuel pc' st' h'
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
    cases op <;> (try dsimp only) <;> first
      | infer_instance
      | (split <;> first
          | infer_instance
          | (split <;> first
              | infer_instance
              | grew_loops3 b₀
              | (split <;> first
                  | infer_instance
                  | grew_loops3 b₀
                  | (split <;> first
                      | infer_instance
                      | grew_loops3 b₀))))

/-- The per-block out-of-compute descriptor: the shared transfers, or the native per-slot
    stepper with its interleaved meter checks. -/
theorem grew_emitX64ColdOocDesc_self (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (desc : ColdOocBlockDesc) (tgt : UInt32) :
    Grew st.cb (emitX64ColdOocDesc ir plan st desc tgt).cb := by
  unfold emitX64ColdOocDesc
  dsimp only
  split
  · infer_instance
  · split
    · infer_instance
    · refine @grew_withCb _ _ _ ?_
      refine @grew_emitJmpFixup _ _ _ ?_
      exact grew_coldOocGo ir plan _ _ _ _ _ inferInstance

instance grew_emitX64ColdOocDesc {b₀ : CodeBuf} (ir : PackedIrProg) (plan : MachPlan)
    (st : EmitState) (desc : ColdOocBlockDesc) (tgt : UInt32) [h : Grew b₀ st.cb] :
    Grew b₀ (emitX64ColdOocDesc ir plan st desc tgt).cb :=
  h.trans (grew_emitX64ColdOocDesc_self ir plan st desc tgt)

/-! ## The shared cold stepper -/

instance grew_emitX64ReloadGuestRegs {b₀ : CodeBuf} (bias : Nat) (b : CodeBuf) [Grew b₀ b] :
    Grew b₀ (emitX64ReloadGuestRegs bias b) := by
  unfold emitX64ReloadGuestRegs; dsimp only; infer_instance

instance grew_emitX64ColdAlu64Cases {b₀ : CodeBuf} (st : CodeBuf × Array UInt32)
    (l1 l2 l3 : UInt32) [Grew b₀ st.1] : Grew b₀ (emitX64ColdAlu64Cases st l1 l2 l3).1 := by
  unfold emitX64ColdAlu64Cases
  simp only [emitX64ColdCase, allocLbl, CodeBuf.recordTarget_eq]
  infer_instance

instance grew_emitX64ColdAlu32Cases {b₀ : CodeBuf} (st : CodeBuf × Array UInt32)
    (l1 l2 l3 : UInt32) [Grew b₀ st.1] : Grew b₀ (emitX64ColdAlu32Cases st l1 l2 l3).1 := by
  unfold emitX64ColdAlu32Cases
  simp only [emitX64ColdCase, allocLbl, CodeBuf.recordTarget_eq]
  infer_instance

instance grew_emitX64ColdMemAndEndianCases {b₀ : CodeBuf} (st : CodeBuf × Array UInt32)
    (l1 l2 l3 l4 l5 l6 l7 : UInt32) [Grew b₀ st.1] :
    Grew b₀ (emitX64ColdMemAndEndianCases st l1 l2 l3 l4 l5 l6 l7).1 := by
  unfold emitX64ColdMemAndEndianCases
  simp only [emitX64ColdCase, allocLbl, CodeBuf.recordTarget_eq]
  infer_instance

instance grew_emitX64ColdJccDispatch {b₀ : CodeBuf} (st : CodeBuf × Array UInt32) (is32 : Bool)
    (l1 l2 : UInt32) [Grew b₀ st.1] : Grew b₀ (emitX64ColdJccDispatch st is32 l1 l2).1 := by
  unfold emitX64ColdJccDispatch
  simp only [allocLbl, CodeBuf.recordTarget_eq, List.foldl]
  infer_instance

instance grew_emitX64ColdMidCases {b₀ : CodeBuf} (bias : Nat) (st : CodeBuf × Array UInt32)
    (mc : X64ColdMidConfig) (l1 l2 l3 l4 l5 l6 l7 l8 : UInt32) [Grew b₀ st.1] :
    Grew b₀ (emitX64ColdMidCases bias st mc l1 l2 l3 l4 l5 l6 l7 l8).1 := by
  unfold emitX64ColdMidCases
  simp only [emitX64ColdCase, allocLbl, CodeBuf.recordTarget_eq]
  infer_instance

/-- The shared cold stepper: decode loop, dispatch over the case tables, the trap exits and,
    with a mid-block configuration, the call and jump re-entries. -/
theorem grew_emitX64ColdStepperCore_self (b : CodeBuf) (offs : Array UInt32)
    (pool tl ts epi : UInt32) (mid : Option X64ColdMidConfig) (dict bias : Nat) :
    Grew b (emitX64ColdStepperCore b offs pool tl ts epi mid dict bias).1 := by
  unfold emitX64ColdStepperCore
  simp only [allocLbl, CodeBuf.recordTarget_eq]
  cases mid <;> (try dsimp only) <;> infer_instance

instance grew_emitX64ColdStepperCore {b₀ : CodeBuf} (b : CodeBuf) (offs : Array UInt32)
    (pool tl ts epi : UInt32) (mid : Option X64ColdMidConfig) (dict bias : Nat) [h : Grew b₀ b] :
    Grew b₀ (emitX64ColdStepperCore b offs pool tl ts epi mid dict bias).1 :=
  h.trans (grew_emitX64ColdStepperCore_self b offs pool tl ts epi mid dict bias)

/-! ## The empty buffer -/

theorem emptyWithCapacity_fixups_size (a b c : Nat) :
    (CodeBuf.emptyWithCapacity a b c).fixups.size = 0 := by
  change (CodeBuf.emptyWithCapacity a b c).fixupCount = 0
  rw [CodeBuf.fixupCount_eq]
  change (0 : Nat) / 9 = 0
  decide

theorem relaxWf_emptyWithCapacity (a b c : Nat) :
    X64RelaxFixupsWf (CodeBuf.emptyWithCapacity a b c) :=
  ⟨by rw [CodeBuf.emptyWithCapacity_bytes_size]; decide,
    fun i hi => by rw [emptyWithCapacity_fixups_size] at hi; omega,
    fun i hi => by rw [emptyWithCapacity_fixups_size] at hi; omega⟩

/-- Every empty buffer is reached from the empty buffer, whatever its capacity hints. -/
instance grew_emptyWithCapacity (a b c : Nat) :
    Grew (CodeBuf.emptyWithCapacity 0 0 0) (CodeBuf.emptyWithCapacity a b c) where
  le := by rw [CodeBuf.emptyWithCapacity_bytes_size, CodeBuf.emptyWithCapacity_bytes_size]; omega
  ext := fun _ _ =>
    ⟨⟨⟨by rw [CodeBuf.emptyWithCapacity_bytes_size, CodeBuf.emptyWithCapacity_bytes_size]; omega,
        fun i hi => by rw [CodeBuf.emptyWithCapacity_bytes_size] at hi; omega⟩,
      by rw [emptyWithCapacity_fixups_size, emptyWithCapacity_fixups_size]; omega,
      fun i hi => by rw [emptyWithCapacity_fixups_size] at hi; omega,
      fun i _ hi => by rw [emptyWithCapacity_fixups_size] at hi; omega⟩,
     CodeBufFixupsWf.emptyWithCapacity a b c⟩
  relax := fun _ _ => relaxWf_emptyWithCapacity a b c

#trjitt_verify_axioms grew_emitX64ExtFast
#trjitt_verify_axioms grew_emitX64ResolveWindowExtHelper
#trjitt_verify_axioms grew_emitX64TranslateHelper
#trjitt_verify_axioms grew_emptyWithCapacity
#trjitt_verify_axioms grew_coldOocGo
#trjitt_verify_axioms grew_emitX64ColdOocDesc_self
#trjitt_verify_axioms grew_emitX64ColdMidCases
#trjitt_verify_axioms grew_emitX64ColdStepperCore_self

end Trjitt.Backend.X64DriverWalk
