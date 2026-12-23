import Trjitt.Backend.X64ColdDeoptIds
import Trjitt.Backend.X64DriverHelpers

/-!
# The window resolver is emitted when a slice needs it

A slice that asks for a window stub sets a flag, and the tail of the image has the resolver only if the flag is up
(`extLoadPhase`, `extStorePhase`). `Flags s t`: no flag goes down from `s` to `t`. `flags_store_at`, `flags_load_at`: a flag that is
up behind a block is up where the resolver is emitted.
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

/-- The flag for windows with permission `wr`. -/
def flagOf (t : EmitState) (wr : Bool) : Bool := if wr then t.hasWinExtStore else t.hasWinExtLoad

/-- The stubs that call the resolver. -/
def asks (wr : Bool) : SharedStub → Bool
  | .window _ w _ | .external _ w _ => w == wr
  | _ => false

/-- A known stub that calls the resolver has its flag up. -/
def Known (t : EmitState) : Prop := ∀ (k : SharedStub) (v : UInt32) (wr : Bool), t.sharedStubs[k]? = some v → asks wr k = true → flagOf t wr = true

/-- No resolver flag goes down from `s` to `t`, `Known` is kept, and queued deopt tasks stay queued. -/
class Flags (s t : EmitState) : Prop where
  up    : ∀ wr, flagOf s wr = true → flagOf t wr = true
  known : Known s → Known t
  tasks : ∀ d ∈ s.coldDeopts, d ∈ t.coldDeopts

instance Flags.refl (s : EmitState) : Flags s s := ⟨fun _ => id, id, fun _ => id⟩

theorem Flags.trans {s t u : EmitState} (h1 : Flags s t) (h2 : Flags t u) : Flags s u :=
  ⟨fun wr => h2.up wr ∘ h1.up wr, h2.known ∘ h1.known, fun d hd => h2.tasks d (h1.tasks d hd)⟩

/-- A step that leaves the flags and the stubs alone. -/
theorem Flags.same {s t u : EmitState} (h : Flags s t) (h1 : u.hasWinExtLoad = t.hasWinExtLoad) (h2 : u.hasWinExtStore = t.hasWinExtStore)
    (h3 : u.sharedStubs = t.sharedStubs := by rfl) (h4 : ∀ d ∈ t.coldDeopts, d ∈ u.coldDeopts := by exact fun _ hd => hd) : Flags s u := by
  have e : ∀ wr, flagOf u wr = flagOf t wr := fun wr => by unfold flagOf; rw [h1, h2]
  exact ⟨fun wr x => by rw [e]; exact h.up wr x, fun x k v wr hk ha => by rw [e]; rw [h3] at hk; exact h.known x k v wr hk ha, fun d hd => h4 d (h.tasks d hd)⟩

instance (priority := low) flags_code {s : EmitState} (t : EmitState) (f : CodeBuf → CodeBuf) [h : Flags s t] : Flags s (t.withCb f) := by
  rcases t with ⟨_, _⟩; exact h.same rfl rfl

instance flags_alloc {s : EmitState} (t : EmitState) [h : Flags s t] : Flags s t.allocTarget.1 := by
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.same rfl rfl

instance flags_mark {s : EmitState} (t : EmitState) (id : UInt32) [h : Flags s t] : Flags s (t.markTargetHere id) := by
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  simp only [EmitState.markTargetHere, EmitState.setTargetOff]
  split <;> exact h.same rfl rfl

instance flags_fault {s : EmitState} (t : EmitState) (pc : UInt32) (r : Nat) (e : ExitCode) (l q : UInt8) [h : Flags s t] :
    Flags s (t.allocFaultStub pc r e l q).1 := by
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.same rfl rfl

instance flags_exit {s : EmitState} (t : EmitState) (pc : UInt32) (r : Nat) [h : Flags s t] : Flags s (t.allocExitStub pc r).1 := by
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.same rfl rfl

/-- A stub that was not known before. -/
theorem stubFor_new (t : EmitState) (key : SharedStub) (h : t.sharedStubs[key]? = none) :
    (∃ v, (t.stubFor key).1.sharedStubs = t.sharedStubs.insert key v) ∧
    (t.stubFor key).1.hasWinExtLoad = (t.hasWinExtLoad || asks false key) ∧
    (t.stubFor key).1.hasWinExtStore = (t.hasWinExtStore || asks true key) ∧ (t.stubFor key).1.coldDeopts = t.coldDeopts := by
  rcases t with ⟨⟨T, o, _, _, _, _, ss, _, a, b⟩, _⟩
  replace h : ss[key]? = none := h
  unfold EmitState.stubFor
  simp only [h]
  refine ⟨⟨_, rfl⟩, ?_, ?_, rfl⟩ <;> cases key <;> first
    | rfl
    | (rename_i w _; cases w <;> rfl)

instance flags_stubFor {s : EmitState} (t : EmitState) (key : SharedStub) [h : Flags s t] : Flags s (t.stubFor key).1 := by
  refine h.trans ?_
  cases hq : t.sharedStubs[key]? with
  | some v => have e : (t.stubFor key).1 = t := by unfold EmitState.stubFor; rw [hq]
              rw [e]; exact .refl _
  | none =>
    obtain ⟨⟨v0, e1⟩, e2, e3, e4⟩ := stubFor_new t key hq
    have up : ∀ wr, flagOf t wr = true ∨ asks wr key = true → flagOf (t.stubFor key).1 wr = true := fun wr hx => by
      cases wr <;> simp only [flagOf, Bool.false_eq_true, ↓reduceIte, e2, e3, Bool.or_eq_true] at hx ⊢ <;> exact hx
    refine ⟨fun wr hx => up wr (.inl hx), fun hk k v wr hs ha => ?_, fun d hd => by rw [e4]; exact hd⟩
    rw [e1, Std.HashMap.getElem?_insert] at hs
    split at hs
    · rename_i he
      exact up wr (.inr (by rw [eq_of_beq he]; exact ha))
    · exact up wr (.inl (hk k v wr hs ha))

instance flags_run {s : EmitState} (t : EmitState) (ir : PackedIrProg) (sp ep c : Nat) [h : Flags s t] :
    Flags s (t.appendColdRun ir sp ep c).1 := by
  unfold EmitState.appendColdRun
  split
  case isFalse => exact h
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.same rfl rfl

instance flags_push {s : EmitState} (t : EmitState) (d : ColdDeoptTask) [h : Flags s t] : Flags s (t.pushColdDeopt d) := by
  rcases t with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact h.same rfl rfl rfl fun _ hd => Array.mem_push_of_mem _ hd

instance flags_ite {s x y : EmitState} {c : Prop} [Decidable c] [h1 : Flags s x] [h2 : Flags s y] : Flags s (if c then x else y) := by
  split <;> assumption

instance flags_fst_ite {s : EmitState} {α : Type} {c : Prop} [Decidable c] {p q : EmitState × α} [h1 : Flags s p.1] [h2 : Flags s q.1] :
    Flags s (if c then p else q).1 := by split <;> assumption

instance flags_eta {s : EmitState} (t : EmitState) [h : Flags s t] : Flags s ⟨t.toEmitTasks, t.cb⟩ := h

theorem Flags.of_tasks {s t u : EmitState} (h : Flags s t) (e : u.toEmitTasks = t.toEmitTasks) : Flags s u :=
  h.same (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]; exact fun _ => id)

class FlagStep (t : EmitState) (m : Id (ForInStep EmitState)) : Prop where
  flags : Flags t (stepVal m.run)

instance flagStep_yield {t : EmitState} (u : EmitState) [h : Flags t u] : FlagStep t (pure (ForInStep.yield u)) := ⟨h⟩

theorem flags_loop {s : EmitState} (r : Std.Legacy.Range) (init : EmitState) (f : Nat → EmitState → Id (ForInStep EmitState))
    (h : Flags s init) (hf : ∀ i t, FlagStep t (f i t)) : Flags s (forIn r init f : Id EmitState).run :=
  forIn_range_inv (fun t => Flags s t) r init f h fun i t ht => ht.trans (hf i t).flags

instance flags_forIn {s : EmitState} (r : Std.Legacy.Range) (init : EmitState) (f : Nat → EmitState → Id (ForInStep EmitState))
    [h : Flags s init] [hf : ∀ i t, FlagStep t (f i t)] : Flags s (forIn r init f : Id EmitState).run := flags_loop r init f h hf

theorem flags_foldl {α : Type} (f : EmitState → α → EmitState) (hf : ∀ t a, Flags t (f t a)) (l : List α) :
    ∀ t : EmitState, Flags t (l.foldl f t) := by
  induction l with
  | nil => exact fun t => .refl t
  | cons a l ih => exact fun t => (hf t a).trans (ih _)

/-! ## The slot emitters -/

theorem flags_aluAt (st : EmitState) (ver : Version) (pc : UInt32) (refund : Nat) (s0 s1 is32 isImm : Bool)
    (op : AluOp) (dst src : Reg) (imm : Int32) : Flags st (emitAluAt st ver pc refund s0 s1 is32 isImm op dst src imm) := by
  unfold emitAluAt
  cases op <;> dsimp only <;> infer_instance

instance flags_emitAluAt {s : EmitState} (st : EmitState) (ver : Version) (pc : UInt32)
    (refund : Nat) (s0 s1 is32 isImm : Bool) (op : AluOp) (dst src : Reg) (imm : Int32) [h : Flags s st] :
    Flags s (emitAluAt st ver pc refund s0 s1 is32 isImm op dst src imm) := h.trans (flags_aluAt ..)

theorem flags_op (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat) (op : IrOpView) (bmax cuB : Nat)
    (w0 w1 slow : Bool) (redirect : Option (UInt32 × Bool)) :
    Flags st (emitX64Op ir plan st pc op bmax cuB w0 w1 slow redirect) := by
  unfold emitX64Op
  rcases redirect with _ | ⟨dest, inv⟩ <;> cases op <;> dsimp only <;> first
    | infer_instance
    | ((repeat' split) <;> first
        | infer_instance
        | (simp only [Id.run_bind, Id.run_pure]; infer_instance))

instance flags_emitX64Op {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat)
    (op : IrOpView) (bmax cuB : Nat) (w0 w1 slow : Bool) (redirect : Option (UInt32 × Bool)) [h : Flags s st] :
    Flags s (emitX64Op ir plan st pc op bmax cuB w0 w1 slow redirect) := h.trans (flags_op ..)

theorem flags_sliceOp (ir : PackedIrProg) (env : SliceEnv) (pc cu : Nat) (tk : EmitTasks) (b : CodeBuf) :
    Flags ⟨tk, b⟩ (sliceOp ir env pc cu tk b) := by
  simp only [sliceOp, emitX64SliceBody.go]
  split
  · exact .refl _
  · generalize ir.getSlot pc = op
    cases op with
    | fastFrameStoreReg w src off =>
      cases w <;> dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact Flags.of_tasks (.refl _) rfl
    | fastFrameLoad w dst off =>
      cases w <;> dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact Flags.of_tasks (.refl _) rfl
    | _ => dsimp only <;> (repeat' split) <;> first
        | infer_instance
        | exact Flags.of_tasks (.refl _) rfl

theorem flags_goE (ir : PackedIrProg) (env : SliceEnv) : ∀ (fuel pc cu : Nat) (tk : EmitTasks) (b : CodeBuf),
    Flags ⟨tk, b⟩ (goE ir env pc cu fuel tk b)
  | 0, pc, cu, tk, b => by simp only [goE, emitX64SliceBody.go]; exact .refl _
  | fuel + 1, pc, cu, tk, b => by
    by_cases hlt : pc < env.endPc
    · rw [go_succ ir env pc cu fuel tk b hlt]
      exact (flags_sliceOp ir env pc cu tk b).trans (flags_goE ir env fuel _ _ _ _)
    · rw [go_done ir env pc cu (fuel + 1) tk b (by omega)]; exact .refl _

instance flags_body {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (sPc ePc bMax cuStart : Nat) (w0 w1 slow : Bool) (xmm : X64Xmm.Plan) [h : Flags s st] :
    Flags s (emitX64SliceBody ir plan st sPc ePc bMax cuStart w0 w1 slow xmm) := by
  rw [emitX64SliceBody_eq]
  exact h.trans (flags_goE ir ⟨plan, ePc, bMax, w0, w1, slow, xmm⟩ _ _ _ _ _)

/-! ## Windows -/

instance flags_probeSite {s : EmitState} (st : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32)
    [h : Flags s st] : Flags s (emitProbeSite st g spill deopt) := by
  unfold emitProbeSite; dsimp only; infer_instance

instance flags_firstProbe {s : EmitState} (st : EmitState) (g : WindowGuardPlan) (spill : Bool) (deopt : UInt32)
    [h : Flags s st] : Flags s (firstProbe st g spill deopt).1 := by
  unfold firstProbe; dsimp only; infer_instance

instance flags_coveredEdge {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (pc : Nat)
    (route : Option (UInt32 × UInt32 × UInt32)) [h : Flags s st] : Flags s (emitCoveredEdge ir plan st pc route) := by
  unfold emitCoveredEdge
  rcases route with _ | ⟨body, cu, ooc⟩ <;> dsimp only <;> infer_instance

instance flags_restore {s : EmitState} (st : EmitState) (g : WindowGuardPlan) (u : X64Xmm.Use) (spill : Bool)
    (miss : UInt32) [h : Flags s st] : Flags s (restoreWindow st g u spill miss) := by
  unfold restoreWindow; dsimp only; infer_instance

instance flags_saveWindows {s : EmitState} (st : EmitState) (h : X64Xmm.Hint) [Flags s st] : Flags s (saveWindows st h) := by
  unfold saveWindows; dsimp only; infer_instance

instance flags_clear {s : EmitState} (st : EmitState) (mask : UInt16) [h : Flags s st] : Flags s (clearWindows st mask) :=
  h.of_tasks (clearWindows_tasks st mask)

instance flags_repair {s : EmitState} (st : EmitState) (h : X64Xmm.Hint) [t : Flags s st] : Flags s (repairReplay st h) := by
  unfold repairReplay
  exact (inferInstance : Flags s (clearWindows st h.invalidate)).trans
    (flags_foldl _ (fun t f => by (try dsimp only); infer_instance) _ _)


/-! ## Slices, loops, blocks -/

theorem flags_slice (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blk : MachBlock) (sl : MachSlice)
    (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan) :
    Flags st (emitX64Slice ir plan st blk sl body route xmm) := by
  unfold emitX64Slice
  cases body <;> dsimp only <;>
    cases hx : ((X64Xmm.hint xmm sl.startPc.toNat).first.xmm == 0) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> split
  all_goals (repeat' split) <;> infer_instance

theorem flags_loopGuards (st : EmitState) (blk : MachBlock) (kind : SliceKind) (ooc : UInt32) :
    Flags st (loopGuards st blk kind ooc) := by
  unfold loopGuards
  cases kind with
  | plain => exact .refl st
  | guarded1 a => dsimp only; infer_instance
  | guarded2 a b => dsimp only; infer_instance

instance flags_guards {s : EmitState} (st : EmitState) (blk : MachBlock) (kind : SliceKind) (ooc : UInt32) [h : Flags s st] :
    Flags s (loopGuards st blk kind ooc) := h.trans (flags_loopGuards ..)

instance flags_debit {s : EmitState} (st : EmitState) (cost ooc : UInt32) [h : Flags s st] : Flags s (debit st cost ooc) := by
  unfold debit; infer_instance

instance flags_iteration {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (st : EmitState)
    (blk : MachBlock) (tail : LoopSuperblock.Tail) (redirect : Option (UInt32 × Bool)) [Flags s st] :
    Flags s (emitIteration ir plan st blk tail redirect) := by
  unfold emitIteration; dsimp only; infer_instance

theorem flags_loop_block (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blk : MachBlock) (kind : SliceKind)
    (loop : LoopSuperblock.Plan) (ooc : UInt32) (child : Option (MachBlock × UInt32)) :
    Flags st (emitLoop ir plan st blk kind loop ooc child) := by
  unfold emitLoop
  simp only [LoopSuperblock.copies, List.foldl]
  rcases child with _ | ⟨c, cold⟩ <;> dsimp only <;> split <;> infer_instance

theorem flags_ordinary (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (blk : MachBlock) (ooc? : Option UInt32)
    (kind : SliceKind) (body : Option UInt32) (route : Option (UInt32 × UInt32 × UInt32)) (xmm : X64Xmm.Plan) :
    Flags st (emitOrdinaryBlock ir plan st blk ooc? kind body route xmm) := by
  have fold : ∀ t, Flags st t → Flags st (blk.slices.foldl (fun acc sl =>
      if sl.startPc == blk.startPc then emitX64Slice ir plan acc blk { sl with kind } body route xmm
      else emitX64Slice ir plan acc blk sl (xmm := xmm)) t) := by
    intro t ht
    rw [← Array.foldl_toList]
    exact ht.trans (flags_foldl _ (fun u sl => by
      split
      · exact flags_slice ..
      · exact flags_slice ..) _ _)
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

theorem flags_open (st : EmitState) (inc : UInt16) (pc : UInt32) : Flags st (blockOpen st inc pc) := by
  unfold blockOpen blockHead
  dsimp only
  split <;> infer_instance

theorem flags_block (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (i : Nat) (blk : MachBlock)
    (next? : Option Nat) (ooc? : Option UInt32) (kind : SliceKind) (body : Option UInt32)
    (route : Option (UInt32 × UInt32 × UInt32)) (childOoc : UInt32) (xmm : X64Xmm.Plan) (nextBlock : Option MachBlock) :
    Flags st (emitX64Block ir plan st i blk next? ooc? kind body route childOoc xmm nextBlock) := by
  rw [emitX64Block_split]
  refine (flags_open st (X64Xmm.hint xmm blk.startPc.toNat).incoming blk.startPc).trans ?_
  generalize blockOpen st (X64Xmm.hint xmm blk.startPc.toNat).incoming blk.startPc = t
  have ord := flags_ordinary ir plan t blk ooc? kind body route xmm
  unfold blockRest
  dsimp only
  generalize hX : (if (body.isSome || route.isSome) = true then _ else _ : EmitState) = X
  haveI : Flags t X := by
    rw [← hX]
    split
    · exact ord
    · cases ooc? with
      | none => exact ord
      | some ooc =>
        dsimp only
        split
        · exact flags_loop_block ..
        · exact ord
  infer_instance

theorem flags_next (ir : PackedIrProg) (inp : X64Stream.Input) (i : Nat) : Flags (hot ir inp i).1 (hot ir inp (i + 1)).1 := by
  have h1 : Flags (hot ir inp i).1 (blockIn ir inp i (hot ir inp i).1) := by
    unfold blockIn
    split
    · exact flags_alloc _
    · exact .refl _
  exact h1.trans (flags_block (i := i) ..)

theorem flags_hot (ir : PackedIrProg) (inp : X64Stream.Input) : ∀ i, Flags (hotStart ir inp) (hot ir inp i).1
  | 0 => .refl _
  | i + 1 => (flags_hot ir inp i).trans (flags_next ir inp i)


theorem known_start (ir : PackedIrProg) (inp : X64Stream.Input) : Known (hotStart ir inp) := fun k v wr hk => by
  have hk' : ({} : Std.HashMap SharedStub UInt32)[k]? = some v := hk
  simp at hk'

theorem known_hot (ir : PackedIrProg) (inp : X64Stream.Input) (i : Nat) : Known (hot ir inp i).1 :=
  (flags_hot ir inp i).known (known_start ir inp)

/-! ## The later phases -/

theorem flags_array {α : Type} (f : EmitState → α → EmitState) (hf : ∀ t a, Flags t (f t a)) (l : Array α) (t : EmitState) :
    Flags t (l.foldl f t) := by rw [← Array.foldl_toList]; exact flags_foldl f hf _ t

theorem flags_deopt (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) (st : EmitState) :
    Flags st (deoptNext ir inp t st) := by
  unfold deoptNext
  cases h2 : t.external <;> cases h1 : t.loopOoc <;>
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte, Id.run_pure, Id.run_bind] <;>
    (repeat' split) <;> (simp only [Id.run_pure]; infer_instance)

theorem flags_coldGo {s : EmitState} (ir : PackedIrProg) (plan : MachPlan) (ePc : Nat) (targets : FixedTargets) :
    ∀ (fuel pc : Nat) (st : EmitState), Flags s st → Flags s (emitX64ColdOocDesc.go ir plan ePc targets pc fuel st)
  | 0, pc, st, h => by rw [emitX64ColdOocDesc.go]; exact h
  | fuel + 1, pc, st, h => by
    haveI := h
    haveI ih : ∀ (pc' : Nat) (st' : EmitState) [Flags s st'], Flags s (emitX64ColdOocDesc.go ir plan ePc targets pc' fuel st') :=
      fun pc' st' h' => flags_coldGo ir plan ePc targets fuel pc' st' h'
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
             have hG : Flags s X := by
               rw [← hX]
               refine flags_loop _ _ _ inferInstance fun k t => ⟨?_⟩
               simp only [Id.run_pure, stepVal]
               split <;> infer_instance
             infer_instance)

theorem flags_cold (ir : PackedIrProg) (plan : MachPlan) (st : EmitState) (desc : ColdOocBlockDesc) (tgt : UInt32) :
    Flags st (emitX64ColdOocDesc ir plan st desc tgt) := by
  unfold emitX64ColdOocDesc
  dsimp only
  split
  · infer_instance
  · split
    · infer_instance
    · haveI := flags_coldGo (s := st) ir plan desc.endPc.toNat st.targets (desc.endPc.toNat - desc.startPc.toNat + 1)
        desc.startPc.toNat _ (inferInstance : Flags st (((st.markTargetHere tgt).appendColdRun ir desc.startPc.toNat
          desc.endPc.toNat desc.blockMaxCu.toNat).1.withCb fun b => emitAlu64ri32 b .add x64Cu (Int32.ofUInt32 desc.blockMaxCu)))
      infer_instance

theorem flags_mid (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState) : Flags st (midPhase ir inp st).1 := by
  unfold midPhase
  split
  · rcases st with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩; exact Flags.same (.refl _) rfl rfl
  · exact .refl st

theorem flags_shared (ir : PackedIrProg) (inp : X64Stream.Input) (key : SharedStub) (tid : UInt32) (st : EmitState) :
    Flags st (sharedNext ir inp key tid st) := by
  unfold sharedNext
  cases key with
  | singleton wr span => unfold emitSingleton; dsimp only; infer_instance
  | window slot wr span => unfold emitProbe resolveExternal; dsimp only; infer_instance
  | external slot wr span => unfold resolveExternal; dsimp only; infer_instance
  | direct callee => dsimp only; infer_instance

/-- **From behind a block to where the resolvers are emitted no flag goes down.** -/
theorem flags_tail (ir : PackedIrProg) (inp : X64Stream.Input) {i : Nat} (hi : i ≤ inp.headers.size) :
    Flags (hot ir inp i).1 (sSyscall ir inp) := by
  have h1 : ∀ d, Flags (hot ir inp i).1 (hot ir inp (i + d)).1 := by
    intro d
    induction d with
    | zero => exact .refl _
    | succ d ih => exact ih.trans (flags_next ir inp (i + d))
  have h1 := h1 (inp.headers.size - i)
  rw [Nat.add_sub_cancel' hi] at h1
  have h2 : Flags (sHot ir inp) (sDeopt ir inp) := by
    unfold sDeopt deoptPhase; exact flags_array _ (fun s t => flags_deopt ir inp t s) _ _
  have h3 : ∀ n, Flags (sDeopt ir inp) (sOoc ir inp n) := by
    intro n
    unfold sOoc
    induction n with
    | zero => exact .refl _
    | succ n ih => exact ih.trans (flags_cold ..)
  have h4 : Flags (sOoc ir inp inp.info.coldOocDescs.size) (sMid ir inp).1 := flags_mid ..
  have h5 : Flags (sMid ir inp).1 (sShared ir inp) := by
    unfold sShared sharedPhase
    haveI := flags_foldl (fun s (kt : SharedStub × UInt32) => sharedNext ir inp kt.1 kt.2 s) (fun t a => flags_shared ir inp a.1 a.2 t)
      (sMid ir inp).1.sharedStubs.toList (sMid ir inp).1
    infer_instance
  have h6 : Flags (sShared ir inp) (sExit ir inp) := by
    unfold sExit exitPhase; exact flags_array _ (fun s t => by unfold exitNext; infer_instance) _ _
  have h7 : Flags (sExit ir inp) (sFault ir inp) := by
    unfold sFault faultPhase; exact flags_array _ (fun s t => by unfold faultNext; infer_instance) _ _
  have h8 : Flags (sFault ir inp) (sOverrun ir inp) := by unfold sOverrun overrunPhase; infer_instance
  have h9 : Flags (sOverrun ir inp) (sEpilogue ir inp) := by unfold sEpilogue epiloguePhase; infer_instance
  have h10 : Flags (sEpilogue ir inp) (sFaultShared ir inp) := by unfold sFaultShared faultSharedPhase; infer_instance
  have h11 : Flags (sFaultShared ir inp) (sOocPure ir inp) := by unfold sOocPure oocPurePhase unpackColdArgs; dsimp only; infer_instance
  have h12 : Flags (sOocPure ir inp) (sRefresh ir inp) := by unfold sRefresh refreshPhase; infer_instance
  have h13 : Flags (sRefresh ir inp) (sLoad ir inp) := by unfold sLoad loadPhase; infer_instance
  have h14 : Flags (sLoad ir inp) (sStore ir inp) := by unfold sStore storePhase; infer_instance
  have h15 : Flags (sStore ir inp) (sSyscall ir inp) := by unfold sSyscall syscallPhase; infer_instance
  exact (((((((((((((h1.trans h2).trans (h3 _)).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans
    h12).trans h13).trans h14).trans h15

/-- **A stub a block asked for has its resolver.** -/
theorem resolver_flag (ir : PackedIrProg) (inp : X64Stream.Input) {i : Nat} (hi : i ≤ inp.headers.size) {k : SharedStub} {v : UInt32}
    {wr : Bool} (hk : (hot ir inp i).1.sharedStubs[k]? = some v) (ha : asks wr k = true) : flagOf (sSyscall ir inp) wr = true :=
  (flags_tail ir inp hi).up wr (known_hot ir inp i k v wr hk ha)

#trjitt_verify_axioms known_hot
#trjitt_verify_axioms resolver_flag

end Trjitt.Backend.X64DriverTotal
