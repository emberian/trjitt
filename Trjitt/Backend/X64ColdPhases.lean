import Trjitt.Backend.X64ColdCost
import Trjitt.Backend.X64ColdBroke
import Trjitt.Backend.X64ExitLabels

/-!
# How much each cold phase appends

`Grown c s t`: at most `c` bytes of code, and nothing queued. `run_sizes` bounds what a run adds to the pool, `desc_grown` what an
out-of-compute descriptor writes when the pool takes its block, and the `grown_` lemmas the shared code, each from any state.
-/

namespace Trjitt.Backend.X64ColdFits

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal Trjitt.Backend.ColdOp
open Trjitt.Backend.X64ColdOoc (PureDesc) 
open Trjitt.Backend.X64ColdBroke (runTakes runTakes_yes takes_any)
open Trjitt.Backend.X64ColdCompiled (bytes_size)

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-! ## The pool of one run -/

theorem intern_sizes (p : ColdPool) (w : UInt64) (lit : Option UInt64) :
    (p.intern w lit).1.words.size ≤ p.words.size + 16 ∧ (p.intern w lit).1.refs = p.refs := by
  obtain ⟨words, refs, index, wide⟩ := p
  cases lit <;> simp only [ColdPool.intern] <;> split <;>
    simp only [pushU64LE_size, Nat.le_add_right, and_self, true_and, and_true] <;> omega

theorem pushRef_sizes (p : ColdPool) (i : UInt32) : (p.pushRef i).words = p.words ∧ (p.pushRef i).refs.size ≤ p.refs.size + 6 := by
  obtain ⟨words, refs, index, wide⟩ := p
  refine ⟨rfl, ?_⟩
  show (ColdPool.pushIndex refs i).size ≤ _
  rw [pushIndex_eq, CodeBuf.pushBytes_size]
  unfold refBytes
  split <;> simp

theorem run_sizes (ir : PackedIrProg) (e cost : Nat) : ∀ (fuel : Nat) (p : ColdPool) (pc count : Nat),
    (ColdPool.appendRun.go ir e cost p pc count fuel).1.words.size ≤ p.words.size + 16 * fuel ∧
      (ColdPool.appendRun.go ir e cost p pc count fuel).1.refs.size ≤ p.refs.size + 6 * fuel := by
  intro fuel
  induction fuel with
  | zero => intro p pc count; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ fuel ih =>
    intro p pc count
    have stop : (p.pushRef 0).words.size ≤ p.words.size + 16 * (fuel + 1) ∧ (p.pushRef 0).refs.size ≤ p.refs.size + 6 * (fuel + 1) := by
      obtain ⟨h1, h2⟩ := pushRef_sizes p 0
      rw [h1]; omega
    have same : p.words.size ≤ p.words.size + 16 * (fuel + 1) ∧ p.refs.size ≤ p.refs.size + 6 * (fuel + 1) := by omega
    rw [ColdPool.appendRun.go]
    split
    · split
      · exact stop
      · exact same
    · simp only [inline]
      cases decodeColdIrSlot ir pc false with
      | error => exact same
      | ok r =>
        obtain ⟨stride, pair⟩ := r
        dsimp only
        split
        · split
          · exact stop
          · exact same
        · cases pair with
          | none => exact same
          | some t =>
            obtain ⟨w, lit⟩ := t
            obtain ⟨a1, a2⟩ := intern_sizes p w lit
            obtain ⟨b1, b2⟩ := pushRef_sizes (p.intern w lit).1 (p.intern w lit).2
            obtain ⟨c1, c2⟩ := ih ((p.intern w lit).1.pushRef (p.intern w lit).2) (pc + stride) (count + 1)
            rw [b1] at c1
            rw [a2] at b2
            exact ⟨Nat.le_trans c1 (by omega), Nat.le_trans c2 (by omega)⟩

/-! ## Phases -/

/-- `t` was reached from `s` by at most `c` bytes of code, and queues nothing. -/
structure Grown (c : Nat) (s t : EmitState) : Prop where
  cb     : t.cb.bytes.size ≤ s.cb.bytes.size + c
  load   : t.hasWinExtLoad = s.hasWinExtLoad
  store  : t.hasWinExtStore = s.hasWinExtStore
  descs  : t.faultDescs = s.faultDescs
  exits  : t.exitStubs = s.exitStubs
  faults : t.faultStubs = s.faultStubs
  shared : t.sharedStubs = s.sharedStubs

theorem Grown.refl (s : EmitState) : Grown 0 s s := ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Grown.trans {c k : Nat} {s t u : EmitState} (h1 : Grown c s t) (h2 : Grown k t u) : Grown (c + k) s u :=
  ⟨by have := h1.cb; have := h2.cb; omega, h2.load.trans h1.load, h2.store.trans h1.store, h2.descs.trans h1.descs,
    h2.exits.trans h1.exits, h2.faults.trans h1.faults, h2.shared.trans h1.shared⟩

theorem Grown.mono {c k : Nat} {s t : EmitState} (h : Grown c s t) (hk : c ≤ k) : Grown k s t :=
  { h with cb := Nat.le_trans h.cb (by omega) }

/-- One label and its code. -/
theorem grown_label (s : EmitState) (tid : UInt32) (f : CodeBuf → CodeBuf) {c : Nat} (h : Costs s.cb (f s.cb) c) :
    Grown c s ((s.markTargetHere tid).withCb f) ∧ ((s.markTargetHere tid).withCb f).coldRawPool = s.coldRawPool := by
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := label_facts s tid f
  obtain ⟨-, m2, m3, m4, -, -⟩ := mark_tasks s tid
  exact ⟨⟨by rw [h1]; exact h.le, h3, h4, h6, by rw [withCb_tasks, m3], by rw [withCb_tasks, m2], by rw [withCb_tasks, m4]⟩, h5⟩

theorem grown_code (s : EmitState) (f : CodeBuf → CodeBuf) {c : Nat} (h : Costs s.cb (f s.cb) c) : Grown c s (s.withCb f) :=
  ⟨by rw [withCb_cb]; exact h.le, by rw [withCb_tasks], by rw [withCb_tasks], by rw [withCb_tasks], by rw [withCb_tasks],
    by rw [withCb_tasks], by rw [withCb_tasks]⟩

/-- The two labels of an unpacking entry, and the code behind them. -/
theorem grown_unpack (s : EmitState) (t w : UInt32) (f : CodeBuf → CodeBuf) {c k : Nat} (h : Costs (unpackCode s.cb) (f (unpackCode s.cb)) c)
    (hk : c + 256 ≤ k) : Grown k s ((unpackColdArgs s t w).withCb f) := by
  have e : unpackColdArgs s t w = ((s.markTargetHere t).withCb unpackCode).markTargetHere w := rfl
  rw [e]
  have h1 := (grown_label s t unpackCode (c := 256) (by unfold unpackCode; exact Costs.mono inferInstance (by decide))).1
  have ec : ((s.markTargetHere t).withCb unpackCode).cb = unpackCode s.cb := by rw [withCb_cb, markTargetHere_cb]
  exact (h1.trans (grown_label _ w f (by rw [ec]; exact h)).1).mono (by omega)

theorem grown_mark (s : EmitState) (tid : UInt32) : Grown 0 s (s.markTargetHere tid) := by
  have h := (grown_label s tid id (Costs.refl _)).1
  rcases hm : s.markTargetHere tid with ⟨tk, b⟩
  rw [hm] at h; exact h

theorem grown_foldl {α : Type} (f : EmitState → α → EmitState) {c : Nat} (hf : ∀ s a, Grown c s (f s a) ∧ (f s a).coldRawPool = s.coldRawPool) :
    ∀ (l : List α) (s : EmitState), Grown (c * l.length) s (l.foldl f s) ∧ (l.foldl f s).coldRawPool = s.coldRawPool
  | [], s => ⟨.refl s, rfl⟩
  | a :: l, s => by
    obtain ⟨h1, h2⟩ := grown_foldl f hf l (f s a)
    obtain ⟨h3, h4⟩ := hf s a
    exact ⟨(h3.trans h1).mono (by rw [List.length_cons, Nat.mul_add]; omega), h2.trans h4⟩

/-! ## The descriptors -/

/-- A descriptor the emitter writes as one transfer: a pure block, or one whose words the pool takes. -/
def descOk (ir : PackedIrProg) (d : ColdOocBlockDesc) : Bool :=
  decide (d.blockMaxCu.toNat ≤ 1) || isPureFixedSlotOocBlock ir d.startPc.toNat d.endPc.toNat ||
    runTakes ir d.startPc.toNat d.endPc.toNat d.blockMaxCu.toNat

/-- The slots the descriptors run over, two more for each. -/
def descSpan (ds : Array ColdOocBlockDesc) : Nat → Nat
  | 0 => 0
  | j + 1 => descSpan ds j + (ds[j]!.endPc.toNat - ds[j]!.startPc.toNat + 2)

theorem desc_grown (ir : PackedIrProg) (info : MachPlan) (s : EmitState) (d : ColdOocBlockDesc) (tgt : UInt32) (h : descOk ir d = true) :
    Grown 96 s (emitX64ColdOocDesc ir info s d tgt) ∧
      (emitX64ColdOocDesc ir info s d tgt).coldRawPool.words.size ≤ s.coldRawPool.words.size + 16 * (d.endPc.toNat - d.startPc.toNat + 2) ∧
      (emitX64ColdOocDesc ir info s d tgt).coldRawPool.refs.size ≤ s.coldRawPool.refs.size + 6 * (d.endPc.toNat - d.startPc.toNat + 2) := by
  unfold emitX64ColdOocDesc
  dsimp only
  have gm := grown_mark s tgt
  have pm := (mark_tasks s tgt).2.2.2.2.2
  split
  · obtain ⟨g1, g2⟩ := grown_label s tgt (fun b => emitColdTransfer b d.startPc d.blockMaxCu s.targets.oocPureShared s.targets.oocPureWide)
      (costs_transfer _ _ _ _ _)
    refine ⟨g1.mono (by decide), ?_, ?_⟩ <;> rw [g2] <;> omega
  · rename_i hc
    have hok : runTakes ir d.startPc.toNat d.endPc.toNat d.blockMaxCu.toNat = true := by
      unfold descOk at h
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact absurd h hc
      · exact h
    rw [← pm]
    generalize s.markTargetHere tgt = m at gm
    rcases m with ⟨⟨T, o, fd, f, x, cd, ss, crp, wl, ws⟩, cb⟩
    have hok' := takes_any crp (runTakes_yes hok).2
    simp only [EmitState.appendColdRun, (runTakes_yes hok).1, EmitState.offerColdRun, appendAt_eq, hok', ↓reduceIte]
    obtain ⟨r1, r2⟩ := run_sizes ir d.endPc.toNat d.blockMaxCu.toNat (d.endPc.toNat - d.startPc.toNat + 1) crp d.startPc.toNat 0
    refine ⟨?_, ?_, ?_⟩
    · refine Grown.mono (c := 0 + 96) (k := 96) (gm.trans ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩) (by decide)
      have c1 : Costs cb (emitMov32ri cb rax crp.refs.size.toUInt32) _ := inferInstance
      have c2 := costs_transfer (emitMov32ri cb rax crp.refs.size.toUInt32) d.startPc d.blockMaxCu s.targets.coldOocStepShared s.targets.oocStepWide
      have := c1.le; have := c2.le
      show (emitColdTransfer _ _ _ _ _).bytes.size ≤ cb.bytes.size + 96
      omega
    · show (crp.appendRun ir _ _ _).1.words.size ≤ crp.words.size + _
      exact Nat.le_trans r1 (by omega)
    · show (crp.appendRun ir _ _ _).1.refs.size ≤ crp.refs.size + _
      exact Nat.le_trans r2 (by omega)

/-! ## The phases, from any state -/

section Phases
variable (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState)

theorem grown_exit (e : ExitStubTask) : Grown 64 st (exitNext ir inp e st) ∧ (exitNext ir inp e st).coldRawPool = st.coldRawPool :=
  grown_label st e.targetId _ (Costs.mono inferInstance (by decide))

theorem grown_fault (f : FaultStubTask) : Grown 64 st (faultNext ir inp f st) ∧ (faultNext ir inp f st).coldRawPool = st.coldRawPool :=
  grown_label st f.targetId _ (Costs.mono inferInstance (by decide))

theorem grown_overrun : Grown 256 st (overrunPhase ir inp st) := by
  unfold overrunPhase
  exact (grown_label st _ _ (Costs.mono inferInstance (by decide))).1

theorem grown_epilogue : Grown 1024 st (epiloguePhase ir inp st) := (grown_label st _ _ (costs_epilogue _)).1

theorem grown_faultShared : Grown 1024 st (faultSharedPhase ir inp st) := (grown_label st _ _ (costs_faultShared _ _)).1

theorem grown_oocPure : Grown 2048 st (oocPurePhase ir inp st) := grown_unpack st _ _ _ (costs_oocPure _ _) (by decide)

theorem grown_refresh : Grown 4096 st (refreshPhase ir inp st) := (grown_label st _ _ (costs_refresh _ _ _ _ _ _ _)).1

theorem grown_load : Grown 20480 st (loadPhase ir inp st) :=
  (grown_label st _ _ (.mk (Nat.le_trans (costs_translate _ _ _ _ _).le
    (by have := (costs_extFast false st.cb (frameOffCtx + 16)).le; omega)))).1

theorem grown_store : Grown 20480 st (storePhase ir inp st) :=
  (grown_label st _ _ (.mk (Nat.le_trans (costs_translate _ _ _ _ _).le
    (by have := (costs_extFast true st.cb (frameOffCtx + 16)).le; omega)))).1

theorem grown_runEntry : Grown 1024 st (runEntryPhase ir inp st) := by
  unfold runEntryPhase
  split
  · have h1 := grown_unpack st (drvTargets ir inp).coldOocStepShared (drvTargets ir inp).oocStepWide
      (fun b => emitX64ColdOocEntry b (drvTargets ir inp).coldStepCore) (costs_oocEntry _ _) (k := 512) (by decide)
    have h2 := (grown_label ((unpackColdArgs st (drvTargets ir inp).coldOocStepShared (drvTargets ir inp).oocStepWide).withCb
      fun b => emitX64ColdOocEntry b (drvTargets ir inp).coldStepCore) (drvTargets ir inp).coldDeoptStepShared
      (fun b => emitX64ColdDeoptEntry b (drvTargets ir inp).coldStepCore) (costs_deoptEntry _ _)).1
    exact (h1.trans h2).mono (by decide)
  · exact (Grown.refl _).mono (by decide)

/-- The depth-fault pad behind the shared stubs. -/
def padCode (epi : UInt32) (c : CodeBuf) : CodeBuf :=
  emitJmpFixup (emitMov32ri (emitAlu64ri32 c .add rsp 8) rax ExitCode.callDepthExceeded.toUInt32) epi

theorem grown_pad (b t : UInt32) : Grown 64 st ((st.markTargetHere t).withCb (padCode b)) ∧
    ((st.markTargetHere t).withCb (padCode b)).coldRawPool = st.coldRawPool :=
  grown_label st t _ (by unfold padCode; exact Costs.mono inferInstance (by decide))

/-- The stepper, in a program without indirect calls. -/
theorem core_grown (r : Bool) (hc : midConfig ir inp = none) : (corePhase ir inp r st).cb.bytes.size ≤ st.cb.bytes.size + 65536 ∧
    (corePhase ir inp r st).faultDescs = st.faultDescs := by
  unfold corePhase
  split
  · have hm := markTargetHere_cb st (drvTargets ir inp).coldStepCore
    have hd := (mark_tasks st (drvTargets ir inp).coldStepCore).2.2.2.2.1
    rw [hc]
    revert hm hd
    generalize st.markTargetHere (drvTargets ir inp).coldStepCore = m
    intro hm hd
    rcases m with ⟨⟨T, o, fd, f, x, cd, ss, crp, wl, ws⟩, cb⟩
    dsimp only at hm hd ⊢
    rw [← hm]
    exact ⟨(costs_core _ _ _ _ _ _ _ _).le, hd⟩
  · exact ⟨by omega, rfl⟩

/-! ### Stubs and resolvers -/

theorem grown_alloc (s : EmitState) : Grown 0 s s.allocTarget.1 ∧ s.allocTarget.1.coldRawPool = s.coldRawPool := by
  rcases s with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩
  exact ⟨⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem pooled {c k : Nat} {s t u : EmitState} (h1 : Grown c s t ∧ t.coldRawPool = s.coldRawPool)
    (h2 : Grown k t u ∧ u.coldRawPool = t.coldRawPool) : Grown (c + k) s u ∧ u.coldRawPool = s.coldRawPool :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem grown_codeP (s : EmitState) (f : CodeBuf → CodeBuf) {c : Nat} (h : Costs s.cb (f s.cb) c) :
    Grown c s (s.withCb f) ∧ (s.withCb f).coldRawPool = s.coldRawPool := ⟨grown_code s f h, by rw [withCb_tasks]⟩

local instance costs_jccRelax {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (cc : X64Cond) (id : UInt32) [h : Costs b₀ b n] :
    Costs b₀ (emitJccRelaxFixup b cc id) (n + 16) :=
  h.step (by unfold emitJccRelaxFixup; rw [emitRel32Fixup_size, u8_size, u8_size]; omega)

local instance costs_jmpRelax {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (id : UInt32) [h : Costs b₀ b n] :
    Costs b₀ (emitJmpRelaxFixup b id) (n + 16) :=
  h.step (by unfold emitJmpRelaxFixup; rw [emitRel32Fixup_size, u8_size]; omega)

local instance costs_add64rm {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (d base : X64Reg) (disp : Int32) [h : Costs b₀ b n] :
    Costs b₀ (emitAdd64rm b d base disp) (n + 16) :=
  h.step (by rcases b with ⟨bytes, pcs, fx⟩; unfold emitAdd64rm; byte_cost)

/-- The span subtraction is one to three steps. -/
theorem costs_chunks {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (span miss : UInt32) [h : Costs b₀ b n] :
    Costs b₀ (emitX64SubSpanChunks b (x64SpanSubChunks span) miss) (n + 96) := by
  have key : Costs b (emitX64SubSpanChunks b (x64SpanSubChunks span) miss) 96 := by
    unfold x64SpanSubChunks
    dsimp only
    split
    · simp only [emitX64SubSpanChunks]; exact Costs.mono inferInstance (by decide)
    · split <;> (simp only [emitX64SubSpanChunks]; exact Costs.mono inferInstance (by decide))
  exact .mk (by have := key.le; have := h.le; omega)

/-- The span addition is one to three steps. -/
theorem costs_addChunks {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (span : UInt32) [h : Costs b₀ b n] :
    Costs b₀ (emitX64AddSpanChunks b (x64SpanSubChunks span)) (n + 96) := by
  have key : Costs b (emitX64AddSpanChunks b (x64SpanSubChunks span)) 96 := by
    unfold x64SpanSubChunks
    dsimp only
    split
    · simp only [emitX64AddSpanChunks]; exact Costs.mono inferInstance (by decide)
    · split <;> (simp only [emitX64AddSpanChunks]; exact Costs.mono inferInstance (by decide))
  exact .mk (by have := key.le; have := h.le; omega)

attribute [local instance] costs_chunks costs_addChunks

theorem costs_calleeFrame (b : CodeBuf) (step : Int32) : Costs b (emitX64CalleeFrame 5 step b) 288 := by
  unfold emitX64CalleeFrame; simp only [heldRegs_at, List.foldl_cons, List.foldl_nil]; exact Costs.mono inferInstance (by decide)

theorem costs_lookup (b : CodeBuf) (r : X64Reg) (t : UInt32) : Costs b (lookupCallPc b r t) 256 := by
  unfold lookupCallPc; dsimp only; exact Costs.mono inferInstance (by decide)

theorem costs_targetCheck (b : CodeBuf) (ok : X64Cond) (t : UInt32) : Costs b (emitX64TargetCheck b ok t) 64 := by
  unfold emitX64TargetCheck; dsimp only; exact Costs.mono inferInstance (by decide)

theorem costs_callxStub (b : CodeBuf) (step maxD : Int32) (tv ns : UInt64) (t : FixedTargets) :
    Costs b (emitX64CallxStub b step maxD tv ns t) 1024 := by
  haveI : ∀ {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) [Costs b₀ b n], Costs b₀ (emitX64CalleeFrame 5 step b) (n + 288) := by
    intro b₀ n b h; exact h.step (costs_calleeFrame b step).le
  haveI : ∀ {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (r : X64Reg) (t : UInt32) [Costs b₀ b n], Costs b₀ (lookupCallPc b r t) (n + 256) := by
    intro b₀ n b r t h; exact h.step (costs_lookup b r t).le
  haveI : ∀ {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (ok : X64Cond) (t : UInt32) [Costs b₀ b n], Costs b₀ (emitX64TargetCheck b ok t) (n + 64) := by
    intro b₀ n b ok t h; exact h.step (costs_targetCheck b ok t).le
  unfold emitX64CallxStub; dsimp only; exact Costs.mono inferInstance (by decide)

/-- One shared stub, whatever it is for. -/
theorem grown_stub (key : SharedStub) (tid : UInt32) :
    Grown 1920 st (sharedNext key tid st) ∧ (sharedNext key tid st).coldRawPool = st.coldRawPool := by
  unfold sharedNext
  have hm : Grown 0 st (st.markTargetHere tid) ∧ (st.markTargetHere tid).coldRawPool = st.coldRawPool :=
    ⟨grown_mark st tid, (mark_tasks st tid).2.2.2.2.2⟩
  dsimp only
  generalize st.markTargetHere tid = s at hm
  cases key with
  | singleton wr span =>
    unfold emitSingleton
    dsimp only
    exact (pooled (pooled (pooled hm (grown_alloc s)) (grown_alloc s.allocTarget.1)) (pooled (grown_codeP _ _ (Costs.mono (m := 384) inferInstance (by decide)))
      (pooled (grown_label _ _ _ (Costs.mono (m := 1280) inferInstance (by decide)))
        (grown_label _ _ _ (Costs.mono (m := 256) inferInstance (by decide)))))).imp (fun h => h.mono (by decide)) id
  | window slot wr span =>
    unfold emitProbe
    dsimp only
    exact (pooled (pooled hm (grown_alloc s)) (pooled (grown_codeP _ _ (Costs.mono (m := 384) inferInstance (by decide)))
      (grown_label _ _ _ (Costs.mono (m := 1280) inferInstance (by decide))))).imp (fun h => h.mono (by decide)) id
  | mem k deepest =>
    exact (pooled hm (grown_codeP _ _
      ⟨X64MemCall.memCall_size_le s.cb k deepest s.targets.frameBias s.targets.winExtLoad s.targets.winExtStore
        (s.targets.directProFor k.callee.toNat)⟩)).imp (fun h => h.mono (by decide)) id
  | callx step maxD tv ns =>
    exact (pooled hm (grown_codeP _ _ (costs_callxStub s.cb step maxD tv ns s.targets))).imp (fun h => h.mono (by decide)) id

local instance sameSize_patchI32 {x y : ByteArray} (k : Nat) (v : Int32) [h : SameSize x y] : SameSize x (CodeBuf.patchI32LE y k v) :=
  ⟨by unfold CodeBuf.patchI32LE; rw [CodeBuf.patchU32LE_size]; exact h.eq⟩

theorem costs_resolve (wr : Bool) (b : CodeBuf) : Costs b (emitX64ResolveWindowExtHelper wr b) 4096 := by
  unfold emitX64ResolveWindowExtHelper
  cases wr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact Costs.mono inferInstance (by decide)

theorem grown_extLoad : Grown 24576 st (extLoadPhase ir inp st) := by
  unfold extLoadPhase
  split
  · have h1 := (costs_extFast false st.cb (frameOffCtx + 24)).le
    have h2 := (costs_resolve false (emitX64ExtFast false st.cb (frameOffCtx + 24))).le
    exact (grown_label st (drvTargets ir inp).winExtLoad (fun b => emitX64ResolveWindowExtHelper false (emitX64ExtFast false b (frameOffCtx + 24)))
      (c := 24576) ⟨Nat.le_trans h2 (by omega)⟩).1
  · exact (Grown.refl _).mono (by decide)

theorem grown_extStore : Grown 24576 st (extStorePhase ir inp st) := by
  unfold extStorePhase
  split
  · have h1 := (costs_extFast true st.cb (frameOffCtx + 24)).le
    have h2 := (costs_resolve true (emitX64ExtFast true st.cb (frameOffCtx + 24))).le
    exact (grown_label st (drvTargets ir inp).winExtStore (fun b => emitX64ResolveWindowExtHelper true (emitX64ExtFast true b (frameOffCtx + 24)))
      (c := 24576) ⟨Nat.le_trans h2 (by omega)⟩).1
  · exact (Grown.refl _).mono (by decide)

/-! ### Queued replays -/

/-- A replay the driver writes as one transfer: an ordinary slice the pool takes to its end, with no vector register to restore. -/
def taskOk (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) : Bool :=
  linearDeoptEnd ir t.startPc.toNat t.endPc.toNat == t.endPc.toNat && (runTakes ir t.startPc.toNat t.endPc.toNat 0 &&
    ((X64Xmm.hint (drvXmm ir inp) t.startPc.toNat).invalidate == 0 && (X64Xmm.hint (drvXmm ir inp) t.startPc.toNat).repair.isEmpty))

theorem deopt_grown (t : ColdDeoptTask) (h : taskOk ir inp t = true) :
    Grown 256 st (deoptNext ir inp t st) ∧
      (deoptNext ir inp t st).coldRawPool.words.size ≤ st.coldRawPool.words.size + 16 * (t.endPc.toNat - t.startPc.toNat + 1) ∧
      (deoptNext ir inp t st).coldRawPool.refs.size ≤ st.coldRawPool.refs.size + 6 * (t.endPc.toNat - t.startPc.toNat + 1) := by
  simp only [taskOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨h2, h3, h4, h5⟩ := h
  have hrep : ∀ s : EmitState, repairReplay s (X64Xmm.hint (drvXmm ir inp) t.startPc.toNat) = s := fun s => by
    unfold repairReplay clearWindows; rw [h4, h5]; rfl
  -- the label of the replay
  obtain ⟨m, g1, g2, em⟩ : ∃ m : EmitState, Grown 64 st m ∧ m.coldRawPool = st.coldRawPool ∧ st.markTargetHere t.targetId = m :=
    ⟨_, (grown_mark _ _).mono (by decide), (mark_tasks _ _).2.2.2.2.2, rfl⟩
  have eN : deoptNext ir inp t st = ((m.appendColdRun ir t.startPc.toNat t.endPc.toNat 0).1.withCb fun b =>
      emitColdTransfer (emitMov32ri b rax (m.appendColdRun ir t.startPc.toNat t.endPc.toNat 0).2.1) t.startPc
        (if t.blockMaxCu.toNat ≥ t.cuConsumedBefore.toNat then UInt32.ofNat (t.blockMaxCu.toNat - t.cuConsumedBefore.toNat) else 0)
        (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore true).withCb fun b => emitJmpRelaxFixup b t.rejoinTgt := by
    have hc : (m.appendColdRun ir t.startPc.toNat t.endPc.toNat 0).2.2 = true := by
      rcases m with ⟨⟨T, o, fd, f, x, cd, ss, crp, wl, ws⟩, cb⟩
      simp only [EmitState.appendColdRun, (runTakes_yes h3).1, ↓reduceIte]
      exact takes_any crp (runTakes_yes h3).2
    unfold deoptNext
    simp only [h2, hrep, ↓reduceIte, beq_self_eq_true, Id.run, em, hc]
    rfl
  rw [eN]
  clear eN em
  rw [← g2]
  unfold EmitState.appendColdRun
  rw [ite_eq_left (runTakes_yes h3).1]
  rcases m with ⟨⟨T, o, fd, f, x, cd, ss, crp, wl, ws⟩, cb⟩
  obtain ⟨r1, r2⟩ := run_sizes ir t.endPc.toNat 0 (t.endPc.toNat - t.startPc.toNat + 1) crp t.startPc.toNat 0
  refine ⟨?_, r1, r2⟩
  have hcall : ∀ (b : CodeBuf) (pc cu x y : UInt32), Costs b (emitColdTransfer b pc cu x y true) 64 := fun b pc cu x y => by
    unfold emitColdTransfer; simp only [↓reduceIte]; exact Costs.mono inferInstance (by decide)
  have k0 : Grown 0 (⟨⟨T, o, fd, f, x, cd, ss, crp, wl, ws⟩, cb⟩ : EmitState)
      ⟨⟨T, o, fd, f, x, cd, ss, (crp.appendRun ir t.startPc.toNat t.endPc.toNat 0).1, wl, ws⟩, cb⟩ := ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k1 : ∀ (s : EmitState) (r cu : UInt32), Grown 128 s (s.withCb fun b => emitColdTransfer (emitMov32ri b rax r) t.startPc cu
      (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore true) := fun s r cu => grown_code _ _ (.mk (by
    have c1 : Costs s.cb (emitMov32ri s.cb rax r) _ := inferInstance
    have := c1.le
    have := (hcall (emitMov32ri s.cb rax r) t.startPc cu (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore).le
    omega))
  have k2 : ∀ (s : EmitState), Grown 16 s (s.withCb fun b => emitJmpRelaxFixup b t.rejoinTgt) := fun s => grown_code _ _ inferInstance
  exact ((g1.trans k0).trans ((k1 _ _ _).trans (k2 _))).mono (by decide)

/-- The slots queued replays run over, one more for each. -/
def taskSpan : List ColdDeoptTask → Nat
  | [] => 0
  | t :: l => (t.endPc.toNat - t.startPc.toNat + 1) + taskSpan l

theorem deopts_grown : ∀ (l : List ColdDeoptTask) (s : EmitState), (l.all fun t => taskOk ir inp t) = true →
    Grown (256 * l.length) s (l.foldl (fun s t => deoptNext ir inp t s) s) ∧
      (l.foldl (fun s t => deoptNext ir inp t s) s).coldRawPool.words.size ≤ s.coldRawPool.words.size + 16 * taskSpan l ∧
      (l.foldl (fun s t => deoptNext ir inp t s) s).coldRawPool.refs.size ≤ s.coldRawPool.refs.size + 6 * taskSpan l
  | [], s, _ => ⟨.refl s, Nat.le_refl _, Nat.le_refl _⟩
  | t :: l, s, h => by
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨a1, a2, a3⟩ := deopt_grown ir inp s t h.1
    obtain ⟨b1, b2, b3⟩ := deopts_grown l (deoptNext ir inp t s) h.2
    rw [List.foldl_cons, List.length_cons, taskSpan, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    exact ⟨(a1.trans b1).mono (by omega), by omega, by omega⟩

end Phases

end Trjitt.Backend.X64ColdFits
