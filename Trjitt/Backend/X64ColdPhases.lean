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
open Trjitt.Backend.X64ColdBroke (coldTakes takes_any)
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
    coldTakes ir d.startPc.toNat d.endPc.toNat d.blockMaxCu.toNat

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
    have hok : coldTakes ir d.startPc.toNat d.endPc.toNat d.blockMaxCu.toNat = true := by
      unfold descOk at h
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact absurd h hc
      · exact h
    rw [← pm]
    generalize s.markTargetHere tgt = m at gm
    rcases m with ⟨⟨T, o, fd, f, x, cd, ss, crp, wl, ws⟩, cb⟩
    have hok' := takes_any crp hok
    simp only [EmitState.appendColdRun, appendAt_eq, hok', ↓reduceIte]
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

end Phases

end Trjitt.Backend.X64ColdFits
