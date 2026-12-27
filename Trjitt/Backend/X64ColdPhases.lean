import Trjitt.Backend.X64ColdCost
import Trjitt.Backend.X64ColdTakes
import Trjitt.Backend.X64ExitLabels

/-!
# How much each cold phase appends

`Grown c s t`: at most `c` bytes of code, and nothing queued. `run_sizes` bounds what a run adds to the pool, `deopt_grown` what a queued
replay writes when the pool takes its slice, and the `grown_` lemmas the shared code, each from any state.
-/

namespace Trjitt.Backend.X64ColdFits

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk Trjitt.Backend.X64DriverTotal Trjitt.Backend.ColdOp
open Trjitt.Backend.X64ColdBroke (runTakes runTakes_yes takes_any)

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

/-! ## The phases, from any state -/

section Phases
variable (ir : PackedIrProg) (inp : X64Stream.Input) (st : EmitState)

theorem grown_exit (e : ExitStubTask) : Grown 64 st (exitNext ir inp e st) ∧ (exitNext ir inp e st).coldRawPool = st.coldRawPool :=
  grown_label st e.targetId _ (Costs.mono inferInstance (by decide))

theorem grown_fault (f : FaultStubTask) : Grown 64 st (faultNext ir inp f st) ∧ (faultNext ir inp f st).coldRawPool = st.coldRawPool :=
  grown_label st f.targetId _ (Costs.mono inferInstance (by decide))

private theorem costs_aligned {b body : CodeBuf} {o n k gap m c : Nat} (h : Costs b body m)
    (hn : 0 < n) (hc : m + gap + n ≤ c) : Costs b (alignCodeBuf body o n k gap) c := by
  have := alignCodeBuf_bound body o n k gap hn
  have := h.le
  constructor
  omega

theorem grown_overrun : Grown 256 st (overrunPhase ir inp st) := by
  let t := drvTargets ir inp
  let shift := runtimeShift st t inp.info.hasCallReg
  have body : Costs st.cb (emitOverrun st.cb ir.numSlots t) 128 := by
    unfold emitOverrun
    dsimp only
    exact Costs.mono inferInstance (by decide)
  have limit (g : Nat) : 128 + min 85 g + 32 ≤ 256 := by omega
  exact (grown_label st t.overrunStub
    (fun b => alignCodeBuf (emitOverrun b ir.numSlots t) shift.1 32 epilogueLead (min 85 shift.2))
    (costs_aligned body (by decide) (limit shift.2))).1

theorem grown_epilogue : Grown 1024 st (epiloguePhase ir inp st) := (grown_label st _ _ (costs_epilogue _)).1

theorem grown_faultShared : Grown 1024 st (faultSharedPhase ir inp st) := (grown_label st _ _ (costs_faultShared _ _ _)).1

theorem grown_tested : Grown 64 st (testedPhase ir inp st) :=
  (grown_label st _ _ (by unfold emitEpilogueTest; exact Costs.mono inferInstance (by decide))).1

theorem grown_oocPure : Grown 256 st (oocPurePhase ir inp st) := (grown_label st _ _ (costs_oocExit _)).1

private theorem grown_aligned (tid : UInt32) (f : CodeBuf → CodeBuf) (n k m c : Nat)
    (h : Costs st.cb (f st.cb) m) (hn : 0 < n) (hc : m + 0 + n ≤ c) :
    Grown c st ((st.markTargetHere tid).withCb fun b =>
      alignCodeBuf (f b) (runtimeOrigin st) n k 0) :=
  (grown_label st tid (fun b => alignCodeBuf (f b) (runtimeOrigin st) n k 0)
    (costs_aligned (o := runtimeOrigin st) (k := k) (gap := 0) h hn hc)).1

theorem grown_refresh : Grown 4096 st (refreshPhase ir inp st) :=
  grown_aligned st (drvTargets ir inp).refreshWinTables
    (fun b => emitRet (emitX64InitRegionTables ir.version inp.info.cfg b rdi
      frameOffRoWinTbl frameOffWrWinTbl rsi)) 16 0 4080 4096
    (costs_refresh ir.version inp.info.cfg st.cb rdi rsi frameOffRoWinTbl frameOffWrWinTbl)
    (by decide) (by decide)

private theorem grown_translate (tid : UInt32) (wr : Bool) (n k : Nat) (hn : 0 < n) (hn' : n ≤ 32) :
    Grown 20480 st ((st.markTargetHere tid).withCb fun b =>
      alignCodeBuf (emitX64TranslateHelper ir.version inp.info.cfg wr
        (emitX64ExtFast wr b (frameOffCtx + 16)) (some (drvTargets ir inp).refreshWinTables))
        (runtimeOrigin st) n k 0) := by
  let f := fun b => emitX64TranslateHelper ir.version inp.info.cfg wr
    (emitX64ExtFast wr b (frameOffCtx + 16)) (some (drvTargets ir inp).refreshWinTables)
  have h1 := costs_extFast wr st.cb (frameOffCtx + 16)
  have h2 := costs_translate ir.version inp.info.cfg wr
    (emitX64ExtFast wr st.cb (frameOffCtx + 16)) (some (drvTargets ir inp).refreshWinTables)
  have cost : Costs st.cb (f st.cb) 20448 :=
    h1.step (b' := f st.cb) (k := 16384) h2.le
  exact grown_aligned st tid f n k 20448 20480 cost hn (by omega)

theorem grown_load : Grown 20480 st (loadPhase ir inp st) :=
  grown_translate ir inp st (drvTargets ir inp).translateLoad false 16 0 (by decide) (by decide)

theorem grown_store : Grown 20480 st (storePhase ir inp st) :=
  grown_translate ir inp st (drvTargets ir inp).translateStore true
    (if inp.info.hasSyscalls then 32 else 1) 9 (by split <;> decide) (by split <;> decide)

theorem grown_runEntry : Grown 256 st (runEntryPhase ir inp st) := by
  unfold runEntryPhase
  split
  · exact (grown_label st _ _ (costs_deoptEntry _ _)).1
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

theorem costs_addChunks_opt {b₀ : CodeBuf} {n : Nat} (b : CodeBuf) (span : UInt32) [h : Costs b₀ b n] :
    Costs b₀ (emitX64AddSpanChunks b (if span == 1 then [] else x64SpanSubChunks span)) (n + 96) := by
  split
  · simp only [emitX64AddSpanChunks]; exact .mk (by have := h.le; omega)
  · exact costs_addChunks b span

attribute [local instance] costs_chunks costs_addChunks costs_addChunks_opt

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
  unfold emitX64CallxStub; dsimp only; split <;> exact Costs.mono inferInstance (by decide)

private theorem encodeMemRM_len_le6 (reg : Nat) (base : X64Reg) (disp : Int32) :
    (encodeMemRM reg base disp).length ≤ 6 := by
  unfold encodeMemRM
  have hle4 : (le32i disp).length = 4 := by simp [le32i, le32]
  dsimp only
  split
  · split
    · simp
    · simp
  · split
    · split <;> simp
    · split <;> simp [hle4]

open X64FundedMulti3 X64FundedMulti3.Native

private theorem guard_bound (q : Shape) (d : Int32) (n : Nat) :
    (guardsAt true q d n).length ≤ 64 := by
  have jcc (cc : X64Cond) (k : Nat) : (guardJcc cc k).length ≤ 6 := by
    unfold guardJcc; split
    · exact (by decide : 2 ≤ 6)
    · exact Nat.le_refl 6
  have ri (op : X64AluOp) (r : X64Reg) (v : Int32) : (alu64ri32 op r v).length ≤ 7 := by
    unfold alu64ri32; split
    · exact (by decide : 4 ≤ 7)
    · exact Nat.le_refl 7
  let ptr := if q.byReg then [] else
    mov64rm rax rsp 40 ++ alu64ri32 .add rax d ++ alu64rr .cmp rax rdi ++ guardJcc .ne n
  let dep := mov64rm rax rsp 48 ++ alu64ri32 .cmp rax 63 ++ guardJcc .ae (ptr.length+n)
  have hp : ptr.length ≤ 21 := by
    unfold ptr; split
    · exact Nat.zero_le _
    simp only [List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 5) (ri ..))
      (Nat.le_refl 3)) (jcc ..)
  have he : dep.length ≤ 15 := by
    simp only [dep, List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl 5) (Nat.le_refl 4)) (jcc ..)
  change (alu64ri32 .cmp r15 (Int32.ofInt q.bound) ++
    guardJcc .l (dep.length+ptr.length+n) ++ dep ++ ptr).length ≤ 64
  rw [List.length_append,List.length_append,List.length_append]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ri ..) (jcc ..)) he) hp) (by decide)

/-- Leave dynamic displacements symbolic. Count register instruction lengths
    before arithmetic, including the optional four moves to align inputs. -/
private theorem body_bound (q : Shape) (bias d : Int32) :
    (bodyBytes q bias d).length ≤ 192 := by
  have mr (r : X64Reg) (v : Int32) : (mov64mr rbp v r).length ≤ 8 := by
    simp only [mov64mr, List.length_append, List.length_cons, List.length_nil]
    have := encodeMemRM_len_le6 r.val rbp v
    omega
  have e1 := mr (if q.byReg then rsi else r8) (bias + Int32.ofInt (4096 + q.first.toInt))
  have e2 := mr rdi (bias + Int32.ofInt (4096 + q.second.toInt))
  have e3 := mr rax (bias + d)
  have e4 := mr rdx (bias + d + 8)
  have e5 := mr rcx (bias + 4088)
  have m (x y) : (mov64rr x y).length = 3 := rfl
  have a (op x y) : (alu64rr op x y).length = 3 := rfl
  have h (x y) : (imul64rr x y).length = 4 := rfl
  have u (x) : (adc64ri8 x 0).length = 4 := rfl
  have z (x) : (shift64imm .shr x 32).length = 4 := rfl
  have v : (mul64 r9).length = 3 := rfl
  have m0 : (mov32ri rcx 0).length = 5 := rfl
  have m1 : (mov32rr rax rsi).length = 2 := rfl
  have m2 : (mov32rr rbx r9).length = 3 := rfl
  have b : (alu64ri32 .sub r15 (Int32.ofInt q.bound)).length = 4 := by cases q <;> rfl
  have align : (if q.byReg then mov64rr r10 r9 ++ mov64rr r9 r8 ++ mov64rr r8 rsi ++ mov64rr rsi rdi
      else []).length ≤ 12 := by split <;> exact Nat.le_of_ble_eq_true rfl
  cases q
  case' ptr _ t => cases t
  case' regs _ w => cases w
  all_goals
    unfold bodyBytes
    dsimp only
    simp only [List.length_append, List.length_nil,m,a,h,u,z,v,m0,m1,m2,b]
    omega

private theorem stub_size (q : Shape) (bias d : Int32) :
    (stubBytes q bias d).length ≤ 512 := by
  unfold stubBytes
  dsimp only
  rw [List.length_append]
  refine Nat.le_trans (Nat.add_le_add (guard_bound ..) ?_) (by decide : 64 + (5 + 193) ≤ 512)
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.le_refl 5) (Nat.add_le_add (body_bound ..) (Nat.le_refl 1))

/-- One shared stub, whatever it is for. -/
theorem grown_stub (key : SharedStub) (tid : UInt32) :
    Grown 1920 st (sharedNext ir inp key tid st) ∧ (sharedNext ir inp key tid st).coldRawPool = st.coldRawPool := by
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
  | multi3 f q d =>
    let bs := X64FundedMulti3.Native.stubBytes q (Int32.ofInt s.targets.frameBias) d
    have hb : Costs s.cb (emitX64List s.cb bs) 512 := by
      constructor
      rw [emitX64List_bytes,CodeBuf.pushBytes_size,List.length_map]
      exact Nat.add_le_add_left (stub_size ..) _
    have hj := @costs_jmpFixup s.cb 512 (emitX64List s.cb bs) (s.targets.directProFor f.toNat) hb
    exact (pooled hm (grown_codeP _ _ hj)).imp (fun h => h.mono (by decide)) id
  | div64 f d =>
    let bs := X64FundedWide.shared s.targets.div64 s.targets.frameBias f.toNat d
    have hb : Costs s.cb (emitX64List s.cb bs) 1800 := by
      constructor
      rw [emitX64List_bytes, CodeBuf.pushBytes_size, List.length_map]
      exact Nat.add_le_add_left (X64FundedWide.shared_size ..) _
    have hj := @costs_jmpFixup s.cb 1800 (emitX64List s.cb bs) (s.targets.directProFor f.toNat) hb
    exact (pooled hm (grown_codeP _ _ hj)).imp (fun h => h.mono (by decide)) id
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

/-- A task the driver writes as one transfer: a second look at the meter, or the replay of an ordinary slice the pool takes to its end, with
    no vector register to restore. -/
def taskOk (ir : PackedIrProg) (inp : X64Stream.Input) (t : ColdDeoptTask) : Bool :=
  t.look.isSome || (linearDeoptEnd ir t.startPc.toNat t.endPc.toNat == t.endPc.toNat && (runTakes ir t.startPc.toNat t.endPc.toNat 0 &&
    ((X64Xmm.hint (drvXmm ir inp) t.startPc.toNat).invalidate == 0 && (X64Xmm.hint (drvXmm ir inp) t.startPc.toNat).repair.isEmpty)))

theorem deopt_grown (t : ColdDeoptTask) (h : taskOk ir inp t = true) :
    Grown 256 st (deoptNext ir inp t st) ∧
      (deoptNext ir inp t st).coldRawPool.words.size ≤ st.coldRawPool.words.size + 16 * (t.endPc.toNat - t.startPc.toNat + 1) ∧
      (deoptNext ir inp t st).coldRawPool.refs.size ≤ st.coldRawPool.refs.size + 6 * (t.endPc.toNat - t.startPc.toNat + 1) := by
  cases hk : t.look with
  | some mark =>
    have e : deoptNext ir inp t st = (st.markTargetHere t.targetId).withCb fun b =>
        emitJmpRelaxFixup (emitJccRelaxFixup (emitAlu64ri32 b .cmp x64Cu mark) .l (drvTargets ir inp).oocPureShared) t.rejoinTgt := by
      unfold deoptNext; simp only [hk]; rfl
    obtain ⟨g1, g2⟩ := grown_label st t.targetId (fun b =>
        emitJmpRelaxFixup (emitJccRelaxFixup (emitAlu64ri32 b .cmp x64Cu mark) .l (drvTargets ir inp).oocPureShared) t.rejoinTgt)
      (c := 256) (Costs.mono inferInstance (by decide))
    rw [e, g2]
    exact ⟨g1, by omega, by omega⟩
  | none =>
  simp only [taskOk, hk, Option.isSome_none, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨h2, h3, h4, h5⟩ := h
  have hrep : ∀ s : EmitState, repairReplay s (X64Xmm.hint (drvXmm ir inp) t.startPc.toNat) = s := fun s => by
    unfold repairReplay clearWindows; rw [h4, h5]; rfl
  -- the label of the replay
  obtain ⟨m, g1, g2, em⟩ : ∃ m : EmitState, Grown 64 st m ∧ m.coldRawPool = st.coldRawPool ∧ st.markTargetHere t.targetId = m :=
    ⟨_, (grown_mark _ _).mono (by decide), (mark_tasks _ _).2.2.2.2.2, rfl⟩
  have eN : deoptNext ir inp t st = ((m.appendColdRun ir t.startPc.toNat t.endPc.toNat 0).1.withCb fun b =>
      emitDeoptTransfer (emitMov32ri b rax (m.appendColdRun ir t.startPc.toNat t.endPc.toNat 0).2.1) t.startPc
        (t.paid - t.cuConsumedBefore.toNat)
        (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore).withCb fun b => emitJmpRelaxFixup b t.rejoinTgt := by
    have hc : (m.appendColdRun ir t.startPc.toNat t.endPc.toNat 0).2.2 = true := by
      rcases m with ⟨⟨T, o, fd, f, x, cd, ss, crp, wl, ws⟩, cb⟩
      simp only [EmitState.appendColdRun, (runTakes_yes h3).1, ↓reduceIte]
      exact takes_any crp (runTakes_yes h3).2
    unfold deoptNext
    simp only [hk, h2, hrep, ↓reduceIte, beq_self_eq_true, Id.run, em, hc]
    rfl
  rw [eN]
  clear eN em
  rw [← g2]
  unfold EmitState.appendColdRun
  rw [ite_eq_left (runTakes_yes h3).1]
  rcases m with ⟨⟨T, o, fd, f, x, cd, ss, crp, wl, ws⟩, cb⟩
  obtain ⟨r1, r2⟩ := run_sizes ir t.endPc.toNat 0 (t.endPc.toNat - t.startPc.toNat + 1) crp t.startPc.toNat 0
  refine ⟨?_, r1, r2⟩
  have k0 : Grown 0 (⟨⟨T, o, fd, f, x, cd, ss, crp, wl, ws⟩, cb⟩ : EmitState)
      ⟨⟨T, o, fd, f, x, cd, ss, (crp.appendRun ir t.startPc.toNat t.endPc.toNat 0).1, wl, ws⟩, cb⟩ := ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have k1 : ∀ (s : EmitState) (r : UInt32) (cu : Int), Grown 128 s (s.withCb fun b => emitDeoptTransfer (emitMov32ri b rax r) t.startPc cu
      (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore) := fun s r cu => grown_code _ _ (.mk (by
    have c1 : Costs s.cb (emitMov32ri s.cb rax r) _ := inferInstance
    have := c1.le
    have := (costs_deoptTransfer (emitMov32ri s.cb rax r) t.startPc cu (drvTargets ir inp).coldDeoptStepShared (drvTargets ir inp).coldStepCore).le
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
