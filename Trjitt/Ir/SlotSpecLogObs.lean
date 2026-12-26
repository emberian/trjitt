-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.SlotSpecBehind
import Trjitt.SbpfEncode

/-!
# Replaying the messages of a skipped prefix

The VM state does not contain the log. Observe successful `sol_log_` calls at dispatch,
including the empty message. Other calls, such as `sol_log_data` and CPI, may
emit host-defined messages. The free monoid of messages retains order and boundaries.
`LogStream.encode` is the length-prefixed format that `skippedCalls` gives the host.
-/

namespace Trjitt.Ir.SlotSpecialize

open Trjitt.Sbpf Trjitt.SvmSyscalls Trjitt.Backend Trjitt.Ir.SlotSpec

abbrev LogStream := List ByteArray

namespace LogStream

def encode : LogStream → ByteArray
  | [] => ByteArray.empty
  | b :: bs => le32Bytes b.size.toUInt32 ++ b ++ encode bs

theorem encode_append (xs ys : LogStream) : encode (xs ++ ys) = encode xs ++ encode ys := by
  induction xs with
  | nil => simp [encode]
  | cons b bs ih => simp only [List.cons_append, encode, ih, ByteArray.append_assoc]

/-- Replay length-prefixed lines in order. A short header or payload is an error. -/
def replay (buf : ByteArray) : Option LogStream :=
  if buf.size = 0 then some []
  else if buf.size < 4 then none
  else
    let n := (readU32LE (buf.extract 0 4) 0).toNat
    if 4 + n > buf.size then none
    else (replay (buf.extract (4 + n) buf.size)).map ((buf.extract 4 (4 + n)) :: ·)
termination_by buf.size
decreasing_by rw [ByteArray.size_extract]; omega

/-- The host accepts at most 2048 bytes. Even the looser 32-bit bound ensures
    that no individual length wraps in the wire format. -/
theorem replay_encode (xs : LogStream) (h : (encode xs).size < 2 ^ 32) :
    replay (encode xs) = some xs := by
  induction xs with
  | nil => rw [encode, replay]; rfl
  | cons b bs ih =>
    have len : (encode (b :: bs)).size = 4 + b.size + (encode bs).size := by
      rw [encode, ByteArray.size_append, ByteArray.size_append, le32Bytes_size]
    rw [len] at h
    have header : (encode (b :: bs)).extract 0 4 = le32Bytes b.size.toUInt32 := by
      rw [encode, ByteArray.append_assoc, ByteArray.extract_append_eq_left (by rfl)]
    have get : readU32LE (le32Bytes b.size.toUInt32) 0 = b.size.toUInt32 :=
      u32_le_roundtrip b.size.toUInt32
    have payload : (encode (b :: bs)).extract 4 (4 + b.size) = b := by
      rw [encode, ByteArray.append_assoc, ByteArray.extract_append_size_add' (i := 0) (k := 4) (by rfl)]
      exact ByteArray.extract_append_eq_left rfl
    have tail : (encode (b :: bs)).extract (4 + b.size) (encode (b :: bs)).size = encode bs := by
      rw [encode, ByteArray.extract_append_eq_right (by rw [ByteArray.size_append, le32Bytes_size])
        ByteArray.size_append]
    have h32 : b.size.toUInt32.toNat = b.size := UInt32.toNat_ofNat_of_lt (show b.size < 2 ^ 32 by omega)
    rw [replay, ite_eq_right (by omega), ite_eq_right (by omega), header, get, h32]
    dsimp only
    rw [ite_eq_right (by omega), payload, tail, ih (by omega)]
    rfl

/-- Additional host messages, such as binary logs or messages from invoked programs.
    Only `sol_log_` has a replay record, so other skippable calls must be silent.
    Calls outside `sysSkip` may emit any stream, including on a halt. -/
structure Other where
  emit : UInt32 → VmState → StepOutcome → LogStream
  silent : ∀ {c h t T S x}, h ≠ SYS_SOL_LOG → sysSkip c h t T S = some x →
    ∀ v o, emit h v o = []

/-- Observe just the plain text lines. -/
def plain : Other := ⟨fun _ _ _ => [], fun _ _ _ _ => rfl⟩

/-- The handler's ordinary result and the messages it emits. A failed `sol_log_` emits nothing. -/
def logged (other : Other) (c : SyscallCfg) (sys : SyscallHandler) (h : UInt32) (s : VmState) : StepOutcome × LogStream :=
  let o := sys h s
  (o, if h = SYS_SOL_LOG then
    match o with
    | .cont _ => (readGuestSlice c.vm s.mem (s.getReg 1) (s.getReg 2)).toList
    | .halt .. => []
  else other.emit h s o)

/-- The argument supplied by `stepOpView` already reflects the debit and the return pc. -/
def atOp (other : Other) (c : SyscallCfg) (sys : SyscallHandler) (v : VmState) : IrOpView → LogStream
  | .callSyscall h => (logged other c sys h { v with pc := v.pc + 1, cu := v.cu - 1 }).2
  | _ => []

/-- Where `stepPackedIr` dispatches to a handler, including a cold landing in raw text. -/
def step (other : Other) (c : SyscallCfg) (P : PackedIrProg) (sys : SyscallHandler) (s : PackedIrState) : LogStream :=
  if s.vm.cu ≤ 0 then []
  else if s.vm.pc ≥ P.numSlots then []
  else if s.coldMidBlock && !P.isLeader s.vm.pc then
    if P.getSlot s.vm.pc == .empty then []
    else match DirectEntries.decoded P s.vm.pc with
      | .ok i => atOp other c sys s.vm (.ofInsn i)
      | .error _ => []
  else atOp other c sys s.vm (P.getSlot s.vm.pc)

/-- Writer semantics over the actual packed steps. Spans have the same fuel and
    short-execution rules as `PackedSemantics.runState`. -/
def run (other : Other) (c : SyscallCfg) (P : PackedIrProg) (sys : SyscallHandler) : Nat → PackedIrState → StepOutcome × LogStream
  | 0, s => (.halt .outOfCompute s.vm, [])
  | f + 1, s =>
    let tail : StepOutcome × LogStream := match packedSemantics.step P (fun h v => (logged other c sys h v).1) s with
      | .halt code v => (.halt code v, [])
      | .cont t => run other c P sys f t
      | .contSpan k t short =>
        if k ≤ f then run other c P sys (f - k) t else (.halt .outOfCompute (short (f + 1)), [])
      | .haltSpan k code v short =>
        if k ≤ f then (.halt code v, []) else (.halt .outOfCompute (short (f + 1)), [])
    (tail.1, step other c P sys s ++ tail.2)
termination_by f _ => f
decreasing_by all_goals omega

variable {other : Other} {c : SyscallCfg} {P : PackedIrProg} {sys : SyscallHandler}

theorem run_fst (other : Other) (c : SyscallCfg) (P : PackedIrProg) (sys : SyscallHandler) (f : Nat) (s : PackedIrState) :
    (run other c P sys f s).1 = packedSemantics.runState P sys f s := by
  induction f using Nat.strongRecOn generalizing s with
  | ind f ih =>
    cases f with
    | zero => simp only [run, PackedSemantics.runState]
    | succ f =>
      rw [run, PackedSemantics.runState, show (fun h v => (logged other c sys h v).1) = sys from rfl]
      cases packedSemantics.step P sys s with
      | halt _ _ => rfl
      | cont t => exact ih f (by omega) t
      | contSpan k t short =>
        dsimp only
        split
        · exact ih _ (by omega) t
        · rfl
      | haltSpan _ _ _ _ => dsimp only; split <;> rfl

/-- Full observation, with the VM result unchanged. -/
def runFuel (other : Other) (c : SyscallCfg) (P : PackedIrProg) (sys : SyscallHandler) (f : Nat) (v : VmState) :=
  run other c P sys f { vm := v }

theorem runFuel_fst (other : Other) (c : SyscallCfg) (P : PackedIrProg) (sys : SyscallHandler) (f : Nat) (v : VmState) :
    (runFuel other c P sys f v).1 = packedSemantics.runFuel P sys f v := run_fst other c P sys f _

private theorem run_cont {s t : PackedIrState} (h : stepPackedIr P sys s = .cont t) (f : Nat) :
    (run other c P sys (f + 1) s).2 = step other c P sys s ++ (run other c P sys f t).2 := by
  rw [run, show packedSemantics.step P (fun h v => (logged other c sys h v).1) s = .cont t from h]

/-- A step simulation that also preserves emission preserves the ordered log. -/
private theorem lockstep {Q : PackedIrProg} (R : PackedIrState → PackedIrState → Prop)
    (hs : ∀ s t, R s t → step other c P sys s = step other c Q sys t ∧
      StepOutcomeRel R (stepPackedIr P sys s) (stepPackedIr Q sys t))
    (f : Nat) (s t : PackedIrState) (hr : R s t) :
    (run other c P sys f s).2 = (run other c Q sys f t).2 := by
  induction f using Nat.strongRecOn generalizing s t with
  | ind f ih =>
    cases f with
    | zero => simp only [run]
    | succ f =>
      obtain ⟨he, ho⟩ := hs s t hr
      rw [run, run, he, show (fun h v => (logged other c sys h v).1) = sys from rfl]
      simp only [packedSemantics]
      cases ha : stepPackedIr P sys s <;> cases hb : stepPackedIr Q sys t <;>
        rw [ha, hb] at ho
      case cont.cont =>
        dsimp only
        rw [ih f (Nat.lt_succ_self f) _ _ ho]
      case contSpan.contSpan =>
        obtain ⟨rfl, hr', _⟩ := ho
        dsimp only
        split
        · rw [ih _ (by omega) _ _ hr']
        · rfl
      case haltSpan.haltSpan =>
        obtain ⟨rfl, _, _, _⟩ := ho
        dsimp only
        split <;> rfl
      all_goals exact False.elim ho

/-! ## Changing landing points -/

/-- At a canonical slot even a cold landing dispatches the packed instruction. -/
private theorem canonical (other : Other) (c : SyscallCfg) (sys : SyscallHandler) (s : PackedIrState)
    (hcu : ¬ s.vm.cu ≤ 0) (hlt : s.vm.pc < P.numSlots)
    (hag : DirectEntries.agrees P s.vm.pc = true) :
    step other c P sys s = atOp other c sys s.vm (P.getSlot s.vm.pc) ∧
    ∃ (u : PackedIrState) (cold : Bool), u.vm = s.vm ∧
      stepPackedIr P sys s = stepOpView P sys (P.getSlot s.vm.pc) u cold := by
  unfold DirectEntries.agrees at hag
  simp only [step, stepPackedIr, hcu, Nat.not_le.mpr hlt, ↓reduceIte, DirectEntries.decoded] at *
  by_cases hc : (s.coldMidBlock && !P.isLeader s.vm.pc) = true
  · simp only [hc, ↓reduceIte]
    cases he : P.getSlot s.vm.pc == .empty with
    | true =>
      have hem : P.getSlot s.vm.pc = .empty := by
        cases eq : P.getSlot s.vm.pc <;> rw [eq] at he <;> first | rfl | cases he
      rw [hem]
      exact ⟨rfl, s, true, rfl, rfl⟩
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hag ⊢
      split at hag
      · rename_i i hd
        rw [hd, of_decide_eq_true hag]
        exact ⟨rfl, s, true, rfl, rfl⟩
      · cases hag
  · simp only [hc, ↓reduceIte]
    exact ⟨rfl, { s with coldMidBlock := false }, false, rfl, rfl⟩

private theorem landings (other : Other) (c : SyscallCfg) (P : PackedIrProg) (L : BitSet) (sys : SyscallHandler)
    (hag : ∀ i, i < P.numSlots → DirectEntries.agrees P i = true) (f : Nat) (st : VmState) :
    (runFuel other c (withLandings P L) sys f st).2 = (runFuel other c P sys f st).2 := by
  refine lockstep (fun s t => s.vm = t.vm) ?_ f _ _ rfl
  intro s t he
  by_cases hc : s.vm.cu ≤ 0
  · simp only [step, stepPackedIr, ← he, hc, ↓reduceIte]
    exact ⟨trivial, rfl, rfl⟩
  by_cases hl : s.vm.pc < P.numSlots
  · have ha := hag s.vm.pc hl
    obtain ⟨ls, u, a, hu, hs⟩ := canonical other (P := withLandings P L) c sys s hc hl ha
    obtain ⟨lt, v, b, hv, ht⟩ := canonical other (P := P) c sys t (he ▸ hc) (he ▸ hl) (he ▸ ha)
    rw [ls, lt, hs, ht, ← he]
    refine ⟨rfl, ?_⟩
    have huv : u.vm = v.vm := hu.trans (he.trans hv.symm)
    change StepOutcomeRel _ (stepOpView (withLandings P L) sys (P.getSlot s.vm.pc) u a) _
    unfold DirectEntries.agrees at ha
    split at ha
    · rename_i hem
      have hemp : P.getSlot s.vm.pc = .empty := by
        cases eq : P.getSlot s.vm.pc <;> rw [eq] at hem <;> first | rfl | cases hem
      rw [hemp]; simp only [stepOpView, huv]; exact ⟨rfl, rfl⟩
    split at ha
    · rename_i i _
      rw [of_decide_eq_true ha]
      cases i <;> simp only [stepOpView, IrOpView.ofInsn, IrOpView.slotSpan, huv, withLandings,
        show ∀ k, ({ P with leaders := L }).getSlot k = P.getSlot k from fun _ => rfl]
      all_goals repeat' first | split | exact rfl | exact ⟨rfl, rfl⟩
    · cases ha
  · simp only [step, stepPackedIr, ← he, hc, show (withLandings P L).numSlots = P.numSlots from rfl,
      Nat.le_of_not_gt hl, ↓reduceIte]
    exact ⟨trivial, rfl, rfl⟩

/-! ## The certified suffix -/

private theorem opAgrees_log (other : Other) {B R : PackedIrProg} {t : VmState} {T : Marks}
    (h : opAgrees B R t T = true) (c : SyscallCfg) (sys : SyscallHandler) (s : VmState) :
    atOp other c sys s (R.getSlot t.pc) = atOp other c sys s (B.getSlot t.pc) := by
  unfold opAgrees at h
  split at h
  · rename_i he
    rw [he]
  split at h
  all_goals first | cases h | (rename_i hb hr; rw [hb, hr]; rfl)

private theorem inv_log {M : SysModel} {obs : SysObs} {B R : PackedIrProg}
    {C : CallTable M.stops B} {S : BitSet} {V : PrefixState → Prop} {init s : PackedIrState}
    (hc : Certified M.stops B R S) (hV : ∀ v, V v → PreHead M obs B R C S V v.t v.T)
    (h : Inv M obs B R C S V sys init s) :
    step other c R sys s = step other c B sys s := by
  simp only [step, h.warm, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hc.hdr.numSlots_eq]
  split
  · rfl
  split
  · rfl
  rename_i hn
  have hlt := Nat.lt_of_not_ge hn
  have kept (hs : S.test s.vm.pc = true) : atOp other c sys s.vm (R.getSlot s.vm.pc) =
      atOp other c sys s.vm (B.getSlot s.vm.pc) := by rw [hc.same _ hlt hs]
  have pre {t T} (hp : Pre M obs B R C S V t T) (hr : PrefixRel T s.vm t) :
      atOp other c sys s.vm (R.getSlot s.vm.pc) = atOp other c sys s.vm (B.getSlot s.vm.pc) := by
    obtain ⟨u, U, head, rel⟩ := hp.head hV hr
    cases head with
    | leaf hin _ => exact kept (inS_test (by rw [rel.pc]; exact hin) hlt)
    | step _ _ _ ha _ _ _ => rw [rel.pc]; exact opAgrees_log other ha _ _ _
    | stop _ _ he _ | call _ _ _ _ he _ _ _ _ | trap _ he _ | fork _ _ he _ _ _ => rw [rel.pc, he]
  rcases h.phase with ⟨_, _, hp, hr⟩ | ⟨hin, _⟩ | ⟨_, _, hp, through⟩
  · exact pre hp hr
  · exact kept (inS_test hin hlt)
  · cases through with
    | here _ hr => exact pre hp hr.1
    | step _ _ hs _ => exact kept hs

private theorem certified_log (other : Other) (c : SyscallCfg) (M : SysModel) (P : PackedIrProg)
    (L : BitSet) (ns : ByteArray) (S : BitSet) (u : SysUse) (C : CallTable M.stops (withLandings P L))
    (hs : certifyStatic M.stops (withLandings P L) ns S = true)
    {lim : PrefixLimits} {t : VmState} {T : Marks}
    (hp : certPrefix M (u.obs P.cfg) (withLandings P L) { withLandings P L with slots := ns } C S lim t T = true)
    (hM : M.Sound sys) (hsys : SyscallPcWf sys) {st : VmState} (hm : PrefixRel T st t)
    (hland : noKeptCallx P S = true ∨ CallsLand P L sys st) (f : Nat) :
    (runFuel other c { withLandings P L with slots := ns } sys f st).2 = (runFuel other c P sys f st).2 := by
  have hc := certifyStatic_sound M.stops (withLandings P L) ns S hs
  obtain ⟨V, hpre, hV⟩ := certPrefix_pre M _ (withLandings P L) _ C S lim t T hp
  have hk : KeptCallsLand (withLandings P L) S sys { vm := st } := by
    rcases hland with hfree | hl
    · exact keptCallsLand_of_none (B := withLandings P L)
        (fun pc hpc hS r => noKeptCallx_spec P S hfree pc hpc hS r) sys _
    · exact fun n vm hr hlt _ r hop hlo hhi => hl n vm hr hlt r hop hlo hhi
  refine Eq.trans ?_ (landings other c P L sys (fun i hi => certifyStatic_agrees M.stops (withLandings P L) ns S hs i hi) f st)
  refine lockstep (fun s t => s = t ∧ Inv M (u.obs P.cfg) (withLandings P L)
    { withLandings P L with slots := ns } C S V sys { vm := st } t) ?_ f _ _ ⟨rfl, Inv.init hpre hm⟩
  intro s t h
  obtain ⟨rfl, hi⟩ := h
  exact ⟨inv_log hc hV hi, certified_step M _ _ _ C S V hV hc sys hM hsys _ hk s hi⟩

/-! ## The skipped calls -/

private theorem template_mem {T : Marks} {m t : GuestMem} (h : MemRel T m t) : MemRel T t t := by
  have self {mk : ByteArray} {r q : MemRegion} (hr : RegionRel mk r q) : RegionRel mk q q :=
    ⟨rfl, rfl, rfl, hr.mkSize, fun _ _ _ => rfl⟩
  exact ⟨self h.stack, self h.input, self h.heap, rfl, rfl, h.mkExt, fun i hi => self (h.ext i hi)⟩

variable {allow : UInt32 → Bool} {M : SysModel} {I : ByteArray} {st : VmState}

private theorem record_step {s u : PackedIrState} {a b : Trail} (h : On I st s a)
    (hk : skipStep c allow M P a = some b) (hs : stepPackedIr P sys s = .cont u)
    (out : ByteArray × Nat) :
    (recordSkippedCall c P a out).1 = out.1 ++ encode (step other c P sys s) ∧
      (allow SYS_SOL_LOG = false → step other c P sys s = []) := by
  have hc : ¬ s.vm.cu ≤ 0 := by
    intro hcu
    rw [stepPackedIr_cu_le_zero _ _ _ hcu] at hs
    cases hs
  have hl : s.vm.pc < P.numSlots := by
    apply Nat.lt_of_not_ge
    intro hge
    simp only [stepPackedIr, hc, hge, ↓reduceIte] at hs
    cases hs
  rw [step_warm _ _ _ hc hl h.warm, h.rel.pc] at hs
  simp only [step, hc, Nat.not_le.mpr hl, h.warm, Bool.false_and, Bool.false_eq_true, ↓reduceIte, recordSkippedCall]
  rw [h.rel.pc]
  obtain ⟨t, T, S, k⟩ := a
  have hlt : t.pc < P.numSlots := h.rel.pc ▸ hl
  dsimp only at hs ⊢
  simp only [skipStep, hlt, ↓reduceIte] at hk
  split at hk
  · rename_i hash hop
    rw [hop] at hs
    split at hk
    rotate_left
    · cases hk
    rename_i hal
    by_cases hh : hash = SYS_SOL_LOG
    · subst hash
      split at hk
      · cases hk
      rename_i n S' hskip
      change skipLog c { t with pc := t.pc + 1 } T S = some (n, S') at hskip
      unfold skipLog at hskip
      split at hskip
      rotate_left
      · cases hskip
      rename_i hr
      split at hskip
      rotate_left
      · cases hskip
      rename_i msg hm
      have ha : readGuestSlice c.vm s.vm.mem (s.vm.getReg 1) (s.vm.getReg 2) = some msg := by
        rw [show s.vm.getReg 1 = t.getReg 1 from h.rel.regs.vals 1 hr.1,
          show s.vm.getReg 2 = t.getReg 2 from h.rel.regs.vals 2 hr.2]
        exact readKnown_sound h.rel.mem hm
      have ht : readGuestSlice c.vm t.mem (t.getReg 1) (t.getReg 2) = some msg :=
        readKnown_sound (template_mem h.rel.mem) hm
      simp only [stepOpView, IrOpView.slotSpan] at hs
      split at hs
      · rename_i v hv
        simp only [hop, atOp, logged, hv, ht, ↓reduceIte, Option.getD_some, Option.toList_some,
          hal, Bool.true_eq_false, false_implies, and_true]
        change _ = out.1 ++ encode (readGuestSlice c.vm s.vm.mem (s.vm.getReg 1) (s.vm.getReg 2)).toList
        rw [ha]
        simp [encode, ByteArray.append_assoc]
      · cases hs
    · split at hk
      · cases hk
      rename_i n S' hskip
      simp [hop, atOp, logged, hh, other.silent hh hskip, encode]
  · rename_i hn
    cases he : P.getSlot t.pc <;> first | exact (hn _ he).elim | simp [atOp, encode]

/-- A successful skip decomposes the run at precisely the debit boundary.
    Its actual messages serialize to the host buffer, for every initial accumulator. -/
private theorem skip_log (other : Other) (hM : M.Sound sys) (hX : Exact c allow sys) {n : Nat} {a b : Trail}
    {s : PackedIrState} (h : skipRun c allow M P n a = some b) (hs : On I st s a)
    (hb : (b.k : Int) ≤ st.cu.toInt) :
    ∃ u, On I st u b ∧
      (∀ f, packedSemantics.runState P sys (n + f) s = packedSemantics.runState P sys f u) ∧
      (∀ f, (run other c P sys (n + f) s).2 = (run other c P sys n s).2 ++ (run other c P sys f u).2) ∧
      (∀ out, (skippedCalls c allow M P n a out).1 = out.1 ++ encode (run other c P sys n s).2) ∧
      (allow SYS_SOL_LOG = false → (run other c P sys n s).2 = []) := by
  induction n generalizing a s with
  | zero =>
    cases h
    exact ⟨s, hs, fun _ => by rw [Nat.zero_add], fun _ => by simp [run], fun _ => by
      simp [skippedCalls, run, encode], fun _ => by simp [run]⟩
  | succ n ih =>
    obtain ⟨a', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, hv'⟩ := skipStep_run hM hX hs h1 (by have := skipRun_k n a' b h2; omega)
    obtain ⟨u, hu, hrun, hlog, hrec, hquiet⟩ := ih h2 hv'
    refine ⟨u, hu, fun f => ?_, fun f => ?_, fun out => ?_, fun hno => ?_⟩
    · rw [Nat.succ_add, runState_succ_cont _ _ _ _ _ hv, hrun]
    · rw [Nat.succ_add, run_cont hv, hlog, run_cont hv, List.append_assoc]
    · rw [skippedCalls, h1]
      dsimp only
      rw [hrec, (record_step (other := other) hs h1 hv out).1, run_cont hv, encode_append, ByteArray.append_assoc]
    · rw [run_cont hv, (record_step (other := other) hs h1 hv (ByteArray.empty, 0)).2 hno, hquiet hno]
      rfl

/-- The two walks meet at the same state. Only the first walk may emit messages. -/
private theorem reentry_log (other : Other) {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {P R : PackedIrProg} {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys)
    {t u : VmState} {T : Marks} {n m : Nat} {a b : Trail} (ha : skipRun c allow M P n ⟨t, T, .start t T, 0⟩ = some a)
    (hb : skipRun c (fun _ => false) M R m ⟨u, T.onlyInput u, .start u T, 0⟩ = some b) (hab : agree a b = true) (hle : b.k ≤ a.k) (hf : t.frames.size = 0) (huf : u.frames = #[]) (hur : u.regs.size = 11)
    (hui : u.mem.input = t.mem.input) (hro : u.mem.rodata = t.mem.rodata) (hue : u.mem.extRegions = t.mem.extRegions) {st : VmState} (hm : PrefixRel T st t) (hcu : (a.k : Int) ≤ st.cu.toInt) {cu : Int64} (hd : cu.toInt = st.cu.toInt - (a.k - b.k : Nat)) :
    (skippedCalls c allow M P n ⟨t, T, .start t T, 0⟩ (ByteArray.empty, 0)).1 =
      encode (runFuel other c P sys n st).2 ∧
    ∃ s : VmState, PrefixRel a.T s a.t ∧
      (∀ f, packedSemantics.runFuel P sys (n + f) st = packedSemantics.runFuel P sys f s) ∧
      (∀ f, (runFuel other c P sys (n + f) st).2 = (runFuel other c P sys n st).2 ++ (runFuel other c P sys f s).2) ∧
      ∀ f, (runFuel other c R sys (m + f) (reentryState st u cu)).2 = (runFuel other c R sys f s).2 := by
  have h1 : On (srcBytes st.mem) st { vm := st } ⟨t, T, .start t T, 0⟩ :=
    ⟨hm, .startAll hm.mem (by rw [hm.frames.size]; exact hf), rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hdd : (reentryState st u cu).cu.toInt = st.cu.toInt - (a.k - b.k : Nat) := hd
  obtain ⟨s1, o1, r1, l1, rec1, _⟩ := skip_log other hM hX ha h1 hcu
  have hrel : PrefixRel (T.onlyInput u) (reentryState st u cu) u := by
    refine ⟨rfl, ⟨by rw [huf]; rfl, by rw [huf]; rfl, fun i hi => by rw [huf] at hi; exact absurd hi (Nat.not_lt_zero _)⟩, ⟨rfl, by rw [hur]; decide, by change 11 ≤ 16; decide, fun _ _ => rfl⟩,
      ⟨⟨rfl, rfl, rfl, Array.size_replicate, fun _ _ _ => rfl⟩, by rw [hui]; exact hm.mem.input,
       ⟨rfl, rfl, rfl, Array.size_replicate, fun _ _ _ => rfl⟩, hm.mem.rodata.trans hro.symm,
       by show st.mem.extRegions.size = u.mem.extRegions.size; rw [hue]; exact hm.mem.extSize,
       by show T.ext.size = u.mem.extRegions.size; rw [hue]; exact hm.mem.mkExt,
       fun idx hidx => by show RegionRel (T.ext[idx]!) (st.mem.extRegions[idx]!) (u.mem.extRegions[idx]!); rw [hue] at hidx ⊢; exact hm.mem.ext idx hidx⟩⟩
  have hsrcEq : srcBytes (reentryState st u cu).mem = srcBytes st.mem := srcBytes_congr rfl rfl
  have hstEq : Prov.start u (T.onlyInput u) = Prov.start u T := rfl
  have h2 : On (srcBytes st.mem) (reentryState st u cu) { vm := reentryState st u cu } ⟨u, T.onlyInput u, .start u T, 0⟩ :=
    ⟨hrel, hstEq ▸ hsrcEq ▸ Copy.startAll hrel.mem (s := reentryState st u cu) rfl, rfl, rfl, rfl, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx : Exact c (fun _ => false) sys := fun _ _ _ h => by cases h
  obtain ⟨s2, o2, _, l2, _, quiet⟩ := skip_log other hM hx hb h2 (by rw [hdd]; omega)
  have e := agree_sound hab o1 o2 rfl (by rw [hdd]; omega) rfl rfl rfl rfl rfl
  subst e
  have es : s2 = { vm := s2.vm } := by
    have a1 := o2.win0; have a2 := o2.win1; have a3 := o2.warm
    obtain ⟨v, w0, w1, w⟩ := s2
    simp only at a1 a2 a3; subst a1 a2 a3; rfl
  rw [es] at r1 l1 l2
  refine ⟨?_, s2.vm, o1.rel, r1, l1, ?_⟩
  · rw [rec1, ByteArray.empty_append]; rfl
  · intro f
    rw [quiet rfl] at l2
    exact l2 f

/-- The actual byte buffer produced for replay by the host ABI. -/
def buffer (c : SyscallCfg) (allow : UInt32 → Bool) (M : SysModel) (env : SlotEnv)
    (P : PackedIrProg) (n : Nat) : ByteArray :=
  (skippedCalls c allow M (openBase P) n
    ⟨env.template, env.marks, .start env.template env.marks, 0⟩ (ByteArray.empty, 0)).1

private theorem certifyBehind_log (other : Other) {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {env : SlotEnv} {P : PackedIrProg} {F : Finder (asProg P)} {n m : Nat} {a b : SlotSpec.Trail} {u : VmState} {L : BitSet}
    {ns : ByteArray} {S : BitSet} {use : SysUse} (ha : skipRun c allow M (openBase P) n ⟨env.template, env.marks, .start env.template env.marks, 0⟩ = some a)
    (h : certifyBehind c allow M env P F n m a u L ns S use = some b) (hui : u.mem.input = env.template.mem.input) (hro : u.mem.rodata = env.template.mem.rodata)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys) (hsys : SyscallPcWf sys) {st : VmState} (hm : env.Matches st) (hcu : (a.k : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - (a.k - b.k : Nat))
    (hland : noKeptCallx P S = true ∨ ∀ s, (∀ f, packedSemantics.runFuel (openBase P) sys (n + f) st = packedSemantics.runFuel (openBase P) sys f s) →
      CallsLand { P with entryPc := u.pc } L sys s) (f : Nat) :
    buffer c allow M env P n = encode (runFuel other c P sys n st).2 ∧
    (runFuel other c P sys (n + f) st).2 = (runFuel other c P sys n st).2 ++
      (runFuel other c { withLandings { P with entryPc := u.pc } L with slots := ns } sys
        (m + f) (reentryState st u cu)).2 := by
  unfold certifyBehind at h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  rename_i hg
  obtain ⟨g1, g2, g3, g4⟩ := hg
  split at h
  · cases h
  rename_i b' hb
  split at h
  rotate_left
  · cases h
  rename_i hk
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨k1, k2⟩, k3⟩ := hk
  obtain ⟨hr, s, hs, r1, l1, l2⟩ := reentry_log other hM hX ha hb k1 k2 g1 (Array.eq_empty_of_size_eq_zero g2) g3 hui hro (memRegionsEq_sound g4) hm hcu hd
  simp only [certifyAll, Bool.and_eq_true] at k3
  obtain ⟨⟨c1, _⟩, c3⟩ := k3
  have hag : ∀ i, i < P.numSlots → DirectEntries.agrees P i = true := fun i hi => certifyStatic_agrees M.stops _ ns S c1 i hi
  have hl : ∀ f v, (runFuel other c (openBase P) sys f v).2 = (runFuel other c P sys f v).2 :=
    landings other c P (everywhere P.numSlots) sys hag
  have he := certified_log other c M { P with entryPc := u.pc } L ns S use _ c1 c3 hM hsys hs
    (hland.imp id fun H => H s r1) f
  have entry : (runFuel other c { P with entryPc := u.pc } sys f s).2 = (runFuel other c P sys f s).2 :=
    lockstep Eq (fun _ _ h => by subst h; exact ⟨rfl, stepOutcomeRel_eq_refl _⟩) f _ _ rfl
  rw [← hl n st, ← hl (n + f) st, l1, l2, he, entry, hl f s]
  exact ⟨hr, rfl⟩

#trjitt_verify_axioms runFuel_fst
#trjitt_verify_axioms encode_append

end LogStream

open LogStream (buffer encode)

/-- The actual recorded buffer encodes the skipped messages. At every remaining fuel,
    prepending those messages to the residual run recovers the original list, including
    message boundaries and repetitions. -/
theorem specializeBehind_log (other : LogStream.Other) {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {env : SlotEnv} {P : PackedIrProg} {r : Behind} (h : specializeBehind c allow M env P = some r)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys) (hsys : SyscallPcWf sys) {st : VmState} (hm : env.Matches st) (hcu : (r.needs : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - r.debit)
    (hland : r.spec.callxFree = true ∨ ∀ s, (∀ f, packedSemantics.runFuel (openBase P) sys (r.steps + f) st = packedSemantics.runFuel (openBase P) sys f s) →
      CallsLand { P with entryPc := r.state.pc } r.spec.prog.leaders sys s) (f : Nat) :
    buffer c allow M env P r.steps = encode (LogStream.runFuel other c P sys r.steps st).2 ∧
    (LogStream.runFuel other c P sys (r.steps + f) st).2 =
      (LogStream.runFuel other c P sys r.steps st).2 ++
        (LogStream.runFuel other c r.spec.prog sys (r.extra + f) (reentryState st r.state cu)).2 := by
  obtain ⟨n, -, h⟩ := List.exists_of_findSome?_eq_some h
  unfold behindAt at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, h⟩ := h
  split at h
  · cases h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨pl, -, ⟨p, entry⟩, -, h⟩ := h
  split at h
  · cases h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨b, hb, h⟩ := h
  cases h
  exact LogStream.certifyBehind_log other ha hb rfl rfl hM hX hsys hm hcu hd hland f

#trjitt_verify_axioms specializeBehind_log

/-- On the wire, replay is concatenation, including when the remaining fuel is zero. -/
theorem specializeBehind_log_bytes (other : LogStream.Other) {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {env : SlotEnv} {P : PackedIrProg} {r : Behind} (h : specializeBehind c allow M env P = some r)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys) (hsys : SyscallPcWf sys) {st : VmState} (hm : env.Matches st) (hcu : (r.needs : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - r.debit)
    (hland : r.spec.callxFree = true ∨ ∀ s, (∀ f, packedSemantics.runFuel (openBase P) sys (r.steps + f) st = packedSemantics.runFuel (openBase P) sys f s) →
      CallsLand { P with entryPc := r.state.pc } r.spec.prog.leaders sys s) (f : Nat) :
    buffer c allow M env P r.steps ++
      encode (LogStream.runFuel other c r.spec.prog sys (r.extra + f) (reentryState st r.state cu)).2 =
    encode (LogStream.runFuel other c P sys (r.steps + f) st).2 := by
  obtain ⟨hr, hs⟩ := specializeBehind_log other h hM hX hsys hm hcu hd hland f
  rw [hr, hs, LogStream.encode_append]

/-- **End-to-end replay.** Decode the host buffer, then append the messages from
    running the residual, including its entry instructions. This is the complete
    original stream under the same conditions as `specializeBehind_sound` and
    a bound on the size of the accepted buffer. -/
theorem specializeBehind_replay (other : LogStream.Other) {c : SyscallCfg} {allow : UInt32 → Bool} {M : SysModel} {env : SlotEnv} {P : PackedIrProg} {r : Behind} (h : specializeBehind c allow M env P = some r)
    {sys : SyscallHandler} (hM : M.Sound sys) (hX : Exact c allow sys) (hsys : SyscallPcWf sys) {st : VmState} (hm : env.Matches st) (hcu : (r.needs : Int) ≤ st.cu.toInt)
    {cu : Int64} (hd : cu.toInt = st.cu.toInt - r.debit)
    (hland : r.spec.callxFree = true ∨ ∀ s, (∀ f, packedSemantics.runFuel (openBase P) sys (r.steps + f) st = packedSemantics.runFuel (openBase P) sys f s) →
      CallsLand { P with entryPc := r.state.pc } r.spec.prog.leaders sys s) (f : Nat)
    (hfit : (buffer c allow M env P r.steps).size < 2 ^ 32) :
    (LogStream.replay (buffer c allow M env P r.steps)).map
      (· ++ (LogStream.runFuel other c r.spec.prog sys (r.extra + f) (reentryState st r.state cu)).2) =
      some (LogStream.runFuel other c P sys (r.steps + f) st).2 := by
  obtain ⟨hr, hs⟩ := specializeBehind_log other h hM hX hsys hm hcu hd hland f
  rw [hr] at hfit ⊢
  rw [LogStream.replay_encode _ hfit, hs]
  rfl

#trjitt_verify_axioms LogStream.replay_encode
#trjitt_verify_axioms specializeBehind_log_bytes
#trjitt_verify_axioms specializeBehind_replay

end Trjitt.Ir.SlotSpecialize
