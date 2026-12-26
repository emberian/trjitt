import Trjitt.Backend.Arm64RelocFooter
import Trjitt.Backend.Arm64Relocation

/-!
# No branch of an ARM64 image under 1 MiB is truncated

`relocOk_of_code_small`: `relocOk` holds for the code and the target table of the driver whenever the code stays below 1 MiB. A site and its
target both stand behind the prologue, which leaves the 32 words of slack at either end of the reach of a conditional branch. A `TBZ` reaches
32 KiB; the driver emits it only where its estimate of the blocks between says so, and `near_ok` says that the estimate holds.
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.Arm64Relocation

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 8192

/-! ## The pool is made of whole half words -/

/-- Dictionary words are 8 bytes, references 2 or 6. -/
def Even (p : ColdOp.ColdPool) : Prop := p.words.size % 8 = 0 ∧ p.refs.size % 2 = 0

theorem even_intern {p : ColdOp.ColdPool} (h : Even p) (w : UInt64) (lit : Option UInt64) : Even (p.intern w lit).1 := by
  obtain ⟨words, refs, index, wide⟩ := p
  have pw : ∀ (b : ByteArray) (v : UInt64), (ColdOp.pushU64LE b v).size = b.size + 8 := fun b v => by
    rw [ColdOp.pushU64LE_eq, CodeBuf.pushBytes_size, ColdOp.word8_length]
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  cases lit <;> simp only [ColdOp.ColdPool.intern] <;> split <;> refine ⟨?_, h2⟩ <;> dsimp only <;> (try simp only [pw]) <;> omega

theorem even_pushRef {p : ColdOp.ColdPool} (h : Even p) (i : UInt32) : Even (p.pushRef i) := by
  obtain ⟨words, refs, index, wide⟩ := p
  refine ⟨h.1, ?_⟩
  show (ColdOp.ColdPool.pushIndex refs i).size % 2 = 0
  have : refs.size % 2 = 0 := h.2
  unfold ColdOp.ColdPool.pushIndex
  split <;> simp only [ByteArray.size_push] <;> omega

theorem even_go (ir : PackedIrProg) (endPc maxCu : Nat) : ∀ (fuel : Nat) (p : ColdOp.ColdPool) (pc count : Nat), Even p →
    Even (ColdOp.ColdPool.appendRun.go ir endPc maxCu p pc count fuel).1 := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ h => h
  | succ fuel ih =>
    intro p pc count h
    rw [ColdOp.ColdPool.appendRun.go]
    split
    · split
      · exact even_pushRef h 0
      · exact h
    · simp only [inline]
      cases ColdOp.decodeColdIrSlot ir pc false with
      | error => exact h
      | ok r =>
        obtain ⟨stride, pair⟩ := r
        dsimp only
        split
        · split
          · exact even_pushRef h 0
          · exact h
        · cases pair with
          | none => exact h
          | some t => exact ih _ _ _ (even_pushRef (even_intern h t.1 t.2) _)

theorem even_midGo (ir : PackedIrProg) (count : Nat) (mid : Nat → Bool) (empty : UInt32) (isEmpty : Nat → Bool) (buckets : UInt64) :
    ∀ (fuel pc : Nat) (p : ColdOp.ColdPool) (offs : Array UInt32) (memo : ByteArray), Even p →
      Even (ColdOp.ColdPool.addMidEntriesBy.go ir count mid empty isEmpty buckets pc fuel p offs memo).1 := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ h => h
  | succ fuel ih =>
    intro pc p offs memo h
    rw [ColdOp.ColdPool.addMidEntriesBy.go]
    dsimp only
    split
    · exact h
    · split
      · split
        · exact ih _ _ _ _ h
        · split
          · exact ih _ _ _ _ h
          · simp only [inline]
            exact ih _ _ _ _ (even_intern h _ _)
      · exact ih _ _ _ _ h

theorem even_appendAt {p : ColdOp.ColdPool} (h : Even p) (ir : PackedIrProg) (sp ep c : Nat) : Even (p.appendAt ir sp ep c).1 := by
  rw [ColdOp.appendAt_eq]
  exact even_go _ _ _ _ _ _ _ h

theorem even_chainOoc (ir : PackedIrProg) (e : EmitEnv) (h next last : UInt32) (stop : Nat) : ∀ (fuel pc : Nat) (t : ChainSt), Even t.pool → Even (chainOoc ir e h next last stop fuel pc t).pool
  | 0, _, _, hp => hp
  | fuel + 1, pc, t, hp => by
    unfold chainOoc
    dsimp only
    split
    · split
      · exact hp
      split
      · exact hp
      · split
        · exact even_chainOoc ir e h next last stop fuel _ _ (even_appendAt hp _ _ _ _)
        · exact even_chainOoc ir e h next last stop fuel _ _ hp
    · exact hp

theorem even_chainReplay (ir : PackedIrProg) (e : EmitEnv) (h r : UInt32) (stop : Nat) : ∀ (fuel pc owed : Nat) (t : ChainSt), Even t.pool → Even (chainReplay ir e h r stop fuel pc owed t).pool
  | 0, _, _, _, hp => hp
  | fuel + 1, pc, owed, t, hp => by
    unfold chainReplay
    dsimp only
    split
    · split
      · exact hp
      split
      · exact even_chainReplay ir e h r stop fuel _ _ _ (even_appendAt hp _ _ _ _)
      · exact even_chainReplay ir e h r stop fuel _ _ _ hp
    · exact hp

theorem even_addMid {p : ColdOp.ColdPool} (h : Even p) (ir : PackedIrProg) (count : Nat) (mid : Nat → Bool) : Even (p.addMidEntriesBy ir count mid).1 := by
  unfold ColdOp.ColdPool.addMidEntriesBy
  exact even_midGo _ _ _ _ _ _ _ _ _ _ _ (even_intern h _ _)

section Phases
variable {ir : PackedIrProg} {plan : MachPlan}

theorem even_fold {α : Type} {g : ColdSt → α → ColdSt} (h : ∀ s x, Even s.pool → Even (g s x).pool) (l : List α) : ∀ s, Even s.pool → Even (l.foldl g s).pool := by
  induction l with
  | nil => exact fun _ h => h
  | cons x l ih => exact fun s hs => ih _ (h s x hs)

theorem even_cold : Even (cold ir plan).pool := by
  unfold cold
  rw [← Array.foldl_toList]
  refine even_fold (fun s x hs => ?_) _ _ ?_
  · have a1 : Even (behindFaults ir plan s x).pool := even_fold (g := faultStep ir plan x.islandId) (fun _ _ h => h) _ (footer ir plan s x) hs
    have a2 : Even (behindOoc ir plan s x).pool := even_fold (fun s x hs => by
      unfold oocNext
      dsimp only
      split
      · exact hs
      split
      · exact hs
      have hq : Even (if X64ColdMacro.replays ir x.2.startPc.toNat x.2.endPc.toNat then s.pool.appendAt ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat else (s.pool, 0, false)).1 := by
        split
        · exact even_appendAt hs _ _ _ _
        · exact hs
      generalize (if X64ColdMacro.replays ir x.2.startPc.toNat x.2.endPc.toNat then s.pool.appendAt ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat else (s.pool, 0, false)) = q at hq ⊢
      split
      · exact hq
      · exact even_chainOoc _ _ _ _ _ _ _ _ _ hq) _ _ a1
    have a3 : Even (behindMisses ir plan s x).pool := even_fold (g := missNext plan) (fun _ _ h => h) _ (behindOoc ir plan s x) a2
    have a4 : Even (behindDeopts ir plan s x).pool := even_fold (fun s x hs => by
      unfold deoptNext
      exact even_chainReplay _ _ _ _ _ _ _ _ _ hs) _ (behindMisses ir plan s x) a3
    rw [islandNext_eq]
    exact even_fold (g := memCallNext ir plan) (fun _ _ h => h) _ (behindDeopts ir plan s x) a4
  · show Even (ColdOp.ColdPool.init ir.numSlots)
    exact ⟨(ColdOp.dict_init ir.numSlots).align, rfl⟩

theorem even_mid : Even (midPool ir plan (cold ir plan).pool).1 := by
  unfold midPool
  split
  · exact even_addMid even_cold _ _ _
  · exact even_cold

/-! ## The tail -/

variable {C B : UInt32 → Prop} {Q : Fixup → Prop} {x p : Cur}

/-- Room for the fixed ids. -/
abbrev Big (plan : MachPlan) (p : Cur) : Prop := plan.blocks.size + 29 ≤ p.2.size

theorem run_put (r : Run C B Q x p) {id : UInt32} {f : CodeBuf → CodeBuf} (hid : id.toNat < p.2.size) (e : Em (fun u => C u ∨ (B u ∨ u = id)) No p.2.size p.1 (f p.1)) :
    Run C (fun u => B u ∨ u = id) Q x (put id f p) :=
  ((Run.bind (b := p.1) (o := p.2) id (r.weak (fun _ h => h.1) (fun _ h => .inl h)) hid).emit e (by rw [set_size]; exact Nat.le_refl _) (fun _ _ _ h => h.elim))

/-- Raw bytes. -/
theorem Run.bytes {b b' : CodeBuf} {o : Array UInt32} (r : Run C B Q x (b, o)) (h : Rise b b') (hf : b'.fixups = b.fixups) : Run C B Q x (b', o) where
  buf := r.buf.trans h
  tab := r.tab
  off hs ha hp i := by
    have := r.off ⟨Nat.lt_of_le_of_lt h.le hs.1, hs.2⟩ ha hp i
    exact ⟨this.1.imp id (fun h' => ⟨h'.1, Nat.le_trans h'.2.1 h.le, h'.2.2⟩), this.2⟩
  fix hs ha hp f hf' := by
    dsimp only at hf'
    rw [hf] at hf'
    exact (r.fix ⟨Nat.lt_of_le_of_lt h.le hs.1, hs.2⟩ ha hp f hf').imp id (fun h' => ⟨h'.1, h'.2.1, Nat.le_trans h'.2.2.1 h.le, h'.2.2.2⟩)
  bnd hs := r.bnd ⟨Nat.lt_of_le_of_lt h.le hs.1, hs.2⟩

attribute [local irreducible] fid

/-- One piece of the tail. -/
def Tail (plan : MachPlan) (B : UInt32 → Prop) (Q : Fixup → Prop) (p q : Cur) : Prop := Big plan p → Big plan q ∧ Run (Fx plan) B Q p q

theorem Tail.refl (p : Cur) : Tail plan No Q p p := fun h => ⟨h, .refl _⟩

theorem Tail.trans {B' : UInt32 → Prop} {q r : Cur} (h1 : Tail plan B Q p q) (h2 : Tail plan B' Q q r) : Tail plan (fun u => B' u ∨ B u) Q p r := fun h =>
  ⟨(h2 (h1 h).1).1, (h1 h).2.trans (h2 (h1 h).1).2⟩

theorem Tail.weak {B' : UInt32 → Prop} {q : Cur} (h : Tail plan B Q p q) (hB : ∀ u, B' u → B u) : Tail plan B' Q p q := fun hb => ⟨(h hb).1, (h hb).2.weak hB (fun _ h => h)⟩

theorem Tail.put {q : Cur} (hB : plan.blocks.size + 29 < 2 ^ 32) (h : Tail plan B Q p q) {k : UInt32} (hk : k.toNat < 29) {f : CodeBuf → CodeBuf}
    (e : Big plan q → Em (Fx plan) No q.2.size q.1 (f q.1)) : Tail plan (fun u => B u ∨ u = fid plan k) Q p (Arm64Driver.put (fid plan k) f q) := fun hb => by
  obtain ⟨h1, h2⟩ := h hb
  exact ⟨by show _ ≤ (Array.set! _ _ _).size; rw [set_size]; exact h1, run_put h2 (fid_lt hB hk h1) ((e h1).mono (fun _ _ h => .inl h) (fun _ h => h) (Nat.le_refl _))⟩

section
variable (hB : plan.blocks.size + 29 < 2 ^ 32)
include hB

theorem fid_jmp {q : Cur} (h : Big plan q) (k : UInt32) (hk : k.toNat < 29) : Jmp (Fx plan) q.2.size (fid plan k) := ⟨fid_lt hB hk h⟩

theorem tail_epilogues (p : Cur) : Tail plan (fun u => ∃ k ∈ ([1, 2, 3, 4, 5, 7] : List UInt32), u = fid plan k) Q p (epilogues ir plan p) := by
  have ep : ∀ (q : Cur) (c : ExitCode), Big plan q → Em (Fx plan) No q.2.size q.1 (emitEpEntry (fid plan 14) q.1 c) := fun q c h => by
    haveI := fid_jmp hB h 14 (by decide)
    infer_instance
  unfold epilogues
  dsimp only
  refine Tail.weak (Tail.put hB (Tail.put hB (Tail.put hB (Tail.put hB (Tail.put hB (Tail.put hB (Tail.put hB (Tail.put hB (Tail.put hB (.refl p)
    (by decide) (ep _ _)) (by decide) (ep _ _)) (by decide) (ep _ _)) (by decide) (ep _ _)) (by decide) (ep _ _)) (by decide) (ep _ _)) (by decide) (fun h => ?_)) (by decide) (fun h => ?_))
    (by decide) (fun h => ?_)) (fun u ⟨k, hk, e⟩ => ?_)
  · haveI := fid_jmp hB h 14 (by decide)
    haveI : Cnd (Fx plan) _ (fid plan 1) := { toJmp := fid_jmp hB h 1 (by decide), ok := .inr ⟨1, by decide, rfl⟩ }
    infer_instance
  · haveI := fid_jmp hB h 14 (by decide)
    infer_instance
  · infer_instance
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e]

theorem tail_helpers (p : Cur) : Tail plan (fun u => ∃ k ∈ ([1, 2, 3, 4, 5, 7] : List UInt32), u = fid plan k) Q p (helpers ir plan p) := by
  unfold helpers
  have h1 : ∀ q : Cur, Tail plan No Q q (loadHelper plan q) := fun q => (Tail.put hB (.refl q) (by decide) (fun _ => inferInstance)).weak (fun _ h => h.elim)
  have h2 : ∀ q : Cur, Tail plan No Q q (storeHelper plan q) := fun q => (Tail.put hB (.refl q) (by decide) (fun _ => inferInstance)).weak (fun _ h => h.elim)
  have h3 : ∀ q : Cur, Tail plan No Q q (syscallHelper plan q) := fun q => by
    unfold syscallHelper
    split
    · exact (Tail.put hB (.refl q) (by decide) (fun _ => inferInstance)).weak (fun _ h => h.elim)
    · exact .refl _
  have h4 : ∀ q : Cur, Tail plan No Q q (returnHelper plan q) := fun q => by
    unfold returnHelper
    split
    · exact (Tail.put hB (.refl q) (by decide) (fun _ => inferInstance)).weak (fun _ h => h.elim)
    · exact .refl _
  exact ((((tail_epilogues hB p).trans (h1 _)).trans (h2 _)).trans (h3 _)).trans (h4 _) |>.weak (fun _ h => .inr (.inr (.inr (.inr h))))

/-- A table behind its dispatcher. -/
theorem tail_table {n : UInt32} (q : Cur) (k1 k2 : UInt32) (h1 : k1.toNat < 29) (h2 : k2.toNat < 29) (t : ByteArray) (ht : t.size % 4 = 0) {f : CodeBuf → CodeBuf}
    (hf : Big plan q → Em (Fx plan) No q.2.size q.1 (f q.1)) :
    Tail plan No Q q (if n > 0 then put (fid plan k2) (·.emitByteArray t) (put (fid plan k1) f q) else q) := by
  split
  · exact (Tail.put hB (Tail.put hB (.refl q) h1 hf) h2 (fun _ => Em.byteArray ht)).weak (fun _ h => h.elim)
  · exact .refl _

omit hB in
theorem em_words (f : Nat → UInt32) (N : Nat) (n : Nat) : ∀ (k : Nat) (b : CodeBuf), Em C No N b (loop (fun pc b => b.emitU32LE (f pc)) k n b) := by
  induction n with
  | zero => exact fun _ b => .refl b
  | succ n ih => exact fun k b => Em.trans (inferInstanceAs (Em C No N b (b.emitU32LE (f k)))) (ih _ _)

theorem tail_callx (e : UInt32) (m : Array UInt32) (q : Cur) : Tail plan No Q q (callxTail ir plan e m q) := by
  unfold callxTail
  split
  · dsimp only
    intro hb
    have j := fun {q : Cur} (h : Big plan q) => fid_jmp hB h
    obtain ⟨h1, h2⟩ := Tail.put (Q := Q) hB (Tail.put hB (Tail.put hB (.refl q) (k := 27) (by decide) (f := (emitArm64ColdMidEntry · (fid plan 25))) (fun h => by
        haveI := j h 25 (by decide); infer_instance)) (k := 12) (by decide)
        (f := (emitCallxHelperToBuf · plan.cfg ir.numSlots (fid plan 13) (fid plan 27) ((put (fid plan 27) (emitArm64ColdMidEntry · (fid plan 25)) q).1.bytes.size + 4 * measureCallxHelperWords plan.cfg ir.numSlots + 4 * measureResolvePcHelperWords).toUInt64)) (fun h => by
        haveI := j h 13 (by decide); haveI := j h 27 (by decide); infer_instance)) (k := 28) (by decide)
        (f := (emitResolvePcHelperToBuf · (fid plan 13) (fid plan 27) ((put (fid plan 27) (emitArm64ColdMidEntry · (fid plan 25)) q).1.bytes.size + 4 * measureCallxHelperWords plan.cfg ir.numSlots + 4 * measureResolvePcHelperWords).toUInt64)) (fun h => by
        haveI := j h 13 (by decide); haveI := j h 27 (by decide); infer_instance) hb
    refine ⟨by show _ ≤ (Array.set! _ _ _).size; rw [set_size]; exact h1, ?_⟩
    have r := (h2.weak (B' := fun u => No u ∧ u ≠ fid plan 13) (C' := fun u => Fx plan u ∨ u = fid plan 13) (fun _ h => h.1.elim) (fun _ h => .inl h)).bind (fid plan 13) (fid_lt hB (by decide) h1)
    exact (r.emit (em_words _ _ _ _ _) (Nat.le_refl _) (fun _ _ _ h => h.elim)).weak (fun _ h => h.elim) (fun _ h => h)
  · exact .refl _

theorem tail_stepper (n : UInt32) (pool : ColdOp.ColdPool) (hp : Even pool) (q : Cur) : Tail plan No Q q (stepper ir plan n pool q) := by
  unfold stepper
  split
  · intro hb
    dsimp only
    have h25 : (fid plan 25).toNat < q.2.size := fid_lt hB (by decide) hb
    have r0 : Run (Fx plan) No Q q (q.1, q.2.set! (fid plan 25).toNat q.1.bytes.size.toUInt32) := (Run.at (b := q.1) (o := q.2) h25).weak (fun _ h => h.elim) (fun _ h => h)
    have z0 : (q.2.set! (fid plan 25).toNat q.1.bytes.size.toUInt32).size = q.2.size := set_size _ _ _
    have L : ∀ S : List UInt32, (S.all fun k => decide (k.toNat < 29)) = true → ∀ t ∈ S.map (fid plan), t.toNat < (q.2.set! (fid plan 25).toNat q.1.bytes.size.toUInt32).size := fun S h =>
      fids_lt hB (by rw [z0]; exact hb) S h
    have r1 : Run (Fx plan) No Q (q.1, q.2.set! (fid plan 25).toNat q.1.bytes.size.toUInt32) (emitArm64ColdStepperCore q.1 (q.2.set! (fid plan 25).toNat q.1.bytes.size.toUInt32) (fid plan 26) (fid plan 8) (fid plan 9)
        (fid plan 1) (fid plan 2) (fid plan 3) (midCfg ir plan) pool.words.size (fixedFrame4K ir.version plan.cfg)) := by
      unfold midCfg
      split
      · refine Run.weak (C := No) (B := No) ?_ (fun _ h => h) (fun _ h => h.elim)
        refine step_core_mid _ _ _ _ _ _ _ _ _ _ _ ?_
        exact L [26, 8, 9, 1, 2, 3, 28, 11, 10, 0, 4, 5, 6, 7] (by decide)
      · exact (step_core _ _ _ _ _ _ _ _ _ _ (L [26, 8, 9, 1, 2, 3] (by decide))).weak (fun _ h => h) (fun _ h => h.elim)
    generalize emitArm64ColdStepperCore _ _ _ _ _ _ _ _ _ _ _ = M at r1 ⊢
    have hM : Big plan M := Nat.le_trans hb (Nat.le_trans (Nat.le_of_eq z0.symm) r1.tab)
    have r2 : Run (Fx plan) No Q q (M.1, M.2.set! (fid plan 26).toNat M.1.bytes.size.toUInt32) :=
      ((((r0.trans r1).weak (B' := fun u => No u ∧ u ≠ fid plan 26) (C' := fun u => Fx plan u ∨ u = fid plan 26) (fun _ h => h.1.elim) (fun _ h => .inl h)).bind (b := M.1) (o := M.2) (fid plan 26) (fid_lt hB (by decide) hM))).weak
        (fun _ h => h.elim) (fun _ h => h)
    have big : Big plan (M.1, M.2.set! (fid plan 26).toNat M.1.bytes.size.toUInt32) := by show _ ≤ (Array.set! _ _ _).size; rw [set_size]; exact hM
    have sz : ∀ (b : CodeBuf) (t : ByteArray), (b.emitByteArray t).bytes.size = b.bytes.size + t.size := fun b t => ByteArray.size_append
    obtain ⟨e1, e2⟩ := hp
    split
    · rename_i h2
      rw [beq_iff_eq] at h2
      have s2 : (((M.1.emitByteArray pool.words).emitByteArray pool.refs).emitU16LE 0).bytes.size = M.1.bytes.size + pool.words.size + pool.refs.size + 2 := by
        rw [show ∀ b : CodeBuf, (b.emitU16LE 0).bytes.size = b.bytes.size + 2 from fun b => by simp [CodeBuf.emitU16LE, CodeBuf.pushPair], sz, sz]
      exact ⟨big, r2.bytes (b' := ((M.1.emitByteArray pool.words).emitByteArray pool.refs).emitU16LE 0) ⟨by rw [s2]; omega, fun h => by rw [s2]; omega, fun _ w => (w.emitByteArray _).emitByteArray _ |>.emitU16LE _⟩ rfl⟩
    · rename_i h2
      rw [beq_iff_eq] at h2
      have s2 : ((M.1.emitByteArray pool.words).emitByteArray pool.refs).bytes.size = M.1.bytes.size + pool.words.size + pool.refs.size := by rw [sz, sz]
      exact ⟨big, r2.bytes (b' := (M.1.emitByteArray pool.words).emitByteArray pool.refs) ⟨by rw [s2]; omega, fun h => by rw [s2]; omega, fun _ w => (w.emitByteArray _).emitByteArray _⟩ rfl⟩
  · exact .refl _
end

/-! ## The bit tests are near -/

/-- The two words of `f` are less than 32 KiB apart, with the slack of a `TBZ`. -/
def Close (o : Array UInt32) (f : Fixup) : Prop :=
  f.1.toNat / 4 + 3 ≤ o[f.2.1.toNat]!.toNat / 4 + 2 ^ 13 ∧ o[f.2.1.toNat]!.toNat / 4 + 3 ≤ f.1.toNat / 4 + 2 ^ 13

theorem Chain.split {l1 l2 : List Arm64Island} {y : Arm64Island} : ∀ {a b : Nat}, Chain a (l1 ++ y :: l2) b → Chain a l1 y.startBlk ∧ y.startBlk ≤ y.endBlk ∧ Chain y.endBlk l2 b := by
  induction l1 with
  | nil =>
    intro a b h
    cases h with
    | cons h1 h2 h3 => subst h1; exact ⟨.nil _, h2, h3⟩
  | cons z l1 ih =>
    intro a b h
    cases h with
    | cons h1 h2 h3 =>
      obtain ⟨a1, a2, a3⟩ := ih h3
      exact ⟨.cons h1 h2 a1, a2, a3⟩

section
variable (F : Fits ir plan)
include F

/-- An island on the way from the prologue to the end. -/
theorem Fits.mid {l1 l2 : List Arm64Island} {y : Arm64Island} (h : (parts ir plan).1.toList = l1 ++ y :: l2) :
    Mid ir plan (l1.foldl (islandNext ir plan) (start ir plan)) y ∧ y.startBlk ≤ y.endBlk ∧ y.endBlk ≤ plan.blocks.size ∧
    ∀ i, y.startBlk ≤ i → i < y.endBlk → Goes i (islandNext ir plan (l1.foldl (islandNext ir plan) (start ir plan)) y) (cold ir plan) ∧
      Goes (bodyAt plan i) (islandNext ir plan (l1.foldl (islandNext ir plan) (start ir plan)) y) (cold ir plan) ∧
      Goes (lastAt plan i) (islandNext ir plan (l1.foldl (islandNext ir plan) (start ir plan)) y) (cold ir plan) := by
  have hB := F.base
  have hc := parts_chain ir plan (baseEnv ir plan)
  rw [h] at hc
  obtain ⟨c1, c2, c3⟩ := hc.split
  have hend := c3.le.1
  have hcold : cold ir plan = l2.foldl (islandNext ir plan) (islandNext ir plan (l1.foldl (islandNext ir plan) (start ir plan)) y) := by
    unfold cold
    rw [← Array.foldl_toList, h, List.foldl_append, List.foldl_cons]
  have a3 := goes_islands ir plan (X := 2 ^ 32) c1 (apart_big plan (by omega) (by omega)) (start ir plan) (.inr (Nat.le_refl _))
  generalize l1.foldl (islandNext ir plan) (start ir plan) = s at *
  have a4 : ∀ X, Apart plan X y.endBlk plan.blocks.size → (X < (islandNext ir plan s y).offs.size ∨ 2 ^ 32 ≤ X) → Goes X (islandNext ir plan s y) (cold ir plan) := fun X hX hz => by
    rw [hcold]; exact goes_islands ir plan c3 hX _ hz
  have hc := Nat.lt_of_le_of_lt (finish_le ir plan (cold ir plan)).1 F.code
  have hids := Nat.lt_of_le_of_lt (finish_le ir plan (cold ir plan)).2 F.ids
  have b1 := a4 (2 ^ 32) (apart_big plan (by omega) (Nat.le_refl _)) (.inr (Nat.le_refl _))
  have b2 := goes_footer_big ir plan s y (Nat.le_refl (2 ^ 32))
  have b3 := goes_hot ir plan (X := 2 ^ 32) s y c2 (apart_big plan (by omega) (by omega))
  have e1 := Nat.lt_of_le_of_lt b1.keeps.buf.le hc
  have e2 := Nat.lt_of_le_of_lt b2.keeps.buf.le e1
  have e3 := Nat.lt_of_le_of_lt b3.keeps.buf.le e2
  have gs : Good s := a3.good e3 (start_good ir plan (Nat.lt_of_le_of_lt a3.keeps.buf.le e3))
  have lo : plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size ≤ s.offs.size := by
    have := a3.keeps.offs.size
    rwa [show (cur (start ir plan)).2.size = plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size from Array.size_replicate] at this
  have hsz : s.offs.size ≤ (islandNext ir plan s y).offs.size := Nat.le_trans b3.keeps.offs.size b2.keeps.offs.size
  exact ⟨⟨gs, lo, fun X h1 h2 => a4 X (apart_big plan h1 (Nat.le_refl _)) (.inl h2), b3.good e2 gs, e1, Nat.lt_of_le_of_lt b2.keeps.offs.size (Nat.lt_of_le_of_lt b1.keeps.offs.size hids)⟩, c2, hend,
    fun i _ h2 => ⟨a4 i (apart_id plan (.inl h2) (by omega)) (.inl (by omega)), a4 _ (apart_body plan (.inl h2) (Nat.le_refl _) (by omega)) (.inl (by unfold bodyAt; omega)),
      a4 _ (apart_last plan (.inl h2) (Nat.le_refl _)) (.inl (by unfold lastAt; omega))⟩⟩

/-- **A `TBZ` site is close to its target.** -/
theorem near_ok {s : ColdSt} {y : Arm64Island} (hy : y ∈ (parts ir plan).1.toList) (M : Mid ir plan s y) (h2 : y.endBlk ≤ plan.blocks.size)
    (hg : ∀ i, y.startBlk ≤ i → i < y.endBlk → Goes i (islandNext ir plan s y) (cold ir plan) ∧ Goes (bodyAt plan i) (islandNext ir plan s y) (cold ir plan) ∧
      Goes (lastAt plan i) (islandNext ir plan s y) (cold ir plan)) {i : Nat} (a1 : y.startBlk ≤ i) (a2 : i < y.endBlk) (f : Fixup)
    (p1 : (inIsland (ir := ir) (plan := plan) s y i).buf.bytes.size ≤ f.1.toNat) (p2 : f.1.toNat + 4 ≤ (inIsland (ir := ir) (plan := plan) s y (i + 1)).buf.bytes.size)
    (n1 : nearIn ir plan y.islandId f.2.1 = true) (n2 : (slotEnv ir plan y.islandId i (baseEnv ir plan).sharedTraps).bitNear f.2.1 = true) : Close (fin ir plan).2 f := by
  have hB := F.base
  have hB' : plan.blocks.size < 2 ^ 32 := by omega
  obtain ⟨q1, -, q3⟩ := parts_spec ir plan hB'
  have n1' := n1
  unfold nearIn at n1'
  rw [Bool.and_eq_true, decide_eq_true_eq, q1, beq_iff_eq] at n1'
  obtain ⟨u1, u2⟩ := q3 y hy _ n1'.1 n1'.2
  have n3 : (nearIn ir plan y.islandId f.2.1 && decide ((parts ir plan).2.2[max i f.2.1.toNat + 1]! - (parts ir plan).2.2[min i f.2.1.toNat]! < 8192)) = true := n2
  rw [Bool.and_eq_true, decide_eq_true_eq] at n3
  have n3 := n3.2
  obtain ⟨-, -, -, v, ex, -⟩ := F.inIsland M u1 u2 h2 (hg _ u1 u2).1 (hg _ u1 u2).2.1 (hg _ u1 u2).2.2
  unfold Close
  generalize f.2.1.toNat = u at *
  let pos : Nat → Nat := fun k => (inIsland (ir := ir) (plan := plan) s y k).buf.bytes.size
  have v : (fin ir plan).2[u]!.toNat = pos u := by
    rw [v]
    have := ex.bytesPrefix.1
    have := (keeps_block ir plan (X := 2 ^ 32) y.islandId y.endBlk u (inIsland (ir := ir) (plan := plan) s y u) (apart_big plan (lo := u) (hi := u + 1) (by omega) (by omega) u (Nat.le_refl _) (Nat.lt_succ_self _))).buf.le
    exact small_id (Nat.lt_of_le_of_lt (Nat.le_trans this ‹_›) F.code)
  -- blocks `lo` to `hi`
  have span : ∀ lo hi, y.startBlk ≤ lo → lo ≤ hi → hi < y.endBlk → pos (hi + 1) + 4 * (parts ir plan).2.2[lo]! + 32 ≤ pos lo + 4 * (parts ir plan).2.2[hi + 1]! := by
    intro lo hi h1 h3 h4
    have := span_le ir plan hB' y.islandId y.endBlk (hi - lo) lo (inIsland (ir := ir) (plan := plan) s y lo) (by omega)
    rw [show lo + (hi - lo + 1) = hi + 1 by omega] at this
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    show (inIsland (ir := ir) (plan := plan) s y (hi + 1)).buf.bytes.size + _ + _ = _
    unfold inIsland
    rw [show hi + 1 - y.startBlk = (lo - y.startBlk) + (hi - lo + 1) by omega, loop_split, show y.startBlk + (lo - y.startBlk) = lo by omega]
  have mono : ∀ lo hi, y.startBlk ≤ lo → lo ≤ hi → hi ≤ y.endBlk → pos lo ≤ pos hi := by
    intro lo hi h1 h3 h4
    have := (keeps_hot ir plan (X := plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size) y.islandId y.endBlk (hi - lo) lo (inIsland (ir := ir) (plan := plan) s y lo) (apart_big plan (Nat.le_refl _) (by omega))).buf.le
    refine Nat.le_trans this (Nat.le_of_eq ?_)
    show _ = (inIsland (ir := ir) (plan := plan) s y hi).buf.bytes.size
    unfold inIsland
    rw [show hi - y.startBlk = (lo - y.startBlk) + (hi - lo) by omega, loop_split, show y.startBlk + (lo - y.startBlk) = lo by omega]
  have p1 : pos i ≤ f.1.toNat := p1
  have p2 : f.1.toNat + 4 ≤ pos (i + 1) := p2
  rw [v]
  by_cases h : u ≤ i
  · rw [Nat.max_eq_left h, Nat.min_eq_right h] at n3
    have := span u i u1 h a2
    have := mono u i u1 h (by omega)
    omega
  · rw [Nat.max_eq_right (by omega), Nat.min_eq_left (by omega)] at n3
    have := span i u a1 (by omega) u2
    have := mono u (u + 1) u1 (by omega) (by omega)
    have := mono (i + 1) u (by omega) (by omega) (by omega)
    omega

/-! ## The whole image -/

theorem run_islands (hB : plan.blocks.size + 29 < 2 ^ 32) : ∀ (l2 l1 : List Arm64Island), (parts ir plan).1.toList = l1 ++ l2 → ∀ a b, Chain a l2 b →
    Run (Fx plan) (fun v => a ≤ v.toNat ∧ v.toNat < b) (Close (fin ir plan).2) (cur (l1.foldl (islandNext ir plan) (start ir plan))) (cur (cold ir plan)) := by
  intro l2
  induction l2 with
  | nil =>
    intro l1 h a b hc
    cases hc
    rw [List.append_nil] at h
    have : cold ir plan = l1.foldl (islandNext ir plan) (start ir plan) := by unfold cold; rw [← Array.foldl_toList, h]
    rw [this]
    exact (Run.refl _).weak (fun _ h => by omega) (fun _ h => h)
  | cons y l2 ih =>
    intro l1 h a b hc
    obtain ⟨M, h1, h2, hg⟩ := F.mid h
    have r := run_island hB (l1.foldl (islandNext ir plan) (start ir plan)) y h1 h2 M.lo (fun i a1 a2 f p1 p2 n1 n2 =>
      near_ok F (by rw [h]; exact List.mem_append_right _ (List.mem_cons_self ..)) M h2 hg a1 a2 f p1 p2 n1 n2)
    cases hc with
    | cons e1 e2 e3 =>
      have r2 := ih (l1 ++ [y]) (by rw [h, List.append_assoc]; rfl) _ _ e3
      rw [List.foldl_append] at r2
      exact (r.trans r2).weak (fun v h => by omega) (fun _ h => h)

/-- **From the prologue to the end, every branch is paid for.** -/
theorem run_fin : Run No No (Close (fin ir plan).2) (cur (start ir plan)) (fin ir plan) := by
  have hB := F.blocks
  have g := F.coldGood
  have r1 := run_islands F hB _ [] rfl 0 plan.blocks.size (parts_chain ir plan (baseEnv ir plan))
  have r1 : Run (Fx plan) _ (Close (fin ir plan).2) (cur (start ir plan)) (cur (cold ir plan)) := r1
  have b0 : Big plan (cur (cold ir plan)) := by
    have := r1.tab
    rw [show (cur (start ir plan)).2.size = plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size from Array.size_replicate] at this
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) this
  have r2 : Tail plan (fun u => ∃ k ∈ ([1, 2, 3, 4, 5, 7] : List UInt32), u = fid plan k) (Close (fin ir plan).2) (cur (cold ir plan)) (fin ir plan) := by
    unfold fin finish
    have j := fun {q : Cur} (h : Big plan q) => fid_jmp hB h
    have w1 : ∀ q : Cur, Tail plan No (Close (fin ir plan).2) q (winLoadHelper plan (cold ir plan).ld q) := fun q => by
      unfold winLoadHelper
      split
      · exact (Tail.put hB (.refl q) (by decide) (fun _ => inferInstance)).weak (fun _ h => h.elim)
      · exact .refl _
    have w2 : ∀ q : Cur, Tail plan No (Close (fin ir plan).2) q (winStoreHelper plan (cold ir plan).wr q) := fun q => by
      unfold winStoreHelper
      split
      · exact (Tail.put hB (.refl q) (by decide) (fun _ => inferInstance)).weak (fun _ h => h.elim)
      · exact .refl _
    refine Tail.weak ((((((((tail_helpers hB _).trans (w1 _)).trans (w2 _)).trans
      (tail_table hB _ 17 18 (by decide) (by decide) _ (by rw [g.table]; omega) (f := (emitArm64FaultTableHelper · (fid plan 18) (fid plan 14))) (fun h => ?_))).trans
      (tail_table hB _ 19 20 (by decide) (by decide) _ (by rw [g.pure]; omega) (f := (emitArm64OocPureHelper · (fid plan 20) (fid plan 1))) (fun h => ?_))).trans
      (tail_table hB _ 21 22 (by decide) (by decide) _ g.step (f := (emitArm64ColdOocEntry · (fid plan 22) (fid plan 25))) (fun h => ?_))).trans
      (tail_table hB _ 23 24 (by decide) (by decide) _ g.replay (f := (emitArm64ColdDeoptEntry · (fid plan 24) (fid plan 25))) (fun h => ?_))).trans
      (tail_stepper hB _ _ even_mid _) |>.trans (tail_callx hB _ _ _)) (fun _ h => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))
    · haveI := j h 18 (by decide); haveI := j h 14 (by decide); infer_instance
    · haveI := j h 20 (by decide); haveI := j h 1 (by decide); infer_instance
    · haveI := j h 22 (by decide); haveI := j h 25 (by decide); infer_instance
    · haveI := j h 24 (by decide); haveI := j h 25 (by decide); infer_instance
  refine (r1.trans (r2 b0).2).mono (fun _ h => h.elim) (fun u _ h => ?_) (fun _ _ _ h => h)
  rcases h with h | h
  · exact .inr (.inr ⟨Nat.zero_le _, h⟩)
  · exact .inr (.inl h)

end

theorem chained_of_wf {size : Nat} : ∀ {fs : List Fixup}, (∀ f ∈ fs, f.1.toNat + 4 ≤ size) → FixupListSorted fs → chained size fs = true
  | [], _, _ => rfl
  | [f], h, _ => decide_eq_true (h f (List.mem_singleton.mpr rfl))
  | f :: g :: rest, h, hs => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    simp only [chained, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1 g (List.mem_cons_self ..), chained_of_wf (fun x hx => h x (List.mem_cons_of_mem _ hx)) h2⟩

theorem regionSlot_long (b : CodeBuf) (t g : Nat) (i : BitVec 7) (c : Bool) (r : BitVec 5) : b.bytes.size + 20 ≤ (emitArm64InitRegionSlot b t g i c r).bytes.size := by
  unfold emitArm64InitRegionSlot
  dsimp only
  (repeat' split) <;> simp only [emitArm64Word_size] <;> omega

/-- The prologue is longer than the slack. -/
theorem start_long : 128 ≤ (start ir plan).buf.bytes.size := by
  have tables : ∀ (b : CodeBuf) (v : Version) (c : AgaveConfig) (x y : Nat), b.bytes.size + 80 ≤ (emitArm64InitRegionTables b v c x y).bytes.size := by
    intro b v c x y
    unfold emitArm64InitRegionTables
    extract_lets z c1 c2 b1 b2 b3 b4 b5 b6 b7 b8
    have hz : ∀ b n, b.bytes.size ≤ (z b n).bytes.size := fun b n => (grew_word b _).le
    have s := regionSlot_long
    have h1 : b.bytes.size ≤ b1.bytes.size := by
      dsimp only [b1]
      split
      · exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (s _ _ _ _ _ _)) (hz _ _)
      · exact Nat.le_trans (Nat.le_trans (hz _ _) (Nat.le_add_right _ _)) (s _ _ _ _ _ _)
    have h2 : b1.bytes.size ≤ b2.bytes.size := by
      dsimp only [b2]
      split
      · exact hz _ _
      · exact Nat.le_trans (Nat.le_add_right _ _) (s _ _ _ _ _ _)
    have h3 : b2.bytes.size + 20 ≤ b3.bytes.size := s _ _ _ _ _ _
    have h4 : b3.bytes.size + 20 ≤ b4.bytes.size := s _ _ _ _ _ _
    have h5 : b4.bytes.size ≤ b5.bytes.size := hz _ _
    have h6 : b5.bytes.size ≤ b6.bytes.size := hz _ _
    have h7 : b6.bytes.size ≤ b7.bytes.size := by
      dsimp only [b7]
      split
      · exact hz _ _
      · exact Nat.le_trans (Nat.le_add_right _ _) (s _ _ _ _ _ _)
    have h8 : b7.bytes.size + 20 ≤ b8.bytes.size := s _ _ _ _ _ _
    refine Nat.le_trans ?_ (s b8 _ _ _ _ _)
    omega
  show 128 ≤ (emitPrologueToBuf _ _ _ _ _).bytes.size
  unfold emitPrologueToBuf
  dsimp only
  have bias : ∀ (b : CodeBuf) (f : Bool), b.bytes.size ≤ (biasFrame b f).bytes.size := fun b f => (inferInstance : Grew b (biasFrame b f)).le
  rw [emitBToTarget_size]
  refine Nat.le_trans ?_ (Nat.add_le_add_right (bias _ _) 4)
  have t := tables ((((((buf0 ir plan).emitArm64Word (encodeStp64Pre 29#5 30#5 31#5 (BitVec.ofInt 7 (-2)))).emitArm64Word (encodeStp64Pre Arm64IsaLemmas.xCallDepth Arm64IsaLemmas.xFrameTop 31#5 (BitVec.ofInt 7 (-2)))).emitArm64Word
    (encodeSubImm64 31#5 31#5 (BitVec.ofNat 12 arm64RegionTablesTotalBytes))).emitArm64Word (encodeMovFromSp 29#5))) plan.version plan.cfg arm64RoWinTblOff arm64WrWinTblOff
  simp only [emitArm64Word_size] at t ⊢
  split <;> (try simp only [emitArm64Word_size]) <;> omega

/-- **No branch of an image under 1 MiB is truncated**, for any plan. -/
theorem relocOk_of_code_small (F : Fits ir plan) (h : (fin ir plan).1.bytes.size < 2 ^ 20) : relocOk (fin ir plan).1 (fin ir plan).2 = true := by
  have hB := F.blocks
  have R := run_fin F
  have hs : Small (fin ir plan) := ⟨F.code, F.ids⟩
  have hl : 128 ≤ (cur (start ir plan)).1.bytes.size := start_long
  have le := R.buf.le
  have gs := start_good ir plan (Nat.lt_of_le_of_lt le F.code)
  have ha : (cur (start ir plan)).1.bytes.size % 4 = 0 := gs.al
  have wf := R.buf.wf F.code gs.wf
  have al := R.buf.al ha
  have zero : ∀ i : Nat, (cur (start ir plan)).2[i]! = 0 := fun i => by
    show (Array.replicate (plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size) (0 : UInt32))[i]! = 0
    by_cases hi : i < plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size
    · rw [getElem!_pos _ _ (by rw [Array.size_replicate]; exact hi), Array.getElem_replicate]
    · simp only [getElem!_def, Array.getElem?_eq_none (show (Array.replicate (plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size) (0 : UInt32)).size ≤ i by rw [Array.size_replicate]; omega)]; rfl
  -- every id is unbound, or bound behind the prologue
  have tab : ∀ i : Nat, (fin ir plan).2[i]! = 0 ∨ Off (cur (start ir plan)).1.bytes.size (fin ir plan).1.bytes.size (fin ir plan).2[i]! := fun i => by
    have := (R.off hs ha (by omega) i).1
    rwa [zero] at this
  have tab4 : ∀ i : Nat, (fin ir plan).2[i]!.toNat % 4 = 0 ∧ (fin ir plan).2[i]!.toNat ≤ (fin ir plan).1.bytes.size := fun i => by
    rcases tab i with e | ⟨-, e1, e2⟩
    · rw [e]; exact ⟨rfl, Nat.zero_le _⟩
    · exact ⟨e2, e1⟩
  -- the prologue records one `B`
  have first : ∀ f ∈ (cur (start ir plan)).1.fixups.toList, f.1.toNat % 4 = 0 ∧ f.1.toNat + 4 ≤ (cur (start ir plan)).1.bytes.size ∧
      Aim No No (plan.blocks.size + 29) f.2.1 f.2.2 := by
    haveI : Jmp No (plan.blocks.size + 29) (entryTgt ir plan) := ⟨by
      unfold entryTgt
      split
      · exact fid_lt hB (by decide) (Nat.le_refl _)
      · split
        · omega
        · exact pcToBlk_lt ir plan hB _ (Nat.le_refl _)⟩
    have e : Em No No (plan.blocks.size + 29) (buf0 ir plan) (cur (start ir plan)).1 :=
      inferInstanceAs (Em No No _ (buf0 ir plan) (emitPrologueToBuf (buf0 ir plan) plan.version plan.cfg plan.hasInternalCalls (entryTgt ir plan)))
    intro f hf
    rcases e.new (Nat.lt_of_le_of_lt le F.code) rfl f hf with h' | ⟨-, p2, p3, p4⟩
    · have := (CodeBufFixupsWf.emptyWithCapacity (ir.numSlots * 16 + 1024) 0 (plan.blocks.size * 3 + 64)).inBounds f h'
      rw [CodeBuf.emptyWithCapacity_bytes_size] at this; omega
    · exact ⟨p2, p3, p4⟩
  simp only [relocOk, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨F.code, chained_of_wf wf.inBounds wf.sorted⟩, List.all_eq_true.mpr fun f hf => ?_⟩
  obtain ⟨t1, t2⟩ := tab4 f.2.1.toNat
  have hz : plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size ≤ (fin ir plan).2.size := by
    have := R.tab
    rwa [show (cur (start ir plan)).2.size = plan.blocks.size + 29 + plan.blocks.size + plan.blocks.size from Array.size_replicate] at this
  -- a `B`, a `BL` or an `ADR` reaches the whole image
  have far : f.1.toNat % 4 = 0 → f.1.toNat + 4 ≤ (fin ir plan).1.bytes.size → f.2.1.toNat < (fin ir plan).2.size → (f.2.2 = 0 ∨ f.2.2 = 1 ∨ f.2.2 = 5) → reaches (fin ir plan).2 f = true := by
    intro b1 b2 b3 k
    unfold reaches
    rcases k with k | k | k <;> rw [k] <;> simp only [show kindBits 0 = some 25 from rfl, show kindBits 1 = some 25 from rfl, show kindBits 5 = none from rfl, show slackOf 25 = 32 from rfl,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] <;> exact ⟨⟨⟨b1, b3⟩, t1⟩, by omega, by omega⟩
  rcases R.fix hs ha (by omega) f hf with h' | ⟨p1, p2, p3, p4, p5⟩
  · obtain ⟨b1, b2, b3, b4⟩ := first f h'
    rcases b4 with k | k | k
    · exact far b1 (by omega) (by omega) k
    · exact k.2.elim
    · exact k.2.elim
  · rcases p5 with k | ⟨k, b⟩ | ⟨k, b⟩
    · exact far p2 p3 p4 k
    · have b : (fin ir plan).2[f.2.1.toNat]! ≠ 0 := b.resolve_left id
      obtain ⟨c1, -, -⟩ := (tab f.2.1.toNat).resolve_left b
      unfold reaches
      rcases k with k | k | k | k | k <;> rw [k] <;> simp only [show kindBits 2 = some 18 from rfl, show kindBits 3 = some 18 from rfl, show kindBits 4 = some 18 from rfl, show kindBits 6 = some 18 from rfl,
        show kindBits 7 = some 18 from rfl, show slackOf 18 = 32 from rfl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] <;> exact ⟨⟨⟨p2, p4⟩, t1⟩, by omega, by omega⟩
    · obtain ⟨c1, c2⟩ := b
      unfold reaches
      rcases k with k | k <;> rw [k] <;> simp only [show kindBits 8 = some 13 from rfl, show kindBits 9 = some 13 from rfl, show slackOf 13 = 3 from rfl,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] <;> exact ⟨⟨⟨p2, p4⟩, t1⟩, c1, c2⟩

end Phases

#trjitt_verify_axioms near_ok
#trjitt_verify_axioms run_fin
#trjitt_verify_axioms relocOk_of_code_small

end Trjitt.Backend.Arm64Driver
