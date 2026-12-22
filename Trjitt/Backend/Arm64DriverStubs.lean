import Trjitt.Backend.ColdPoolDict
import Trjitt.Backend.Arm64DriverIds

/-!
# The footers of the ARM64 islands

Behind its blocks an island emits one stub per queued fault and one per out-of-compute exit, in queue order.
`fold_thru` says where each lands: some state of the driver stands at the stub, the next one is behind it, and
the stub's id is not bound again. `Goes` is the relation between driver states that composes: emission, ids
kept, and the fault and pure tables only appended to.
-/

namespace Trjitt.Backend.Arm64Driver

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim
open_private Trjitt.Backend.Arm64Emit.pushFaultTableEntry Trjitt.Backend.Arm64Emit.pushTableU32LE from Trjitt.Backend.Arm64Emit

/-! ## Tables -/

theorem prefix_push (t : ByteArray) (v : UInt8) : CodeBuf.IsPrefix t (t.push v) := CodeBuf.isPrefix_push t v

theorem word_prefix (t : ByteArray) (v : UInt32) : CodeBuf.IsPrefix t (pushTableU32LE t v) := by
  unfold pushTableU32LE
  exact (((prefix_push _ _).trans (prefix_push _ _)).trans (prefix_push _ _)).trans (prefix_push _ _)

theorem word_size (t : ByteArray) (v : UInt32) : (pushTableU32LE t v).size = t.size + 4 := by
  unfold pushTableU32LE; simp only [ByteArray.size_push]

theorem entry_prefix (t : ByteArray) (p r : Nat) (c : ExitCode) (k l : UInt32) : CodeBuf.IsPrefix t (entryOf t p r c k l) := by
  unfold entryOf pushFaultTableEntry
  exact ((((word_prefix _ _).trans (prefix_push _ _)).trans (prefix_push _ _)).trans (prefix_push _ _)).trans (prefix_push _ _)

theorem entry_size (t : ByteArray) (p r : Nat) (c : ExitCode) (k l : UInt32) : (entryOf t p r c k l).size = t.size + 8 := by
  unfold entryOf pushFaultTableEntry
  simp only [ByteArray.size_push, word_size]

/-! ## Driver states -/

/-- What every driver state satisfies: well-formed code, and tables that hold as many entries as were counted. -/
structure Good (t : ColdSt) : Prop where
  wf    : CodeBufFixupsWf t.buf
  al    : t.buf.bytes.size % 4 = 0
  table : t.table.size = 8 * t.count.toNat
  pure  : t.pure.size = 8 * t.pureN.toNat
  -- each entry has a stub of two words or more
  room  : t.table.size + t.pure.size + 8 * t.stepN.toNat ≤ t.buf.bytes.size
  steps : t.step.size = 12 * t.stepN.toNat
  dict  : t.pool.words.size < 2 ^ 32 → ColdOp.Dict t.pool

theorem Good.step {t : ColdSt} (h : Good t) : t.step.size % 4 = 0 := by rw [h.steps]; omega

/-- `t` was reached from `s` without binding `X`. -/
structure Goes (X : Nat) (s t : ColdSt) : Prop where
  keeps : Keeps X (s.buf, s.offs) (t.buf, t.offs)
  table : CodeBuf.IsPrefix s.table t.table
  pure  : CodeBuf.IsPrefix s.pure t.pure
  step  : CodeBuf.IsPrefix s.step t.step
  pool  : ColdOp.PoolLe s.pool t.pool
  good  : t.buf.bytes.size < 2 ^ 32 → Good s → Good t

theorem Goes.refl (X : Nat) (s : ColdSt) : Goes X s s := ⟨.refl _ _, .refl _, .refl _, .refl _, .refl _, fun _ => id⟩

theorem Goes.trans {X : Nat} {s t u : ColdSt} (h1 : Goes X s t) (h2 : Goes X t u) : Goes X s u :=
  ⟨h1.keeps.trans h2.keeps, h1.table.trans h2.table, h1.pure.trans h2.pure, h1.step.trans h2.step, h1.pool.trans h2.pool,
    fun h g => h2.good h (h1.good (Nat.lt_of_le_of_lt h2.keeps.buf.le h) g)⟩

theorem goes_fold {α : Type} {g : ColdSt → α → ColdSt} {id : α → Nat} {X : Nat} (l : List α)
    (hg : ∀ s, ∀ x ∈ l, id x ≠ X → Goes X s (g s x)) (hX : ∀ x ∈ l, id x ≠ X) : ∀ s, Goes X s (l.foldl g s) := by
  induction l with
  | nil => exact fun s => .refl _ _
  | cons x l ih =>
    exact fun s => (hg s x (List.mem_cons_self ..) (hX x (List.mem_cons_self ..))).trans
      (ih (fun s y hy => hg s y (List.mem_cons_of_mem _ hy)) (fun y hy => hX y (List.mem_cons_of_mem _ hy)) _)

/-- **Where a fold binds each id**: a state at which `x` is emitted, before and behind which `x`'s id is not
    bound. -/
theorem fold_thru {α : Type} {g : ColdSt → α → ColdSt} {id : α → Nat} (hg : ∀ X s x, id x ≠ X → Goes X s (g s x)) :
    ∀ (l : List α) (s0 : ColdSt), (l.map id).Nodup → ∀ x ∈ l, ∃ s, Goes (id x) s0 s ∧ Goes (id x) (g s x) (l.foldl g s0) := by
  intro l
  induction l with
  | nil => exact fun _ _ _ h => (List.not_mem_nil h).elim
  | cons y l ih =>
    intro s0 hn x hx
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨s0, .refl _ _, goes_fold l (fun s z _ => hg _ s z) (fun z hz h => hn.1 ?_) _⟩
      rw [← h]; exact List.mem_map_of_mem hz
    · obtain ⟨s, h1, h2⟩ := ih (g s0 y) hn.2 x hx
      exact ⟨s, (hg _ _ _ (fun h => hn.1 (by rw [h]; exact List.mem_map_of_mem hx))).trans h1, h2⟩

/-! ## One stub -/

theorem idxJump_grows (b : CodeBuf) (i t : UInt32) :
    Grew b (emitArm64CompactIdxJump b i t) ∧ b.bytes.size + 8 ≤ (emitArm64CompactIdxJump b i t).bytes.size := by
  refine ⟨inferInstance, ?_⟩
  unfold emitArm64CompactIdxJump
  rw [emitBToTarget_size, emitMovImm64ToBuf_size]
  have : 1 ≤ measureMovImm64Words i.toUInt64 := by unfold measureMovImm64Words; dsimp only; (repeat' split) <;> omega
  omega

theorem next_count {c : UInt32} {n m : Nat} (h : 8 * c.toNat + 8 ≤ n) (hn : n < 2 ^ 32) : (c + 1).toNat = c.toNat + 1 := by
  rw [UInt32.toNat_add]
  show (c.toNat + 1) % 2 ^ 32 = _
  omega

section Phases
variable (ir : PackedIrProg) (plan : MachPlan)

/-- One fault stub, on the whole driver state. -/
def faultStep (isl : UInt32) (t : ColdSt) (x : QueuedFaultStub) : ColdSt :=
  let q := faultNext (coldEnv ir plan isl) (fid plan 17) (t.buf, t.offs, t.table, t.count) x
  { t with buf := q.1, offs := q.2.1, table := q.2.2.1, count := q.2.2.2 }

theorem faultStep_fold (isl : UInt32) (l : List QueuedFaultStub) : ∀ t : ColdSt,
    l.foldl (faultStep ir plan isl) t =
      let q := l.foldl (faultNext (coldEnv ir plan isl) (fid plan 17)) (t.buf, t.offs, t.table, t.count)
      { t with buf := q.1, offs := q.2.1, table := q.2.2.1, count := q.2.2.2 } := by
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih => exact fun t => (ih _).trans rfl

theorem goes_fault (isl : UInt32) (X : Nat) (t : ColdSt) (x : QueuedFaultStub) (hX : x.targetId.toNat ≠ X) :
    Goes X t (faultStep ir plan isl t x) := by
  have k := keeps_fault (coldEnv ir plan isl) (fid plan 17) (t.buf, t.offs, t.table, t.count) x hX
  refine ⟨k, ?_, .refl _, .refl _, .refl _, fun hs g => ?_⟩
  · unfold faultStep faultNext
    split
    · exact entry_prefix _ _ _ _ _ _
    · exact .refl _
  · refine ⟨k.buf.wf hs g.wf, k.buf.al g.al, ?_, g.pure, ?_, g.steps, g.dict⟩
    all_goals
      revert hs
      unfold faultStep faultNext
      split
      · intro hs
        have h8 := (idxJump_grows t.buf t.count (fid plan 17)).2
        have := g.room
        have := g.table
        have hs' : (emitArm64CompactIdxJump t.buf t.count (fid plan 17)).bytes.size < 2 ^ 32 := hs
        dsimp only
        rw [entry_size]
        first
          | (rw [next_count (n := (emitArm64CompactIdxJump t.buf t.count (fid plan 17)).bytes.size) (m := 0) (by omega) hs']; omega)
          | omega
      · intro hs
        have := k.buf.le
        first
          | exact g.table
          | (have := g.room; exact Nat.le_trans this (Grew.le (b := t.buf) (self := inferInstance)))

end Phases

/-! ## Allocated ids -/

/-- The ids of the stubs a slot queues are the fresh ones, in order. -/
theorem allocFaults_spec (l : List (TrapSite × ExitCode × UInt32 × UInt32)) (pc cu : Nat) :
    ∀ (t : TrapTargets) (o : Array UInt32) (q : Array QueuedFaultStub),
      (allocFaults l pc cu t o q).2.1.size = o.size + l.length ∧
      ∃ new : List QueuedFaultStub, (allocFaults l pc cu t o q).2.2.toList = q.toList ++ new ∧
        new.map (·.targetId) = (List.range' o.size l.length).map (·.toUInt32) := by
  induction l with
  | nil => intro t o q; exact ⟨rfl, [], (List.append_nil _).symm, rfl⟩
  | cons x l ih =>
    intro t o q
    obtain ⟨h1, new, h2, h3⟩ := ih (t.set x.1 o.size.toUInt32) (o.push 0)
      (q.push { targetId := o.size.toUInt32, haltPc := pc, cuRefund := cu, exitCode := x.2.1, faultKind := x.2.2.1, faultLen := x.2.2.2 })
    rw [Array.size_push] at h1 h3
    refine ⟨by show (allocFaults l _ _ _ _ _).2.1.size = _; rw [h1, List.length_cons]; omega,
      { targetId := o.size.toUInt32, haltPc := pc, cuRefund := cu, exitCode := x.2.1, faultKind := x.2.2.1, faultLen := x.2.2.2 } :: new, ?_, ?_⟩
    · show (allocFaults l _ _ _ _ _).2.2.toList = _
      rw [h2, Array.toList_push, List.append_assoc]; rfl
    · rw [List.map_cons, h3, List.length_cons, List.range'_succ]; rfl

/-- The ids of a queue lie in `[lo, hi)`, once each. -/
structure Ids (lo hi : Nat) (l : List UInt32) : Prop where
  nodup : (l.map UInt32.toNat).Nodup
  range : ∀ x ∈ l, lo ≤ x.toNat ∧ x.toNat < hi

theorem Ids.nil (lo hi : Nat) : Ids lo hi [] := ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩

theorem Ids.mono {lo hi hi' : Nat} {l : List UInt32} (h : Ids lo hi l) (hh : hi ≤ hi') : Ids lo hi' l :=
  ⟨h.nodup, fun x hx => ⟨(h.range x hx).1, Nat.lt_of_lt_of_le (h.range x hx).2 hh⟩⟩

theorem fresh_ids (n k : Nat) (hs : n + k < 2 ^ 32) : Ids n (n + k) ((List.range' n k).map (·.toUInt32)) := by
  have e : ((List.range' n k).map (·.toUInt32)).map UInt32.toNat = List.range' n k := by
    rw [List.map_map]
    refine (List.map_congr_left (fun x hx => ?_)).trans (List.map_id _)
    exact small_id (by have := List.mem_range'_1.mp hx; omega)
  refine ⟨by rw [e]; exact List.nodup_range', fun x hx => ?_⟩
  have : x.toNat ∈ List.range' n k := by rw [← e]; exact List.mem_map_of_mem hx
  have := List.mem_range'_1.mp this; omega

theorem Ids.append {lo mid hi : Nat} {a b : List UInt32} (h1 : Ids lo mid a) (h2 : Ids mid hi b) (hm : lo ≤ mid) (hh : mid ≤ hi) : Ids lo hi (a ++ b) where
  nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨h1.nodup, h2.nodup, fun x hx y hy h => ?_⟩
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    have := (h1.range x' hx').2
    have := (h2.range y' hy').1
    omega
  range x hx := by
    rcases List.mem_append.mp hx with h | h
    · have := h1.range x h; omega
    · have := h2.range x h; omega

theorem Ids.perm {lo hi : Nat} {a b : List UInt32} (h : Ids lo hi a) (p : a.Perm b) : Ids lo hi b :=
  ⟨(p.map _).nodup_iff.mp h.nodup, fun x hx => h.range x (p.mem_iff.mpr hx)⟩

/-- `r` extends the table `o` and the queue `q` by fresh ids. -/
def Extends (o : Array UInt32) (q : Array QueuedFaultStub) (r : Array UInt32 × Array QueuedFaultStub) : Prop :=
  (∀ X, KeepsO X o r.1) ∧ ∃ new : List QueuedFaultStub, r.2.toList = q.toList ++ new ∧
    ∀ x ∈ new, ∃ k, o.size ≤ k ∧ k < r.1.size ∧ x.targetId = k.toUInt32

theorem Extends.refl (o : Array UInt32) (q : Array QueuedFaultStub) : Extends o q (o, q) :=
  ⟨fun X => .refl _ _, [], (List.append_nil _).symm, fun _ h => (List.not_mem_nil h).elim⟩

theorem Extends.trans {o : Array UInt32} {q : Array QueuedFaultStub} {r s : Array UInt32 × Array QueuedFaultStub}
    (h1 : Extends o q r) (h2 : Extends r.1 r.2 s) : Extends o q s := by
  obtain ⟨k1, new1, s2, s3⟩ := h1
  obtain ⟨k2, new2, s4, s5⟩ := h2
  refine ⟨fun X => (k1 X).trans (k2 X), new1 ++ new2, by rw [s4, s2, List.append_assoc], fun x hx => ?_⟩
  have hz := (k2 0).size
  have hz' := (k1 0).size
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨k, a, b, c⟩ := s3 x h
    exact ⟨k, a, by omega, c⟩
  · obtain ⟨k, a, b, c⟩ := s5 x h
    exact ⟨k, by omega, b, c⟩

theorem allocFaults_extends (l : List (TrapSite × ExitCode × UInt32 × UInt32)) (pc cu : Nat) (t : TrapTargets) (o : Array UInt32)
    (q : Array QueuedFaultStub) : Extends o q (allocFaults l pc cu t o q).2 := by
  obtain ⟨s1, new, s2, s3⟩ := allocFaults_spec l pc cu t o q
  refine ⟨fun X => allocFaults_keeps X l pc cu t o q, new, s2, fun x h => ?_⟩
  have : x.targetId ∈ new.map (·.targetId) := List.mem_map_of_mem h
  rw [s3] at this
  obtain ⟨k, hk, e⟩ := List.mem_map.mp this
  have := List.mem_range'_1.mp hk
  exact ⟨k, this.1, by omega, e.symm⟩

theorem coldFaults_extends (ir : PackedIrProg) (e : EmitEnv) (stop charged : Nat) :
    ∀ (fuel pc used : Nat) (ts : Array TrapTargets) (o : Array UInt32) (q : Array QueuedFaultStub),
      Extends o q (allocColdFaults.go ir e stop charged pc used fuel ts o q).2 := by
  intro fuel
  induction fuel with
  | zero => intro pc used ts o q; exact .refl _ _
  | succ n ih =>
    intro pc used ts o q
    unfold allocColdFaults.go
    split
    · exact .refl _ _
    · exact Extends.trans (allocFaults_extends _ _ _ _ _ _) (ih _ _ _ _ _)

/-! ## One out-of-compute stub -/

theorem grew_ooc (b : CodeBuf) (ir : PackedIrProg) (e : EmitEnv) (d : ColdOocBlockDesc) : Grew b (emitColdOocBlockToBuf b ir e d) := by
  unfold emitColdOocBlockToBuf
  dsimp only
  split
  · infer_instance
  split
  · infer_instance
  · exact Grew.trans (by infer_instance) (grew_replay ir e _ _ _ _)

section Phases
variable (ir : PackedIrProg) (plan : MachPlan)

theorem goes_ooc (isl : UInt32) (X : Nat) (t : ColdSt) (x : UInt32 × ColdOocBlockDesc) (hX : x.1.toNat ≠ X) :
    Goes X t (oocNext ir plan isl t x) := by
  have o1 : KeepsO X t.offs (t.offs.set! x.1.toNat t.buf.bytes.size.toUInt32) := (KeepsO.refl _ _).set _ hX
  unfold oocNext
  dsimp only
  split
  · -- cost one: an entry of the fault table
    obtain ⟨g1, g2⟩ := idxJump_grows t.buf t.count (fid plan 17)
    refine ⟨⟨g1, o1⟩, entry_prefix _ _ _ _ _ _, .refl _, .refl _, .refl _, fun hs g => ?_⟩
    have := g.room; have := g.table
    have hs' : (emitArm64CompactIdxJump t.buf t.count (fid plan 17)).bytes.size < 2 ^ 32 := hs
    refine ⟨g1.wf hs g.wf, g1.al g.al, ?_, g.pure, ?_, g.steps, g.dict⟩
    · show (entryOf t.table _ _ _ _ _).size = 8 * (t.count + 1).toNat
      rw [entry_size, next_count (m := 0) (by omega) hs']; omega
    · show (entryOf t.table _ _ _ _ _).size + t.pure.size + 8 * t.stepN.toNat ≤ (emitArm64CompactIdxJump t.buf t.count (fid plan 17)).bytes.size
      rw [entry_size]; omega
  split
  · -- pure: an entry of the pure table
    obtain ⟨g1, g2⟩ := idxJump_grows t.buf t.pureN (fid plan 19)
    refine ⟨⟨g1, o1⟩, .refl _, (word_prefix _ _).trans (word_prefix _ _), .refl _, .refl _, fun hs g => ?_⟩
    have := g.room; have := g.pure
    have hs' : (emitArm64CompactIdxJump t.buf t.pureN (fid plan 19)).bytes.size < 2 ^ 32 := hs
    refine ⟨g1.wf hs g.wf, g1.al g.al, g.table, ?_, ?_, g.steps, g.dict⟩
    · show (pushTableU32LE (pushTableU32LE t.pure _) _).size = 8 * (t.pureN + 1).toNat
      rw [word_size, word_size, next_count (m := 0) (by omega) hs']; omega
    · show t.table.size + (pushTableU32LE (pushTableU32LE t.pure _) _).size + 8 * t.stepN.toNat ≤ (emitArm64CompactIdxJump t.buf t.pureN (fid plan 19)).bytes.size
      rw [word_size, word_size]; omega
  split
  · -- a run of the shared stepper
    obtain ⟨g1, g2⟩ := idxJump_grows t.buf t.stepN (fid plan 21)
    have hp := ColdOp.poolLe_appendRun t.pool ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat
    refine ⟨⟨g1, o1⟩, .refl _, .refl _, ((word_prefix _ _).trans (word_prefix _ _)).trans (word_prefix _ _), hp, fun hs g => ?_⟩
    have := g.room; have hst := g.steps
    have hs' : (emitArm64CompactIdxJump t.buf t.stepN (fid plan 21)).bytes.size < 2 ^ 32 := hs
    have hn : (t.stepN + 1).toNat = t.stepN.toNat + 1 := next_count (m := 0) (by omega) hs'
    refine ⟨g1.wf hs g.wf, g1.al g.al, g.table, g.pure, ?_, ?_, fun hz => hp.dict hz (g.dict (Nat.lt_of_le_of_lt hp.words.1 hz))⟩
    · show t.table.size + t.pure.size + 8 * (t.stepN + 1).toNat ≤ (emitArm64CompactIdxJump t.buf t.stepN (fid plan 21)).bytes.size
      rw [hn]; omega
    · show (pushTableU32LE (pushTableU32LE (pushTableU32LE t.step _) _) _).size = 12 * (t.stepN + 1).toNat
      rw [word_size, word_size, word_size, hn]; omega
  · -- a native replay, with stubs of its own
    generalize hc : allocColdFaults ir (coldEnv ir plan isl) x.2.startPc.toNat x.2.endPc.toNat 0 (t.offs.set! x.1.toNat t.buf.bytes.size.toUInt32) = c
    have hE : Extends (t.offs.set! x.1.toNat t.buf.bytes.size.toUInt32) #[] c.2 := by rw [← hc]; exact coldFaults_extends _ _ _ _ _ _ _ _ _ _
    obtain ⟨k, new, e1, e2⟩ := hE
    have e1 : c.2.2.toList = new := e1
    have hp := ColdOp.poolLe_appendRun t.pool ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat
    have gb := grew_ooc t.buf ir ((coldEnv ir plan isl).withTraps x.2.startPc.toNat c.1) x.2
    let s1 : ColdSt := { t with offs := c.2.1, buf := emitColdOocBlockToBuf t.buf ir ((coldEnv ir plan isl).withTraps x.2.startPc.toNat c.1) x.2,
                                pool := (t.pool.appendAt ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat).1 }
    have key : ∀ Y, (∀ y ∈ new, y.targetId.toNat ≠ Y) → Goes Y s1 (new.foldl (faultStep ir plan isl) s1) := fun Y hY =>
      goes_fold (id := fun y => y.targetId.toNat) new (fun s y _ h => goes_fault ir plan isl Y s y h) hY s1
    rw [faultStubs_eq, e1]
    have es := faultStep_fold ir plan isl new s1
    dsimp only at es
    obtain ⟨Y, hY⟩ : ∃ Y, ∀ y ∈ new, y.targetId.toNat ≠ Y := by
      refine ⟨2 ^ 32, fun y _ h => ?_⟩
      have := y.targetId.toNat_lt; omega
    have g0 := key Y hY
    rw [es] at g0
    refine ⟨⟨gb.trans g0.keeps.buf, Nat.le_trans (o1.trans (k X)).size g0.keeps.offs.size, fun hs hx => ?_⟩, g0.table, g0.pure, g0.step, hp.trans g0.pool, fun hs g => g0.good hs ?_⟩
    · have hz := g0.keeps.offs.size
      have hz' := (k X).size
      have hz'' := o1.size
      have hx' : X < t.offs.size := hx
      have g1 := key X (fun y hy => by
        obtain ⟨n, a, b, h⟩ := e2 y hy
        rw [h, small_id (Nat.lt_trans b (Nat.lt_of_le_of_lt hz hs))]
        omega)
      rw [es] at g1
      exact ((o1.trans (k X)).trans g1.keeps.offs).keep hs hx
    · have h1 : s1.buf.bytes.size < 2 ^ 32 := Nat.lt_of_le_of_lt g0.keeps.buf.le hs
      exact ⟨gb.wf h1 g.wf, gb.al g.al, g.table, g.pure, Nat.le_trans g.room gb.le, g.steps, fun hz => hp.dict hz (g.dict (Nat.lt_of_le_of_lt hp.words.1 hz))⟩

end Phases

/-! ## The queues of an island -/

section Phases
variable (ir : PackedIrProg) (plan : MachPlan)

/-- The ids a run of blocks has queued: once each, all from `lo` on. -/
def Queued (lo : Nat) (t : HotSt) : Prop :=
  lo ≤ t.offs.size ∧
  (t.offs.size < 2 ^ 32 → Ids lo t.offs.size (t.faults.toList.map (·.targetId) ++ t.ooc.toList.map (·.1)))

/-- One slot queues fresh ids. -/
theorem slot_queue (isl : UInt32) (bi k : Nat) (t : SlotSt) :
    Extends t.offs t.faults ((slotNext ir plan isl bi k t).offs, (slotNext ir plan isl bi k t).faults) ∧
    ∀ L lo, lo ≤ t.offs.size → ((slotNext ir plan isl bi k t).offs.size < 2 ^ 32 →
      Ids lo t.offs.size (t.faults.toList.map (·.targetId) ++ L) →
      Ids lo (slotNext ir plan isl bi k t).offs.size ((slotNext ir plan isl bi k t).faults.toList.map (·.targetId) ++ L)) := by
  unfold slotNext
  split
  · refine ⟨allocFaults_extends _ _ _ _ _ _, fun L lo hlo hs h => ?_⟩
    dsimp only at hs ⊢
    unfold slotTraps at hs ⊢
    obtain ⟨s1, new, s2, s3⟩ := allocFaults_spec (slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot t.pc)) t.pc
      (if plan.blocks[bi]!.blockMaxCu.toNat ≥ trapUsed (ir.getSlot t.pc) t.cu then plan.blocks[bi]!.blockMaxCu.toNat - trapUsed (ir.getSlot t.pc) t.cu else 0)
      (baseEnv ir plan).sharedTraps t.offs t.faults
    rw [s1] at hs ⊢
    rw [s2, List.map_append, s3]
    have := h.append (fresh_ids _ _ hs) hlo (Nat.le_add_right _ _)
    refine this.perm ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  · exact ⟨.refl _ _, fun _ _ _ _ h => h⟩

theorem slots_queue (isl : UInt32) (bi : Nat) : ∀ (n k : Nat) (t : SlotSt),
    let u := loop (slotNext ir plan isl bi) k n t
    Extends t.offs t.faults (u.offs, u.faults) ∧
    ∀ L lo, lo ≤ t.offs.size → (u.offs.size < 2 ^ 32 → Ids lo t.offs.size (t.faults.toList.map (·.targetId) ++ L) →
      Ids lo u.offs.size (u.faults.toList.map (·.targetId) ++ L)) := by
  intro n
  induction n with
  | zero => intro k t; exact ⟨.refl _ _, fun _ _ _ _ h => h⟩
  | succ n ih =>
    intro k t
    obtain ⟨a1, a2⟩ := slot_queue ir plan isl bi k t
    obtain ⟨b1, b2⟩ := ih (k + 1) (slotNext ir plan isl bi k t)
    have h1 := (a1.1 0).size
    have h2 := (b1.1 0).size
    refine ⟨a1.trans b1, fun L lo hlo hs h => b2 L lo (Nat.le_trans hlo h1) hs (a2 L lo hlo (Nat.lt_of_le_of_lt h2 hs) h)⟩

theorem block_queue (isl : UInt32) (stop bi : Nat) {lo : Nat} (t : HotSt) (h : Queued lo t) : Queued lo (blockNext ir plan isl stop bi t) := by
  obtain ⟨h1, h2⟩ := h
  have key := slots_queue ir plan isl bi (plan.blocks[bi]!.endPc.toNat - plan.blocks[bi]!.startPc.toNat - 0) 0 (blockHead plan bi t)
  obtain ⟨k1, k2⟩ := key
  have hz : (blockHead plan bi t).offs.size = t.offs.size + 2 := by
    show (((t.offs.set! bi _).push 0).push 0).size = _
    rw [Array.size_push, Array.size_push, set_size]
  have hz1 := (k1.1 0).size
  have e : (blockNext ir plan isl stop bi t).offs.size = (blockSlots ir plan isl bi t).offs.size := set_size _ _ _
  have hz2 : (blockHead plan bi t).offs.size ≤ (blockSlots ir plan isl bi t).offs.size := hz1
  refine ⟨by omega, fun hs => ?_⟩
  rw [e] at hs ⊢
  have h3 := h2 (by omega)
  have h4 : Ids lo (t.offs.size + 2) (t.faults.toList.map (·.targetId) ++ (t.ooc.toList.map (·.1) ++ [t.offs.size.toUInt32])) := by
    rw [← List.append_assoc]
    exact (h3.append (fresh_ids t.offs.size 1 (by omega)) h1 (by omega)).mono (by omega)
  have h5 := k2 (t.ooc.toList.map (·.1) ++ [t.offs.size.toUInt32]) lo (by omega) hs (by rw [hz]; exact h4)
  show Ids _ _ ((blockSlots ir plan isl bi t).faults.toList.map _ ++ (blockNext ir plan isl stop bi t).ooc.toList.map _)
  unfold blockNext
  dsimp only
  split
  · rw [Array.toList_push, List.map_append]
    simp only [set_size]
    exact h5
  · refine ⟨?_, fun x hx => h5.range x (by
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_append_left _ h))⟩
    have := h5.nodup
    rw [← List.append_assoc, List.map_append, List.nodup_append] at this
    exact this.1

theorem hot_queue (isl : UInt32) (stop : Nat) {lo : Nat} : ∀ (n k : Nat) (t : HotSt), Queued lo t → Queued lo (loop (blockNext ir plan isl stop) k n t)
  | 0, _, _, h => h
  | n + 1, k, t, h => hot_queue isl stop n (k + 1) _ (block_queue ir plan isl stop k t h)

end Phases

#trjitt_verify_axioms fold_thru
#trjitt_verify_axioms goes_ooc
#trjitt_verify_axioms hot_queue

end Trjitt.Backend.Arm64Driver
