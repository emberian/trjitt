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
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64IsaLemmas (xTmp1)
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.Arm64MemCall Trjitt.Backend.TargetCfgSim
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
  room  : t.table.size + t.pure.size + 8 * t.stepN.toNat + 8 * t.deoptN.toNat ≤ t.buf.bytes.size
  steps : t.step.size = 12 * t.stepN.toNat
  replays : t.deopt.size = 12 * t.deoptN.toNat
  dict  : t.pool.words.size < 2 ^ 32 → ColdOp.Dict t.pool

theorem Good.step {t : ColdSt} (h : Good t) : t.step.size % 4 = 0 := by rw [h.steps]; omega
theorem Good.replay {t : ColdSt} (h : Good t) : t.deopt.size % 4 = 0 := by rw [h.replays]; omega

/-- `t` was reached from `s` without binding `X`. -/
structure Goes (X : Nat) (s t : ColdSt) : Prop where
  /-- A resolver that is asked for stays asked for. -/
  uses  : (s.ld = true → t.ld = true) ∧ (s.wr = true → t.wr = true)
  keeps : Keeps X (s.buf, s.offs) (t.buf, t.offs)
  table : CodeBuf.IsPrefix s.table t.table
  pure  : CodeBuf.IsPrefix s.pure t.pure
  step  : CodeBuf.IsPrefix s.step t.step
  pool  : ColdOp.PoolLe s.pool t.pool
  deopt : CodeBuf.IsPrefix s.deopt t.deopt
  good  : t.buf.bytes.size < 2 ^ 32 → Good s → Good t

theorem Goes.refl (X : Nat) (s : ColdSt) : Goes X s s := ⟨⟨id, id⟩, .refl _ _, .refl _, .refl _, .refl _, .refl _, .refl _, fun _ => id⟩

theorem Goes.trans {X : Nat} {s t u : ColdSt} (h1 : Goes X s t) (h2 : Goes X t u) : Goes X s u :=
  ⟨⟨fun h => h2.uses.1 (h1.uses.1 h), fun h => h2.uses.2 (h1.uses.2 h)⟩, h1.keeps.trans h2.keeps, h1.table.trans h2.table, h1.pure.trans h2.pure, h1.step.trans h2.step, h1.pool.trans h2.pool, h1.deopt.trans h2.deopt,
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
  refine ⟨by unfold faultStep; exact ⟨id, id⟩, k, ?_, .refl _, .refl _, .refl _, .refl _, fun hs g => ?_⟩
  · unfold faultStep faultNext
    split
    · exact entry_prefix _ _ _ _ _ _
    · exact .refl _
  · refine ⟨k.buf.wf hs g.wf, k.buf.al g.al, ?_, g.pure, ?_, g.steps, g.replays, g.dict⟩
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

/-- `allocMemCall` either reuses an existing entry or appends one fresh target ID. -/
theorem allocMemCall_spec (k? : Option StubKey) (o : Array UInt32) (q : Array QueuedMemCall) :
    ((allocMemCall k? o q).2.1 = o ∧ (allocMemCall k? o q).2.2 = q ∧
        ∀ tid, (allocMemCall k? o q).1 = some tid → ∃ k, k? = some k ∧ ∃ x ∈ q.toList, x.targetId = tid ∧ x.key = k) ∨
    (∃ k, k? = some k ∧ (allocMemCall k? o q).1 = some o.size.toUInt32 ∧
        (allocMemCall k? o q).2.1 = o.push 0 ∧
        (allocMemCall k? o q).2.2 = q.push ⟨o.size.toUInt32, k⟩) := by
  unfold allocMemCall
  cases k? with
  | none => exact .inl ⟨rfl, rfl, fun _ h => by cases h⟩
  | some k =>
    dsimp only
    cases hf : findMemCall q k with
    | some tid =>
      dsimp only
      refine .inl ⟨rfl, rfl, fun t ht => ?_⟩
      cases ht
      unfold findMemCall at hf
      cases hq : q.find? (fun e => e.key == k) with
      | none => rw [hq] at hf; cases hf
      | some x =>
        rw [hq] at hf
        cases hf
        exact ⟨k, rfl, x, Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some hq), rfl,
          by have e := Array.find?_some hq; exact beq_iff_eq.mp e⟩
    | none =>
      dsimp only
      split
      · exact .inr ⟨k, rfl, rfl, rfl, rfl⟩
      · exact .inl ⟨rfl, rfl, fun _ h => by cases h⟩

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

theorem Ids.once {lo hi : Nat} {l : List UInt32} (h : Ids lo hi l) (a : UInt32) : l.count a ≤ 1 :=
  List.nodup_iff_count.mp ((List.pairwise_map.mp h.nodup).imp fun h e => h (congrArg _ e)) a

/-- Two parts of the ids have none in common. -/
theorem Ids.apart {lo hi : Nat} {l A B : List UInt32} (h : Ids lo hi l) (hc : ∀ a, A.count a + B.count a ≤ l.count a) : ∀ x ∈ A, ∀ y ∈ B, x.toNat ≠ y.toNat := by
  intro x hx y hy e
  obtain rfl := UInt32.toNat_inj.mp e
  have h1 := List.count_pos_iff.mpr hx
  have h2 := List.count_pos_iff.mpr hy
  have h3 := hc x
  have h4 := h.once x
  omega

theorem Ids.part {lo hi : Nat} {l A : List UInt32} (h : Ids lo hi l) (hc : ∀ a, A.count a ≤ l.count a) : Ids lo hi A where
  nodup := by
    have : A.Nodup := List.nodup_iff_count.mpr fun a => Nat.le_trans (hc a) (h.once a)
    exact List.pairwise_map.mpr (this.imp fun hn e => hn (UInt32.toNat_inj.mp e))
  range x hx := h.range x (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hx) (hc x)))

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

/-! ## Chains of runs -/

/-- What a chain keeps: code and pool grow, the table keeps its entries, and every entry has its stub. -/
structure Chains (t u : ChainSt) : Prop where
  buf   : Grew t.buf u.buf
  pool  : ColdOp.PoolLe t.pool u.pool
  table : CodeBuf.IsPrefix t.table u.table
  count : u.buf.bytes.size < 2 ^ 32 → 8 * t.count.toNat ≤ t.buf.bytes.size →
    ∃ k, u.count.toNat = t.count.toNat + k ∧ u.table.size = t.table.size + 12 * k ∧ t.buf.bytes.size + 8 * k ≤ u.buf.bytes.size

theorem Chains.refl (t : ChainSt) : Chains t t := ⟨.refl _, .refl _, .refl _, fun _ _ => ⟨0, rfl, rfl, Nat.le_refl _⟩⟩

theorem Chains.trans {t u v : ChainSt} (h1 : Chains t u) (h2 : Chains u v) : Chains t v :=
  ⟨h1.buf.trans h2.buf, h1.pool.trans h2.pool, h1.table.trans h2.table, fun hs hc => by
    obtain ⟨k, a, b, c⟩ := h1.count (Nat.lt_of_le_of_lt h2.buf.le hs) hc
    obtain ⟨l, a', b', c'⟩ := h2.count hs (by omega)
    exact ⟨k + l, by omega, by omega, by omega⟩⟩

theorem Chains.code (t : ChainSt) {b : CodeBuf} (g : Grew t.buf b) : Chains t { t with buf := b } := ⟨g, .refl _, .refl _, fun _ _ => ⟨0, rfl, rfl, g.le⟩⟩

theorem deoptStub_grows (b : CodeBuf) (i t : UInt32) :
    Grew b (emitArm64CompactDeoptStub b i t) ∧ b.bytes.size + 8 ≤ (emitArm64CompactDeoptStub b i t).bytes.size := by
  refine ⟨inferInstance, ?_⟩
  unfold emitArm64CompactDeoptStub
  simp only [emitArm64Word_size, emitBlToTarget, emitFixupWord_size]
  have : Grew (b.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))) (emitMovImm64ToBuf (b.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))) xTmp1 i.toUInt64) := inferInstance
  have := this.le
  rw [emitArm64Word_size] at this
  omega

theorem chains_run (ir : PackedIrProg) (h : UInt32) (t : ChainSt) (pc stop r : Nat) : Chains t (chainRun ir h t pc stop r) := by
  have hp := ColdOp.poolLe_appendRun t.pool ir pc stop 0
  obtain ⟨g1, g2⟩ := deoptStub_grows t.buf t.count h
  refine ⟨g1, hp, ((word_prefix _ _).trans (word_prefix _ _)).trans (word_prefix _ _), fun hs hc => ⟨1, ?_, ?_, by show t.buf.bytes.size + 8 * 1 ≤ (emitArm64CompactDeoptStub t.buf t.count h).bytes.size; omega⟩⟩
  · have hs : (emitArm64CompactDeoptStub t.buf t.count h).bytes.size < 2 ^ 32 := hs
    exact next_count (n := (emitArm64CompactDeoptStub t.buf t.count h).bytes.size) (m := 0) (by omega) hs
  · show (pushTableU32LE (pushTableU32LE (pushTableU32LE t.table _) _) _).size = _
    rw [word_size, word_size, word_size]

theorem chains_ooc (ir : PackedIrProg) (e : EmitEnv) (h next last : UInt32) (stop : Nat) : ∀ (fuel pc : Nat) (t : ChainSt), Chains t (chainOoc ir e h next last stop fuel pc t)
  | 0, _, t => .code t inferInstance
  | fuel + 1, pc, t => by
    unfold chainOoc
    dsimp only
    split
    · split
      · exact .code t inferInstance
      split
      · exact .code t inferInstance
      · split
        · exact (chains_run ir h t _ _ _).trans (chains_ooc ir e h next last stop fuel _ _)
        · exact Chains.trans (.code t inferInstance) (chains_ooc ir e h next last stop fuel _ _)
    · exact .code t inferInstance

theorem chains_replay (ir : PackedIrProg) (e : EmitEnv) (h r : UInt32) (stop : Nat) : ∀ (fuel pc owed : Nat) (t : ChainSt), Chains t (chainReplay ir e h r stop fuel pc owed t)
  | 0, _, _, t => .code t inferInstance
  | fuel + 1, pc, owed, t => by
    unfold chainReplay
    dsimp only
    split
    · split
      · exact .code t inferInstance
      split
      · exact (chains_run ir h t _ _ _).trans (chains_replay ir e h r stop fuel _ _ _)
      · exact Chains.trans (.code t inferInstance) (chains_replay ir e h r stop fuel _ _ _)
    · exact .code t inferInstance

/-! ## One out-of-compute stub -/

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
    refine ⟨⟨id, id⟩, ⟨g1, o1⟩, entry_prefix _ _ _ _ _ _, .refl _, .refl _, .refl _, .refl _, fun hs g => ?_⟩
    have := g.room; have := g.table
    have hs' : (emitArm64CompactIdxJump t.buf t.count (fid plan 17)).bytes.size < 2 ^ 32 := hs
    refine ⟨g1.wf hs g.wf, g1.al g.al, ?_, g.pure, ?_, g.steps, g.replays, g.dict⟩
    · show (entryOf t.table _ _ _ _ _).size = 8 * (t.count + 1).toNat
      rw [entry_size, next_count (m := 0) (by omega) hs']; omega
    · show (entryOf t.table _ _ _ _ _).size + t.pure.size + 8 * t.stepN.toNat + 8 * t.deoptN.toNat ≤ (emitArm64CompactIdxJump t.buf t.count (fid plan 17)).bytes.size
      rw [entry_size]; omega
  split
  · -- pure: an entry of the pure table
    obtain ⟨g1, g2⟩ := idxJump_grows t.buf t.pureN (fid plan 19)
    refine ⟨⟨id, id⟩, ⟨g1, o1⟩, .refl _, (word_prefix _ _).trans (word_prefix _ _), .refl _, .refl _, .refl _, fun hs g => ?_⟩
    have := g.room; have := g.pure
    have hs' : (emitArm64CompactIdxJump t.buf t.pureN (fid plan 19)).bytes.size < 2 ^ 32 := hs
    refine ⟨g1.wf hs g.wf, g1.al g.al, g.table, ?_, ?_, g.steps, g.replays, g.dict⟩
    · show (pushTableU32LE (pushTableU32LE t.pure _) _).size = 8 * (t.pureN + 1).toNat
      rw [word_size, word_size, next_count (m := 0) (by omega) hs']; omega
    · show t.table.size + (pushTableU32LE (pushTableU32LE t.pure _) _).size + 8 * t.stepN.toNat + 8 * t.deoptN.toNat ≤ (emitArm64CompactIdxJump t.buf t.pureN (fid plan 19)).bytes.size
      rw [word_size, word_size]; omega
  have hp : ColdOp.PoolLe t.pool (if X64ColdMacro.replays ir x.2.startPc.toNat x.2.endPc.toNat then t.pool.appendAt ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat else (t.pool, 0, false)).1 := by
    split
    · exact ColdOp.poolLe_appendRun t.pool ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat
    · exact .refl _
  generalize (if X64ColdMacro.replays ir x.2.startPc.toNat x.2.endPc.toNat then t.pool.appendAt ir x.2.startPc.toNat x.2.endPc.toNat x.2.blockMaxCu.toNat else (t.pool, 0, false)) = q at hp ⊢
  split
  · -- a run of the shared stepper
    obtain ⟨g1, g2⟩ := idxJump_grows t.buf t.stepN (fid plan 21)
    refine ⟨⟨id, id⟩, ⟨g1, o1⟩, .refl _, .refl _, ((word_prefix _ _).trans (word_prefix _ _)).trans (word_prefix _ _), hp, .refl _, fun hs g => ?_⟩
    have := g.room; have hst := g.steps
    have hs' : (emitArm64CompactIdxJump t.buf t.stepN (fid plan 21)).bytes.size < 2 ^ 32 := hs
    have hn : (t.stepN + 1).toNat = t.stepN.toNat + 1 := next_count (m := 0) (by omega) hs'
    refine ⟨g1.wf hs g.wf, g1.al g.al, g.table, g.pure, ?_, ?_, g.replays, fun hz => hp.dict hz (g.dict (Nat.lt_of_le_of_lt hp.words.1 hz))⟩
    · show t.table.size + t.pure.size + 8 * (t.stepN + 1).toNat + 8 * t.deoptN.toNat ≤ (emitArm64CompactIdxJump t.buf t.stepN (fid plan 21)).bytes.size
      rw [hn]; omega
    · show (pushTableU32LE (pushTableU32LE (pushTableU32LE t.step _) _) _).size = 12 * (t.stepN + 1).toNat
      rw [word_size, word_size, word_size, hn]; omega
  · -- a chain of runs
    have hC := chains_ooc ir (coldEnv ir plan isl) (fid plan 21) (pcToBlk ir plan x.2.endPc.toNat) (lastAt plan x.2.blockId.toNat).toUInt32 x.2.endPc.toNat (x.2.endPc.toNat - x.2.startPc.toNat + 1)
      x.2.startPc.toNat ⟨emitRefundToBuf t.buf x.2.blockMaxCu.toNat, q.1, t.step, t.stepN⟩
    revert hC
    generalize chainOoc ir _ _ _ _ _ _ _ _ = u
    intro hC
    have g0 : Grew t.buf (emitRefundToBuf t.buf x.2.blockMaxCu.toNat) := inferInstance
    refine ⟨⟨id, id⟩, ⟨g0.trans hC.buf, o1⟩, .refl _, .refl _, hC.table, hp.trans hC.pool, .refl _, fun hs g => ?_⟩
    have := g.room; have hst := g.steps; have := g0.le
    obtain ⟨k, c1, c2, c3⟩ := hC.count hs (by show 8 * t.stepN.toNat ≤ (emitRefundToBuf t.buf x.2.blockMaxCu.toNat).bytes.size; omega)
    dsimp only at c1 c2 c3 hs
    refine ⟨(g0.trans hC.buf).wf hs g.wf, (g0.trans hC.buf).al g.al, g.table, g.pure, ?_, ?_, g.replays,
      fun hz => (hp.trans hC.pool).dict hz (g.dict (Nat.lt_of_le_of_lt (hp.trans hC.pool).words.1 hz))⟩
    · show t.table.size + t.pure.size + 8 * u.count.toNat + 8 * t.deoptN.toNat ≤ u.buf.bytes.size
      omega
    · show u.table.size = 12 * u.count.toNat
      omega

/-! ## The stubs of the window checks -/

omit ir in
theorem goes_miss (X : Nat) (t : ColdSt) (x : QueuedWinMiss) (hX : x.targetId.toNat ≠ X) : Goes X t (missNext plan t x) := by
  have g1 : Grew t.buf (missNext plan t x).buf := by unfold missNext; dsimp only; infer_instance
  exact ⟨⟨id, id⟩, ⟨g1, (KeepsO.refl _ _).set _ hX⟩, .refl _, .refl _, .refl _, .refl _, .refl _,
    fun hs g => ⟨g1.wf hs g.wf, g1.al g.al, g.table, g.pure, Nat.le_trans g.room g1.le, g.steps, g.replays, g.dict⟩⟩

theorem goes_deopt (isl : UInt32) (X : Nat) (t : ColdSt) (x : QueuedDeoptSlice) (hX : x.targetId.toNat ≠ X) : Goes X t (deoptNext ir plan isl t x) := by
  have o1 : KeepsO X t.offs (t.offs.set! x.targetId.toNat t.buf.bytes.size.toUInt32) := (KeepsO.refl _ _).set _ hX
  have hC := chains_replay ir (coldEnv ir plan isl) (fid plan 23) x.resumeTarget x.slice.endPc.toNat (x.slice.endPc.toNat - x.slice.startPc.toNat + 1) x.slice.startPc.toNat
    (x.blockMaxCu - x.slice.cuConsumedBefore.toNat) ⟨t.buf, t.pool, t.deopt, t.deoptN⟩
  unfold deoptNext
  dsimp only
  revert hC
  generalize chainReplay ir _ _ _ _ _ _ _ _ = u
  intro hC
  refine ⟨⟨id, id⟩, ⟨hC.buf, o1⟩, .refl _, .refl _, .refl _, hC.pool, hC.table, fun hs g => ?_⟩
  have := g.room; have hst := g.replays
  obtain ⟨k, c1, c2, c3⟩ := hC.count hs (by show 8 * t.deoptN.toNat ≤ t.buf.bytes.size; omega)
  dsimp only at c1 c2 c3 hs
  refine ⟨hC.buf.wf hs g.wf, hC.buf.al g.al, g.table, g.pure, ?_, g.steps, ?_, fun hz => hC.pool.dict hz (g.dict (Nat.lt_of_le_of_lt hC.pool.words.1 hz))⟩
  · show t.table.size + t.pure.size + 8 * t.stepN.toNat + 8 * u.count.toNat ≤ u.buf.bytes.size
    omega
  · show u.table.size = 12 * u.count.toNat
    omega

theorem goes_memCall (X : Nat) (t : ColdSt) (x : QueuedMemCall) (hX : x.targetId.toNat ≠ X) :
    Goes X t (memCallNext ir plan t x) := by
  have g1 : Grew t.buf (memCallNext ir plan t x).buf := by unfold memCallNext; dsimp only; infer_instance
  exact ⟨⟨id, id⟩, ⟨g1, (KeepsO.refl _ _).set _ hX⟩, .refl _, .refl _, .refl _, .refl _, .refl _,
    fun hs g => ⟨g1.wf hs g.wf, g1.al g.al, g.table, g.pure, Nat.le_trans g.room g1.le, g.steps, g.replays, g.dict⟩⟩

end Phases

/-! ## The queues of an island -/

section Phases
variable (ir : PackedIrProg) (plan : MachPlan)

/-- The ids an emitter has queued stubs for, and the labels those stubs go back to. -/
def SlotSt.ids (t : SlotSt) : List UInt32 :=
  t.faults.toList.map (·.targetId) ++ (t.misses.toList.map (·.targetId) ++ (t.misses.toList.map (·.resumeAfterGuard) ++
    (t.deopts.toList.map (·.targetId) ++ (t.deopts.toList.map (·.resumeTarget) ++ t.memCalls.toList.map (·.targetId)))))

def HotSt.ids (t : HotSt) : List UInt32 :=
  t.faults.toList.map (·.targetId) ++ (t.misses.toList.map (·.targetId) ++ (t.misses.toList.map (·.resumeAfterGuard) ++
    (t.deopts.toList.map (·.targetId) ++ (t.deopts.toList.map (·.resumeTarget) ++ t.memCalls.toList.map (·.targetId))))) ++ t.ooc.toList.map (·.1)

/-- They occur once each, all from `lo` on. -/
def Queued (lo : Nat) (t : HotSt) : Prop := lo ≤ t.offs.size ∧ (t.offs.size < 2 ^ 32 → Ids lo t.offs.size t.ids)

/-- `u` was reached from `t` by queueing fresh ids. -/
structure Queues (t u : SlotSt) : Prop where
  size     : t.offs.size ≤ u.offs.size
  faults   : ∀ x ∈ t.faults.toList, x ∈ u.faults.toList
  misses   : ∀ x ∈ t.misses.toList, x ∈ u.misses.toList
  deopts   : ∀ x ∈ t.deopts.toList, x ∈ u.deopts.toList
  memCalls : ∀ x ∈ t.memCalls.toList, x ∈ u.memCalls.toList
  ids      : ∀ L lo, lo ≤ t.offs.size → u.offs.size < 2 ^ 32 → Ids lo t.offs.size (t.ids ++ L) → Ids lo u.offs.size (u.ids ++ L)

theorem Queues.refl (t : SlotSt) : Queues t t := ⟨Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ _ _ _ h => h⟩

theorem Queues.trans {t u v : SlotSt} (h1 : Queues t u) (h2 : Queues u v) : Queues t v where
  size := Nat.le_trans h1.size h2.size
  faults x h := h2.faults x (h1.faults x h)
  misses x h := h2.misses x (h1.misses x h)
  deopts x h := h2.deopts x (h1.deopts x h)
  memCalls x h := h2.memCalls x (h1.memCalls x h)
  ids L lo hlo hs h := h2.ids L lo (Nat.le_trans hlo h1.size) hs (h1.ids L lo hlo (Nat.lt_of_le_of_lt h2.size hs) h)

/-- Queueing `new` fresh ids, in any order. -/
theorem Queues.of_perm {t u : SlotSt} {n : Nat} (hz : u.offs.size = t.offs.size + n) (h1 : ∀ x ∈ t.faults.toList, x ∈ u.faults.toList)
    (h2 : ∀ x ∈ t.misses.toList, x ∈ u.misses.toList) (h3 : ∀ x ∈ t.deopts.toList, x ∈ u.deopts.toList)
    (h4 : ∀ x ∈ t.memCalls.toList, x ∈ u.memCalls.toList)
    (h : ∀ a, u.ids.count a = t.ids.count a + ((List.range' t.offs.size n).map (·.toUInt32)).count a) : Queues t u where
  size := by omega
  faults := h1
  misses := h2
  deopts := h3
  memCalls := h4
  ids L lo hlo hs hi := by
    rw [hz] at hs ⊢
    refine (hi.append (fresh_ids _ _ hs) hlo (Nat.le_add_right _ _)).perm (List.perm_iff_count.mpr fun a => ?_)
    simp only [List.count_append, h a]
    omega

theorem loop_queues {g : Nat → SlotSt → SlotSt} (h : ∀ k t, Queues t (g k t)) : ∀ (n k : Nat) (t : SlotSt), Queues t (loop g k n t)
  | 0, _, _ => .refl _
  | n + 1, k, t => (h k t).trans (loop_queues h n (k + 1) _)

theorem slotMemCall_spec (bi : Nat) (o : Array UInt32) (t : SlotSt) :
    ((slotMemCall ir plan bi o t).2.1 = o ∧ (slotMemCall ir plan bi o t).2.2 = t.memCalls) ∨
    ((slotMemCall ir plan bi o t).2.1 = o.push 0 ∧
      ∃ k, (slotMemCall ir plan bi o t).2.2 = t.memCalls.push ⟨o.size.toUInt32, k⟩) := by
  unfold slotMemCall
  rcases allocMemCall_spec _ o t.memCalls with ⟨m1, m2, _⟩ | ⟨k, _, _, m1, m2⟩
  · exact .inl ⟨m1, m2⟩
  · exact .inr ⟨m1, k, m2⟩

theorem queues_slot (isl : UInt32) (bi stop k : Nat) (t : SlotSt) : Queues t (slotNext ir plan isl bi stop k t) := by
  unfold slotNext
  split
  · obtain ⟨s1, new, s2, s3⟩ := allocFaults_spec (slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot t.pc)) t.pc
      (if plan.blocks[bi]!.blockMaxCu.toNat ≥ trapUsed (ir.getSlot t.pc) t.cu then plan.blocks[bi]!.blockMaxCu.toNat - trapUsed (ir.getSlot t.pc) t.cu else 0)
      (baseEnv ir plan).sharedTraps t.offs t.faults
    rcases slotMemCall_spec ir plan bi (slotTraps ir plan plan.blocks[bi]!.blockMaxCu.toNat t).2.1 t with
      ⟨m1, m2⟩ | ⟨m1, k0, m2⟩
    · dsimp only
      split <;>
        exact .of_perm (by rw [m1]; dsimp only [slotTraps]; exact s1)
          (fun x hx => by dsimp only [slotTraps]; rw [s2]; exact List.mem_append_left _ hx) (fun _ h => h) (fun _ h => h)
          (fun x hx => by rw [m2]; exact hx) (fun a => by
            dsimp only [SlotSt.ids]
            rw [m2]; dsimp only [slotTraps]
            rw [s2, List.map_append, s3]
            simp only [List.count_append]
            omega)
    · dsimp only
      split <;>
        exact .of_perm (n := (slotFaults (baseEnv ir plan).isInvalidCallImm false (ir.getSlot t.pc)).length + 1)
          (by rw [m1, Array.size_push]; dsimp only [slotTraps]; rw [s1]; omega)
          (fun x hx => by dsimp only [slotTraps]; rw [s2]; exact List.mem_append_left _ hx) (fun _ h => h) (fun _ h => h)
          (fun x hx => by rw [m2, Array.toList_push]; exact List.mem_append_left _ hx) (fun a => by
            dsimp only [SlotSt.ids]
            rw [m2]; dsimp only [slotTraps]
            rw [s2, Array.toList_push, List.map_append, List.map_append, List.map_cons, List.map_nil, s3, s1,
              List.range'_1_concat, List.map_append, List.map_cons, List.map_nil]
            simp only [List.count_append]
            omega)
  · exact .refl _

omit ir plan in
theorem queues_guard (tbl : Nat) (d : UInt32) (t : SlotSt) (g : WindowGuardPlan) : Queues t (guardAt tbl d t g) := by
  have e : (List.range' t.offs.size 2).map (·.toUInt32) = [t.offs.size.toUInt32, (t.offs.size + 1).toUInt32] := rfl
  refine .of_perm (n := 2) (by unfold guardAt; dsimp only; rw [set_size, Array.size_push, Array.size_push]) (fun _ h => h)
    (fun x h => by unfold guardAt; dsimp only; rw [Array.toList_push]; exact List.mem_append_left _ h) (fun _ h => h) (fun _ h => h) (fun a => ?_)
  rw [e]
  dsimp only [SlotSt.ids, guardAt]
  simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil, Array.size_push]
  omega

omit ir plan in
theorem queues_guards (d : UInt32) (l : List WindowGuardPlan) : ∀ t : SlotSt, Queues t (l.foldl (guardNext d) t) := by
  induction l with
  | nil => exact fun t => .refl _
  | cons g l ih => exact fun t => (queues_guard _ d t g).trans (ih _)

/-- What a slice queues, but for its resume label when it has no checks. -/
theorem queues_slice (isl : UInt32) (bi k : Nat) (t : SlotSt) : Queues t (sliceNext ir plan isl bi k t) := by
  have h1 : Queues t (sliceHead ir plan bi k t) := by
    cases h : (guardsOf (sliceAt ir plan bi k).kind).isEmpty
    · rw [sliceHead_checks rfl h]
      refine Queues.trans (.of_perm (n := 2) (u := checksFrom plan bi (sliceAt ir plan bi k) t) (by unfold checksFrom; dsimp only; rw [Array.size_push, Array.size_push]) (fun _ h => h) (fun _ h => h)
        (fun x h => by unfold checksFrom; dsimp only; rw [Array.toList_push]; exact List.mem_append_left _ h) (fun _ h => h) (fun a => ?_)) (queues_guards _ _ _)
      rw [show (List.range' t.offs.size 2).map (·.toUInt32) = [t.offs.size.toUInt32, (t.offs.size + 1).toUInt32] from rfl]
      dsimp only [SlotSt.ids, checksFrom]
      simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, List.count_append, List.count_cons, List.count_nil, Array.size_push]
      omega
    · unfold sliceHead
      dsimp only
      rw [ite_eq_left h]
      exact ⟨by rw [Array.size_push]; omega, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun L lo hlo hs hi => hi.mono (by dsimp only; rw [Array.size_push]; omega)⟩
  have h2 := h1.trans (loop_queues (queues_slot ir plan isl bi (sliceAt ir plan bi k).endPc.toNat) ((sliceAt ir plan bi k).endPc.toNat - (sliceAt ir plan bi k).startPc.toNat - 0) 0 _)
  have e : (sliceNext ir plan isl bi k t).offs.size = (sliceSlots ir plan isl bi k t).offs.size := (bindBody_size _ _ _ _ _).trans (set_size _ _ _)
  obtain ⟨-, -, r1, r2, r3, -, -⟩ := edge_rest ir plan isl bi k (sliceSlots ir plan isl bi k t)
  have r4 := edge_memCalls ir plan isl bi k (sliceSlots ir plan isl bi k t)
  have ei : (sliceNext ir plan isl bi k t).ids = (sliceSlots ir plan isl bi k t).ids := by
    show (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ _)))) : List UInt32) = _
    rw [show (sliceNext ir plan isl bi k t).faults = _ from r1, show (sliceNext ir plan isl bi k t).misses = _ from r2,
      show (sliceNext ir plan isl bi k t).deopts = _ from r3, show (sliceNext ir plan isl bi k t).memCalls = _ from r4]; rfl
  exact ⟨by rw [e]; exact h2.size, fun x hx => by rw [show (sliceNext ir plan isl bi k t).faults = _ from r1]; exact h2.faults x hx,
    fun x hx => by rw [show (sliceNext ir plan isl bi k t).misses = _ from r2]; exact h2.misses x hx,
    fun x hx => by rw [show (sliceNext ir plan isl bi k t).deopts = _ from r3]; exact h2.deopts x hx,
    fun x hx => by rw [show (sliceNext ir plan isl bi k t).memCalls = _ from r4]; exact h2.memCalls x hx,
    fun L lo hlo hs hi => by rw [e] at hs ⊢; rw [ei]; exact h2.ids L lo hlo hs hi⟩

theorem queues_block (isl : UInt32) (bi : Nat) (t : HotSt) : Queues (blockHead plan bi t) (blockSlots ir plan isl bi t) :=
  loop_queues (queues_slice ir plan isl bi) _ _ _

theorem block_queue (isl : UInt32) (stop bi : Nat) {lo : Nat} (t : HotSt) (h : Queued lo t) : Queued lo (blockNext ir plan isl stop bi t) := by
  obtain ⟨h1, h2⟩ := h
  have key := queues_block ir plan isl bi t
  have hz : (blockHead plan bi t).offs.size = t.offs.size + 1 := by
    show ((t.offs.set! bi _).push 0).size = _
    rw [Array.size_push, set_size]
  have hz2 := key.size
  have e : (blockNext ir plan isl stop bi t).offs.size = (blockSlots ir plan isl bi t).offs.size := set_size _ _ _
  refine ⟨by omega, fun hs => ?_⟩
  rw [e] at hs ⊢
  have h3 := h2 (by omega)
  have h4 : Ids lo (t.offs.size + 1) ((blockHead plan bi t).ids ++ (t.ooc.toList.map (·.1) ++ [t.offs.size.toUInt32])) := by
    rw [← List.append_assoc]
    exact h3.append (fresh_ids t.offs.size 1 (by omega)) h1 (by omega)
  have h5 := key.ids (t.ooc.toList.map (·.1) ++ [t.offs.size.toUInt32]) lo (by omega) hs (by rw [hz]; exact h4)
  show Ids _ _ ((blockSlots ir plan isl bi t).ids ++ (blockNext ir plan isl stop bi t).ooc.toList.map _)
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
#trjitt_verify_axioms goes_deopt
#trjitt_verify_axioms hot_queue

end Trjitt.Backend.Arm64Driver
