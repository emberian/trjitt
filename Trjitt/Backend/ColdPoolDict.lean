import Trjitt.Backend.TargetCfgSim
import Trjitt.Backend.CodeSep
import Trjitt.Backend.ColdStepperProofs

/-!
# The dictionary of the cold pool

`Dict` says every index `ColdPool` hands out is the place of its word. `PoolLe` is what emission does to a
pool: words and references are only appended, and the dictionary stays right.
-/

namespace Trjitt.Backend.ColdOp

open BitVec ZellicX86 Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas
open Trjitt.Backend.X64CodeBuf
open Trjitt.Tactics.FrameSpec Trjitt.Emit.X64Encoder Trjitt.Backend.CodeSep Trjitt.Backend.TargetCfgSim

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The bytes of a pool word. -/
def word8 (v : UInt64) : List UInt8 := (toBytesLE v.toBitVec 8).map byteToU8

theorem word8_length (v : UInt64) : (word8 v).length = 8 := by simp [word8, toBytesLE]

theorem slice_append {b : ByteArray} {k : Nat} {xs ys : List UInt8} :
    CodeBuf.SliceAt b k (xs ++ ys) ↔ CodeBuf.SliceAt b k xs ∧ CodeBuf.SliceAt b (k + xs.length) ys := codeSliceAt_append_iff _ _ _ _

theorem pushU64LE_eq (b : ByteArray) (v : UInt64) : pushU64LE b v = CodeBuf.pushBytes b (word8 v) := by
  have h : word8 v = [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8, (v >>> 32).toUInt8,
      (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8] := by
    simp only [word8, toBytesLE, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  rw [h]; rfl

theorem slice_mono {xs zs : ByteArray} {k : Nat} {bs : List UInt8} (h : CodeBuf.SliceAt xs k bs) (hp : CodeBuf.IsPrefix xs zs) :
    CodeBuf.SliceAt zs k bs :=
  ⟨Nat.le_trans h.1 hp.1, fun i hi => (hp.2 _ (by have := h.1; omega)).trans (h.2 i hi)⟩

theorem prefix_push (b : ByteArray) (bs : List UInt8) : CodeBuf.IsPrefix b (CodeBuf.pushBytes b bs) := CodeBuf.isPrefix_pushBytes b bs

/-- The bytes of a token: its word and the literal behind it. -/
def tokBytes (t : Token) : List UInt8 := word8 t.1 ++ (match t.2 with | some v => word8 v | none => [])

/-! ## The dictionary -/

/-- **Every index the dictionary knows is the place of its word**, and word 0 is the end mark. -/
structure Dict (p : ColdPool) : Prop where
  align : p.words.size % 8 = 0
  zero  : CodeBuf.SliceAt p.words 0 [0]
  index : ∀ w i, p.index[w]? = some i → CodeBuf.SliceAt p.words (8 * i.toNat) (tokBytes (w, none))
  wide  : ∀ w v i, p.wide[(w, v)]? = some i → CodeBuf.SliceAt p.words (8 * i.toNat) (tokBytes (w, some v))

theorem dict_init (n : Nat) : Dict (ColdPool.init n) := by
  have e : (ColdPool.init n).words = CodeBuf.pushBytes (ByteArray.emptyWithCapacity (2 * n + 8)) (word8 0) := pushU64LE_eq _ _
  have h0 : CodeBuf.SliceAt (ColdPool.init n).words 0 (word8 0) := by
    rw [e]; exact CodeBuf.sliceAt_pushBytes (ByteArray.emptyWithCapacity (2 * n + 8)) (word8 0)
  refine ⟨by rw [e, CodeBuf.pushBytes_size, word8_length]; simp [ByteArray.size, ByteArray.emptyWithCapacity]; rfl, ?_, fun w i h => ?_, fun w v i h => ?_⟩
  · rw [show word8 0 = [0] ++ [0, 0, 0, 0, 0, 0, 0] by decide +kernel] at h0
    exact (slice_append.mp h0).1
  · simp [ColdPool.init] at h
  · simp [ColdPool.init] at h

theorem lookup_some {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α] {m : Std.HashMap α UInt32} {k : α} {i : UInt32}
    (h : ColdPool.lookup m k = some i) : m[k]? = some i := by
  unfold ColdPool.lookup at h
  split at h
  · cases h
  · exact h

/-- What interning a token leaves: a dictionary that knows it, with the words before it in place. -/
structure Interned (p p' : ColdPool) (t : Token) (i : UInt32) : Prop where
  dict : Dict p'
  pre  : CodeBuf.IsPrefix p.words p'.words
  refs : p'.refs = p.refs
  at_  : CodeBuf.SliceAt p'.words (8 * i.toNat) (tokBytes t)

theorem intern_spec {p : ColdPool} (D : Dict p) (w : UInt64) (lit : Option UInt64)
    (hs : (p.intern w lit).1.words.size < 2 ^ 32) : Interned p (p.intern w lit).1 (w, lit) (p.intern w lit).2 := by
  obtain ⟨words, refs, index, wide⟩ := p
  obtain ⟨d1, d2, d3, d4⟩ := D
  dsimp only at d1 d2 d3 d4
  have hoff : ∀ (ys : List UInt8), (CodeBuf.pushBytes words ys).size < 2 ^ 32 →
      8 * (words.size / 8).toUInt32.toNat = words.size := fun ys h => by
    rw [CodeBuf.pushBytes_size] at h
    rw [show (words.size / 8).toUInt32.toNat = words.size / 8 from Nat.mod_eq_of_lt (by omega)]; omega
  have hat : ∀ (ys : List UInt8), (CodeBuf.pushBytes words ys).size < 2 ^ 32 →
      CodeBuf.SliceAt (CodeBuf.pushBytes words ys) (8 * (words.size / 8).toUInt32.toNat) ys := fun ys h => by
    rw [hoff ys h]; exact CodeBuf.sliceAt_pushBytes words ys
  cases lit with
  | none =>
    unfold ColdPool.intern at hs ⊢
    dsimp only at hs ⊢
    cases hl : ColdPool.lookup index w with
    | some i => exact ⟨⟨d1, d2, d3, d4⟩, CodeBuf.IsPrefix.refl _, rfl, d3 w i (lookup_some hl)⟩
    | none =>
      rw [hl] at hs
      dsimp only at hs ⊢
      have e : pushU64LE words w = CodeBuf.pushBytes words (tokBytes (w, none)) := by
        rw [pushU64LE_eq, tokBytes, List.append_nil]
      rw [e] at hs ⊢
      have hp := prefix_push words (tokBytes (w, none))
      refine ⟨⟨?_, slice_mono d2 hp, fun w' i h => ?_, fun w' v i h => slice_mono (d4 w' v i h) hp⟩, hp, rfl, hat _ hs⟩
      · show (CodeBuf.pushBytes words _).size % 8 = 0
        rw [CodeBuf.pushBytes_size, tokBytes, List.append_nil, word8_length]; omega
      · dsimp only at h
        rw [Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i he
          have he' : w = w' := by simpa using he
          cases h; subst he'; exact hat _ hs
        · exact slice_mono (d3 w' i h) hp
  | some v =>
    unfold ColdPool.intern at hs ⊢
    dsimp only at hs ⊢
    cases hl : ColdPool.lookup wide (w, v) with
    | some i => exact ⟨⟨d1, d2, d3, d4⟩, CodeBuf.IsPrefix.refl _, rfl, d4 w v i (lookup_some hl)⟩
    | none =>
      rw [hl] at hs
      dsimp only at hs ⊢
      have e : pushU64LE (pushU64LE words w) v = CodeBuf.pushBytes words (tokBytes (w, some v)) := by
        rw [pushU64LE_eq, pushU64LE_eq, tokBytes, ← CodeBuf.pushBytes_append]
      rw [e] at hs ⊢
      have hp := prefix_push words (tokBytes (w, some v))
      refine ⟨⟨?_, slice_mono d2 hp, fun w' i h => slice_mono (d3 w' i h) hp, fun w' v' i h => ?_⟩, hp, rfl, hat _ hs⟩
      · show (CodeBuf.pushBytes words _).size % 8 = 0
        rw [CodeBuf.pushBytes_size, tokBytes, List.length_append, word8_length, word8_length]; omega
      · dsimp only at h
        rw [Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i he
          have he' : (w, v) = (w', v') := by simpa using he
          cases h; cases he'; exact hat _ hs
        · exact slice_mono (d4 w' v' i h) hp

/-! ## References -/

/-- The bytes of a reference. -/
def refBytes (i : UInt32) : List UInt8 :=
  if i < 65535 then [i.toUInt8, (i >>> 8).toUInt8]
  else [255, 255, i.toUInt8, (i >>> 8).toUInt8, (i >>> 16).toUInt8, (i >>> 24).toUInt8]

theorem pushIndex_eq (b : ByteArray) (i : UInt32) : ColdPool.pushIndex b i = CodeBuf.pushBytes b (refBytes i) := by
  unfold ColdPool.pushIndex refBytes
  split <;> rfl

/-! ## Growth -/

structure PoolLe (p q : ColdPool) : Prop where
  words : CodeBuf.IsPrefix p.words q.words
  refs  : CodeBuf.IsPrefix p.refs q.refs
  dict  : q.words.size < 2 ^ 32 → Dict p → Dict q

theorem PoolLe.refl (p : ColdPool) : PoolLe p p := ⟨CodeBuf.IsPrefix.refl _, CodeBuf.IsPrefix.refl _, fun _ h => h⟩

theorem PoolLe.trans {p q r : ColdPool} (h : PoolLe p q) (h' : PoolLe q r) : PoolLe p r :=
  ⟨h.words.trans h'.words, h.refs.trans h'.refs, fun hs hd => h'.dict hs (h.dict (Nat.lt_of_le_of_lt h'.words.1 hs) hd)⟩

theorem poolLe_intern (p : ColdPool) (w : UInt64) (lit : Option UInt64) : PoolLe p (p.intern w lit).1 := by
  refine ⟨?_, ?_, fun hs hd => (intern_spec hd w lit hs).dict⟩
  · obtain ⟨words, refs, index, wide⟩ := p
    cases lit <;> simp only [ColdPool.intern] <;> split
    · exact CodeBuf.IsPrefix.refl _
    · exact isPrefix_pushU64LE _ _
    · exact CodeBuf.IsPrefix.refl _
    · exact (isPrefix_pushU64LE _ _).trans (isPrefix_pushU64LE _ _)
  · obtain ⟨words, refs, index, wide⟩ := p
    cases lit <;> simp only [ColdPool.intern] <;> split <;> exact CodeBuf.IsPrefix.refl _

theorem poolLe_pushRef (p : ColdPool) (i : UInt32) : PoolLe p (p.pushRef i) := by
  obtain ⟨words, refs, index, wide⟩ := p
  refine ⟨CodeBuf.IsPrefix.refl _, ?_, fun _ h => ⟨h.align, h.zero, h.index, h.wide⟩⟩
  show CodeBuf.IsPrefix refs (ColdPool.pushIndex refs i)
  rw [pushIndex_eq]; exact prefix_push _ _

theorem poolLe_go (ir : PackedIrProg) (endPc maxCu : Nat) : ∀ (fuel : Nat) (p : ColdPool) (pc count : Nat),
    PoolLe p (ColdPool.appendRun.go ir endPc maxCu p pc count fuel).1 := by
  intro fuel
  induction fuel with
  | zero => intro p pc count; exact .refl p
  | succ fuel ih =>
    intro p pc count
    rw [ColdPool.appendRun.go]
    split
    · split
      · exact poolLe_pushRef p 0
      · exact .refl p
    · simp only [inline]
      cases decodeColdIrSlot ir pc false with
      | error => exact .refl p
      | ok r =>
        obtain ⟨stride, pair⟩ := r
        dsimp only
        split
        · split
          · exact poolLe_pushRef p 0
          · exact .refl p
        · cases pair with
          | none => exact .refl p
          | some t =>
            obtain ⟨w, lit⟩ := t
            exact ((poolLe_intern p w lit).trans (poolLe_pushRef _ _)).trans (ih _ _ _)

/-- A run only appends, accepted or not. -/
theorem poolLe_appendRun (p : ColdPool) (ir : PackedIrProg) (sp ep cost : Nat) : PoolLe p (p.appendRun ir sp ep cost).1 :=
  poolLe_go ir ep cost _ p sp 0

theorem appendAt_eq (p : ColdPool) (ir : PackedIrProg) (sp ep cost : Nat) : p.appendAt ir sp ep cost =
    ((p.appendRun ir sp ep cost).1, p.refs.size.toUInt32, (p.appendRun ir sp ep cost).2) := rfl

theorem poolLe_midGo (ir : PackedIrProg) (count : Nat) (mid : Nat → Bool) (empty : UInt32) (isEmpty : Nat → Bool) (buckets : UInt64) :
    ∀ (fuel pc : Nat) (p : ColdPool) (offs : Array UInt32) (memo : ByteArray),
      PoolLe p (ColdPool.addMidEntriesBy.go ir count mid empty isEmpty buckets pc fuel p offs memo).1 := by
  intro fuel
  induction fuel with
  | zero => intro pc p offs memo; exact .refl p
  | succ fuel ih =>
    intro pc p offs memo
    rw [ColdPool.addMidEntriesBy.go]
    dsimp only
    split
    · exact .refl p
    · split
      · split
        · exact ih _ _ _ _
        · split
          · exact ih _ _ _ _
          · simp only [inline]
            exact (poolLe_intern p _ _).trans (ih _ _ _ _)
      · exact ih _ _ _ _

/-- The mid-block entries only append. -/
theorem poolLe_addMid (p : ColdPool) (ir : PackedIrProg) (count : Nat) (mid : Nat → Bool) :
    PoolLe p (p.addMidEntriesBy ir count mid).1 := by
  unfold ColdPool.addMidEntriesBy
  exact (poolLe_intern p _ _).trans (poolLe_midGo _ _ _ _ _ _ _ _ _ _ _)

#trjitt_verify_axioms intern_spec
#trjitt_verify_axioms poolLe_appendRun
#trjitt_verify_axioms poolLe_addMid

end Trjitt.Backend.ColdOp
