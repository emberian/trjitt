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

/-- The words are whole, and word 0 is the end mark. That an index found is the place of its word needs no invariant: `findWord_spec`. -/
structure Dict (p : ColdPool) : Prop where
  align : p.words.size % 8 = 0
  zero  : CodeBuf.SliceAt p.words 0 [0]

theorem dict_init (n : Nat) : Dict (ColdPool.init n) := by
  have e : (ColdPool.init n).words = CodeBuf.pushBytes (ByteArray.emptyWithCapacity (2 * n + 8)) (word8 0) := pushU64LE_eq _ _
  have h0 : CodeBuf.SliceAt (ColdPool.init n).words 0 (word8 0) := by
    rw [e]; exact CodeBuf.sliceAt_pushBytes (ByteArray.emptyWithCapacity (2 * n + 8)) (word8 0)
  refine ⟨by rw [e, CodeBuf.pushBytes_size, word8_length]; simp [ByteArray.size, ByteArray.emptyWithCapacity]; rfl, ?_⟩
  rw [show word8 0 = [0] ++ [0, 0, 0, 0, 0, 0, 0] by decide +kernel] at h0
  exact (slice_append.mp h0).1

/-- A word read is a word that stands there. -/
theorem slice_of_read {b : ByteArray} {o : Nat} (h : o + 8 ≤ b.size) : CodeBuf.SliceAt b o (word8 (FastByteSlab.baReadU64LE b o)) := by
  refine ⟨by rw [word8_length]; exact h, fun i hi => ?_⟩
  rw [word8_length] at hi
  have h4 : o + 4 ≤ b.size := by omega
  have h8 : o + 4 + 4 ≤ b.size := by omega
  simp only [word8, toBytesLE, List.getElem_map, List.getElem_range, FastByteSlab.baReadU64LE, FastByteSlab.baReadU32LE, h, h4, h8, ↓reduceIte,
    Nat.add_assoc, Nat.reduceAdd]
  apply UInt8.eq_of_toBitVec_eq
  rw [byteToU8_toBitVec]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals first | omega | skip
  all_goals
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j
  all_goals first | omega | skip
  all_goals
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64, UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
      UInt8.toBitVec_toUInt32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.shiftLeft_eq',
      BitVec.getLsbD_shiftLeft, BitVec.toNat_umod, UInt64.toNat_toBitVec, UInt32.toNat_toBitVec, UInt64.toNat_ofNat, UInt32.toNat_ofNat]
    simp

/-- **What a search returns is the place of its word**, whatever the table holds. -/
theorem findWord_spec (words tab : ByteArray) (w mask : UInt64) : ∀ (fuel : Nat) (pos : UInt64),
    (ColdPool.findWord words tab w mask fuel pos != 0) = true →
      CodeBuf.SliceAt words (8 * (ColdPool.findWord words tab w mask fuel pos).toNat) (tokBytes (w, none))
  | 0, _, h => absurd h (by simp [ColdPool.findWord])
  | fuel + 1, pos, h => by
    rw [ColdPool.findWord] at h ⊢
    simp only [ColdPool.wordAt_eq] at h ⊢
    split at h
    · exact absurd h (by decide)
    · rename_i h0
      rw [ite_eq_right h0]
      split at h
      · rename_i hit
        rw [ite_eq_left hit]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
        rw [tokBytes, List.append_nil, ← hit.1]
        exact slice_of_read hit.2
      · rename_i miss
        rw [ite_eq_right miss]
        exact findWord_spec words tab w mask fuel _ h

theorem findPair_spec (words tab : ByteArray) (w v mask : UInt64) : ∀ (fuel : Nat) (pos : UInt64),
    (ColdPool.findPair words tab w v mask fuel pos != 0) = true →
      CodeBuf.SliceAt words (8 * (ColdPool.findPair words tab w v mask fuel pos).toNat) (tokBytes (w, some v))
  | 0, _, h => absurd h (by simp [ColdPool.findPair])
  | fuel + 1, pos, h => by
    rw [ColdPool.findPair] at h ⊢
    simp only [ColdPool.wordAt_eq] at h ⊢
    split at h
    · exact absurd h (by decide)
    · rename_i h0
      rw [ite_eq_right h0]
      split at h
      · rename_i hit
        rw [ite_eq_left hit]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hit
        obtain ⟨⟨h1, h2⟩, h3⟩ := hit
        refine slice_append.mpr ⟨?_, ?_⟩
        · rw [← h1]; exact slice_of_read (by omega)
        · rw [word8_length]; dsimp only; rw [← h2]; exact slice_of_read h3
      · rename_i miss
        rw [ite_eq_right miss]
        exact findPair_spec words tab w v mask fuel _ h

/-- What interning a token leaves: a dictionary that knows it, with the words before it in place. -/
structure Interned (p p' : ColdPool) (t : Token) (i : UInt32) : Prop where
  dict : Dict p'
  pre  : CodeBuf.IsPrefix p.words p'.words
  refs : p'.refs = p.refs
  at_  : CodeBuf.SliceAt p'.words (8 * i.toNat) (tokBytes t)

theorem intern_spec {p : ColdPool} (D : Dict p) (w : UInt64) (lit : Option UInt64)
    (hs : (p.intern w lit).1.words.size < 2 ^ 32) : Interned p (p.intern w lit).1 (w, lit) (p.intern w lit).2 := by
  obtain ⟨words, refs, index, wide⟩ := p
  obtain ⟨d1, d2⟩ := D
  dsimp only at d1 d2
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
    by_cases hl : (ColdPool.lookupWord words index w != 0) = true
    · rw [ite_eq_left hl]
      exact ⟨⟨d1, d2⟩, CodeBuf.IsPrefix.refl _, rfl, findWord_spec words index w _ _ _ hl⟩
    · rw [ite_eq_right hl] at hs ⊢
      dsimp only at hs ⊢
      have e : pushU64LE words w = CodeBuf.pushBytes words (tokBytes (w, none)) := by
        rw [pushU64LE_eq, tokBytes, List.append_nil]
      rw [e] at hs ⊢
      have hp := prefix_push words (tokBytes (w, none))
      refine ⟨⟨?_, slice_mono d2 hp⟩, hp, rfl, hat _ hs⟩
      show (CodeBuf.pushBytes words _).size % 8 = 0
      rw [CodeBuf.pushBytes_size, tokBytes, List.append_nil, word8_length]; omega
  | some v =>
    unfold ColdPool.intern at hs ⊢
    dsimp only at hs ⊢
    by_cases hl : (ColdPool.lookupPair words wide w v != 0) = true
    · rw [ite_eq_left hl]
      exact ⟨⟨d1, d2⟩, CodeBuf.IsPrefix.refl _, rfl, findPair_spec words wide w v _ _ _ hl⟩
    · rw [ite_eq_right hl] at hs ⊢
      dsimp only at hs ⊢
      have e : pushU64LE (pushU64LE words w) v = CodeBuf.pushBytes words (tokBytes (w, some v)) := by
        rw [pushU64LE_eq, pushU64LE_eq, tokBytes, ← CodeBuf.pushBytes_append]
      rw [e] at hs ⊢
      have hp := prefix_push words (tokBytes (w, some v))
      refine ⟨⟨?_, slice_mono d2 hp⟩, hp, rfl, hat _ hs⟩
      show (CodeBuf.pushBytes words _).size % 8 = 0
      rw [CodeBuf.pushBytes_size, tokBytes, List.length_append, word8_length, word8_length]; omega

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
  refine ⟨CodeBuf.IsPrefix.refl _, ?_, fun _ h => ⟨h.align, h.zero⟩⟩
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

theorem poolLe_midGo (ir : PackedIrProg) (count : Nat) (mid : Nat → Bool) (empty : UInt32) (isEmpty : Nat → Bool) (mask : UInt64) :
    ∀ (fuel pc : Nat) (p : ColdPool) (offs : Array UInt32) (memo : ByteArray),
      PoolLe p (ColdPool.addMidEntriesBy.go ir count mid empty isEmpty mask pc fuel p offs memo).1 := by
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

#trjitt_verify_axioms findWord_spec
#trjitt_verify_axioms findPair_spec
#trjitt_verify_axioms intern_spec
#trjitt_verify_axioms poolLe_appendRun
#trjitt_verify_axioms poolLe_addMid

end Trjitt.Backend.ColdOp
