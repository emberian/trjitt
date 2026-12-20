import Trjitt.Tactics.FrameSpec

/-! Ordered task joins and relocation of private hot buffers. The separation
predicate here is the definition underlying CodeSep.CodeSliceAt. CodeSep
itself imports both emitters, so this layer depends only on FrameSpec. -/
namespace Trjitt.Backend.ParallelEmit
open Trjitt.Tactics.FrameSpec

variable {α β σ : Type}

/-- Keep the spawn pass separate from the join pass even after inlining. -/
@[noinline] def start (f : α → β) (xs : List α) : List (Task β) :=
  xs.map fun x => Task.spawn fun _ => f x

def orderedMap (f : α → β) (xs : List α) : List β :=
  (start f xs).map Task.get

theorem orderedMap_eq (f : α → β) (xs : List α) : orderedMap f xs = xs.map f := by
  rw [orderedMap, start, List.map_map]
  rfl

structure Span where
  lo : Nat
  hi : Nat
  deriving Inhabited

def Span.indices (r : Span) := List.range' r.lo (r.hi - r.lo)

/-- A requested cut may move forward, e.g. to keep a guard and its
secondary entry together. Even a cut outside the interval is harmless. -/
def partition (cut : Nat → Nat) (width : Nat) : Nat → Nat → Nat → List Span
  | fuel, lo, hi => if lo ≥ hi then [] else
    match fuel with
    | 0 => [⟨lo,hi⟩]
    | n+1 =>
      let mid := min hi (max (lo+1) (cut (lo+width)))
      ⟨lo,mid⟩ :: partition cut width n mid hi

theorem partition_covers (cut : Nat → Nat) (width n lo hi : Nat) :
    ((partition cut width n lo hi).map Span.indices).flatten = List.range' lo (hi-lo) := by
  induction n generalizing lo with
  | zero =>
    rw [partition]; split
    · simp [Nat.sub_eq_zero_of_le (by omega : hi ≤ lo)]
    · simp [Span.indices]
  | succ n ih =>
    rw [partition]; split
    · simp [Nat.sub_eq_zero_of_le (by omega : hi ≤ lo)]
    · let mid := min hi (max (lo+1) (cut (lo+width)))
      have hlo : lo ≤ mid := by unfold mid; omega
      have hhi : mid ≤ hi := Nat.min_le_left ..
      simp only [List.map_cons, List.flatten_cons, ih, Span.indices]
      change List.range' lo (mid-lo) ++ List.range' mid (hi-mid) = _
      conv => lhs; rhs; arg 1; rw [← Nat.add_sub_of_le hlo]
      rw [List.range'_append_1, show mid-lo+(hi-mid) = hi-lo by omega]

/-- Do not split a chain with internal entry labels. -/
def afterChain (continues : Nat → Bool) (hi i : Nat) : Nat := Id.run do
  for j in [i:hi] do
    if !continues (j-1) then return j
  return hi

def spans (cut : Nat → Nat) (width lo hi : Nat) : List Span :=
  partition cut width ((hi-lo) / max 1 width) lo hi

/-- Shift only the packed patch positions and the chunk-private label IDs.
Guest and fixed helper IDs live in the common namespace. -/
@[inline] def relocate (dst src : FixupSlab) (base : UInt32) (rename : UInt32 → UInt32) :
    FixupSlab := Id.run do
  let mut out := dst
  for i in [:src.size] do
    let (pos,id,k) := src.read i
    out := CodeBuf.pushFixup out (pos + base) (rename id) k
  return out

@[noinline] private def appendAtBase (bytes : α → ByteArray) (link : σ → Nat → α → σ)
    (buf : ByteArray) (state : σ) (c : α) (base : Nat) : ByteArray × σ :=
  (buf ++ bytes c, link state base c)

/-- Exclusive scan fused into the copy. The metadata callback consumes the
old byte count before the following append, never a reference to the bytes. -/
def concatChunksWithPrefixSum (bytes : α → ByteArray) (link : σ → Nat → α → σ)
    (initial : ByteArray × σ) (chunks : List α) : ByteArray × σ :=
  chunks.foldl (fun (buf, state) c => appendAtBase bytes link buf state c buf.size) initial

def stream (bytes : α → ByteArray) (out : ByteArray) (xs : List α) :=
  xs.foldl (fun b x => b ++ bytes x) out

variable (bytes : α → ByteArray) (link : σ → Nat → α → σ)

theorem concat_eq_stream (b : ByteArray) (s : σ) (xs : List α) :
    (concatChunksWithPrefixSum bytes link (b,s) xs).1 = stream bytes b xs := by
  induction xs generalizing b s with
  | nil => rfl
  | cons x xs ih => exact ih _ _

theorem stream_size (b : ByteArray) (xs : List α) :
    (stream bytes b xs).size = b.size + (xs.map (fun x => (bytes x).size)).sum := by
  induction xs generalizing b with
  | nil => simp [stream]
  | cons x xs ih =>
    change (stream bytes (b ++ bytes x) xs).size = _
    simp [ih, Nat.add_assoc]

theorem stream_append (b : ByteArray) (xs : List α) :
    stream bytes b xs = b ++ stream bytes ByteArray.empty xs := by
  induction xs generalizing b with
  | nil => simp [stream]
  | cons x xs ih =>
    change stream bytes (b ++ bytes x) xs = b ++ stream bytes (ByteArray.empty ++ bytes x) xs
    rw [ByteArray.empty_append, ih (b ++ bytes x), ih (bytes x), ByteArray.append_assoc]

/-- Every chunk, including an empty one, owns its exact half-open
interval after an arbitrary prefix and before an arbitrary suffix. -/
theorem chunk_slice (b : ByteArray) (s : σ) (pre post : List α) (x : α) :
    CodeBuf.SliceAt (concatChunksWithPrefixSum bytes link (b,s) (pre ++ x :: post)).1
      (b.size + (pre.map (fun y => (bytes y).size)).sum) (bytes x).data.toList := by
  rw [concat_eq_stream, ← stream_size]
  unfold stream
  rw [List.foldl_append, List.foldl_cons]
  generalize List.foldl _ b pre = a
  change CodeBuf.SliceAt (stream bytes (a ++ bytes x) post) a.size _
  rw [stream_append]
  generalize stream bytes ByteArray.empty post = z
  constructor
  · simp
  · intro i hi
    have h : i < (bytes x).size := by simpa using hi
    change ((a ++ bytes x ++ z).data)[a.size+i]! = _
    rw [getElem!_pos _ _ (by simp; omega), Array.getElem_toList]
    change (a ++ bytes x ++ z)[a.size+i]'(by simp; omega) = (bytes x)[i]
    rw [ByteArray.getElem_append_left (by simp; omega),
      ByteArray.getElem_append_right (by omega)]
    simp

/-- The same scan argument supplied to the relocation callback is the
offset of the next chunk. This includes the nonempty prologue. -/
theorem link_base (b : ByteArray) (s : σ) (pre post : List α) (x : α) :
    let p := concatChunksWithPrefixSum bytes link (b,s) pre
    concatChunksWithPrefixSum bytes link (b,s) (pre ++ x :: post) =
      concatChunksWithPrefixSum bytes link
        (p.1 ++ bytes x, link p.2 (b.size + (pre.map (fun y => (bytes y).size)).sum) x) post := by
  dsimp only
  rw [← stream_size, ← concat_eq_stream bytes link b s]
  unfold concatChunksWithPrefixSum
  rw [List.foldl_append, List.foldl_cons]
  rfl

/-- Transport a previously established instruction slice, even when it
does not start or end at a chunk boundary. -/
theorem shift_slice (b : ByteArray) (s : σ) (pre post : List α) (x : α)
    {k : Nat} {bs : List UInt8} (hs : CodeBuf.SliceAt (bytes x) k bs) :
    CodeBuf.SliceAt (concatChunksWithPrefixSum bytes link (b,s) (pre ++ x :: post)).1
      (b.size + (pre.map (fun y => (bytes y).size)).sum + k) bs := by
  have hc := chunk_slice bytes link b s pre post x
  have bound := hs.1
  have size := hc.1
  simp only [Array.length_toList, ByteArray.size_data] at size
  refine ⟨by omega, fun i hi => ?_⟩
  have hki : k + i < (bytes x).size := by omega
  rw [Nat.add_assoc _ k i, hc.2 (k+i) (by simpa using hki), Array.getElem_toList, ← hs.2 i hi]
  exact (getElem!_pos (bytes x).data (k+i) hki).symm

theorem disjoint (b : ByteArray) (pre middle : List α) (x : α) :
    (stream bytes b pre).size + (bytes x).size ≤
      (stream bytes b (pre ++ x :: middle)).size := by
  simp [stream_size, Nat.add_assoc]

/-- Partitioning a sequential per-block stream cannot change any byte.
The block emitter is arbitrary. The chunk worker may fuse the inner fold
as long as it emits that range's stream. -/
theorem parallel_blocks (block : Nat → ByteArray) (cut : Nat → Nat)
    (w lo hi : Nat) (b : ByteArray) (s : σ) (worker : Span → α)
    (h : ∀ r, bytes (worker r) = stream block ByteArray.empty r.indices) :
    (concatChunksWithPrefixSum bytes link (b,s) (orderedMap worker (spans cut w lo hi))).1 =
      stream block b (List.range' lo (hi-lo)) := by
  rw [orderedMap_eq, concat_eq_stream, spans, ← partition_covers cut w ((hi-lo) / max 1 w)]
  generalize partition cut w _ lo hi = rs
  induction rs generalizing b with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.map_cons, List.flatten_cons]
    change stream bytes (b ++ bytes (worker r)) _ = _
    rw [ih, h, ← stream_append]
    exact (List.foldl_append ..).symm

#trjitt_verify_axioms orderedMap_eq
#trjitt_verify_axioms partition_covers
#trjitt_verify_axioms chunk_slice
#trjitt_verify_axioms link_base
#trjitt_verify_axioms shift_slice
#trjitt_verify_axioms disjoint
#trjitt_verify_axioms parallel_blocks
end Trjitt.Backend.ParallelEmit
