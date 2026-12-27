-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.EarlyKernelSound
import Trjitt.Decompile.ShiftBatchBridge

/-!
# What a path needs of each account

A path ran early. Which of the accounts that it wrote may others have changed since, and what is to be stored then?

`footprint` (`PathTake.lean`) follows words through a tape: a word that a path only adds to, takes from and compares may hold another number at the turn. That says something of
addresses in the memory of a tape. A host has accounts, versions, and 64 bits for the pieces of an account that changed. `extractDeltaLens` puts the one in terms of the other. For every account it gives

* `lam`: the room of the lamports;
* `rooms`: the words of the data that only move, **at any byte offset** (36 for the supply of a mint, 64 for the amount of a token account), each with the least and the most that it may be;
* `reads`, `writes`: the pieces of the data that hold anything else that was read or stored.

`extractDeltaLens_sound`: if every account passes `AcctLens.ok` with what there is now, then the transaction comes now to what `hostTake` puts together out of the image that the early run left and the account of now.
Nothing is asked of the extraction itself: it checks what it needs of the footprint and gives `none` otherwise.
-/

set_option autoImplicit false

namespace Trjitt.Decompile.DeltaLens
open Sbpf FissionCert PathWindow EarlyRun EarlyKernel

/-! ## Rooms as two words -/

/-- The words that differ from `v` by at least `r.1` and at most `r.2`. -/
def absRoom (v : UInt64) (r : Int × Int) : UInt64 × UInt64 :=
  let l := max 0 ((v.toNat : Int) + r.1)
  let h := min (2 ^ 64 - 1) ((v.toNat : Int) + r.2)
  if l ≤ h then (l.toNat.toUInt64, h.toNat.toUInt64) else (1, 0)

theorem absRoom_holds {v w : UInt64} {r : Int × Int} (h1 : (absRoom v r).1 ≤ w) (h2 : w ≤ (absRoom v r).2) :
    r.1 ≤ (w.toNat : Int) - v.toNat ∧ (w.toNat : Int) - v.toNat ≤ r.2 := by
  have a1 := v.toNat_lt; have a2 := w.toNat_lt
  unfold absRoom at h1 h2
  dsimp only at h1 h2
  split at h1
  · rename_i h
    rw [ite_eq_left h] at h2
    rw [UInt64.le_iff_toNat_le] at h1 h2
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat'] at h1 h2
    omega
  · rename_i h
    rw [ite_eq_right h] at h2
    rw [UInt64.le_iff_toNat_le] at h1 h2
    simp only [UInt64.reduceToNat] at h1 h2
    omega

/-- And neither does the word leave the 64 bits when it is moved as `seen` was moved to `post`. -/
def closeRoom (seen post : UInt64) (r : UInt64 × UInt64) : UInt64 × UInt64 := (leastEnd r.1 seen post, mostEnd r.2 seen post)

theorem closeRoom_holds {seen post w : UInt64} {r : UInt64 × UInt64} (h : EarlyKernel.roomOk (closeRoom seen post r).1 (closeRoom seen post r).2 w = true) : r.1 ≤ w ∧ w ≤ r.2 := by
  unfold EarlyKernel.roomOk closeRoom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨((least_iff r.1 seen post 0 w).mp h1).1, ?_⟩
  unfold mostEnd at h2
  split at h2
  · exact ((most_iff r.2 seen seen _ w).mp h2).1
  · exact h2

/-- What all needs of the word at `a` leave room for. -/
def needRoom (T : Array UInt64) (needs : List Need) (a : Nat) : Int × Int :=
  needs.foldr (fun n r => if n.word = a then (max (n.room T).1 r.1, min (n.room T).2 r.2) else r) (-2 ^ 64, 2 ^ 64)

theorem needRoom_holds {T : Array UInt64} {a : Nat} {d : Int} : ∀ {needs : List Need}, (needRoom T needs a).1 ≤ d → d ≤ (needRoom T needs a).2 →
    ∀ n ∈ needs, n.word = a → (n.room T).1 ≤ d ∧ d ≤ (n.room T).2
  | [], _, _, n, hn, _ => by cases hn
  | k :: l, h1, h2, n, hn, ha => by
    unfold needRoom at h1 h2
    rw [List.foldr_cons] at h1 h2
    rcases List.mem_cons.mp hn with rfl | hn
    · rw [ite_eq_left ha] at h1 h2; dsimp only at h1 h2; omega
    · refine needRoom_holds (needs := l) ?_ ?_ n hn ha <;> unfold needRoom <;> split at h1 <;> simp_all <;> omega

/-! ## Bytes and pieces -/

/-- The addresses of the bytes at `l`. -/
def bytesOf (l : List (Nat × Nat)) : List Nat := l.flatMap fun r => (List.range r.2).map (r.1 + ·)

theorem mem_bytesOf {l : List (Nat × Nat)} {j : Nat} : j ∈ bytesOf l ↔ ∃ r ∈ l, r.1 ≤ j ∧ j < r.1 + r.2 := by
  unfold bytesOf
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨r, hr, i, hi, e⟩ => ⟨r, hr, by omega, by omega⟩, fun ⟨r, hr, h1, h2⟩ => ⟨r, hr, j - r.1, by omega, by omega⟩⟩

/-- Whether one of them is in the lamports of account `s`. -/
def lamIn (s : Nat) (js : List Nat) : Bool := js.any fun j => j / 2 ^ 24 == s && decide (j % 2 ^ 24 < 8)

/-- The offsets in the data of account `s`. -/
def dataIn (s : Nat) (js : List Nat) : List Nat := js.filterMap fun j => if j / 2 ^ 24 = s ∧ 8 ≤ j % 2 ^ 24 then some (j % 2 ^ 24 - 8) else none

theorem mem_dataIn {s o : Nat} {js : List Nat} (h : s * 2 ^ 24 + 8 + o ∈ js) (ho : o + 8 < 2 ^ 24) : o ∈ dataIn s js := by
  refine List.mem_filterMap.mpr ⟨_, h, ?_⟩
  rw [ite_eq_left (by omega)]
  congr 1; omega

theorem lamIn_of {s i : Nat} {js : List Nat} (h : s * 2 ^ 24 + i ∈ js) (hi : i < 8) : lamIn s js = true :=
  List.any_eq_true.mpr ⟨_, h, by rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega⟩

/-- The pieces that hold the offsets. -/
def chunksOf (shift : UInt64) (os : List Nat) : UInt64 := os.foldr (fun o m => chunkMark m o.toUInt64 shift) 0

theorem chunksOf_mem {shift : UInt64} : ∀ {os : List Nat} {o : Nat}, o ∈ os → (chunksOf shift os &&& chunkBit o.toUInt64 shift) ≠ 0
  | k :: l, o, h => by
    unfold chunksOf
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact (chunkMark_spec _ _ _).1
    · exact (chunkMark_spec _ _ _).2 _ (chunksOf_mem h)

theorem chunkBit_ne (off shift : UInt64) : chunkBit off shift ≠ 0 := fun h => (chunkMark_spec 0 off shift).1 (by rw [h]; exact UInt64.and_zero)

theorem and_none (x : UInt64) : none_ &&& x = x := by
  refine word_ext fun i hi => ?_
  rw [byteOf_and _ _ hi, show byteOf none_ i = 0xFF by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide, UInt8.and_comm, and_ff]

/-- A piece that changed is in neither of two masks that are apart from what changed. -/
theorem apart_bits {r w d off shift : UInt64} (h : ((r ||| w) &&& d) = 0) (hd : (d &&& chunkBit off shift) ≠ 0) :
    (r &&& chunkBit off shift) = 0 ∧ (w &&& chunkBit off shift) = 0 := by
  have hn : ¬ ((r ||| w) &&& chunkBit off shift) ≠ 0 := fun g => hd (chunks_disjoint_at _ _ off shift h g)
  rw [and_chunkBit_ne_zero_iff, UInt64.toBitVec_or, BitVec.getLsbD_or, Bool.or_eq_true, not_or] at hn
  exact ⟨Classical.byContradiction fun g => hn.1 ((and_chunkBit_ne_zero_iff _ _ _).mp g), Classical.byContradiction fun g => hn.2 ((and_chunkBit_ne_zero_iff _ _ _).mp g)⟩

/-! ## The extraction -/

/-- What a path needs of one account, and what it does to it. -/
structure AcctLens where
  lam : UInt64 × UInt64
  /-- Byte offset in the data, least, most. -/
  rooms : List (Nat × UInt64 × UInt64)
  reads : UInt64
  writes : UInt64
  deriving Repr, Inhabited

def apart (a w b : Nat) : Bool := decide (a + w ≤ b) || decide (b + 8 ≤ a)

/-- Which words of the footprint are words of accounts, and that nothing else is read or stored there. -/
def clean (n : Nat) (len : Nat → Nat) (F : Footprint) (stores : List (Nat × MemWidth × UInt64)) : Bool :=
  F.moves.all (fun b => decide (b / 2 ^ 24 < n) && (b % 2 ^ 24 == 0 || (decide (8 ≤ b % 2 ^ 24) && decide (b % 2 ^ 24 ≤ len (b / 2 ^ 24)))) &&
    F.moves.all (fun c => b == c || apart b 8 c) && F.reads.all (fun r => apart r.1 r.2 b) && F.whole.all (fun u => u != b / 2 ^ 24)) &&
  F.needs.all (fun k => F.moves.contains k.word) &&
  F.marks.length == stores.length &&
  (F.marks.zip stores).all fun q => match q.1 with
    | some b => F.moves.contains b && q.2.1 == b && decide (q.2.2.1 = .b8)
    | none => F.moves.all fun b => apart q.2.1 q.2.2.1.bytes.toNat b

/-- The stores of values that move with no word. -/
def plain (marks : List (Option Nat)) (stores : List (Nat × MemWidth × UInt64)) : List (Nat × Nat) :=
  (marks.zip stores).filterMap fun q => match q.1 with
    | none => some (q.2.1, q.2.2.1.bytes.toNat)
    | some _ => none

def lensOf (shift : UInt64) (M : Mem) (F : Footprint) (fin : TSt) (s : Nat) : AcctLens :=
  let R := bytesOf F.reads
  let W := bytesOf (plain F.marks fin.stores)
  let M' := applyStores M fin.stores
  let close (b : Nat) := closeRoom (readM M b .b8) (readM M' b .b8) (absRoom (readM M b .b8) (needRoom fin.vals F.needs b))
  let la := s * 2 ^ 24
  { lam := if F.moves.contains la then close la else if lamIn s R || lamIn s W || F.whole.contains s then (readM M la .b8, readM M la .b8) else (0, none_)
    rooms := (F.moves.filter fun b => b / 2 ^ 24 == s && decide (8 ≤ b % 2 ^ 24)).map fun b => (b % 2 ^ 24 - 8, close b)
    reads := if F.whole.contains s then none_ else chunksOf shift (dataIn s R)
    writes := chunksOf shift (dataIn s W) }

/-- **What a path needs of each of its `n` accounts**, from its footprint and its run on the memory `M`. `len`: the lengths of their data; `shift`: the host's pieces of account `s` have `2 ^ shift s` bytes. `none`: something else is
read or stored where a word moves. -/
def extractDeltaLens (n : Nat) (len : Nat → Nat) (shift : Nat → UInt64) (M : Mem) (F : Footprint) (fin : TSt) : Option (Nat → AcctLens) :=
  if clean n len F fin.stores then some fun s => lensOf (shift s) M F fin s else none

theorem apart_iff {a w b : Nat} : apart a w b = true ↔ a + w ≤ b ∨ b + 8 ≤ a := by unfold apart; simp

/-! ## Compiled footprint validation

Sort only for validation. Equal starts are legal, and their multiplicity
and original order remain observable in the serialized rooms. -/

private def separated : List Nat → Bool
  | a :: b :: rest => (a == b || decide (a + 8 ≤ b)) && separated (b :: rest)
  | _ => true

private theorem separated_spec : ∀ xs : List Nat, xs.Pairwise (· ≤ ·) →
    (separated xs = true ↔ ∀ a ∈ xs, ∀ b ∈ xs, a = b ∨ a + 8 ≤ b ∨ b + 8 ≤ a)
  | [], _ => by simp [separated]
  | [_], _ => by simp [separated]
  | a :: b :: xs, sorted => by
    obtain ⟨ha, tail⟩ := List.pairwise_cons.mp sorted
    have hab := ha b (by simp)
    rw [separated, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      separated_spec _ tail]
    constructor
    · rintro ⟨step, rest⟩
      have front : ∀ c ∈ b :: xs, a = c ∨ a + 8 ≤ c := by
        intro c hc
        have hbc : b ≤ c := (List.mem_cons.mp hc).elim (by rintro rfl; exact Nat.le_refl _)
          ((List.pairwise_cons.mp tail).1 c)
        have := rest b (by simp) c hc
        omega
      intro x hx y hy
      rcases List.mem_cons.mp hx with ex | hx <;> rcases List.mem_cons.mp hy with ey | hy
      · omega
      · subst x; have := front y hy; omega
      · subst y; have := front x hx; omega
      · exact rest x hx y hy
    · intro h
      have := h a (by simp) b (by simp)
      exact ⟨by omega, fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩

private def movesOk (xs : List Nat) : Bool :=
  separated (xs.mergeSort (· ≤ ·))

private theorem movesOk_spec (xs : List Nat) :
    movesOk xs = true ↔ ∀ a ∈ xs, ∀ b ∈ xs, a = b ∨ a + 8 ≤ b ∨ b + 8 ≤ a := by
  have sorted : (xs.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
        (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
        (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Nat.le_total) xs)
  simp only [movesOk, separated_spec _ sorted, List.mem_mergeSort]

private theorem contains_index (xs : List Nat) (k : Nat) :
    (Std.HashSet.ofList xs).contains k = xs.contains k := by
  exact Bool.eq_iff_iff.mpr (by rw [Std.HashSet.contains_iff_mem, Std.HashSet.mem_ofList])

/-- A word can intersect [a, a+w) only if it starts in [a-7, a+w).
    At most fifteen probes for a fixed access, or the span length plus seven for a window. -/
private def clearRange (starts : Std.HashSet Nat) (a w : Nat) : Bool :=
  let lo := a - 7
  (List.range (a + w - lo)).all fun i => !starts.contains (lo + i)

private theorem clearRange_spec (xs : List Nat) (a w : Nat) :
    clearRange (Std.HashSet.ofList xs) a w = (xs.all fun b => apart a w b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [clearRange, List.all_eq_true, List.mem_range, contains_index,
    Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, apart_iff]
  constructor
  · intro h b hb
    by_cases lo : a - 7 ≤ b
    · by_cases hi : b < a + w
      · have hn := h (b - (a - 7)) (by omega)
        rw [Nat.add_sub_of_le lo] at hn
        exact (hn hb).elim
      · omega
    · omega
  · intro h i hi hm
    have := h _ hm
    omega

private def checkIndexed (n : Nat) (len : Nat → Nat) (F : Footprint)
    (stores : List (Nat × MemWidth × UInt64)) (starts whole : Std.HashSet Nat) : Bool :=
  F.marks.length == stores.length &&
  F.moves.all (fun b => decide (b / 2 ^ 24 < n) &&
    (b % 2 ^ 24 == 0 || (decide (8 ≤ b % 2 ^ 24) && decide (b % 2 ^ 24 ≤ len (b / 2 ^ 24)))) &&
    !whole.contains (b / 2 ^ 24)) &&
  movesOk F.moves &&
  F.reads.all (fun r => clearRange starts r.1 r.2) &&
  F.needs.all (fun k => starts.contains k.word) &&
  (F.marks.zip stores).all fun q => match q.1 with
    | some b => starts.contains b && q.2.1 == b && decide (q.2.2.1 = .b8)
    | none => clearRange starts q.2.1 q.2.2.1.bytes.toNat

/-- Check adjacent sorted moves and probe only the few possible starts
    of words that could overlap a read or unmarked store. -/
def validFootprintFast (n : Nat) (len : Nat → Nat) (F : Footprint)
    (stores : List (Nat × MemWidth × UInt64)) : Bool :=
  checkIndexed n len F stores (Std.HashSet.ofList F.moves) (Std.HashSet.ofList F.whole)

@[csimp] theorem clean_eq_fast : clean = validFootprintFast := by
  funext n len F stores
  unfold clean validFootprintFast checkIndexed
  simp only [clearRange_spec, contains_index]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true, movesOk_spec, Bool.or_eq_true, beq_iff_eq,
    apart_iff, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨h, needs⟩, same⟩, st⟩
    exact ⟨⟨⟨⟨⟨same, fun b hb => ⟨(h b hb).1.1.1, fun hm => (h b hb).2 _ hm rfl⟩⟩,
      fun b hb => (h b hb).1.1.2⟩, fun r hr b hb => (h b hb).1.2 r hr⟩, needs⟩, st⟩
  · rintro ⟨⟨⟨⟨⟨same, h⟩, moves⟩, reads⟩, needs⟩, st⟩
    exact ⟨⟨⟨fun b hb => ⟨⟨⟨(h b hb).1, moves b hb⟩, fun r hr => reads r hr b hb⟩,
      fun u hu e => (h b hb).2 (e ▸ hu)⟩, needs⟩, same⟩, st⟩

/-! ## Indexed account projection -/

/-- Group a right fold by address or account. Folding from the right keeps
    both store priority (newest first) and the wire order of rooms. -/
private def indexFold {α β : Type} (key : α → Nat) (step : α → β → β) (init : β)
    (xs : List α) : Std.HashMap Nat β :=
  xs.foldr (fun x t => t.alter (key x) fun old => some (step x (old.getD init))) {}

private theorem indexFold_get {α β : Type} (key : α → Nat) (step : α → β → β) (init : β)
    (xs : List α) (s : Nat) :
    (indexFold key step init xs).getD s init =
      xs.foldr (fun x r => if key x = s then step x r else r) init := by
  induction xs with
  | nil => exact Std.HashMap.getD_empty
  | cons x xs ih =>
    unfold indexFold at *
    rw [List.foldr_cons, Std.HashMap.getD_alter, List.foldr_cons, ← ih]
    simp only [beq_iff_eq, Option.getD_some, Std.HashMap.getD_eq_getD_getElem?]
    split <;> simp_all only

private def roomIndex (T : Array UInt64) (ns : List Need) : Std.HashMap Nat (Int × Int) :=
  indexFold Need.word (fun k r => (max (k.room T).1 r.1, min (k.room T).2 r.2))
    (-2 ^ 64, 2 ^ 64) ns

private theorem roomIndex_get (T : Array UInt64) (ns : List Need) (b : Nat) :
    (roomIndex T ns).getD b (-2 ^ 64, 2 ^ 64) = needRoom T ns b :=
  indexFold_get ..

private def buckets (xs : List Nat) : Std.HashMap Nat (List Nat) :=
  indexFold (· / 2 ^ 24) List.cons [] xs

private theorem buckets_get (xs : List Nat) (s : Nat) :
    (buckets xs).getD s [] = xs.filter (fun j => j / 2 ^ 24 == s) := by
  rw [buckets, indexFold_get]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, ih, List.filter_cons, beq_iff_eq]

private theorem buckets_lam (xs : List Nat) (s : Nat) :
    lamIn s ((buckets xs).getD s []) = lamIn s xs := by
  rw [buckets_get, lamIn, lamIn, List.any_filter]
  simp only [← Bool.and_assoc, Bool.and_self]

private theorem buckets_data (xs : List Nat) (s : Nat) :
    dataIn s ((buckets xs).getD s []) = dataIn s xs := by
  rw [buckets_get]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold dataIn at *
    rw [List.filter_cons]
    by_cases h : x / 2 ^ 24 = s
    · rw [ite_eq_left (beq_iff_eq.mpr h), List.filterMap_cons, List.filterMap_cons, ih]
    · rw [ite_eq_right (mt beq_iff_eq.mp h), List.filterMap_cons, ih, ite_eq_right (fun e => h e.1)]

private theorem buckets_rooms (xs : List Nat) (s : Nat) :
    ((buckets xs).getD s []).filter (fun b => decide (8 ≤ b % 2 ^ 24)) =
      xs.filter (fun b => b / 2 ^ 24 == s && decide (8 ≤ b % 2 ^ 24)) := by
  rw [buckets_get, List.filter_filter]
  simp only [Bool.and_comm]

/-- Materialize the last writer of each byte. A chain of `writeM` closures
    would still walk all the stores for every untouched byte. -/
private def putBytes (a : Nat) (v : UInt64) : Nat → Std.HashMap Nat UInt8 → Std.HashMap Nat UInt8
  | 0, t => t
  | i + 1, t => putBytes a v i (t.insert (a + i) (byteOf v i))

private theorem putBytes_get (a : Nat) (v : UInt64) (w j : Nat) (d : UInt8) (t : Std.HashMap Nat UInt8) :
    (putBytes a v w t).getD j d =
      if a ≤ j ∧ j < a + w then byteOf v (j - a) else t.getD j d := by
  induction w generalizing t with
  | zero => rw [putBytes, ite_eq_right (by omega)]
  | succ i ih =>
    rw [putBytes, ih, Std.HashMap.getD_insert]
    simp only [beq_iff_eq]
    (repeat' split) <;> first | rfl | omega | (congr 1; omega)

private def storeIndex (stores : List (Nat × MemWidth × UInt64)) : Std.HashMap Nat UInt8 :=
  stores.foldr (fun q t => putBytes q.1 q.2.2 q.2.1.bytes.toNat t) {}

private theorem storeIndex_eq (M : Mem) (stores : List (Nat × MemWidth × UInt64)) :
    (fun j => (storeIndex stores).getD j (M j)) = applyStores M stores := by
  funext j
  induction stores with
  | nil => exact Std.HashMap.getD_empty
  | cons q qs ih =>
    obtain ⟨a, w, v⟩ := q
    unfold storeIndex at *
    rw [List.foldr_cons, putBytes_get, ih, applyStores, writeM]

/-- Materialize in-range lenses once. The proof-facing function is total,
    so retain the same indexed projection outside the exported interval.
    Return the Option here. A function-valued result gets eta-expanded by
    the compiler and would build the entire array at every lookup. -/
private def cacheLenses (n : Nat) (project : Nat → AcctLens) : Option (Nat → AcctLens) :=
  let lenses : Array AcctLens := Array.ofFn (n := n) fun i => project i.val
  some fun s => match lenses[s]? with
    | some l => l
    | none => project s

private theorem cacheLenses_eq (n : Nat) (project : Nat → AcctLens) :
    cacheLenses n project = some project := by
  unfold cacheLenses
  apply congrArg some
  funext s
  by_cases h : s < n <;> simp [h]

/-- Compile the footprint into an account table. All address-based grouping
    happens before the projection, including stores that cross slot boundaries. -/
def extractLensesFast (n : Nat) (len : Nat → Nat) (shift : Nat → UInt64) (M : Mem)
    (F : Footprint) (fin : TSt) : Option (Nat → AcctLens) :=
  let starts := Std.HashSet.ofList F.moves
  let whole := Std.HashSet.ofList F.whole
  if checkIndexed n len F fin.stores starts whole then
    let reads := buckets (bytesOf F.reads)
    let writes := buckets (bytesOf (plain F.marks fin.stores))
    let moves := buckets F.moves
    let needs := roomIndex fin.vals F.needs
    let post := storeIndex fin.stores
    let after : Mem := fun j => post.getD j (M j)
    let close (b : Nat) :=
      let seen := readM M b .b8
      closeRoom seen (readM after b .b8) (absRoom seen (needs.getD b (-2 ^ 64, 2 ^ 64)))
    cacheLenses n fun s =>
      let R := reads.getD s []
      let W := writes.getD s []
      let la := s * 2 ^ 24
      { lam := if starts.contains la then close la
               else if lamIn s R || lamIn s W || whole.contains s then (readM M la .b8, readM M la .b8)
               else (0, none_)
        rooms := ((moves.getD s []).filter fun b => decide (8 ≤ b % 2 ^ 24)).map fun b =>
          (b % 2 ^ 24 - 8, close b)
        reads := if whole.contains s then none_ else chunksOf (shift s) (dataIn s R)
        writes := chunksOf (shift s) (dataIn s W) }
  else none

@[csimp] theorem extractDeltaLens_eq_fast : extractDeltaLens = extractLensesFast := by
  funext n len shift M F fin
  simp only [extractDeltaLens, clean_eq_fast, validFootprintFast, extractLensesFast, cacheLenses_eq, lensOf,
    storeIndex_eq, roomIndex_get, contains_index, buckets_lam, buckets_data, buckets_rooms]

#trjitt_verify_axioms clean_eq_fast
#trjitt_verify_axioms extractDeltaLens_eq_fast

/-! ## What the host does at the turn -/

def windowOf (L : AcctLens) (o : Nat) : Option (Nat × UInt64 × UInt64) := L.rooms.find? fun r => decide (r.1 ≤ o) && decide (o < r.1 + 8)

/-- **May the result be taken**, for one account? `now`: the account as it is. `dirty`: the pieces that changed since the early run. `rest`: outside of `rooms` the data is what it was, byte for byte (`differRest`). -/
def AcctLens.ok (L : AcctLens) (now : AcctSt) (dirty : UInt64) (rest : Bool) : Bool :=
  EarlyKernel.roomOk L.lam.1 L.lam.2 now.lam && L.rooms.all (fun r => EarlyKernel.roomOk r.2.1 r.2.2 (dataWord now r.1)) && (((L.reads ||| L.writes) &&& dirty) == 0 || rest)

/-- What `dirty` and `rest` say of an account that was `was` and is `now`. -/
structure Compared (L : AcctLens) (shift : UInt64) (was now : AcctSt) (dirty : UInt64) (rest : Bool) : Prop where
  dirty : ∀ o, now.data o ≠ was.data o → (dirty &&& chunkBit o.toUInt64 shift) ≠ 0
  rest : rest = true → ∀ o, windowOf L o = none → now.data o = was.data o

/-- **The account to store**: the words that move by as much as they moved in the early run, the pieces that it stored to from its image, everything else as it is now. -/
def hostTake (L : AcctLens) (shift : UInt64) (was image now : AcctSt) : AcctSt where
  lam := balance was.lam image.lam now.lam
  owner := image.owner
  len := image.len
  data o := match windowOf L o with
    | some r => byteOf (balance (dataWord was r.1) (dataWord image r.1) (dataWord now r.1)) (o - r.1)
    | none => if (L.writes &&& chunkBit o.toUInt64 shift) ≠ 0 then image.data o else if o < image.len then now.data o else 0

/-! ## The memory of the stores -/

section
variable {n : Nat} {len : Nat → Nat} {F : Footprint} {stores : List (Nat × MemWidth × UInt64)}

/-- What `clean` checks, said once. -/
structure Clean (n : Nat) (len : Nat → Nat) (F : Footprint) (marks : List (Option Nat)) (stores : List (Nat × MemWidth × UInt64)) : Prop where
  slot : ∀ b ∈ F.moves, b / 2 ^ 24 < n
  place : ∀ b ∈ F.moves, b % 2 ^ 24 = 0 ∨ 8 ≤ b % 2 ^ 24 ∧ b % 2 ^ 24 ≤ len (b / 2 ^ 24)
  moves : ∀ b ∈ F.moves, ∀ c ∈ F.moves, b = c ∨ b + 8 ≤ c ∨ c + 8 ≤ b
  reads : ∀ b ∈ F.moves, ∀ r ∈ F.reads, r.1 + r.2 ≤ b ∨ b + 8 ≤ r.1
  whole : ∀ b ∈ F.moves, ∀ u ∈ F.whole, u ≠ b / 2 ^ 24
  needs : ∀ k ∈ F.needs, k.word ∈ F.moves
  same : marks.length = stores.length
  stores : ∀ q ∈ marks.zip stores, match q.1 with
    | some b => b ∈ F.moves ∧ q.2.1 = b ∧ q.2.2.1 = .b8
    | none => ∀ b ∈ F.moves, q.2.1 + q.2.2.1.bytes.toNat ≤ b ∨ b + 8 ≤ q.2.1

/-- Forward direction used by extraction. See `clean_eq_true_iff` for both directions. -/
theorem clean_iff (h : clean n len F stores = true) : Clean n len F F.marks stores := by
  unfold clean at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.contains_iff_mem, apart_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨fun b hb => (h1 b hb).1.1.1.1, fun b hb => (h1 b hb).1.1.1.2, fun b hb c hc => (h1 b hb).1.1.2 c hc, fun b hb r hr => (h1 b hb).1.2 r hr, fun b hb u hu => (h1 b hb).2 u hu, h2, h3, fun q hq => ?_⟩
  have := h4 q hq
  obtain ⟨k, a, w, v⟩ := q
  cases k with
  | none => simpa only [List.all_eq_true, apart_iff] using this
  | some b => simpa only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq, and_assoc] using this

theorem Clean.check (h : Clean n len F F.marks stores) : clean n len F stores = true := by
  unfold clean
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, List.contains_iff_mem, apart_iff]
  refine ⟨⟨⟨fun b hb => ⟨⟨⟨⟨h.slot b hb, h.place b hb⟩, h.moves b hb⟩,
    h.reads b hb⟩, h.whole b hb⟩, h.needs⟩, h.same⟩, fun q hq => ?_⟩
  have := h.stores q hq
  obtain ⟨k, a, w, v⟩ := q
  cases k with
  | none => simpa only [List.all_eq_true, apart_iff] using this
  | some b => simpa only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq, and_assoc] using this

theorem clean_eq_true_iff : clean n len F stores = true ↔ Clean n len F F.marks stores :=
  ⟨clean_iff, Clean.check⟩

/-- A moving word, a read and an ordinary byte store just past the word.
    Moving the ordinary store back one byte makes the check fail. -/
theorem clean_adjacent :
    let F : Footprint := ⟨[(16, 1)], [], [8], [], [some 8, none]⟩
    Clean 1 (fun _ => 16) F F.marks [(8, .b8, 5), (16, .b1, 3)] ∧
    ¬ Clean 1 (fun _ => 16) F F.marks [(8, .b8, 5), (15, .b1, 3)] := by
  dsimp only
  rw [← clean_eq_true_iff, ← clean_eq_true_iff]
  decide +kernel

#trjitt_verify_axioms Clean.check
#trjitt_verify_axioms clean_eq_true_iff
#trjitt_verify_axioms clean_adjacent

theorem Clean.tail {k : Option Nat} {q : Nat × MemWidth × UInt64} {ks : List (Option Nat)} {l : List (Nat × MemWidth × UInt64)} (h : Clean n len F (k :: ks) (q :: l)) : Clean n len F ks l :=
  { h with same := by have := h.same; simpa using this
           stores := fun p hp => h.stores p (List.mem_cons_of_mem _ hp) }

/-- **A word that moves**: after the stores on `N` there is as much more in it than after those on `M` as there was before. -/
theorem word_after {M N : Mem} {b : Nat} (hb : b ∈ F.moves) : ∀ {ks : List (Option Nat)} {l : List (Nat × MemWidth × UInt64)}, Clean n len F ks l →
    readM (applyStores N (adjust M N ks l)) b .b8 = readM (applyStores M l) b .b8 + more M N b
  | [], [], _ => by
    show readM N b .b8 = readM M b .b8 + (readM N b .b8 - readM M b .b8)
    rw [UInt64.add_comm, UInt64.sub_add_cancel]
  | [], _ :: _, h => by have := h.same; simp at this
  | _ :: _, [], h => by have := h.same; simp at this
  | k :: ks, (a, w, v) :: l, h => by
    have ih := word_after (M := M) (N := N) hb h.tail
    have hq := h.stores (k, a, w, v) (List.mem_cons_self ..)
    have out : ∀ {X : Mem} {u : UInt64} {a : Nat} {w : MemWidth}, (a + w.bytes.toNat ≤ b ∨ b + 8 ≤ a) → readM (writeM X a w u) b .b8 = readM X b .b8 := fun {X u a w} g =>
      readM_congr fun i hi => writeM_out (by have : i < 8 := hi; omega)
    cases k with
    | none =>
      show readM (writeM _ a w v) b .b8 = readM (writeM _ a w v) b .b8 + _
      rw [out (hq b hb), out (hq b hb), ih]
    | some c =>
      dsimp only at hq
      obtain ⟨hc, rfl, rfl⟩ := hq
      show readM (writeM _ a .b8 (v + more M N a)) b .b8 = readM (writeM _ a .b8 v) b .b8 + _
      rcases h.moves a hc b hb with rfl | g
      · rw [readM_put, readM_put]
      · rw [out (by show a + 8 ≤ b ∨ _; omega), out (by show a + 8 ≤ b ∨ _; omega), ih]

/-- **Any other byte** is what the early run stored there, if it did, and else what it was. -/
theorem byte_after {M N : Mem} {j : Nat} (hj : ∀ b ∈ F.moves, ¬ (b ≤ j ∧ j < b + 8)) : ∀ {ks : List (Option Nat)} {l : List (Nat × MemWidth × UInt64)}, Clean n len F ks l →
    (j ∈ bytesOf (plain ks l) ∧ applyStores N (adjust M N ks l) j = applyStores M l j) ∨ (j ∉ bytesOf (plain ks l) ∧ applyStores N (adjust M N ks l) j = N j ∧ applyStores M l j = M j)
  | [], [], _ => .inr ⟨by simp [plain, bytesOf], rfl, rfl⟩
  | [], _ :: _, h => by have := h.same; simp at this
  | _ :: _, [], h => by have := h.same; simp at this
  | k :: ks, (a, w, v) :: l, h => by
    have ih := byte_after (M := M) (N := N) hj h.tail
    have hq := h.stores (k, a, w, v) (List.mem_cons_self ..)
    cases k with
    | some c =>
      dsimp only at hq
      obtain ⟨hc, rfl, rfl⟩ := hq
      have g := hj a hc
      show (j ∈ bytesOf (plain ks l) ∧ writeM _ a .b8 _ j = writeM _ a .b8 v j) ∨ (j ∉ bytesOf (plain ks l) ∧ writeM _ a .b8 _ j = N j ∧ writeM _ a .b8 v j = M j)
      rw [writeM_out (by show _ ∨ a + 8 ≤ j; omega), writeM_out (by show _ ∨ a + 8 ≤ j; omega)]
      exact ih
    | none =>
      show (j ∈ bytesOf ((a, w.bytes.toNat) :: plain ks l) ∧ writeM _ a w v j = writeM _ a w v j) ∨ (j ∉ bytesOf ((a, w.bytes.toNat) :: plain ks l) ∧ writeM _ a w v j = N j ∧ writeM _ a w v j = M j)
      by_cases g : a ≤ j ∧ j < a + w.bytes.toNat
      · refine .inl ⟨mem_bytesOf.mpr ⟨_, List.mem_cons_self .., g⟩, ?_⟩
        unfold writeM; rw [ite_eq_left g, ite_eq_left g]
      · rw [writeM_out (by omega), writeM_out (by omega)]
        rcases ih with ⟨i1, i2⟩ | ⟨i1, i2⟩
        · obtain ⟨r, hr, i⟩ := mem_bytesOf.mp i1
          exact .inl ⟨mem_bytesOf.mpr ⟨r, List.mem_cons_of_mem _ hr, i⟩, i2⟩
        · refine .inr ⟨fun hm => ?_, i2⟩
          obtain ⟨r, hr, i⟩ := mem_bytesOf.mp hm
          rcases List.mem_cons.mp hr with rfl | hr
          · exact g i
          · exact i1 (mem_bytesOf.mpr ⟨r, hr, i⟩)

end

/-! ## The memory of a tape and the accounts -/

theorem dataWord_byte (a : AcctSt) (off : Nat) {i : Nat} (hi : i < 8) : byteOf (dataWord a off) i = a.data (off + i) := by
  unfold dataWord
  rw [show ((8 : UInt64)) = (8 * 1).toUInt64 from rfl, show ((16 : UInt64)) = (8 * 2).toUInt64 from rfl, show ((24 : UInt64)) = (8 * 3).toUInt64 from rfl, show ((32 : UInt64)) = (8 * 4).toUInt64 from rfl,
    show ((40 : UInt64)) = (8 * 5).toUInt64 from rfl, show ((48 : UInt64)) = (8 * 6).toUInt64 from rfl, show ((56 : UInt64)) = (8 * 7).toUInt64 from rfl]
  simp only [byteOf_or _ _ hi, byteOf_shl _ (show 1 < 8 by omega) hi, byteOf_shl _ (show 2 < 8 by omega) hi, byteOf_shl _ (show 3 < 8 by omega) hi, byteOf_shl _ (show 4 < 8 by omega) hi,
    byteOf_shl _ (show 5 < 8 by omega) hi, byteOf_shl _ (show 6 < 8 by omega) hi, byteOf_shl _ (show 7 < 8 by omega) hi, byteOf_byte _ hi]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [byteOf_byte]

theorem dataWord_ext {a : AcctSt} {off : Nat} {v : UInt64} (h : ∀ i, i < 8 → byteOf v i = a.data (off + i)) : v = dataWord a off :=
  word_ext fun i hi => (h i hi).trans (dataWord_byte a off hi).symm

section
variable {m : Member} {X Y : Bank} {s : Nat}

theorem view_lam (hs : s < m.size) {i : Nat} (hi : i < 8) : m.view X (s * 2 ^ 24 + i) = byteOf (X (m.acct s)).lam i := by
  unfold Member.view
  dsimp only
  rw [show (s * 2 ^ 24 + i) / 2 ^ 24 = s by omega, show (s * 2 ^ 24 + i) % 2 ^ 24 = i by omega, ite_eq_left hs, ite_eq_left hi]

theorem view_data (hs : s < m.size) {o : Nat} (ho : o + 8 < 2 ^ 24) : m.view X (s * 2 ^ 24 + 8 + o) = if o < (X (m.acct s)).len then (X (m.acct s)).data o else 0 := by
  unfold Member.view
  dsimp only
  rw [show (s * 2 ^ 24 + 8 + o) / 2 ^ 24 = s by omega, show (s * 2 ^ 24 + 8 + o) % 2 ^ 24 = 8 + o by omega, ite_eq_left hs, ite_eq_right (by omega), show 8 + o - 8 = o by omega]

theorem word_lam (hs : s < m.size) : readM (m.view X) (s * 2 ^ 24) .b8 = (X (m.acct s)).lam :=
  word_ext fun i hi => by rw [byteOf_read hi, view_lam hs hi]

theorem word_data (hs : s < m.size) {off : Nat} (ho : off + 8 ≤ (X (m.acct s)).len) (hl : (X (m.acct s)).len + 8 ≤ 2 ^ 24) :
    readM (m.view X) (s * 2 ^ 24 + 8 + off) .b8 = dataWord (X (m.acct s)) off :=
  dataWord_ext fun i hi => by rw [byteOf_read hi, Nat.add_assoc, view_data hs (by omega), ite_eq_left (by omega)]

/-- Outside of the accounts the memory is the same on every bank of the shape. -/
theorem view_out (hX : m.fits X = true) (hY : m.fits Y = true) {j : Nat} (hj : ¬ j / 2 ^ 24 < m.size) : m.view Y j = m.view X j := by
  unfold Member.view
  dsimp only
  rw [ite_eq_right hj, ite_eq_right hj]
  split
  · split
    · rename_i ht
      obtain ⟨x1, x2⟩ := Member.fits_at hX ht
      obtain ⟨y1, y2⟩ := Member.fits_at hY ht
      split
      · rename_i h32; rw [x2 _ h32, y2 _ h32]
      · rw [x1, y1]
    · rfl
  · rfl

end

/-! ## Every account is as the path needs it -/

theorem windowOf_none {L : AcctLens} {o : Nat} : windowOf L o = none ↔ ∀ r ∈ L.rooms, ¬ (r.1 ≤ o ∧ o < r.1 + 8) := by
  unfold windowOf
  rw [List.find?_eq_none]
  exact ⟨fun h r hr g => h r hr (by simp [g]), fun h r hr g => h r hr (by simpa using g)⟩

section
variable {m : Member} {A B : Bank} {F : Footprint} {fin : TSt} {len : Nat → Nat} {shift : UInt64} {s : Nat} {dirty : UInt64} {rest : Bool}

theorem mem_rooms {M : Mem} {r : Nat × UInt64 × UInt64} : r ∈ (lensOf shift M F fin s).rooms ↔ ∃ b ∈ F.moves, b / 2 ^ 24 = s ∧ 8 ≤ b % 2 ^ 24 ∧
    r = (b % 2 ^ 24 - 8, closeRoom (readM M b .b8) (readM (applyStores M fin.stores) b .b8) (absRoom (readM M b .b8) (needRoom fin.vals F.needs b))) := by
  unfold lensOf
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun ⟨b, ⟨h1, h2, h3⟩, e⟩ => ⟨b, h1, h2, h3, e.symm⟩, fun ⟨b, h1, h2, h3, e⟩ => ⟨b, ⟨h1, h2, h3⟩, e.symm⟩⟩

/-- A byte that is in no word that moves is in no window. -/
theorem no_window {M : Mem} {o : Nat} (h : ∀ b ∈ F.moves, ¬ (b ≤ s * 2 ^ 24 + 8 + o ∧ s * 2 ^ 24 + 8 + o < b + 8)) : windowOf (lensOf shift M F fin s) o = none := by
  rw [windowOf_none]
  intro r hr g
  obtain ⟨b, hb, h1, h2, rfl⟩ := mem_rooms.mp hr
  dsimp only at g
  exact h b hb (by omega)

variable (hc : Clean m.size len F F.marks fin.stores) (hl : ∀ s, s < m.size → (A (m.acct s)).len = len s ∧ (B (m.acct s)).len = len s ∧ len s + 8 ≤ 2 ^ 24) (hs : s < m.size)
  (hC : Compared (lensOf shift (m.view A) F fin s) shift (A (m.acct s)) (B (m.acct s)) dirty rest) (hok : (lensOf shift (m.view A) F fin s).ok (B (m.acct s)) dirty rest = true)
include hok

include hc hl hs in

/-- The word at `b` stays in its room. -/
theorem room_holds {b : Nat} (hb : b ∈ F.moves) (hbs : b / 2 ^ 24 = s) : (absRoom (readM (m.view A) b .b8) (needRoom fin.vals F.needs b)).1 ≤ readM (m.view B) b .b8 ∧
    readM (m.view B) b .b8 ≤ (absRoom (readM (m.view A) b .b8) (needRoom fin.vals F.needs b)).2 := by
  obtain ⟨l1, l2, l3⟩ := hl s hs
  unfold AcctLens.ok at hok
  rw [Bool.and_eq_true, Bool.and_eq_true] at hok
  obtain ⟨⟨h1, h2⟩, -⟩ := hok
  rcases hc.place b hb with g | ⟨g, g'⟩
  · obtain rfl : b = s * 2 ^ 24 := by omega
    unfold lensOf at h1
    dsimp only at h1
    rw [ite_eq_left (List.contains_iff_mem.mpr hb), ← word_lam hs] at h1
    exact closeRoom_holds h1
  · have := List.all_eq_true.mp h2 _ (mem_rooms.mpr ⟨b, hb, hbs, g, rfl⟩)
    dsimp only at this
    rw [hbs] at g'
    rw [← word_data hs (by omega) (by omega), show s * 2 ^ 24 + 8 + (b % 2 ^ 24 - 8) = b by omega] at this
    exact closeRoom_holds this

include hC in
/-- Outside of the windows, a byte in a piece that the path read or stored to is what it was. -/
theorem byte_same {o : Nat} (hw : windowOf (lensOf shift (m.view A) F fin s) o = none)
    (hm : ((lensOf shift (m.view A) F fin s).reads &&& chunkBit o.toUInt64 shift) ≠ 0 ∨ ((lensOf shift (m.view A) F fin s).writes &&& chunkBit o.toUInt64 shift) ≠ 0) :
    (B (m.acct s)).data o = (A (m.acct s)).data o := by
  unfold AcctLens.ok at hok
  rw [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok.2 with h | h
  · refine Classical.byContradiction fun g => ?_
    obtain ⟨h1, h2⟩ := apart_bits h (hC.dirty o g)
    rcases hm with hm | hm
    · exact hm h1
    · exact hm h2
  · exact hC.rest h o hw

include hs in
/-- The lamports, if they do not move and somebody read them or stored to them. -/
theorem lam_same (h0 : s * 2 ^ 24 ∉ F.moves) (h : lamIn s (bytesOf F.reads) = true ∨ lamIn s (bytesOf (plain F.marks fin.stores)) = true ∨ s ∈ F.whole) :
    (B (m.acct s)).lam = (A (m.acct s)).lam := by
  unfold AcctLens.ok at hok
  rw [Bool.and_eq_true, Bool.and_eq_true] at hok
  have e : (lensOf shift (m.view A) F fin s).lam = ((A (m.acct s)).lam, (A (m.acct s)).lam) := by
    unfold lensOf
    dsimp only
    rw [ite_eq_right (by rwa [List.contains_iff_mem]), ite_eq_left (by rw [Bool.or_eq_true, Bool.or_eq_true, List.contains_iff_mem]; exact or_assoc.mpr h), word_lam hs]
  have h1 := hok.1.1
  rw [e] at h1
  unfold EarlyKernel.roomOk at h1
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
  exact UInt64.le_antisymm h1.2 h1.1

end

/-- **Where every account passes, the memory agrees with the footprint.** -/
theorem agrees {m : Member} {A B : Bank} {F : Footprint} {fin : TSt} {len : Nat → Nat} {shift dirty : Nat → UInt64} {rest : Nat → Bool} (hc : Clean m.size len F F.marks fin.stores)
    (hA : m.fits A = true) (hB : m.fits B = true) (hl : ∀ s, s < m.size → (A (m.acct s)).len = len s ∧ (B (m.acct s)).len = len s ∧ len s + 8 ≤ 2 ^ 24)
    (hC : ∀ s, s < m.size → Compared (lensOf (shift s) (m.view A) F fin s) (shift s) (A (m.acct s)) (B (m.acct s)) (dirty s) (rest s))
    (hok : ∀ s, s < m.size → (lensOf (shift s) (m.view A) F fin s).ok (B (m.acct s)) (dirty s) (rest s) = true) : Agrees F fin.vals (m.view A) (m.view B) where
  reads r hr i hi := by
    have hj : r.1 + i ∈ bytesOf F.reads := mem_bytesOf.mpr ⟨r, hr, by omega, by omega⟩
    have hout : ∀ b ∈ F.moves, ¬ (b ≤ r.1 + i ∧ r.1 + i < b + 8) := fun b hb => by have := hc.reads b hb r hr; omega
    generalize r.1 + i = j at hj hout ⊢
    by_cases hs : j / 2 ^ 24 < m.size
    · obtain ⟨s, k, hk, rfl⟩ : ∃ s k, k < 2 ^ 24 ∧ j = s * 2 ^ 24 + k := ⟨j / 2 ^ 24, j % 2 ^ 24, by omega, by omega⟩
      replace hs : s < m.size := by omega
      by_cases h8 : k < 8
      · rw [view_lam hs h8, view_lam hs h8]
        rw [lam_same hs (hok s hs) (fun g => hout _ g (by omega)) (.inl (lamIn_of hj h8))]
      · obtain ⟨o, rfl⟩ : ∃ o, k = 8 + o := ⟨k - 8, by omega⟩
        rw [← Nat.add_assoc] at hj hout ⊢
        rw [view_data hs (by omega), view_data hs (by omega), (hl s hs).1, (hl s hs).2.1]
        split
        · refine byte_same (hC s hs) (hok s hs) (no_window hout) (.inl ?_)
          unfold lensOf
          dsimp only
          split
          · rw [and_none]; exact chunkBit_ne _ _
          · exact chunksOf_mem (mem_dataIn hj (by omega))
        · rfl
    · exact view_out hA hB hs
  whole u hu i hi := by
    by_cases hs : u < m.size
    · have hmv : ∀ b ∈ F.moves, b / 2 ^ 24 ≠ u := fun b hb e => hc.whole b hb u hu e.symm
      by_cases h8 : i < 8
      · rw [view_lam hs h8, view_lam hs h8, lam_same hs (hok u hs) (fun g => hmv _ g (by omega)) (.inr (.inr hu))]
      · obtain ⟨o, rfl⟩ : ∃ o, i = 8 + o := ⟨i - 8, by omega⟩
        rw [← Nat.add_assoc, view_data hs (by omega), view_data hs (by omega), (hl u hs).1, (hl u hs).2.1]
        split
        · refine byte_same (hC u hs) (hok u hs) (no_window fun b hb g => hmv b hb ?_) (.inl ?_)
          · have := hc.place b hb
            have := hl (b / 2 ^ 24) (hc.slot b hb)
            omega
          · unfold lensOf
            dsimp only
            rw [ite_eq_left (List.contains_iff_mem.mpr hu), and_none]; exact chunkBit_ne _ _
        · rfl
    · exact view_out hA hB (by omega)
  needs k hk := by
    have hb := hc.needs k hk
    have hs := hc.slot _ hb
    obtain ⟨h1, h2⟩ := room_holds hc hl hs (hok _ hs) hb rfl
    obtain ⟨g1, g2⟩ := absRoom_holds h1 h2
    exact needRoom_holds g1 g2 k hk rfl

/-! ## What is stored -/

theorem moved_word (v p w : UInt64) : balance v p w = p + (w - v) := by
  unfold balance
  rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg]; ac_rfl

/-- **The account that the host puts together is the one that the path leaves.** -/
theorem hostTake_eq {m : Member} {A B : Bank} {F : Footprint} {fin : TSt} {len : Nat → Nat} {shift dirty : UInt64} {rest : Bool} {s : Nat} (hc : Clean m.size len F F.marks fin.stores) (hm : m.size ≤ 125)
    (hA : m.fits A = true) (hB : m.fits B = true) (hl : ∀ s, s < m.size → (A (m.acct s)).len = len s ∧ (B (m.acct s)).len = len s ∧ len s + 8 ≤ 2 ^ 24) (hs : s < m.size)
    (hC : Compared (lensOf shift (m.view A) F fin s) shift (A (m.acct s)) (B (m.acct s)) dirty rest) (hok : (lensOf shift (m.view A) F fin s).ok (B (m.acct s)) dirty rest = true)
    {image : AcctSt} (hi : image = readAcct (applyStores (m.view A) fin.stores) (m.view A) s) (h0 : image.lam ≠ 0) (h1 : balance (A (m.acct s)).lam image.lam (B (m.acct s)).lam ≠ 0) :
    hostTake (lensOf shift (m.view A) F fin s) shift (A (m.acct s)) image (B (m.acct s)) =
      readAcct (applyStores (m.view B) (adjust (m.view A) (m.view B) F.marks fin.stores)) (m.view B) s := by
  obtain ⟨l1, l2, l3⟩ := hl s hs
  have eA : lenOf (m.view A) s = len s := by rw [Member.lenOf_view hm hs (by omega), l1]
  have eB : lenOf (m.view B) s = len s := by rw [Member.lenOf_view hm hs (by omega), l2]
  -- the image is not of an account that is gone
  have hn : lamOf (applyStores (m.view A) fin.stores) s ≠ 0 := fun g => h0 (by rw [hi]; unfold readAcct; rw [ite_eq_left g]; rfl)
  have im : image = ⟨lamOf (applyStores (m.view A) fin.stores) s, fun j => if j < 32 then (m.view A) (metaAt s + j) else 0, len s,
      fun o => if o < len s then applyStores (m.view A) fin.stores (s * 2 ^ 24 + 8 + o) else 0⟩ := by
    rw [hi]; unfold readAcct; rw [ite_eq_right hn, eA]
  -- the lamports
  have hlam : lamOf (applyStores (m.view B) (adjust (m.view A) (m.view B) F.marks fin.stores)) s = balance (A (m.acct s)).lam image.lam (B (m.acct s)).lam := by
    rw [moved_word, im]
    show readM _ (s * 2 ^ 24) .b8 = readM _ (s * 2 ^ 24) .b8 + _
    by_cases hb : s * 2 ^ 24 ∈ F.moves
    · rw [word_after hb hc]; unfold more; rw [word_lam hs, word_lam hs]
    · have hout : ∀ i, i < 8 → ∀ b ∈ F.moves, ¬ (b ≤ s * 2 ^ 24 + i ∧ s * 2 ^ 24 + i < b + 8) := fun i hi b hb' g => by
        have := hc.place b hb'
        have := hl (b / 2 ^ 24) (hc.slot b hb')
        rcases this with ⟨-, -, this⟩
        have : b ≠ s * 2 ^ 24 := fun e => hb (e ▸ hb')
        omega
      by_cases hw : lamIn s (bytesOf (plain F.marks fin.stores)) = true
      · have e := lam_same hs hok hb (.inr (.inl hw))
        rw [e, UInt64.sub_self, UInt64.add_zero]
        refine readM_congr fun i hi => ?_
        rcases byte_after (M := m.view A) (N := m.view B) (hout i hi) hc with ⟨-, g⟩ | ⟨-, g1, g2⟩
        · exact g
        · rw [g1, g2, view_lam hs hi, view_lam hs hi, e]
      · have e1 : readM (applyStores (m.view B) (adjust (m.view A) (m.view B) F.marks fin.stores)) (s * 2 ^ 24) .b8 = (B (m.acct s)).lam := by
          rw [← word_lam hs]
          refine readM_congr fun i hi => ?_
          rcases byte_after (M := m.view A) (N := m.view B) (hout i hi) hc with ⟨g, -⟩ | ⟨-, g1, -⟩
          · exact absurd (lamIn_of g hi) hw
          · exact g1
        have e2 : readM (applyStores (m.view A) fin.stores) (s * 2 ^ 24) .b8 = (A (m.acct s)).lam := by
          rw [← word_lam hs]
          refine readM_congr fun i hi => ?_
          rcases byte_after (M := m.view A) (N := m.view B) (hout i hi) hc with ⟨g, -⟩ | ⟨-, -, g2⟩
          · exact absurd (lamIn_of g hi) hw
          · exact g2
        rw [e1, e2, UInt64.add_comm, UInt64.sub_add_cancel]
  unfold readAcct
  rw [ite_eq_right (by rw [hlam]; exact h1), hlam, eB]
  unfold hostTake
  have imd : ∀ o, image.data o = if o < len s then applyStores (m.view A) fin.stores (s * 2 ^ 24 + 8 + o) else 0 := fun o => by rw [im]
  congr 1
  · rw [im]; funext j
    dsimp only
    split
    · rename_i hj
      rw [Member.view_meta hm hs (by omega), Member.view_meta hm hs (by omega), ite_eq_left hj, ite_eq_left hj, (Member.fits_at hA hs).2 _ hj, (Member.fits_at hB hs).2 _ hj]
    · rfl
  · rw [im]
  · funext o
    cases hw : windowOf (lensOf shift (m.view A) F fin s) o with
    | some r =>
      have hr := List.mem_of_find?_eq_some hw
      have ho := List.find?_some hw
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ho
      obtain ⟨b, hb, hbs, g8, rfl⟩ := mem_rooms.mp hr
      have pl := hc.place b hb
      rw [hbs] at pl
      dsimp only at ho ⊢
      generalize ho' : b % 2 ^ 24 - 8 = off at ho ⊢
      obtain rfl : b = s * 2 ^ 24 + 8 + off := by omega
      have ew : dataWord image off = readM (applyStores (m.view A) fin.stores) (s * 2 ^ 24 + 8 + off) .b8 :=
        (dataWord_ext fun i hi => by rw [byteOf_read hi, imd, ite_eq_left (by omega), Nat.add_assoc]).symm
      rw [moved_word, ew, ← word_data hs (by omega) (by omega), ← word_data hs (by omega) (by omega), ite_eq_left (by omega)]
      have := word_after (M := m.view A) (N := m.view B) hb hc
      unfold more at this
      rw [← this, byteOf_read (by omega), show s * 2 ^ 24 + 8 + off + (o - off) = s * 2 ^ 24 + 8 + o by omega]
    | none =>
      dsimp only
      rw [imd, show image.len = len s by rw [im]]
      by_cases ho : o < len s
      · rw [ite_eq_left ho, ite_eq_left ho, ite_eq_left ho]
        have hout : ∀ b ∈ F.moves, ¬ (b ≤ s * 2 ^ 24 + 8 + o ∧ s * 2 ^ 24 + 8 + o < b + 8) := fun b hb g => by
          have pl := hc.place b hb
          have := hl (b / 2 ^ 24) (hc.slot b hb)
          have hbs : b / 2 ^ 24 = s := by omega
          exact windowOf_none.mp hw _ (mem_rooms.mpr ⟨b, hb, hbs, by omega, rfl⟩) (by dsimp only; omega)
        have vB : m.view B (s * 2 ^ 24 + 8 + o) = (B (m.acct s)).data o := by rw [view_data hs (by omega), l2, ite_eq_left ho]
        have vA : m.view A (s * 2 ^ 24 + 8 + o) = (A (m.acct s)).data o := by rw [view_data hs (by omega), l1, ite_eq_left ho]
        rcases byte_after (M := m.view A) (N := m.view B) hout hc with ⟨g, e⟩ | ⟨g, e1, e2⟩
        · rw [ite_eq_left (show ((lensOf shift (m.view A) F fin s).writes &&& chunkBit o.toUInt64 shift) ≠ 0 from chunksOf_mem (mem_dataIn g (by omega))), e]
        · rw [e1, vB]
          split
          · rename_i hb
            rw [e2, vA]
            exact (byte_same hC hok hw (.inr hb)).symm
          · rfl
      · rw [ite_eq_right ho, ite_eq_right ho, ite_eq_right ho, ite_self]

/-- **A result by its lenses.** The path ran early on the accounts `A`, to `fin`. At the turn the fee is taken from the bank as it is, `B`, and its accounts have the path's shape. If every account passes with what
there is of it now, the transaction comes now to `hostTake` of every account, and to the same units and the same error. -/
theorem extractDeltaLens_sound {t : Tx} (h : t.Ok) {m : Member} (hm : t.path = some m) {A B B' : Bank} {F : Footprint} {fin : TSt} (hF : footprint m.cert.tape = some F)
    (hr : trun m.Ps m.cert.tape (m.view A) m.cert.tape.ops.toList { vals := m.cert.tape.consts } = some fin) (hA : m.fits A = true) (hp : m.pay B = some B') (hf : m.fits B' = true)
    {shift : Nat → UInt64} {L : Nat → AcctLens} (hL : extractDeltaLens m.size (fun s => (m.cert.shape.acct s).dlen) shift (m.view A) F fin = some L)
    {dirty : Nat → UInt64} {rest : Nat → Bool} (hC : ∀ s, s < m.size → Compared (L s) (shift s) (A (m.acct s)) (B' (m.acct s)) (dirty s) (rest s))
    (hok : ∀ s, s < m.size → (L s).ok (B' (m.acct s)) (dirty s) (rest s) = true)
    {image : Nat → AcctSt} (hi : ∀ s, s < m.size → image s = readAcct (applyStores (m.view A) fin.stores) (m.view A) s)
    (live : m.cert.code = 0 → ∀ s, s < m.size → (image s).lam ≠ 0 ∧ balance (A (m.acct s)).lam (image s).lam (B' (m.acct s)).lam ≠ 0) :
    t.run B = some (if m.cert.code = 0 then (m.writeBack B' fun s => hostTake (L s) (shift s) (A (m.acct s)) (image s) (B' (m.acct s)), ⟨fin.units.toNat, none⟩)
      else (B', ⟨fin.units.toNat, some m.cert.code⟩)) := by
  unfold extractDeltaLens at hL
  split at hL
  case isFalse => cases hL
  rename_i hcl
  cases hL
  have hc := clean_iff hcl
  obtain ⟨hs, hd⟩ := (h.member hm).shape
  have hl : ∀ s, s < m.size → (A (m.acct s)).len = (m.cert.shape.acct s).dlen ∧ (B' (m.acct s)).len = (m.cert.shape.acct s).dlen ∧ (m.cert.shape.acct s).dlen + 8 ≤ 2 ^ 24 :=
    fun s hs => ⟨(Member.fits_at hA hs).1, (Member.fits_at hf hs).1, hd s hs⟩
  rw [path_take h hm hF hr hp hf (agrees hc hA hf hl hC hok)]
  split
  · rename_i h0
    rw [Member.writeBack_congr fun s hs' => (hostTake_eq hc hs hA hf hl hs' (hC s hs') (hok s hs') (hi s hs') (live h0 s hs').1 (live h0 s hs').2).symm]
  · rfl

/-- The same of the tape alone, with nothing asked of where it came from: it holds on the accounts of now, in the same units, and leaves of every account what the host puts together. -/
theorem extractDeltaLens_tape {m : Member} (hm : m.size ≤ 125) {A B : Bank} {F : Footprint} {fin : TSt} (hF : footprint m.cert.tape = some F)
    (hr : trun m.Ps m.cert.tape (m.view A) m.cert.tape.ops.toList { vals := m.cert.tape.consts } = some fin) (hA : m.fits A = true) (hB : m.fits B = true)
    (hd : ∀ s, s < m.size → (m.cert.shape.acct s).dlen + 8 ≤ 2 ^ 24)
    {shift : Nat → UInt64} {L : Nat → AcctLens} (hL : extractDeltaLens m.size (fun s => (m.cert.shape.acct s).dlen) shift (m.view A) F fin = some L)
    {dirty : Nat → UInt64} {rest : Nat → Bool} (hC : ∀ s, s < m.size → Compared (L s) (shift s) (A (m.acct s)) (B (m.acct s)) (dirty s) (rest s))
    (hok : ∀ s, s < m.size → (L s).ok (B (m.acct s)) (dirty s) (rest s) = true)
    {image : Nat → AcctSt} (hi : ∀ s, s < m.size → image s = readAcct (applyStores (m.view A) fin.stores) (m.view A) s)
    (live : ∀ s, s < m.size → (image s).lam ≠ 0 ∧ balance (A (m.acct s)).lam (image s).lam (B (m.acct s)).lam ≠ 0) :
    ∃ M', evalTape m.Ps m.cert.tape (m.view B) = some (M', fin.units) ∧ ∀ s, s < m.size → readAcct M' (m.view B) s = hostTake (L s) (shift s) (A (m.acct s)) (image s) (B (m.acct s)) := by
  unfold extractDeltaLens at hL
  split at hL
  case isFalse => cases hL
  rename_i hcl
  cases hL
  have hc := clean_iff hcl
  have hl : ∀ s, s < m.size → (A (m.acct s)).len = (m.cert.shape.acct s).dlen ∧ (B (m.acct s)).len = (m.cert.shape.acct s).dlen ∧ (m.cert.shape.acct s).dlen + 8 ≤ 2 ^ 24 :=
    fun s hs => ⟨(Member.fits_at hA hs).1, (Member.fits_at hB hs).1, hd s hs⟩
  exact ⟨_, take_sound hF hr (agrees hc hA hB hl hC hok), fun s hs => (hostTake_eq hc hm hA hB hl hs (hC s hs) (hok s hs) (hi s hs) (live s hs).1 (live s hs).2).symm⟩

/-! ## A word that moves, moves by as much -/

/-- **`v' = v + δ`.** The early run found `was` in the word and left `image`. At the turn there is `now`, inside of the room. What is stored is `now + (image - was)` as numbers: no wrap, whatever others added or took. -/
theorem room_exact {m : Member} {M : Mem} {F : Footprint} {fin : TSt} {len : Nat → Nat} {shift sh dirty : UInt64} {rest : Bool} {s b : Nat} {was image now : AcctSt} (hc : Clean m.size len F F.marks fin.stores)
    (hb : b ∈ F.moves) (hbs : b / 2 ^ 24 = s) (h8 : 8 ≤ b % 2 ^ 24) (hok : (lensOf shift M F fin s).ok now dirty rest = true) (hw : readM M b .b8 = dataWord was (b % 2 ^ 24 - 8))
    (hi : readM (applyStores M fin.stores) b .b8 = dataWord image (b % 2 ^ 24 - 8)) :
    ((dataWord (hostTake (lensOf shift M F fin s) sh was image now) (b % 2 ^ 24 - 8)).toNat : Int) =
      (dataWord now (b % 2 ^ 24 - 8)).toNat + ((dataWord image (b % 2 ^ 24 - 8)).toNat - (dataWord was (b % 2 ^ 24 - 8)).toNat) := by
  have hr := (mem_rooms (shift := shift) (M := M) (fin := fin)).mpr ⟨b, hb, hbs, h8, rfl⟩
  unfold AcctLens.ok at hok
  rw [Bool.and_eq_true, Bool.and_eq_true] at hok
  have hk := List.all_eq_true.mp hok.1.2 _ hr
  dsimp only at hk
  unfold closeRoom at hk
  rw [hw, hi] at hk
  have e : dataWord (hostTake (lensOf shift M F fin s) sh was image now) (b % 2 ^ 24 - 8) =
      balance (dataWord was (b % 2 ^ 24 - 8)) (dataWord image (b % 2 ^ 24 - 8)) (dataWord now (b % 2 ^ 24 - 8)) := by
    refine (dataWord_ext fun i hi => ?_).symm
    unfold hostTake
    dsimp only
    cases hf : windowOf (lensOf shift M F fin s) (b % 2 ^ 24 - 8 + i) with
    | none => exact absurd ⟨by dsimp only; omega, by dsimp only; omega⟩ (windowOf_none.mp hf _ hr)
    | some r =>
      have ho := List.find?_some hf
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ho
      obtain ⟨c, hc', hcs, c8, rfl⟩ := mem_rooms.mp (List.mem_of_find?_eq_some hf)
      dsimp only at ho ⊢
      have := hc.moves b hb c hc'
      obtain rfl : b = c := by omega
      rw [show b % 2 ^ 24 - 8 + i - (b % 2 ^ 24 - 8) = i by omega]
  rw [e]
  exact (balance_no_wrap_sound _ _ _ _ _ hk).2.2

/-! ## `rest`, as C finds it -/

theorem byteOf_none {i : Nat} (hi : i < 8) : byteOf none_ i = 0xFF := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem byteOf_xor (x y : UInt64) {i : Nat} (hi : i < 8) : byteOf (x ^^^ y) i = byteOf x i ^^^ byteOf y i := by
  refine byte_ext fun k hk => ?_
  rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor, byteOf_bit _ hi, byteOf_bit _ hi, byteOf_bit _ hi, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  simp [hk]

/-- **`windowMask` has the bytes of the window**, wherever that starts. -/
theorem windowMask_byte {off i : UInt64} {k : Nat} (hk : k < 8) (ho : off.toNat + 8 < 2 ^ 64) :
    byteOf (windowMask off i) k = if off.toNat ≤ 8 * i.toNat + k ∧ 8 * i.toNat + k < off.toNat + 8 then 0xFF else 0 := by
  obtain ⟨r, hr, er⟩ : ∃ r, r < 8 ∧ off.toNat % 8 = r := ⟨_, Nat.mod_lt _ (by decide), rfl⟩
  have e7 : (off &&& 7).toNat = r := by
    rw [UInt64.toNat_and, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact er
  have es : (off &&& 7) <<< 3 = (8 * r).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, e7, Nat.toUInt64_eq, UInt64.toNat_ofNat', show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]; omega
  have ew : (off >>> 3).toNat = off.toNat / 8 := by
    rw [UInt64.toNat_shiftRight, show (3 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow]
  unfold windowMask
  dsimp only
  rw [es]
  by_cases h1 : i = off >>> 3
  · have hi : i.toNat = off.toNat / 8 := by rw [h1, ew]
    rw [ite_eq_left (by simpa using h1), and63 (by omega), byteOf_shl _ hr hk]
    by_cases g : k < r
    · rw [ite_eq_left g, ite_eq_right (by omega)]
    · rw [ite_eq_right g, ite_eq_left (by omega), byteOf_none (by omega)]
  have hi : i.toNat ≠ off.toNat / 8 := fun e => h1 (UInt64.toNat_inj.mp (by rw [ew]; exact e))
  rw [ite_eq_right (by simpa using h1)]
  by_cases h2 : r = 0
  · subst h2
    rw [ite_eq_left (by decide), byteOf_zero, ite_eq_right (by omega)]
  have hne : ((8 * r).toUInt64 == 0) = false := beq_eq_false_iff_ne.mpr fun e => by
    have := congrArg UInt64.toNat e
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat'] at this
    simp only [UInt64.toNat_zero] at this; omega
  rw [ite_eq_right (by rw [hne]; decide)]
  have e1 : (off >>> 3 + 1).toNat = off.toNat / 8 + 1 := by rw [UInt64.toNat_add, ew]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
  by_cases h3 : i = off >>> 3 + 1
  · have hi : i.toNat = off.toNat / 8 + 1 := by rw [h3, e1]
    have e64 : (64 : UInt64) - (8 * r).toUInt64 = (8 * (8 - r)).toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub, Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
      simp only [UInt64.reduceToNat]; omega
    rw [ite_eq_left (by simpa using h3), e64, and63 (by omega), byteOf_shr _ (by omega) hk]
    by_cases g : k < r
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), byteOf_none (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · have : i.toNat ≠ off.toNat / 8 + 1 := fun e => h3 (UInt64.toNat_inj.mp (by rw [e1]; exact e))
    rw [ite_eq_right (by simpa using h3), byteOf_zero, ite_eq_right (by omega)]

/-- The mask of all windows of an account, word by word. -/
def masksOf (rooms : List (Nat × UInt64 × UInt64)) (i : UInt64) : UInt64 := rooms.foldr (fun r m => m ||| windowMask r.1.toUInt64 i) 0

theorem masksOf_byte {i : UInt64} {k : Nat} (hk : k < 8) : ∀ {rooms : List (Nat × UInt64 × UInt64)}, (∀ r ∈ rooms, r.1 + 8 < 2 ^ 64) → (∀ r ∈ rooms, ¬ (r.1 ≤ 8 * i.toNat + k ∧ 8 * i.toNat + k < r.1 + 8)) →
    byteOf (masksOf rooms i) k = 0
  | [], _, _ => byteOf_zero k
  | r :: l, h1, h2 => by
    have hr := h1 r (List.mem_cons_self ..)
    have e : r.1.toUInt64.toNat = r.1 := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    unfold masksOf
    rw [List.foldr_cons, byteOf_or _ _ hk, windowMask_byte hk (by omega), e, ite_eq_right (h2 r (List.mem_cons_self ..))]
    have := masksOf_byte hk (rooms := l) (fun r hr => h1 r (List.mem_cons_of_mem _ hr)) (fun r hr => h2 r (List.mem_cons_of_mem _ hr))
    unfold masksOf at this
    rw [this]; rfl

/-- What a word has outside of the mask is nothing only if the bytes there are the same. -/
theorem wordRest_byte {a b mask : UInt64} {k : Nat} (hk : k < 8) (h : wordRest a b mask = 0) (hm : byteOf mask k = 0) : byteOf a k = byteOf b k := by
  have h := congrArg (byteOf · k) h
  unfold wordRest at h
  rw [byteOf_xor _ _ hk, byteOf_and _ _ hk, hm, byteOf_xor _ _ hk, byteOf_zero] at h
  revert h
  generalize byteOf a k = x; generalize byteOf b k = y
  intro h
  have h : x ^^^ y = 0 := by simpa using h
  simpa using h

theorem differRest_none {a b mask : ByteArray} {n : UInt64} : ∀ (k : Nat) (i : UInt64), n.toNat - i.toNat = k → differRest a b mask n i = none_ →
    ∀ j : UInt64, i ≤ j → j < n → wordRest (word a j) (word b j) (word mask j) = 0
  | 0, i, hk, _, j, h1, h2 => by rw [UInt64.le_iff_toNat_le] at h1; rw [UInt64.lt_iff_toNat_lt] at h2; omega
  | k + 1, i, hk, h, j, h1, h2 => by
    have hi : i < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hs := succ_toNat hi
    rw [differRest, dite_eq_left hi] at h
    split at h
    · rename_i g
      by_cases e : j = i
      · subst e; simpa using g
      · refine differRest_none k (i + 1) (by omega) h j ?_ h2
        rw [UInt64.le_iff_toNat_le] at h1 ⊢
        have : j.toNat ≠ i.toNat := fun x => e (UInt64.toNat_inj.mp x)
        omega
    · exact absurd h (none_top _ _ hi)

/-- **`differRest` finds nothing**: this is `Compared.rest`. The tables `x`, `y` have the data of the account as it was and as it is, `n` words, with zeros behind the end; `mask` has the masks of the windows. -/
theorem differRest_rest {L : AcctLens} {was now : AcctSt} {x y mask : ByteArray} {n : UInt64} (hn : 8 * n.toNat < 2 ^ 64) (hx : ∀ i : UInt64, i < n → word x i = dataWord was (8 * i.toNat)) (hy : ∀ i : UInt64, i < n → word y i = dataWord now (8 * i.toNat))
    (hm : ∀ i : UInt64, i < n → word mask i = masksOf L.rooms i) (hr : ∀ r ∈ L.rooms, r.1 + 8 < 2 ^ 64) (end_ : ∀ o, 8 * n.toNat ≤ o → now.data o = was.data o) (h : differRest x y mask n 0 = none_) :
    ∀ o, windowOf L o = none → now.data o = was.data o := by
  intro o ho
  rcases Nat.lt_or_ge o (8 * n.toNat) with g | g
  · have ei : (o / 8).toUInt64.toNat = o / 8 := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hi : (o / 8).toUInt64 < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have := differRest_none _ 0 rfl h _ (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) hi
    have := wordRest_byte (k := o % 8) (by omega) this (by
      rw [hm _ hi]
      exact masksOf_byte (by omega) hr fun r hr g => windowOf_none.mp ho r hr (by omega))
    rw [hx _ hi, hy _ hi, dataWord_byte _ _ (by omega), dataWord_byte _ _ (by omega), ei, show 8 * (o / 8) + o % 8 = o by omega] at this
    exact this.symm
  · exact end_ o g

#trjitt_verify_axioms extractDeltaLens_sound
#trjitt_verify_axioms extractDeltaLens_tape
#trjitt_verify_axioms room_exact
#trjitt_verify_axioms windowMask_byte
#trjitt_verify_axioms differRest_rest

end Trjitt.Decompile.DeltaLens
