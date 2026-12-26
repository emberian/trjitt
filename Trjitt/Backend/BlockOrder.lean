-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate

/-!
# The order of the blocks

A layout hint is data nobody has to trust. `blockOrder n want` lists the wanted indices that exist,
each once, and then all others in program order, so whatever `want` holds the result names every
block exactly once (`blockOrder_nodup`, `mem_blockOrder`).
-/

namespace Trjitt.Backend.BlockOrder

/-- Take `i` unless it is taken or does not exist. -/
@[inline] def take (s : Array Bool × Array Nat) (i : Nat) : Array Bool × Array Nat :=
  if h : i < s.1.size then
    if s.1[i] then s else (s.1.set i true h, s.2.push i)
  else s

def rest : Nat → Nat → Array Bool × Array Nat → Array Bool × Array Nat
  | 0, _, s => s
  | n + 1, i, s => rest n (i + 1) (take s i)

def blockOrder (n : Nat) (want : Array Nat) : Array Nat :=
  (rest n 0 (want.foldl take (Array.replicate n false, Array.emptyWithCapacity n))).2

/-! The compiler stores marks as bytes. Decoding is only used in the proof. -/

private def zeros : Nat → ByteArray → ByteArray
  | 0, b => b
  | n + 1, b => zeros n (b.push 0)

private abbrev OrderState := ByteArray × Array Nat

@[inline] private def takeByte (s : OrderState) (i : Nat) : OrderState :=
  if h : i < s.1.size then
    if s.1[i] == 1 then s else (s.1.set i 1 h, s.2.push i)
  else s

-- In the suffix pass each candidate occurs just once. No later read can
-- observe a mark written here, so borrow the table and only append to out.
private def restBytes (marks : ByteArray) : Nat → Nat → Array Nat → Array Nat
  | 0, _, out => out
  | n + 1, i, out =>
    let out := if h : i < marks.size then
        if marks[i] == 1 then out else out.push i
      else out
    restBytes marks n (i + 1) out

private def blockOrderBytes (n : Nat) (want : Array Nat) : Array Nat :=
  let init := (zeros n (ByteArray.emptyWithCapacity n), Array.emptyWithCapacity n)
  let (marks, out) := want.foldl takeByte init
  restBytes marks n 0 out

private def decodeMarks (s : OrderState) : Array Bool × Array Nat :=
  (s.1.data.map (· == 1), s.2)

private theorem zeros_data (n : Nat) (b : ByteArray) :
    (zeros n b).data = b.data ++ Array.replicate n 0 := by
  induction n generalizing b with
  | zero => simp [zeros]
  | succ n ih =>
    rw [zeros, ih]
    change b.data.push 0 ++ _ = _
    apply Array.toList_inj.mp
    simp [List.replicate_succ, List.append_assoc]

private theorem decode_take (s : OrderState) (i : Nat) :
    decodeMarks (takeByte s i) = take (decodeMarks s) i := by
  by_cases h : i < s.1.size
  · have hm : i < (decodeMarks s).1.size := by simpa [decodeMarks] using h
    rw [takeByte, dite_eq_left h, take, dite_eq_left hm]
    simp only [decodeMarks, Array.getElem_map, ByteArray.getElem_eq_getElem_data]
    split
    · rfl
    · simp [ByteArray.set, Array.map_set]
  · have hm : ¬ i < (decodeMarks s).1.size := by simpa [decodeMarks] using h
    rw [takeByte, dite_eq_right h, take, dite_eq_right hm]

private theorem decode_rest (marks : ByteArray) (n i : Nat) (seen : Array Bool) (out : Array Nat)
    (sz : seen.size = marks.size)
    (same : ∀ j, i ≤ j → ∀ hj : j < marks.size, seen[j]'(by omega) = (marks[j] == 1)) :
    (rest n i (seen, out)).2 = restBytes marks n i out := by
  induction n generalizing i seen out with
  | zero => rfl
  | succ n ih =>
    rw [rest, restBytes, take]
    dsimp only
    by_cases hi : i < marks.size
    · rw [dite_eq_left hi, dite_eq_left (show i < seen.size by omega), same i (Nat.le_refl _) hi]
      split
      · apply ih _ _ _ sz
        exact fun j h => same j (by omega)
      · refine ih _ _ _ (by simp [sz]) ?_
        intro j h hj
        rw [Array.getElem_set_ne, same j (by omega) hj] <;> omega
    · rw [dite_eq_right hi, dite_eq_right (show ¬ i < seen.size by omega)]
      apply ih _ _ _ sz
      exact fun j h => same j (by omega)

@[csimp] private theorem blockOrder_eq_bytes : blockOrder = blockOrderBytes := by
  funext n want
  have fold (l : List Nat) (s : OrderState) :
      decodeMarks (l.foldl takeByte s) = l.foldl take (decodeMarks s) := by
    induction l generalizing s with
    | nil => rfl
    | cons i l ih => rw [List.foldl_cons, ih, decode_take, List.foldl_cons]
  let init : OrderState := (zeros n (ByteArray.emptyWithCapacity n), Array.emptyWithCapacity n)
  have h : decodeMarks init = (Array.replicate n false, Array.emptyWithCapacity n) := by
    simp [init, decodeMarks, zeros_data, ByteArray.emptyWithCapacity, Array.map_replicate]
    rfl
  unfold blockOrder blockOrderBytes
  dsimp only
  rw [← h, ← Array.foldl_toList, ← Array.foldl_toList, ← fold]
  generalize List.foldl takeByte _ _ = st
  obtain ⟨marks, out⟩ := st
  refine decode_rest _ _ _ _ _ (by simp [decodeMarks]) ?_
  intro j _ hj
  simp [decodeMarks, ByteArray.getElem_eq_getElem_data]

#trjitt_verify_axioms blockOrder_eq_bytes

/-- The marks and the list agree. -/
structure Inv (n : Nat) (s : Array Bool × Array Nat) : Prop where
  size  : s.1.size = n
  nodup : s.2.toList.Nodup
  marks : ∀ i, i ∈ s.2 ↔ s.1[i]? = some true

theorem Inv.init (n : Nat) : Inv n (Array.replicate n false, Array.emptyWithCapacity n) := by
  refine ⟨by simp, by simp, fun i => ?_⟩
  simp [Array.getElem?_replicate]

theorem Inv.take {n : Nat} {s : Array Bool × Array Nat} (h : Inv n s) (i : Nat) : Inv n (take s i) := by
  unfold BlockOrder.take
  split
  · rename_i hi
    split
    · exact h
    · rename_i hf
      have hf : s.1[i] = false := by simpa using hf
      have new : i ∉ s.2 := fun hm => by
        have := (h.marks i).mp hm
        rw [Array.getElem?_eq_getElem hi, hf] at this
        cases this
      refine ⟨by simp [h.size], ?_, fun j => ?_⟩
      · simp only [Array.toList_push]
        exact List.nodup_append.mpr ⟨h.nodup, by simp, fun a ha b hb => by
          rw [List.mem_singleton] at hb; subst hb
          exact fun e => new (e ▸ Array.mem_toList_iff.mp ha)⟩
      · rw [Array.mem_push, h.marks j, Array.getElem?_set]
        by_cases e : i = j
        · subst e; simp
        · simp [e, Ne.symm e]
  · exact h

/-- A taken index stays taken. -/
theorem mark_take {s : Array Bool × Array Nat} {i j : Nat} (h : s.1[j]? = some true) : (take s i).1[j]? = some true := by
  unfold take
  split
  · split
    · exact h
    · rw [Array.getElem?_set]; split <;> simp_all
  · exact h

theorem mark_self {s : Array Bool × Array Nat} {i : Nat} (h : i < s.1.size) : (take s i).1[i]? = some true := by
  unfold take
  rw [dite_eq_left h]
  split
  · rename_i ht; rw [Array.getElem?_eq_getElem h, ht]
  · simp

theorem take_size (s : Array Bool × Array Nat) (i : Nat) : (take s i).1.size = s.1.size := by
  unfold take; split
  · split <;> simp
  · rfl

theorem Inv.rest {n : Nat} : ∀ (m i : Nat) {s : Array Bool × Array Nat}, Inv n s → Inv n (rest m i s)
  | 0, _, _, h => h
  | m + 1, i, _, h => Inv.rest m (i + 1) (h.take i)

theorem mark_rest : ∀ (m i : Nat) {s : Array Bool × Array Nat} {j : Nat}, j < s.1.size →
    s.1[j]? = some true ∨ (i ≤ j ∧ j < i + m) → (rest m i s).1[j]? = some true
  | 0, _, _, _, _, h => by rcases h with h | h; exact h; omega
  | m + 1, i, s, j, hj, h => by
    unfold BlockOrder.rest
    refine mark_rest m (i + 1) (by rw [take_size]; exact hj) ?_
    rcases h with h | h
    · exact .inl (mark_take h)
    · by_cases e : i = j
      · subst e; exact .inl (mark_self hj)
      · exact .inr (by omega)

theorem wanted (n : Nat) (want : Array Nat) :
    Inv n (want.foldl take (Array.replicate n false, Array.emptyWithCapacity n)) := by
  rw [← Array.foldl_toList]
  generalize want.toList = l
  have key : ∀ (l : List Nat) (s : Array Bool × Array Nat), Inv n s → Inv n (l.foldl take s) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih => exact fun _ h => ih _ (h.take a)
  exact key l _ (Inv.init n)

/-- **No block twice.** -/
theorem blockOrder_nodup (n : Nat) (want : Array Nat) : (blockOrder n want).toList.Nodup :=
  (Inv.rest n 0 (wanted n want)).nodup

/-- **Every block, and nothing else.** -/
theorem mem_blockOrder {n : Nat} {want : Array Nat} {i : Nat} : i ∈ blockOrder n want ↔ i < n := by
  have W := wanted n want
  have R := Inv.rest n 0 W
  unfold blockOrder
  rw [R.marks]
  constructor
  · intro h
    obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp h
    rw [R.size] at hi; exact hi
  · exact fun h => mark_rest n 0 (by rw [W.size]; exact h) (.inr ⟨Nat.zero_le _, by omega⟩)

theorem blockOrder_size (n : Nat) (want : Array Nat) : (blockOrder n want).size = n := by
  have h1 : (blockOrder n want).toList.Perm (List.range n) :=
    (List.perm_ext_iff_of_nodup (blockOrder_nodup n want) List.nodup_range).mpr fun i => by
      rw [Array.mem_toList_iff, mem_blockOrder, List.mem_range]
  simpa using h1.length_eq

/-- Different numbers below `n` are at most `n` many. -/
theorem length_le_of_lt : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, [], _, _ => Nat.le_refl _
  | 0, a :: l, _, h => absurd (h a (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, l, hn, h => by
    have ih := length_le_of_lt n (l.erase n) (hn.erase n) fun x hx => by
      have := (hn.mem_erase_iff).mp hx
      have := h x this.2
      omega
    have := List.length_erase (a := n) (l := l)
    split at this <;> omega

/-! ## The bounds of the blocks in the wanted order -/

/-- Index of the last start at or below `pc`, in ascending `starts`. Only a guess: `blockOrder` uses any index safely. -/
def startIndex (starts : Array UInt32) (pc : UInt32) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo + 1 ≥ hi then lo else
    let mid := (lo + hi) / 2
    if starts[mid]! ≤ pc then startIndex starts pc fuel mid hi else startIndex starts pc fuel lo mid

/-- With strictly increasing leaders, the containing block is the last leader at
    or below the hinted PC. The threshold premise states that property for block
    `k`. The search needs at most 32 bisections for up to 2^32 blocks. -/
theorem startIndex_of_cut (starts : Array UInt32) (pc : UInt32) (k : Nat)
    (cut : ∀ j, j < starts.size → (starts[j]! ≤ pc ↔ j ≤ k))
    (fuel lo hi : Nat) (hl : lo ≤ k) (hk : k < hi) (hh : hi ≤ starts.size)
    (width : hi - lo ≤ 2 ^ fuel) : startIndex starts pc fuel lo hi = k := by
  induction fuel generalizing lo hi with
  | zero => simp only [Nat.pow_zero] at width; rw [startIndex]; omega
  | succ fuel ih =>
    rw [Nat.pow_succ] at width
    rw [startIndex]
    split
    · omega
    · dsimp only
      have hmid := cut ((lo + hi) / 2) (by omega)
      split
      · rename_i h; exact ih _ _ (hmid.mp h) hk hh (by omega)
      · rename_i h
        have := mt hmid.mpr h
        exact ih _ _ hl (by omega) (by omega) (by omega)

/-- CAbiExports.orderOf passes arbitrary slot PCs. A profile can name an interior
    slot, and direct emission can merge blocks. Take each containing block once,
    at its first hint. Out-of-range hints clamp to the first or last block,
    and an empty table ignores every hint. -/
def arrange (order starts ends : Array UInt32) : Array UInt32 × Array UInt32 :=
  if order.isEmpty then (starts, ends) else
  let ids := blockOrder starts.size (order.map fun pc => startIndex starts pc 32 0 starts.size)
  (ids.map (starts[·]!), ids.map (ends[·]!))

theorem get_map_bang {α β : Type} [Inhabited α] [Inhabited β] (xs : Array α) (f : α → β) {i : Nat} (h : i < xs.size) :
    (xs.map f)[i]! = f xs[i]! := by
  rw [getElem!_pos _ i (by simpa using h), getElem!_pos _ i h, Array.getElem_map]

/-- **A hint permutes the blocks.** Whatever `order` holds, slot `k` of the result has the bounds of block `at k`, and `at` hits every block
    exactly once. -/
theorem arrange_spec (order starts ends : Array UInt32) (hsz : starts.size = ends.size) :
    (arrange order starts ends).1.size = starts.size ∧ (arrange order starts ends).2.size = starts.size ∧
    ∃ at_ : Nat → Nat,
      (∀ k, k < starts.size → at_ k < starts.size ∧ (arrange order starts ends).1[k]! = starts[at_ k]! ∧ (arrange order starts ends).2[k]! = ends[at_ k]!) ∧
      (∀ i j, i < starts.size → j < starts.size → at_ i = at_ j → i = j) ∧
      ∀ k, k < starts.size → ∃ j, j < starts.size ∧ at_ j = k := by
  unfold arrange
  split
  · exact ⟨rfl, hsz.symm, id, fun k hk => ⟨hk, rfl, rfl⟩, fun _ _ _ _ h => h, fun k hk => ⟨k, hk, rfl⟩⟩
  · dsimp only
    generalize order.map _ = want
    have S := blockOrder_size starts.size want
    have N := blockOrder_nodup starts.size want
    have M := fun i => mem_blockOrder (n := starts.size) (want := want) (i := i)
    generalize blockOrder starts.size want = ids at S N M
    refine ⟨by simpa using S, by simpa using S, fun k => ids[k]!, fun k hk => ⟨?_, ?_, ?_⟩, fun i j hi hj h => ?_, fun k hk => ?_⟩
    · dsimp only; rw [getElem!_pos ids k (by omega)]; exact (M _).mp (Array.getElem_mem _)
    · exact get_map_bang _ _ (by omega)
    · exact get_map_bang _ _ (by omega)
    · dsimp only at h
      rw [getElem!_pos ids i (by omega), getElem!_pos ids j (by omega)] at h
      exact (List.Nodup.getElem_inj N (hi := by simpa using (by omega : i < ids.size)) (hj := by simpa using (by omega : j < ids.size))).mp (by simpa using h)
    · obtain ⟨j, hj, e⟩ := Array.mem_iff_getElem.mp ((M k).mpr hk)
      exact ⟨j, by omega, by dsimp only; rw [getElem!_pos ids j hj, e]⟩

/-- Without a hint the blocks stay in program order. -/
theorem arrange_empty (starts ends : Array UInt32) : arrange #[] starts ends = (starts, ends) := rfl

/-- An order that names wanted blocks out of turn, one twice and one that does not exist. -/
example : blockOrder 5 #[3, 1, 9, 3] = #[3, 1, 0, 2, 4] := by decide

/-- Blocks at 0, 4, 9; the hint names the last one, a slot inside the second and one behind the end. -/
example : arrange #[9, 5, 99] #[0, 4, 9] #[4, 9, 12] = (#[9, 4, 0], #[12, 9, 4]) := by decide +kernel

-- A non-leader names its predecessor even when the hint list has no exact leaders.
example : arrange #[8, 5, 12, 1] #[0, 4, 9] #[4, 9, 12] = (#[4, 9, 0], #[9, 12, 4]) := by decide +kernel
example : arrange #[1] #[] #[] = (#[], #[]) := by decide +kernel

#trjitt_verify_axioms startIndex_of_cut

-- Only `arrange_spec` and `arrange_empty` are used from here on.
attribute [irreducible] arrange

#trjitt_verify_axioms blockOrder_nodup
#trjitt_verify_axioms mem_blockOrder
#trjitt_verify_axioms blockOrder_size
#trjitt_verify_axioms length_le_of_lt
#trjitt_verify_axioms arrange_spec

end Trjitt.Backend.BlockOrder
