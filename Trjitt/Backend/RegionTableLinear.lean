-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.RegionTableCheck

/-!
# Linear check of a host region table

Check adjacent account boundaries. In table order, the external owners must form
runs of 0, 1, …, with flat entries ignored. The cursor counts runs already
started. The first piece of a run must begin at its region's base, since all
pieces start at or above it and entry addresses never decrease. Empty accounts
have just one piece, even when several have the same address.

The loops consume one unit of fuel per account or entry. The three flat
regions each need at most one further pass over the entries. For constant-time
layout projections this takes O(A + P) time, constant stack and no lists.
-/

namespace Trjitt.Backend.X64HostOracle

open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim

set_option autoImplicit false

namespace Linear

variable {S : Shape} {L : HostLayout} {k n : Nat}

@[inline] def three (p : MemRegionId → Bool) : Bool :=
  p .stack && p .heap && p .input

private theorem three_eq (p : MemRegionId → Bool) : three p = stores.all p := by
  simp [three, stores, Bool.and_assoc]

@[specialize] def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => p i && allBelow p i

private theorem allBelow_iff {p : Nat → Bool} :
    allBelow p n = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    exact ⟨fun ⟨a, b⟩ i hi => if e : i = n then e ▸ a else b i (by omega),
      fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩⟩

def adjacent (S : Shape) : Nat → Bool
  | 0 => true
  | i + 1 => decide ((S.ext[i]!).stop ≤ (S.ext[i + 1]!).vaddr)

@[inline] def account (S : Shape) (j : Nat) : Bool :=
  let e := S.ext[j]!
  let apart := fun rid => decide (e.stop ≤ (S.flat rid).vaddr) || decide ((S.flat rid).stop ≤ e.vaddr)
  decide (e.stop ≤ 2 ^ 64) && adjacent S j && (apart .rodata && three apart)

def regions (S : Shape) : Bool :=
  three (fun rid => (S.flat rid).vaddr == (flatBase rid).toNat && decide ((S.flat rid).size ≤ 2 ^ 32)) &&
  allBelow (account S) S.ext.size

private theorem chain (h : ∀ j, j < S.ext.size → adjacent S j = true) {i j : Nat}
    (lt : i < j) (hj : j < S.ext.size) : (S.ext[i]!).stop ≤ (S.ext[j]!).vaddr := by
  induction j with
  | zero => omega
  | succ j ih =>
    have a := of_decide_eq_true (show decide ((S.ext[j]!).stop ≤ (S.ext[j + 1]!).vaddr) = true from h _ hj)
    by_cases e : i = j
    · exact e ▸ a
    · exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_trans (Nat.le_add_right _ _) a)

theorem regions_eq (S : Shape) : regions S = S.regionsB := by
  apply Bool.eq_iff_iff.mpr
  unfold regions Shape.regionsB
  simp only [account, three_eq, Bool.and_eq_true, allBelow_iff, every_iff, List.all_cons, stores]
  refine and_congr_right' ⟨fun h j hj => ⟨⟨(h j hj).1.1, ?_⟩, (h j hj).2⟩,
    fun h j hj => ⟨⟨(h j hj).1.1, ?_⟩, (h j hj).2⟩⟩
  · exact fun i hi => decide_eq_true (chain (fun k hk => (h k hk).1.2) hi hj)
  · cases j with
    | zero => rfl
    | succ j => exact (h _ hj).1.2 j (Nat.lt_succ_self _)

/-- The non-ordering conjuncts of `entryB`. Keep the owner bounds check
    before looking up the region, also on malformed input. -/
def piece (S : Shape) (L : HostLayout) (k : Nat) : Bool :=
  let e := L.ext k
  let vm := e.vmAddr.toNat
  let next := if k + 1 < L.count then (L.ext (k + 1)).vmAddr.toNat else 2 ^ 64
  (match L.home k with | .flat rid => rid != .rodata | .table => false | .ext i => decide (i < S.ext.size)) &&
  (let g := S.region (L.home k)
   decide (g.vaddr ≤ vm) && decide (vm + e.len.toNat ≤ g.stop) &&
   e.hostPtr == (L.base (L.home k)).add (vm - g.vaddr) &&
   g.writable == (e.flags &&& 3 == 1 || e.flags &&& 3 == 2) &&
   decide (vm ≤ next) && (decide (next ≤ vm) || decide (min g.stop (next + 7) ≤ vm + e.len.toNat)) &&
   (decide (0 < e.len.toNat) || (match L.home k with
     | .ext _ => g.size == 0 && three (fun rid => vm != (flatBase rid).toNat || (S.flat rid).size == 0)
     | _ => false)))

def Ordered (S : Shape) (L : HostLayout) (k : Nat) : Prop :=
  ∀ j i t, j < k → L.home j = .ext i → L.home k = .ext t →
    i < t ∨ (i = t ∧ (S.region (.ext t)).size ≠ 0)

private theorem entry_iff : entryB S L k = true ↔ piece S L k = true ∧ Ordered S L k := by
  unfold entryB piece
  simp only [three_eq, Bool.and_eq_true, every_iff, ← and_assoc]
  apply and_congr_right'
  constructor
  · intro h j i t hj a b
    have q := h j hj
    simpa only [a, b, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] using q
  · intro h j hj
    cases a : L.home j <;> cases b : L.home k <;> try rfl
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
    exact h j _ _ hj a b

def Seen (S : Shape) (L : HostLayout) (k : Nat) (o : Owner) : Prop :=
  ∃ j, j < k ∧ L.home j = o ∧ (L.ext j).vmAddr.toNat = (S.region o).vaddr

private theorem seen_iff {o : Owner} : listedB S L o = true ↔ Seen S L L.count o := by
  simp [listedB, Seen, List.any_eq_true]

/-- A prefix has seen exactly the owners below the cursor, all at their bases. -/
structure Prefix (S : Shape) (L : HostLayout) (k n : Nat) : Prop where
  ok : ∀ j, j < k → entryB S L j = true
  seen : ∀ i, i < n → Seen S L k (.ext i)
  below : ∀ j i, j < k → L.home j = .ext i → i < n

def Good (S : Shape) (L : HostLayout) : Prop :=
  (∀ k, k < L.count → entryB S L k = true) ∧ (∀ i, i < S.ext.size → Seen S L L.count (.ext i))

def accepts (S : Shape) (L : HostLayout) (k n : Nat) : Bool :=
  match L.home k with
  | .ext i => (i == n && (L.ext k).vmAddr.toNat == (S.region (.ext i)).vaddr) ||
                (i + 1 == n && (S.region (.ext i)).size != 0)
  | _ => true

def advance (L : HostLayout) (k n : Nat) : Nat :=
  match L.home k with
  | .ext i => i + 1
  | _ => n

private theorem accepts_iff {i : Nat} (e : L.home k = .ext i) :
    accepts S L k n = true ↔
    (i = n ∧ (L.ext k).vmAddr.toNat = (S.region (.ext i)).vaddr) ∨
    (i + 1 = n ∧ (S.region (.ext i)).size ≠ 0) := by
  simp only [accepts, e, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]

private theorem Prefix.step (p : Prefix S L k n) (b : piece S L k = true) (q : accepts S L k n = true) :
    Prefix S L (k + 1) (advance L k n) := by
  have ord : Ordered S L k := by
    intro j i t hj a e
    have := p.below j i hj a
    rcases (accepts_iff e).mp q with ⟨h, _⟩ | ⟨h, z⟩
    · exact .inl (by omega)
    · exact if eq : i = t then .inr ⟨eq, z⟩ else .inl (by omega)
  have old : n ≤ advance L k n := by
    unfold advance
    cases e : L.home k with
    | ext i => dsimp only; have := (accepts_iff e).mp q; omega
    | _ => exact Nat.le_refl _
  refine ⟨fun j hj => ?_, fun i hi => ?_, fun j i hj e => ?_⟩
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
    · exact entry_iff.mpr ⟨b, ord⟩
    · exact p.ok j h
  · by_cases lt : i < n
    · obtain ⟨j, hj, a, v⟩ := p.seen i lt
      exact ⟨j, by omega, a, v⟩
    unfold advance at hi
    cases e : L.home k with
    | ext t =>
      rw [e] at hi
      dsimp only at hi
      rcases (accepts_iff e).mp q with ⟨h, v⟩ | ⟨h, _⟩
      · have : i = t := by omega
        subst i
        exact ⟨k, by omega, e, v⟩
      · omega
    | _ => rw [e] at hi; exact absurd hi lt
  · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h
    · simp [advance, e]
    · exact Nat.lt_of_lt_of_le (p.below j i h e) old


private theorem Good.mono (g : Good S L) {j : Nat} (le : k ≤ j) (lt : j < L.count) :
    (L.ext k).vmAddr.toNat ≤ (L.ext j).vmAddr.toNat := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    have b := (entry_iff.mp (g.1 j (by omega))).1
    simp only [piece, Bool.and_eq_true, decide_eq_true_eq, ite_eq_left lt] at b
    exact Nat.le_trans (ih (by omega)) b.2.1.1.2

private theorem Good.accepts (g : Good S L) (p : Prefix S L k n) (hk : k < L.count) :
    Linear.accepts S L k n = true := by
  have ⟨b, ord⟩ := entry_iff.mp (g.1 k hk)
  cases e : L.home k with
  | ext i =>
    apply (accepts_iff e).mpr
    by_cases lt : i < n
    · obtain ⟨j, hj, a, _⟩ := p.seen (n - 1) (by omega)
      rcases ord j _ _ hj a e with h | ⟨h, z⟩
      · omega
      · exact .inr ⟨by omega, z⟩
    simp only [piece, Bool.and_eq_true, decide_eq_true_eq, e] at b
    have size : i < S.ext.size := b.1
    obtain ⟨j, hj, a, v⟩ := g.2 n (by omega)
    have le : k ≤ j := Nat.le_of_not_lt fun h => Nat.lt_irrefl n (p.below j n h a)
    have eq : i = n := by
      rcases Nat.eq_or_lt_of_le le with rfl | h
      · exact Owner.ext.inj (e.symm.trans a)
      · have := (entry_iff.mp (g.1 j hj)).2 k i n h e a
        omega
    subst i
    exact .inl ⟨rfl, Nat.le_antisymm (by rw [← v]; exact g.mono le hj) b.2.1.1.1.1.1.1⟩
  | _ => simp [Linear.accepts, e]

def rows (S : Shape) (L : HostLayout) (k n : Nat) : Nat → Bool
  | 0 => decide (S.ext.size ≤ n)
  | fuel + 1 => piece S L k && accepts S L k n && rows S L (k + 1) (advance L k n) fuel

private theorem rows_iff (p : Prefix S L k n) {fuel : Nat} (len : k + fuel = L.count) :
    rows S L k n fuel = true ↔ Good S L := by
  induction fuel generalizing k n with
  | zero =>
    rw [Nat.add_zero] at len
    subst k
    rw [rows, decide_eq_true_eq]
    constructor
    · exact fun h => ⟨p.ok, fun i hi => p.seen i (Nat.lt_of_lt_of_le hi h)⟩
    · intro g
      apply Nat.le_of_not_lt
      intro h
      obtain ⟨j, hj, a, _⟩ := g.2 n (by omega)
      exact Nat.lt_irrefl n (p.below j n hj a)
  | succ fuel ih =>
    rw [rows, Bool.and_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨b, q⟩, rest⟩
      exact (ih (p.step b q) (by omega)).mp rest
    · intro g
      have b := (entry_iff.mp (g.1 k (by omega))).1
      have q := g.accepts p (by omega)
      exact ⟨⟨b, q⟩, (ih (p.step b q) (by omega)).mpr g⟩

@[inline] def miss (S : Shape) (L : HostLayout) (o : Owner) (k : Nat) : Bool :=
  !(decide (L.home k = o) && (L.ext k).vmAddr.toNat == (S.region o).vaddr)

def listed (S : Shape) (L : HostLayout) (o : Owner) : Bool :=
  !allBelow (miss S L o) L.count

private theorem listed_eq (S : Shape) (L : HostLayout) (o : Owner) : listed S L o = listedB S L o := by
  apply Bool.eq_iff_iff.mpr
  rw [listed, Bool.not_eq_true', ← Bool.not_eq_true, allBelow_iff, seen_iff]
  simp [miss, Seen]

theorem rows_eq (S : Shape) (L : HostLayout) :
    rows S L 0 0 L.count =
      (every L.count (entryB S L) && every S.ext.size (fun i => listedB S L (.ext i))) := by
  have p : Prefix S L 0 0 :=
    ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  apply Bool.eq_iff_iff.mpr
  simp only [rows_iff p (Nat.zero_add L.count), Good, Bool.and_eq_true, every_iff, seen_iff]

/-! ## Loop iteration bound

Count one visit per nonempty iteration, including a failing iteration.
This proof-only relation follows the short-circuit equations of both
workers. For an upper bound, charge even the passes skipped at top level.
-/

inductive Visits {α : Type} (test : α → Nat → Bool) (step : α → α) (finish : α → Bool) :
    α → Nat → Bool → Nat → Prop
  | done (s) : Visits test step finish s 0 (finish s) 0
  | fail {s i} (h : test s i = false) : Visits test step finish s (i + 1) false 1
  | next {s i b t} (h : test s i = true) (rest : Visits test step finish (step s) i b t) :
      Visits test step finish s (i + 1) b (t + 1)

private theorem visits_le {α : Type} (test : α → Nat → Bool) (step : α → α) (finish : α → Bool)
    (f : α → Nat → Bool) (zero : ∀ s, f s 0 = finish s)
    (succ : ∀ s i, f s (i + 1) = (test s i && f (step s) i)) (s : α) (fuel : Nat) :
    ∃ t, Visits test step finish s fuel (f s fuel) t ∧ t ≤ fuel := by
  induction fuel generalizing s with
  | zero => rw [zero]; exact ⟨0, .done s, Nat.le_refl _⟩
  | succ i ih =>
    rw [succ]
    cases h : test s i with
    | false => exact ⟨1, .fail h, by omega⟩
    | true =>
      obtain ⟨t, v, le⟩ := ih (step s)
      exact ⟨t + 1, .next h v, Nat.succ_le_succ le⟩

def Scan (p : Nat → Bool) (n t : Nat) : Prop :=
  Visits (fun (_ : Unit) i => p i) id (fun _ => true) () n (allBelow p n) t

private theorem scan_le (p : Nat → Bool) (n : Nat) : ∃ t, Scan p n t ∧ t ≤ n :=
  visits_le (fun (_ : Unit) i => p i) id (fun _ => true) (fun _ => allBelow p)
    (fun _ => rfl) (fun _ _ => rfl) () n

def RowsCost (S : Shape) (L : HostLayout) (t : Nat) : Prop :=
  Visits (fun (s : Nat × Nat) _ => piece S L s.1 && accepts S L s.1 s.2)
    (fun s => (s.1 + 1, advance L s.1 s.2)) (fun s => decide (S.ext.size ≤ s.2))
    (0, 0) L.count (rows S L 0 0 L.count) t

/-- Visits by the account pass, the owner cursor, and all three possible
    flat lookups. The bound holds on malformed layouts too. -/
theorem visits (S : Shape) (L : HostLayout) :
    ∃ a p s h i, Scan (account S) S.ext.size a ∧ RowsCost S L p ∧
      Scan (miss S L (.flat .stack)) L.count s ∧ Scan (miss S L (.flat .heap)) L.count h ∧
      Scan (miss S L (.flat .input)) L.count i ∧ a + p + s + h + i ≤ S.ext.size + 4 * L.count := by
  obtain ⟨a, ha, ba⟩ := scan_le (account S) S.ext.size
  obtain ⟨p, hp, bp⟩ := visits_le
    (fun (s : Nat × Nat) _ => piece S L s.1 && accepts S L s.1 s.2)
    (fun s => (s.1 + 1, advance L s.1 s.2)) (fun s => decide (S.ext.size ≤ s.2))
    (fun s => rows S L s.1 s.2) (fun _ => rfl) (fun _ _ => rfl) (0, 0) L.count
  obtain ⟨s, hs, bs⟩ := scan_le (miss S L (.flat .stack)) L.count
  obtain ⟨h, hh, bh⟩ := scan_le (miss S L (.flat .heap)) L.count
  obtain ⟨i, hi, bi⟩ := scan_le (miss S L (.flat .input)) L.count
  exact ⟨a, p, s, h, i, ha, hp, hs, hh, hi, by omega⟩

end Linear

/-- Check the same layouts as `tableB` with a bounded number of linear passes. -/
def tableBLinear (S : Shape) (L : HostLayout) : Bool :=
  Linear.regions S && Linear.rows S L 0 0 L.count && decide (L.opened .rodata = 0) &&
  Linear.three fun rid =>
    decide (L.opened rid ≤ if (S.flat rid).writable then (S.flat rid).size else 0) &&
      (!(S.flat rid).writable || decide ((S.flat rid).size ≤ L.opened rid) || Linear.listed S L (.flat rid))

theorem tableBLinear_eq (S : Shape) (L : HostLayout) : tableBLinear S L = tableB S L := by
  simp only [tableBLinear, tableB, Linear.regions_eq, Linear.rows_eq, Linear.three_eq, Linear.listed_eq,
    Bool.and_assoc]

@[csimp] theorem tableB_eq_linear : @tableB = @tableBLinear := by
  funext S L
  exact (tableBLinear_eq S L).symm

#trjitt_verify_axioms Linear.visits
#trjitt_verify_axioms tableB_eq_linear

end Trjitt.Backend.X64HostOracle
