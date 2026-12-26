-- SPDX-License-Identifier: Apache-2.0
import Trjitt.AxiomGate
import Trjitt.Backend.RegionTableCheck

/-!
# An account that gets longer or shorter during a run

`tableB_sound` is about one table and the guest that it shows. When a system call changes the length of an account, both change: the account in guest
memory (`GuestMem.growExt`), where it ends (`Shape.growExt`), and the entries that show it (`HostLayout.growExt`). `canGrowExtB` decides from numbers
alone whether the account may have the new length: it is writable, and it reaches neither the next account nor a flat region. If it says yes, a table that
passed the check passes it again (`canGrowExtB_tableB`), and so serves the guest after the change (`canGrowExtB_layout_valid`).

Solana leaves `maxPermittedDataIncrease` bytes free behind each account. The bound is on the length at the start of the instruction, so it is not a
condition on one step: `canGrowExtB_upto` and `canGrowExtB_growExt` reduce every later change to one check of the longest length allowed.

The bytes that a growth adds are a parameter (`tail`). The semantics of the guest has no growth by a plain store, so these theorems are about a host that
changes the length in a callback.
-/

namespace Trjitt.Backend.X64HostOracle

open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim
open ZellicX86 (Addr)

/-- `MAX_PERMITTED_DATA_INCREASE`: how many bytes an account may gain during one instruction. -/
def maxPermittedDataIncrease : Nat := 10240

/-! ## The change -/

/-- Account `i` has `n` bytes: the first ones are the old ones, and `tail` is what a growth adds. -/
def _root_.Trjitt.Sbpf.GuestMem.growExt (m : GuestMem) (i n : Nat) (tail : ByteArray) : GuestMem :=
  { m with extRegions := m.extRegions.setIfInBounds i { m.extRegions[i]! with data := (m.extRegions[i]!).data.extract 0 n ++ tail } }

def Shape.growExt (S : Shape) (i n : Nat) : Shape :=
  { S with ext := S.ext.setIfInBounds i { S.ext[i]! with size := n } }

/-- Where the entry after `k` starts. -/
def HostLayout.next (L : HostLayout) (k : Nat) : Nat := if k + 1 < L.count then (L.ext (k + 1)).vmAddr.toNat else 2 ^ 64

/-- The new end of an entry that ended at `stop`, in an account that ended at `old` and now ends at `new`. An entry that showed the end of the account
    follows it, but if another entry starts at `next`, only as far as an access of 8 bytes that starts before `next` can reach. Any other entry is at
    most cut. -/
def growEnd (old new next stop : Nat) : Nat := if stop = old then min new (max stop (next + 7)) else min stop new

/-- The table after the change: only the lengths of the entries of account `i` are new. -/
def HostLayout.growExt (L : HostLayout) (S : Shape) (i n : Nat) : HostLayout :=
  { L with ext := fun k =>
      if L.home k = .ext i then
        { L.ext k with len := BitVec.ofNat 64 (growEnd (S.ext[i]!).stop ((S.ext[i]!).vaddr + n) (L.next k) ((L.ext k).vmAddr.toNat + (L.ext k).len.toNat) -
            (L.ext k).vmAddr.toNat) }
      else L.ext k }

/-! ## The guard -/

/-- Entry `k` can stay when account `i` has `n` bytes: it belongs to another region, or it starts inside of the account, or the account is empty then and
    `k` is its only entry. -/
def growRowB (S : Shape) (L : HostLayout) (i n k : Nat) : Bool :=
  !decide (L.home k = .ext i) || decide ((L.ext k).vmAddr.toNat < (S.ext[i]!).vaddr + n) ||
    (n == 0 && (L.ext k).vmAddr.toNat == (S.ext[i]!).vaddr &&
      stores.all (fun rid => (L.ext k).vmAddr.toNat != (flatBase rid).toNat || (S.flat rid).size == 0) &&
      every L.count fun j => j == k || !decide (L.home j = .ext i))

/-- **May account `i` have `n` bytes?** -/
def canGrowExtB (S : Shape) (L : HostLayout) (i n : Nat) : Bool :=
  decide (i < S.ext.size) && (S.ext[i]!).writable && decide (n < 2 ^ 64) && decide ((S.ext[i]!).vaddr + n ≤ 2 ^ 64) &&
  every S.ext.size (fun j => decide (j ≤ i) || decide ((S.ext[i]!).vaddr + n ≤ (S.ext[j]!).vaddr)) &&
  [MemRegionId.rodata, .stack, .heap, .input].all (fun rid =>
    decide ((S.ext[i]!).vaddr + n ≤ (S.flat rid).vaddr) || decide ((S.flat rid).stop ≤ (S.ext[i]!).vaddr)) &&
  every L.count (growRowB S L i n)

section
variable {S : Shape} {L : HostLayout} {m : GuestMem} {i n : Nat}

theorem growRowB_iff {k : Nat} : growRowB S L i n k = true ↔ (L.home k = .ext i → (L.ext k).vmAddr.toNat < (S.ext[i]!).vaddr + n ∨
    (n = 0 ∧ (L.ext k).vmAddr.toNat = (S.ext[i]!).vaddr ∧ (∀ rid ∈ stores, (L.ext k).vmAddr.toNat ≠ (flatBase rid).toNat ∨ (S.flat rid).size = 0) ∧
      ∀ j, j < L.count → L.home j = .ext i → j = k)) := by
  unfold growRowB
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, List.all_eq_true,
    every_iff, and_assoc]
  by_cases h : L.home k = .ext i
  · simp only [h, not_true_eq_false, false_or, forall_const]
    refine or_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun _ => ?_))))
    rw [← Decidable.or_iff_not_imp_right.trans (imp_congr Decidable.not_not Iff.rfl)]
  · simp only [h, not_false_eq_true, true_or, false_imp_iff]

/-- What the guard says. -/
structure CanGrow (S : Shape) (L : HostLayout) (i n : Nat) : Prop where
  valid    : i < S.ext.size
  writable : (S.ext[i]!).writable = true
  word     : n < 2 ^ 64
  nowrap   : (S.ext[i]!).vaddr + n ≤ 2 ^ 64
  behind   : ∀ j, j < S.ext.size → i < j → (S.ext[i]!).vaddr + n ≤ (S.ext[j]!).vaddr
  flat     : ∀ rid, (S.ext[i]!).vaddr + n ≤ (S.flat rid).vaddr ∨ (S.flat rid).stop ≤ (S.ext[i]!).vaddr
  row      : ∀ k, k < L.count → growRowB S L i n k = true

theorem canGrowExtB_iff : canGrowExtB S L i n = true ↔ CanGrow S L i n := by
  unfold canGrowExtB
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, every_iff, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    exact ⟨h1, h2, h3, h4, fun j hj hij => (h5 j hj).resolve_left (by omega), fun rid => h6 rid (by cases rid <;> simp), h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun j hj => (Nat.lt_or_ge i j).symm.imp id (h5 j hj)⟩, fun rid _ => h6 rid⟩, h7⟩

/-! ## What the change leaves alone -/

theorem getElem!_put {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α) (j : Nat) :
    (a.setIfInBounds i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  simp only [getElem!_def, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h' : i < a.size <;> simp [h']
  · simp [h]

theorem Shape.growExt_size : (S.growExt i n).ext.size = S.ext.size := Array.size_setIfInBounds

theorem Shape.growExt_ne {j : Nat} (h : j ≠ i) : (S.growExt i n).ext[j]! = S.ext[j]! := by
  unfold Shape.growExt
  rw [getElem!_put, ite_eq_right (fun x => h x.1.symm)]

theorem Shape.growExt_self (h : i < S.ext.size) : (S.growExt i n).ext[i]! = { S.ext[i]! with size := n } := by
  unfold Shape.growExt
  rw [getElem!_put, ite_eq_left ⟨rfl, h⟩]

/-- Addresses and access rights stay. -/
theorem Shape.growExt_place (j : Nat) :
    ((S.growExt i n).ext[j]!).vaddr = (S.ext[j]!).vaddr ∧ ((S.growExt i n).ext[j]!).writable = (S.ext[j]!).writable := by
  unfold Shape.growExt
  rw [getElem!_put]
  split
  · next h => rw [h.1]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem Shape.growExt_region {o : Owner} (h : o ≠ .ext i) : (S.growExt i n).region o = S.region o := by
  cases o with
  | flat rid => rfl
  | table => rfl
  | ext j => exact Shape.growExt_ne fun x => h (by rw [x])

/-- An entry stays where it is, in the guest and in the host, and keeps its access right. -/
theorem HostLayout.growExt_place (k : Nat) : ((L.growExt S i n).ext k).vmAddr = (L.ext k).vmAddr ∧
    ((L.growExt S i n).ext k).hostPtr = (L.ext k).hostPtr ∧ ((L.growExt S i n).ext k).flags = (L.ext k).flags := by
  unfold HostLayout.growExt
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem HostLayout.growExt_other {k : Nat} (h : L.home k ≠ .ext i) : (L.growExt S i n).ext k = L.ext k := ite_eq_right h

theorem growExt_getRegion (tail : ByteArray) (rid : MemRegionId) : getRegion (m.growExt i n tail) rid = getRegion m rid := by cases rid <;> rfl

theorem growExt_count (tail : ByteArray) : (m.growExt i n tail).extRegions.size = m.extRegions.size := Array.size_setIfInBounds

theorem growExt_ne (tail : ByteArray) {j : Nat} (h : j ≠ i) : (m.growExt i n tail).extRegions[j]! = m.extRegions[j]! := by
  unfold GuestMem.growExt
  rw [getElem!_put, ite_eq_right (fun x => h x.1.symm)]

theorem growExt_self (tail : ByteArray) (h : i < m.extRegions.size) :
    (m.growExt i n tail).extRegions[i]! = { m.extRegions[i]! with data := (m.extRegions[i]!).data.extract 0 n ++ tail } := by
  unfold GuestMem.growExt
  rw [getElem!_put, ite_eq_left ⟨rfl, h⟩]

/-- The account has the length that was asked for. -/
theorem growExt_length {tail : ByteArray} (h : i < m.extRegions.size) (hLen : tail.size = n - (m.extRegions[i]!).data.size) :
    ((m.growExt i n tail).extRegions[i]!).data.size = n := by
  rw [growExt_self tail h]
  show ((m.extRegions[i]!).data.extract 0 n ++ tail).size = n
  rw [ByteArray.size_append, ByteArray.size_extract, hLen]
  omega

/-- The bytes that the account had before and has after are the same. -/
theorem growExt_prefix (tail : ByteArray) (h : i < m.extRegions.size) {b : Nat} (hb : b < (m.extRegions[i]!).data.size) (hn : b < n) :
    ((m.growExt i n tail).extRegions[i]!).data[b]? = (m.extRegions[i]!).data[b]? := by
  rw [growExt_self tail h]
  show ((m.extRegions[i]!).data.extract 0 n ++ tail)[b]? = _
  have hs : b < ((m.extRegions[i]!).data.extract 0 n).size := by rw [ByteArray.size_extract]; omega
  rw [getElem?_pos _ b (by rw [ByteArray.size_append]; omega), getElem?_pos _ b hb, ByteArray.getElem_append_left hs, ByteArray.getElem_extract]
  simp

/-- The bytes behind them are those of `tail`. -/
theorem growExt_tail (tail : ByteArray) (h : i < m.extRegions.size) (hn : (m.extRegions[i]!).data.size ≤ n) {b : Nat} (hb : b < tail.size) :
    ((m.growExt i n tail).extRegions[i]!).data[(m.extRegions[i]!).data.size + b]? = tail[b]? := by
  rw [growExt_self tail h]
  show ((m.extRegions[i]!).data.extract 0 n ++ tail)[_]? = _
  have hs : ((m.extRegions[i]!).data.extract 0 n).size = (m.extRegions[i]!).data.size := by rw [ByteArray.size_extract]; omega
  rw [getElem?_pos _ _ (by rw [ByteArray.size_append, hs]; omega), getElem?_pos _ b hb, ByteArray.getElem_append_right (by omega)]
  simp [hs]

/-! ## The check passes again -/

/-- **`S` still says where the regions are.** -/
theorem canGrowExtB_shape_of {tail : ByteArray} (h : S.Of m) (hc : canGrowExtB S L i n = true) (hLen : tail.size = n - (m.extRegions[i]!).data.size) :
    (S.growExt i n).Of (m.growExt i n tail) := by
  have hi : i < m.extRegions.size := by rw [← h.count]; exact (canGrowExtB_iff.mp hc).valid
  refine ⟨fun rid => by rw [growExt_getRegion]; exact h.flat rid, by rw [Shape.growExt_size, growExt_count]; exact h.count, fun j hj => ?_⟩
  rw [growExt_count] at hj
  by_cases e : j = i
  · subst e
    have hl := growExt_length hi hLen
    rw [Shape.growExt_self (by rw [h.count]; exact hi), h.ext j hi]
    unfold Extent.of
    rw [hl, growExt_self tail hi]
  · rw [Shape.growExt_ne e, growExt_ne tail e]
    exact h.ext j hj

theorem growExt_regionsB (hc : CanGrow S L i n) (h : S.regionsB = true) : (S.growExt i n).regionsB = true := by
  unfold Shape.regionsB at h ⊢
  rw [Bool.and_eq_true, every_iff] at h ⊢
  refine ⟨h.1, fun j hj => ?_⟩
  rw [Shape.growExt_size] at hj
  have hj' := h.2 j hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, every_iff, List.all_eq_true] at hj' ⊢
  obtain ⟨⟨a1, a2⟩, a3⟩ := hj'
  by_cases e : j = i
  · subst e
    rw [Shape.growExt_self hc.valid]
    exact ⟨⟨hc.nowrap, fun k hk => by rw [Shape.growExt_ne (by omega)]; exact a2 k hk⟩, fun rid _ => hc.flat rid⟩
  · rw [Shape.growExt_ne e]
    refine ⟨⟨a1, fun k hk => ?_⟩, a3⟩
    by_cases e' : k = i
    · subst e'
      rw [Shape.growExt_self hc.valid]
      exact hc.behind j hj hk
    · rw [Shape.growExt_ne e']; exact a2 k hk

/-- An entry of another region passes as before. -/
theorem growExt_entryB_other {k : Nat} (hk : L.home k ≠ .ext i) : entryB (S.growExt i n) (L.growExt S i n) k = entryB S L k := by
  have hv : ∀ j, ((L.growExt S i n).ext j).vmAddr = (L.ext j).vmAddr := fun j => (HostLayout.growExt_place j).1
  have hb : ∀ o, (L.growExt S i n).base o = L.base o := fun o => by cases o <;> rfl
  unfold entryB
  simp only [show (L.growExt S i n).home = L.home from rfl, show (L.growExt S i n).count = L.count from rfl, show (S.growExt i n).flat = S.flat from rfl,
    HostLayout.growExt_other hk, hv, hb, Shape.growExt_region hk, Shape.growExt_size]

/-- An entry of the account passes with its new length. -/
theorem growExt_entryB_self (hc : CanGrow S L i n) {k : Nat} (hk : k < L.count) (e : L.home k = .ext i) (h : entryB S L k = true) :
    entryB (S.growExt i n) (L.growExt S i n) k = true := by
  have hv : ∀ j, ((L.growExt S i n).ext j).vmAddr = (L.ext j).vmAddr := fun j => (HostLayout.growExt_place j).1
  have hb : ∀ o, (L.growExt S i n).base o = L.base o := fun o => by cases o <;> rfl
  have hl : ((L.growExt S i n).ext k).len = BitVec.ofNat 64 (growEnd (S.ext[i]!).stop ((S.ext[i]!).vaddr + n) (L.next k)
      ((L.ext k).vmAddr.toNat + (L.ext k).len.toNat) - (L.ext k).vmAddr.toNat) := by
    unfold HostLayout.growExt; dsimp only; rw [ite_eq_left e]
  have row := growRowB_iff.mp (hc.row k hk) e
  have nowrap := hc.nowrap
  have hn := hc.word
  unfold entryB at h ⊢
  simp only [show (L.growExt S i n).home = L.home from rfl, show (L.growExt S i n).count = L.count from rfl, show (S.growExt i n).flat = S.flat from rfl,
    hv, hb, (HostLayout.growExt_place k).2.1, (HostLayout.growExt_place k).2.2, Shape.growExt_size, e, Shape.region, Shape.growExt_self hc.valid,
    hl, show (if k + 1 < L.count then (L.ext (k + 1)).vmAddr.toNat else 2 ^ 64) = L.next k from rfl] at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, every_iff, List.all_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
  simp only [Extent.stop] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := h
  -- the new length fits a word
  have fits : (BitVec.ofNat 64 (growEnd ((S.ext[i]!).vaddr + (S.ext[i]!).size) ((S.ext[i]!).vaddr + n) (L.next k)
      ((L.ext k).vmAddr.toNat + (L.ext k).len.toNat) - (L.ext k).vmAddr.toNat)).toNat =
      growEnd ((S.ext[i]!).vaddr + (S.ext[i]!).size) ((S.ext[i]!).vaddr + n) (L.next k) ((L.ext k).vmAddr.toNat + (L.ext k).len.toNat) -
        (L.ext k).vmAddr.toNat := by
    rw [BitVec.toNat_ofNat]
    refine Nat.mod_eq_of_lt ?_
    unfold growEnd
    split <;> omega
  rw [fits]
  have ends : (L.ext k).vmAddr.toNat ≤ growEnd ((S.ext[i]!).vaddr + (S.ext[i]!).size) ((S.ext[i]!).vaddr + n) (L.next k)
      ((L.ext k).vmAddr.toNat + (L.ext k).len.toNat) := by
    unfold growEnd
    split <;> omega
  refine ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, ?_⟩, c4⟩, c5⟩, c6⟩, ?_⟩, ?_⟩, ?_⟩
  · unfold growEnd at ends ⊢
    split at ends <;> split <;> omega
  · refine c7.imp_right fun c7 => ?_
    unfold growEnd at ends ⊢
    split at ends <;> split <;> omega
  · rcases row with row | ⟨r1, -, r3, -⟩
    · left
      unfold growEnd at ends ⊢
      split at ends <;> split <;> omega
    · exact .inr ⟨r1, r3⟩
  · intro j hj
    have c9 := c9 j hj
    cases ej : L.home j with
    | flat rid => rfl
    | table => rfl
    | ext i' =>
      rw [ej] at c9
      dsimp only at c9 ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at c9 ⊢
      refine c9.imp_right fun ⟨x, _⟩ => ⟨x, fun z => ?_⟩
      subst x
      rcases row with row | ⟨-, -, -, r4⟩
      · omega
      · exact absurd (r4 j (by omega) ej) (by omega)

/-- **A table that passes the check passes it with the new length.** -/
theorem canGrowExtB_tableB (h : tableB S L = true) (hc : canGrowExtB S L i n = true) : tableB (S.growExt i n) (L.growExt S i n) = true := by
  have c := canGrowExtB_iff.mp hc
  have hl : ∀ o, listedB (S.growExt i n) (L.growExt S i n) o = listedB S L o := fun o => by
    have hr : ((S.growExt i n).region o).vaddr = (S.region o).vaddr := by
      cases o with
      | flat rid => rfl
      | table => rfl
      | ext j => exact (Shape.growExt_place j).1
    unfold listedB
    simp only [show (L.growExt S i n).home = L.home from rfl, show (L.growExt S i n).count = L.count from rfl, (HostLayout.growExt_place _).1, hr]
  unfold tableB at h ⊢
  simp only [show (L.growExt S i n).count = L.count from rfl, show (S.growExt i n).flat = S.flat from rfl,
    show (L.growExt S i n).opened = L.opened from rfl, hl, Shape.growExt_size] at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := h
  refine ⟨⟨⟨⟨growExt_regionsB c c1, every_iff.mpr fun k hk => ?_⟩, c3⟩, c4⟩, c5⟩
  have old := every_iff.mp c2 k hk
  by_cases e : L.home k = .ext i
  · exact growExt_entryB_self c hk e old
  · rw [growExt_entryB_other e]; exact old

/-! ## Many changes during one instruction -/

/-- Growing an account does not change how long it may become. -/
theorem canGrowExtB_growExt (c : Nat) : canGrowExtB (S.growExt i n) (L.growExt S i n) i c = canGrowExtB S L i c := by
  unfold canGrowExtB growRowB
  simp only [Shape.growExt_size, (Shape.growExt_place _).1, (Shape.growExt_place _).2, (HostLayout.growExt_place _).1,
    show (L.growExt S i n).home = L.home from rfl, show (L.growExt S i n).count = L.count from rfl, show (S.growExt i n).flat = S.flat from rfl]

/-- **If an account may have `cap` bytes, it may have any length from the present one up to `cap`.** With `cap` the length at the start of the
    instruction and `maxPermittedDataIncrease`, one check answers for every growth of the instruction (`canGrowExtB_growExt`). -/
theorem canGrowExtB_upto {cap : Nat} (h : tableB S L = true) (hc : canGrowExtB S L i cap = true) (h0 : 0 < n) (hs : (S.ext[i]!).size ≤ n)
    (hn : n ≤ cap) : canGrowExtB S L i n = true := by
  have c := canGrowExtB_iff.mp hc
  refine canGrowExtB_iff.mpr ⟨c.valid, c.writable, Nat.lt_of_le_of_lt hn c.word, by have := c.nowrap; omega,
    fun j hj hij => by have := c.behind j hj hij; omega, fun rid => (c.flat rid).imp_left fun _ => by omega, fun k hk => growRowB_iff.mpr fun e => .inl ?_⟩
  unfold tableB at h
  simp only [Bool.and_eq_true] at h
  have old := every_iff.mp h.1.1.1.2 k hk
  unfold entryB at old
  simp only [e, Shape.region, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at old
  simp only [Extent.stop] at old
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, c3⟩, -⟩, -⟩, -⟩, -⟩, c8⟩ := old.1
  rcases c8 with c8 | c8
  · omega
  · have := c8.1; omega

/-- One growth of an instruction, ready for the next one: the table passes, and the longest length allowed is still allowed. -/
theorem canGrowExtB_step {cap : Nat} (h : tableB S L = true) (hc : canGrowExtB S L i cap = true) (h0 : 0 < n) (hs : (S.ext[i]!).size ≤ n) (hn : n ≤ cap) :
    tableB (S.growExt i n) (L.growExt S i n) = true ∧ canGrowExtB (S.growExt i n) (L.growExt S i n) i cap = true :=
  ⟨canGrowExtB_tableB h (canGrowExtB_upto h hc h0 hs hn), by rw [canGrowExtB_growExt]; exact hc⟩

/-! ## The guest after the change -/

/-- What stays as it was in guest memory. -/
structure GrowFrame (m m' : GuestMem) (i n : Nat) : Prop where
  flat   : ∀ rid, getRegion m' rid = getRegion m rid
  count  : m'.extRegions.size = m.extRegions.size
  other  : ∀ j, j ≠ i → m'.extRegions[j]! = m.extRegions[j]!
  place  : (m'.extRegions[i]!).vaddr = (m.extRegions[i]!).vaddr ∧ (m'.extRegions[i]!).writable = (m.extRegions[i]!).writable
  length : (m'.extRegions[i]!).data.size = n
  bytes  : ∀ b, b < (m.extRegions[i]!).data.size → b < n → (m'.extRegions[i]!).data[b]? = (m.extRegions[i]!).data[b]?

/-- **The table serves the guest after the change**, and nothing but the length of account `i` and the bytes behind its old end is new. -/
theorem canGrowExtB_layout_valid {tail : ByteArray} (h : S.Of m) (ht : tableB S L = true) (hc : canGrowExtB S L i n = true)
    (hLen : tail.size = n - (m.extRegions[i]!).data.size) :
    (TableOk (L.growExt S i n) (m.growExt i n tail) ∧ Regions (m.growExt i n tail)) ∧ GrowFrame m (m.growExt i n tail) i n := by
  have hi : i < m.extRegions.size := by rw [← h.count]; exact (canGrowExtB_iff.mp hc).valid
  exact ⟨tableB_sound (canGrowExtB_shape_of h hc hLen) (canGrowExtB_tableB ht hc), growExt_getRegion tail, growExt_count tail, fun _ => growExt_ne tail,
    by rw [growExt_self tail hi]; exact ⟨rfl, rfl⟩, growExt_length hi hLen, fun _ => growExt_prefix tail hi⟩

/-- The host has to have the room: if the new span of the account meets no other one, all spans are apart after the change. -/
theorem growExt_apart {tail : ByteArray} (A : Apart L m) (hi : i < m.extRegions.size) (hLen : tail.size = n - (m.extRegions[i]!).data.size)
    (room : ∀ o, o.Valid m → o ≠ .ext i → (⟨L.acct i, n⟩ : HostSpan).disjoint (span L m o)) : Apart (L.growExt S i n) (m.growExt i n tail) := by
  have hv : ∀ o : Owner, o.Valid (m.growExt i n tail) → o.Valid m := fun o ho => by
    cases o with
    | flat rid => trivial
    | table => trivial
    | ext j => have ho : j < _ := ho; rw [growExt_count] at ho; exact ho
  have self : span (L.growExt S i n) (m.growExt i n tail) (.ext i) = ⟨L.acct i, n⟩ := by
    show (⟨L.acct i, _⟩ : HostSpan) = _
    rw [growExt_length hi hLen]
  have other : ∀ o, o ≠ .ext i → span (L.growExt S i n) (m.growExt i n tail) o = span L m o := fun o ho => by
    cases o with
    | flat rid => show (⟨L.flatPtr rid, _⟩ : HostSpan) = _; rw [growExt_getRegion]; rfl
    | table => rfl
    | ext j => show (⟨L.acct j, _⟩ : HostSpan) = _; rw [growExt_ne tail fun x => ho (by rw [x])]; rfl
  intro o o' h h' hne
  by_cases e : o = .ext i
  · subst e
    rw [self, other o' (Ne.symm hne)]
    exact room o' (hv _ h') (Ne.symm hne)
  · by_cases e' : o' = .ext i
    · subst e'
      rw [self, other o e]
      exact (room o (hv _ h) e).symm
    · rw [other o e, other o' e']
      exact A o o' (hv _ h) (hv _ h') hne

end

/-! ## An input with two accounts

The first account is an SPL token account (165 bytes) that the program owns, at offset 96 of the input. It is shown in two pieces: the program wrote to the
first 128 bytes already, a store to the rest asks the host. Behind its 10240 free bytes come the header of the second account and its data, a mint that
may only be read. Stack and heap are open in part. -/

namespace GrowWitness

def shape : Shape where
  flat
    | .rodata => ⟨0, 4096, false⟩
    | .stack => ⟨0x200000000, 0x40000, true⟩
    | .heap => ⟨0x300000000, 0x8000, true⟩
    | .input => ⟨0x400000000, 96, true⟩
  ext := #[⟨0x400000060, 165, true⟩, ⟨0x400002908, 96, true⟩, ⟨0x400002968, 82, false⟩]

def layout : HostLayout where
  flatPtr
    | .rodata => 0x7f0000000000#64
    | .stack => 0x7f0000100000#64
    | .heap => 0x7f0000200000#64
    | .input => 0x7f0000300000#64
  opened
    | .rodata => 0
    | .stack => 4096
    | .heap => 0
    | .input => 96
  acct i := 0x7f0000400000#64 + BitVec.ofNat 64 (i * 0x100000)
  extPtr := 0x7f0000800000#64
  count := 6
  ext
    | 0 => ⟨0x200000000#64, 0x40000#64, 0x7f0000100000#64, 2#32⟩
    | 1 => ⟨0x300000000#64, 0x8000#64, 0x7f0000200000#64, 2#32⟩
    | 2 => ⟨0x400000060#64, 135#64, 0x7f0000400000#64, 1#32⟩
    | 3 => ⟨0x4000000e0#64, 37#64, 0x7f0000400080#64, 6#32⟩
    | 4 => ⟨0x400002908#64, 96#64, 0x7f0000500000#64, 1#32⟩
    | _ => ⟨0x400002968#64, 82#64, 0x7f0000600000#64, 0#32⟩
  home
    | 0 => .flat .stack
    | 1 => .flat .heap
    | 2 => .ext 0
    | 3 => .ext 0
    | 4 => .ext 1
    | _ => .ext 2

def mem : GuestMem where
  rodata := ⟨0, zeroByteArray 4096, false⟩
  stack := ⟨0x200000000, zeroByteArray 0x40000, true⟩
  heap := ⟨0x300000000, zeroByteArray 0x8000, true⟩
  input := ⟨0x400000000, zeroByteArray 96, true⟩
  extRegions := #[⟨0x400000060, zeroByteArray 165, true⟩, ⟨0x400002908, zeroByteArray 96, true⟩, ⟨0x400002968, zeroByteArray 82, false⟩]

/-- A region of zeros, without unfolding them. -/
theorem of_zero (v : UInt64) (n : Nat) (w : Bool) : Extent.of ⟨v, zeroByteArray n, w⟩ = ⟨v.toNat, n, w⟩ := by
  unfold Extent.of; rw [zeroByteArray_size]

theorem of_size (g : MemRegion) : (Extent.of g).size = g.data.size := rfl

theorem shape_of : shape.Of mem where
  flat rid := by
    cases rid with
    | rodata => exact (of_zero 0 4096 false).symm
    | stack => exact (of_zero 0x200000000 0x40000 true).symm
    | heap => exact (of_zero 0x300000000 0x8000 true).symm
    | input => exact (of_zero 0x400000000 96 true).symm
  count := rfl
  ext i hi := by
    match i, hi with
    | 0, _ => exact (of_zero 0x400000060 165 true).symm
    | 1, _ => exact (of_zero 0x400002908 96 true).symm
    | 2, _ => exact (of_zero 0x400002968 82 false).symm
    | i + 3, hi => exact absurd (show i + 3 < 3 from hi) (by omega)

theorem length : (mem.extRegions[0]!).data.size = 165 := by
  rw [← of_size, ← shape_of.ext 0 (show 0 < 3 by omega)]
  rfl

theorem table : tableB shape layout = true := by decide +kernel

/-- The longest growth that Solana permits. -/
theorem grows : canGrowExtB shape layout 0 (165 + maxPermittedDataIncrease) = true := by decide +kernel

/-- The guard is not always true: 3 bytes of padding later the next region starts; the last region may not be written; and a cut below the second
    piece leaves an entry outside of the account. -/
theorem refuses : canGrowExtB shape layout 0 (165 + maxPermittedDataIncrease + 4) = false ∧ canGrowExtB shape layout 2 83 = false ∧
    canGrowExtB shape layout 0 128 = false := by decide +kernel

/-- What the growth does to the two entries of the account: the first stays, the second follows the end. -/
theorem entries : (((layout.growExt shape 0 (165 + maxPermittedDataIncrease)).ext 2).len = 135#64) ∧
    ((layout.growExt shape 0 (165 + maxPermittedDataIncrease)).ext 3).len = 10277#64 := by decide +kernel

end GrowWitness

/-- **The premises hold together**: a guest with three accounts, a table that passes, an account in two pieces that may gain all of the
    `maxPermittedDataIncrease` bytes, and the table serves the guest afterwards. -/
theorem canGrowExtB_witness : ∃ (S : Shape) (L : HostLayout) (m : GuestMem), S.Of m ∧ m.extRegions.size = 3 ∧ tableB S L = true ∧
    (∃ j k, j < k ∧ k < L.count ∧ L.home j = .ext 0 ∧ L.home k = .ext 0) ∧
    canGrowExtB S L 0 ((m.extRegions[0]!).data.size + maxPermittedDataIncrease) = true ∧
    TableOk (L.growExt S 0 ((m.extRegions[0]!).data.size + maxPermittedDataIncrease))
      (m.growExt 0 ((m.extRegions[0]!).data.size + maxPermittedDataIncrease) (zeroByteArray maxPermittedDataIncrease)) := by
  have e := GrowWitness.length
  refine ⟨GrowWitness.shape, GrowWitness.layout, GrowWitness.mem, GrowWitness.shape_of, rfl, GrowWitness.table,
    ⟨2, 3, by decide, by decide, rfl, rfl⟩, by rw [e]; exact GrowWitness.grows, ?_⟩
  rw [e]
  exact (canGrowExtB_layout_valid GrowWitness.shape_of GrowWitness.table GrowWitness.grows (by rw [e, zeroByteArray_size, Nat.add_sub_cancel_left])).1.1

#trjitt_verify_axioms canGrowExtB_iff
#trjitt_verify_axioms growExt_tail
#trjitt_verify_axioms canGrowExtB_shape_of
#trjitt_verify_axioms canGrowExtB_tableB
#trjitt_verify_axioms canGrowExtB_growExt
#trjitt_verify_axioms canGrowExtB_upto
#trjitt_verify_axioms canGrowExtB_step
#trjitt_verify_axioms canGrowExtB_layout_valid
#trjitt_verify_axioms growExt_apart
#trjitt_verify_axioms GrowWitness.refuses
#trjitt_verify_axioms GrowWitness.entries
#trjitt_verify_axioms canGrowExtB_witness

end Trjitt.Backend.X64HostOracle
