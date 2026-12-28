-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.RegionTableGrow
import Trjitt.Backend.RegionTableSame

/-!
# A partially materialized region table

`capacity vm` gives the readable extent from a row's guest base, as known to the
host. It is shared between readings of a table. Without it even one lazy row
of length zero could mean any number of bytes, and two compatible guests
need not agree about success of a callback.

Run the usual table check on the completed lengths. All other fields, including
the actual row starts, permission bits and host pointers, are left alone.
Thus even at zero visible length the account has a unique home. A short
writable row must also be able to trigger the *store* callback.
-/
namespace Trjitt.Backend.X64HostOracle
open Sbpf Ir Emit.MemAndCallSim

abbrev Capacity := BitVec 64 → BitVec 64

def ExtEntry.reveal (e : ExtEntry) (capacity : Capacity) : ExtEntry :=
  { e with len :=
      if (e.flags &&& 8 ≠ 0 ∧ (e.flags &&& 3 = 1 → e.flags &&& 6 ≠ 0)) ∧
        e.len.toNat < (capacity e.vmAddr).toNat then capacity e.vmAddr else e.len }

def HostLayout.reveal (L : HostLayout) (capacity : Capacity) : HostLayout :=
  { L with ext := fun k => (L.ext k).reveal capacity }

/-- The contract index for a lazy table. The physical rows in `GuestMapped.ext_at`
still carry their actual lengths. -/
structure SkewTableOk (capacity : Capacity) (L : HostLayout) (m : GuestMem) : Prop where
  logical : TableOk (L.reveal capacity) m

def skewTableB (capacity : Capacity) (S : Shape) (L : HostLayout) : Bool :=
  tableB S (L.reveal capacity)

variable {C : Capacity} {L L' : HostLayout} {m m' : GuestMem} {a : UInt64} {n k : Nat}

theorem skewTableB_sound {S : Shape} (hs : S.Of m) (h : skewTableB C S L = true) :
    SkewTableOk C L m ∧ Regions m :=
  let ⟨t, r⟩ := tableB_sound hs h
  ⟨⟨t⟩, r⟩

theorem ExtEntry.reveal_idem (e : ExtEntry) (C : Capacity) :
    (e.reveal C).reveal C = e.reveal C := by
  simp only [reveal]
  split <;> simp_all

theorem ExtEntry.len_le (e : ExtEntry) (C : Capacity) :
    e.len.toNat ≤ (e.reveal C).len.toNat := by
  simp only [reveal]
  split
  · next h => exact Nat.le_of_lt h.2
  · exact Nat.le_refl _

theorem ExtEntry.short {e : ExtEntry} (h : e.len.toNat < (e.reveal C).len.toNat) :
    e.flags &&& 8 ≠ 0 ∧ (e.flags &&& 3 = 1 → e.flags &&& 6 ≠ 0) := by
  simp only [reveal] at h
  split at h
  · next c => exact c.1
  · omega

theorem Candidate.reveal (C : Capacity) (h : Candidate L a k) : Candidate (L.reveal C) a k :=
  ⟨h.lt, h.le, h.last⟩

theorem Candidate.physical (h : Candidate (L.reveal C) a k) : Candidate L a k :=
  ⟨h.lt, h.le, h.last⟩

theorem TableOk.skew (T : TableOk L m) : SkewTableOk (fun _ => 0) L m := by
  have e : L.reveal (fun _ => 0) = L := by
    have id : ∀ e : ExtEntry, e.reveal (fun _ => 0) = e := by
      intro e
      simp [ExtEntry.reveal]
    unfold HostLayout.reveal
    rw [show (fun k => (L.ext k).reveal (fun _ => 0)) = L.ext from funext fun _ => id _]
  exact ⟨by rw [e]; exact T⟩

namespace SkewTableOk

theorem congr (T : SkewTableOk C L m) (h : SameShape m m') : SkewTableOk C L m' :=
  ⟨T.logical.congr h⟩

theorem same (T : SkewTableOk C L m) (h : SameMem m m') : SkewTableOk C L m' :=
  ⟨T.logical.same h⟩

theorem home (T : SkewTableOk C L m) (k : Nat) (hk : k < L.count) :
    (L.home k).Valid m ∧ L.home k ≠ .table ∧ L.home k ≠ .flat .rodata :=
  T.logical.home k hk

theorem piece (T : SkewTableOk C L m) (k : Nat) (hk : k < L.count) :
    Piece (regionOf m (L.home k)) (L.base (L.home k)) (L.ext k) := by
  have p := T.logical.piece k hk
  exact ⟨p.lo, Nat.le_trans (Nat.add_le_add_left ((L.ext k).len_le C) _) p.hi, p.host, p.writable_iff⟩

theorem covers (T : SkewTableOk C L m) (i : Nat) (hi : i < m.extRegions.size)
    (a : UInt64) (n : Nat) (h1 : 1 ≤ n) (h8 : n ≤ 8)
    (lo : (m.extRegions[i]!).vaddr.toNat ≤ a.toNat)
    (stop : a.toNat + n ≤ (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size) :
    ∃ k, Candidate L a k ∧ L.home k = .ext i ∧
      (a.toNat + n ≤ (L.ext k).vmAddr.toNat + (L.ext k).len.toNat ∨ (L.ext k).flags &&& 8 ≠ 0) := by
  obtain ⟨k, c, home, reach⟩ := T.logical.covers i hi a n h1 h8 lo stop
  change a.toNat + n ≤ (L.ext k).vmAddr.toNat + ((L.ext k).reveal C).len.toNat at reach
  refine ⟨k, c.physical, home, ?_⟩
  by_cases miss : a.toNat + n ≤ (L.ext k).vmAddr.toNat + (L.ext k).len.toNat
  · exact .inl miss
  right
  exact (ExtEntry.short (e := L.ext k) (C := C) (by omega)).1

instance (capacity : Capacity) : ReadableTable (SkewTableOk capacity) where
  home h := h.home
  piece h := h.piece
  mono h := h.logical.mono
  covers h := h.covers

theorem oneTable (T : SkewTableOk C L m) (T' : SkewTableOk C L' m')
    (R : Regions m) (R' : Regions m') (count : L'.count = L.count)
    (rows : ∀ k, k < L.count → L'.ext k = L.ext k)
    (flat : ∀ rid, rid ≠ .rodata → (getRegion m' rid).data.size = (getRegion m rid).data.size) :
    OneTable (L.reveal C) m (L'.reveal C) m' :=
  ⟨T.logical, T'.logical, R, R', count, fun k hk => congrArg (fun e : ExtEntry => e.reveal C) (rows k hk), flat⟩

/-- Opening all the rows is one valid layout transition. A host may instead
open just the requested chunks and return any checked layout where they hit. -/
theorem materialize (T : SkewTableOk C L m) (ok : GuestLoadOk m a n) :
    ∃ L' : HostLayout, L'.flatPtr = L.flatPtr ∧ SkewTableOk C L' m ∧ L'.LoadHit m a n ∧
      ∀ k, (L.ext k).len.toNat ≤ (L'.ext k).len.toNat := by
  refine ⟨L.reveal C, rfl, ⟨?_⟩, T.logical.loadHit ok, fun k => (L.ext k).len_le C⟩
  simpa only [HostLayout.reveal, ExtEntry.reveal_idem] using T.logical

theorem lazy_miss (T : SkewTableOk C L m) (R : Regions m)
    (ok : GuestLoadOk m a n) (miss : ¬ L.LoadHit m a n) :
    a.toNat + (n - 1) < 2 ^ 64 ∧
    (∀ rid, ¬ ((getRegion m rid).vaddr.toNat ≤ a.toNat ∧
       a.toNat - (getRegion m rid).vaddr.toNat + n ≤ (getRegion m rid).data.size)) ∧
    ∃ k, Candidate L a k ∧ ¬ a.toNat - (L.ext k).vmAddr.toNat + n ≤ (L.ext k).len.toNat ∧
      (L.ext k).flags &&& 8 ≠ 0 := by
  obtain ⟨h1, h8, flat | ⟨i, hi, lo, stop⟩⟩ := ok
  · exact absurd (.inl flat) miss
  obtain ⟨k, c, _, hit⟩ := T.covers i hi a n h1 h8 lo (by omega)
  have bad : ¬ a.toNat - (L.ext k).vmAddr.toNat + n ≤ (L.ext k).len.toNat :=
    fun h => miss (.inr ⟨k, c, h⟩)
  exact ⟨by have := R.ext_nowrap i hi; omega, fun rid h => miss (.inl ⟨rid, h⟩),
    k, c, bad, hit.resolve_left (by have := c.le; omega)⟩

/-- The search for a guest-writable access outside the open flats can
either store, request CoW, or ask the host because the entry is short.
Bit 3 by itself is insufficient for that last case. -/
theorem store_candidate (T : SkewTableOk C L m) (R : Regions m) (h1 : 1 ≤ n) (h8 : n ≤ 8)
    (ok : GuestStoreOk m a n) (closed : ¬ L.Open a n) :
    ∃ k, Candidate L a k ∧
      ((a.toNat - (L.ext k).vmAddr.toNat + n ≤ (L.ext k).len.toNat ∧
        ((L.ext k).flags &&& 3 = 1 ∨ (L.ext k).flags &&& 3 = 2)) ∨
       (¬ a.toNat - (L.ext k).vmAddr.toNat + n ≤ (L.ext k).len.toNat ∧
        (L.ext k).flags &&& 6 ≠ 0)) := by
  have key : ∃ k, Candidate L a k ∧ (regionOf m (L.home k)).writable = true ∧
      a.toNat + n ≤ (L.ext k).vmAddr.toNat + ((L.ext k).reveal C).len.toNat := by
    rcases ok with ⟨rid, hr, hw, lo, stop⟩ | ⟨i, hi, hw, lo, stop⟩
    · have lt : L.opened rid < (getRegion m rid).data.size := by
        refine Nat.lt_of_not_le fun h => closed ⟨rid, hr, ?_, ?_⟩ <;> rw [← R.flat_vaddr rid hr] <;> omega
      obtain ⟨k, c, e, h⟩ := T.logical.shut rid hr hw lt a n h1 h8 lo (by omega)
      exact ⟨k, c.physical, by change L.home k = _ at e; rw [e]; exact hw, h⟩
    · obtain ⟨k, c, e, h⟩ := T.logical.covers i hi a n h1 h8 lo (by omega)
      exact ⟨k, c.physical, by change L.home k = _ at e; rw [e]; exact hw, h⟩
  obtain ⟨k, c, hw, h⟩ := key
  have flags := (T.piece k c.lt).writable_iff.mp hw
  refine ⟨k, c, ?_⟩
  by_cases fit : a.toNat - (L.ext k).vmAddr.toNat + n ≤ (L.ext k).len.toNat
  · exact .inl ⟨fit, flags⟩
  refine .inr ⟨fit, ?_⟩
  have sl := ExtEntry.short (e := L.ext k) (C := C) (by have := c.le; omega)
  rcases flags with f | f
  · exact sl.2 f
  · generalize (L.ext k).flags = b at f ⊢
    intro h
    have eq : (b &&& 3) &&& 2 = (b &&& 6) &&& 2 := by
      rw [BitVec.and_assoc, BitVec.and_assoc]; rfl
    rw [f, h] at eq
    exact absurd eq (by decide)

instance (capacity : Capacity) : TablePolicy (SkewTableOk capacity) where
  opened h := h.logical.opened
  store h R _ _ h1 h8 ok closed := h.store_candidate R h1 h8 ok closed
  congr h s := h.congr s

/-- Account identity comes from the shared extent information, never from
the visible prefix length alone. -/
theorem accounts_unique {entry : Nat → ExtEntry → Prop} {byte : ZellicX86.Addr → BitVec 8}
    {count : BitVec 64} (one : ∀ k e e', entry k e → entry k e' → e = e')
    (h : AccountsAt (fun k e => ∃ raw, entry k raw ∧ e = raw.reveal C) byte count m (L.reveal C))
    (h' : AccountsAt (fun k e => ∃ raw, entry k raw ∧ e = raw.reveal C) byte count m' (L'.reveal C))
    (flat : ∀ rid, rid ≠ .rodata → (getRegion m' rid).data.size = (getRegion m rid).data.size) :
    m'.extRegions = m.extRegions := by
  refine AccountsAt.unique ?_ h h' flat
  rintro k _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  rw [one k x y hx hy]

end SkewTableOk

namespace LazyWitness
open GrowWitness

/-- A zero prefix followed by a four-byte run. The remaining bytes are shut. -/
def partialTable (len : BitVec 64) (flags : BitVec 32 := 10) : HostLayout :=
  { layout with ext := fun k => match k with
    | 2 => { layout.ext 2 with len, flags }
    | 3 => { layout.ext 3 with len := 4, flags := 10 }
    | _ => layout.ext k }

def cap : Capacity := fun v =>
  if v = 0x400000060 then 165 else if v = 0x4000000e0 then 37 else 0

theorem checked : skewTableB cap shape (partialTable 0) = true ∧
    skewTableB cap shape (partialTable 4) = true ∧
    skewTableB cap shape (partialTable 0 9) = false ∧
    tableB shape (partialTable 0) = false := by decide +kernel

theorem starts_shut : SkewTableOk cap (partialTable 0) mem ∧
    GuestLoadOk mem 0x400000060 4 ∧ ¬ (partialTable 0).LoadHit mem 0x400000060 4 := by
  refine ⟨(skewTableB_sound shape_of checked.1).1,
    ⟨by decide, by decide, .inr ⟨0, by decide, by decide, ?_⟩⟩, ?_⟩
  · simp [mem, zeroByteArray_size]
  · rintro (⟨rid, lo, hi⟩ | ⟨k, c, hit⟩)
    · cases rid <;> simp [mem, getRegion, zeroByteArray_size] at lo hi
    · have ck : Candidate (partialTable 0) 0x400000060 2 := by
        refine ⟨by decide, by decide, ?_⟩
        intro j hj hj'
        change j < 6 at hj'
        have : j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases this with rfl | rfl | rfl <;> decide
      have := c.unique ck
      subst k
      exact absurd hit (by decide)

end LazyWitness
#trjitt_verify_axioms skewTableB_sound
#trjitt_verify_axioms SkewTableOk.materialize
#trjitt_verify_axioms SkewTableOk.store_candidate
#trjitt_verify_axioms SkewTableOk.accounts_unique
#trjitt_verify_axioms LazyWitness.starts_shut
end Trjitt.Backend.X64HostOracle
