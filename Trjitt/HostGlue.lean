import Trjitt.OverlapRegionLookup
import Trjitt.Backend.TxPlacement

/-!
# The region tables that our hosts build

A host lists regions in address order (`Item`). Each is shown in pieces (`split`): runs of chunks that the program may write
at once, and entries that ask the host before a store. An account that is not tracked has all chunks marked or none.
`shows` is the table, and `shows_table` says that it serves the guest (`TableOk`), whatever the marks are.

`emberdancer` is what `trjitt_refresh_all_regions` and `trjitt_publish_regions` list, `agave` what `fill_regions` of the Agave adapters
lists. `host_table` proves service for a table with the specified count, entries and opening conditions.
-/

namespace Trjitt.HostGlue

open Trjitt.Sbpf Trjitt.Backend Trjitt.Backend.X64HostOracle Trjitt.OverlapRegionLookup
open Trjitt.Emit.MemAndCallSim

/-- A region that the host lists. The first `cnt` chunks of `chunk` bytes have marks: a marked chunk is the program's to write without asking. -/
structure Item where
  home     : Owner
  chunk    : Nat
  cnt      : Nat
  marked   : Nat → Bool
  /-- A store past the end asks the host, which may make the account longer. -/
  growable : Bool

/-- The region as `OverlapRegionLookup` has it. -/
def Item.account (A : Item) (Q : TxPlaces) (m : GuestMem) : Account where
  base     := (regionOf m A.home).vaddr.toBitVec
  host     := Q.base A.home
  len      := BitVec.ofNat 64 (regionOf m A.home).data.size
  chunk    := A.chunk
  cnt      := A.cnt
  marked   := A.marked
  writable := (regionOf m A.home).writable
  growable := A.growable

/-- An entry of the table: a piece of a region. -/
def Item.show_ (A : Item) (m : GuestMem) (p : Piece) : Show :=
  ⟨A.home, p.lo, p.hi - p.lo,
    if p.direct then (if p.hi = (BitVec.ofNat 64 (regionOf m A.home).data.size).toNat && A.growable then 5#32 else 1#32)
    else if (regionOf m A.home).writable then 2#32 else 0#32⟩

/-- The pieces of all regions, in address order. They do not depend on where the host keeps the bytes. -/
def pieces (items : List Item) (m : GuestMem) : List (Item × Piece) :=
  items.flatMap fun A => (A.account ⟨fun _ => 0, fun _ => 0, 0, fun _ => 0, 0, fun _ => ⟨.table, 0, 0, 0⟩⟩ m).pieces.map fun p => (A, p)

/-- **The table.** -/
def shows (items : List Item) (m : GuestMem) : List Show := (pieces items m).map fun q => q.1.show_ m q.2

/-- What a host's list satisfies: it lists stack, heap or input only if they have bytes, and every account, in address order; marks are only
    on what may be written, and they cover the region. -/
structure Lists (items : List Item) (m : GuestMem) : Prop where
  home    : ∀ A ∈ items, A.home.Valid m ∧ A.home ≠ .table ∧ A.home ≠ .flat .rodata
  size    : ∀ A ∈ items, (regionOf m A.home).data.size < 2 ^ 64
  filled  : ∀ A ∈ items, 0 < (regionOf m A.home).data.size ∨ ∃ i, A.home = .ext i
  chunk   : ∀ A ∈ items, 8 ≤ A.chunk ∧ (regionOf m A.home).data.size ≤ A.cnt * A.chunk
  ro      : ∀ A ∈ items, (regionOf m A.home).writable = false → ∀ c, A.marked c = false
  apart   : items.Pairwise fun A B => (regionOf m A.home).vaddr.toNat + (regionOf m A.home).data.size ≤ (regionOf m B.home).vaddr.toNat
  ordered : items.Pairwise fun A B => ∀ i j, A.home = .ext i → B.home = .ext j → i < j
  all     : ∀ i, i < m.extRegions.size → ∃ A ∈ items, A.home = .ext i

section
variable {items : List Item} {m : GuestMem} {Q : TxPlaces}

/-- An entry that asks before a store: writable or read-only as its region. -/
theorem trap_flags (b : Bool) : b = true ↔ ((if b = true then 2#32 else 0#32) &&& 3 = 1 ∨ (if b = true then 2#32 else 0#32) &&& 3 = 2) := by
  cases b <;> decide

theorem mem_pieces {q : Item × Piece} : q ∈ pieces items m ↔ q.1 ∈ items ∧ q.2 ∈ (q.1.account Q m).pieces := by
  unfold pieces
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨A, hA, p, hp, rfl⟩; exact ⟨hA, hp⟩
  · rintro ⟨h1, h2⟩; exact ⟨q.1, h1, q.2, h2, rfl⟩

theorem Item.len_toNat (A : Item) (h : (regionOf m A.home).data.size < 2 ^ 64) : (A.account Q m).len.toNat = (regionOf m A.home).data.size := by
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem Item.stop_eq (A : Item) (h : (regionOf m A.home).data.size < 2 ^ 64) :
    (A.account Q m).stop = (regionOf m A.home).vaddr.toNat + (regionOf m A.home).data.size := by
  unfold Account.stop
  rw [A.len_toNat h]; rfl

theorem Lists.ok (h : Lists items m) (hw : ∀ A ∈ items, (regionOf m A.home).vaddr.toNat + (regionOf m A.home).data.size ≤ 2 ^ 64) {A : Item} (hA : A ∈ items) :
    (A.account Q m).Ok where
  fits := by rw [A.stop_eq (h.size A hA)]; exact hw A hA
  chunk := (h.chunk A hA).1
  cnt := by rw [A.len_toNat (h.size A hA)]; exact (h.chunk A hA).2
  ro := h.ro A hA

/-- The entry that a host writes for a piece is the one of `OverlapRegionLookup.glue`. -/
theorem entry_eq {k : Nat} (hk : k < (shows items m).length) (hs : Q.shows k = (shows items m)[k]) :
    ∃ q ∈ pieces items m, (Q.shows k).home = q.1.home ∧ Q.entry m k = (q.1.account Q m).entry q.2 := by
  have hk' : k < (pieces items m).length := by simpa [shows] using hk
  refine ⟨(pieces items m)[k], List.getElem_mem hk', ?_, ?_⟩
  · rw [hs]; simp [shows, Item.show_]
  · unfold TxPlaces.entry
    rw [hs]
    simp only [shows, List.getElem_map, Item.show_, Account.entry, Item.account]
    rfl

/-- **The table serves the guest**, whatever is marked. A flat region is open to its end, or the host lists it. -/
theorem shows_table (ho : ∀ rid, rid ≠ .rodata → (getRegion m rid).data.size ≤ Q.opened rid ∨ ∃ A ∈ items, A.home = .flat rid) (hR : Regions m) (h : Lists items m) (hc : Q.count = (shows items m).length)
    (hs : ∀ k (hk : k < (shows items m).length), Q.shows k = (shows items m)[k]) : TableOk (Q.layout m) m := by
  have hw : ∀ A ∈ items, (regionOf m A.home).vaddr.toNat + (regionOf m A.home).data.size ≤ 2 ^ 64 := fun A hA => by
    have hh := h.home A hA
    cases e : A.home with
    | table => exact absurd e hh.2.1
    | ext i => rw [e] at hh; exact hR.ext_nowrap i hh.1
    | flat rid =>
      have hr : rid ≠ .rodata := fun x => hh.2.2 (by rw [e, x])
      have h1 := hR.flat_size rid hr
      have h2 : (flatBase rid).toNat ≤ 4 * 2 ^ 32 := by cases rid <;> decide
      show (getRegion m rid).vaddr.toNat + (getRegion m rid).data.size ≤ _
      rw [hR.flat_vaddr rid hr]; omega
  have ok : ∀ {A : Item}, A ∈ items → (A.account Q m).Ok := fun hA => h.ok hw hA
  -- the accounts and the table of `OverlapRegionLookup`
  let accts := items.map (·.account Q m)
  have hok : ∀ A ∈ accts, A.Ok := fun A hA => by obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA; exact ok hB
  have hap : accts.Pairwise fun A B => A.stop ≤ B.base.toNat :=
    List.pairwise_map.mpr (h.apart.imp_of_mem fun {A B} hA _ hAB => by rw [A.stop_eq (h.size A hA)]; exact hAB)
  have coh := glue_coherent hok hap
  have tab : glue accts = (pieces items m).map fun q => (q.1.account Q m).entry q.2 := by
    unfold glue pieces
    rw [List.flatMap_map, List.map_flatMap]
    congr 1
    funext A
    rw [List.map_map]; rfl
  have len : (glue accts).length = (Q.layout m).count := by rw [tab, List.length_map]; exact (hc.trans (by simp [shows])).symm
  have cnt : ∀ {k}, k < (Q.layout m).count → k < (shows items m).length := fun hk => by rw [← hc]; exact hk
  have ent : ∀ k (hk : k < (Q.layout m).count), (Q.layout m).ext k = (glue accts)[k]'(by rw [len]; exact hk) := fun k hk => by
    show Q.entry m k = _
    unfold TxPlaces.entry
    rw [hs k (cnt hk)]
    simp only [tab, shows, List.getElem_map, Item.show_, Account.entry, Item.account]
    rfl
  have hom : ∀ k (hk : k < (Q.layout m).count), (Q.layout m).home k = ((pieces items m)[k]'(by have := cnt hk; simpa [shows] using this)).1.home := fun k hk => by
    show (Q.shows k).home = _
    rw [hs k (cnt hk)]; simp [shows, Item.show_]
  have src : ∀ k (hk : k < (Q.layout m).count), ∃ A ∈ items, ∃ p ∈ (A.account Q m).pieces, (Q.layout m).home k = A.home ∧ (Q.layout m).ext k = (A.account Q m).entry p := by
    intro k hk
    have hk' : k < (pieces items m).length := by have := cnt hk; simpa [shows] using this
    obtain ⟨h1, h2⟩ := (mem_pieces (Q := Q)).mp (List.getElem_mem hk')
    refine ⟨_, h1, _, h2, hom k hk, ?_⟩
    rw [ent k hk]; simp only [tab, List.getElem_map]
  have srt := List.pairwise_iff_getElem.mp coh.sorted
  -- an access inside a listed region ends at the last entry at or below it
  have cov : ∀ o, (∃ A ∈ items, A.home = o) → ∀ (a : UInt64) (n : Nat), 1 ≤ n → n ≤ 8 → (regionOf m o).vaddr.toNat ≤ a.toNat →
      a.toNat + n ≤ (regionOf m o).vaddr.toNat + (regionOf m o).data.size →
      ∃ k, Candidate (Q.layout m) a k ∧ (Q.layout m).home k = o ∧ a.toNat + n ≤ ((Q.layout m).ext k).vmAddr.toNat + ((Q.layout m).ext k).len.toNat := by
    intro o hA a n h1 h2 h3 h4
    obtain ⟨A, hA, hh⟩ := hA
    have hv := h.home A hA
    rw [hh] at hv
    have hAa : A.account Q m ∈ accts := List.mem_map_of_mem hA
    have hin : (A.account Q m).Inside a.toNat n := by
      refine ⟨?_, ?_⟩
      · show (regionOf m A.home).vaddr.toNat ≤ _; rw [hh]; exact h3
      · rw [A.stop_eq (h.size A hA), hh]; exact h4
    obtain ⟨e0, he0, hv0, -⟩ := coh.head _ hAa (by rw [A.len_toNat (h.size A hA), hh]; omega)
    obtain ⟨c, hl⟩ := lastAt_exists (a := a.toNat) ⟨e0, he0, by have := hin.1; omega⟩
    obtain ⟨hcl, hho⟩ := last_holds coh hAa (by omega) h2 hin hl
    have hc' : c < (Q.layout m).count := by rw [← len]; exact hcl
    have e := ent c hc'
    refine ⟨c, ⟨hc', by rw [e]; exact hho.1, fun j h5 h6 => by rw [ent j h6]; exact hl.2.2 j (by rw [len]; exact h6) h5⟩, ?_, by rw [e]; exact hho.2⟩
    -- the entry shows this region and no other
    obtain ⟨B, hB, p, hp, e1, e2⟩ := src c hc'
    have q := (ok hB).pieceOf hp
    rw [← e, e2] at hho
    have b1 := q.lo
    have b2 := q.hi
    rw [B.stop_eq (h.size B hB)] at b2
    have hho1 := hho.1
    have hho2 := hho.2
    rw [e1]
    refine hR.unique (h.home B hB) hv (b := a.toNat) ⟨?_, ?_⟩ ⟨h3, by omega⟩
    · exact Nat.le_trans b1 hho1
    · omega
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun j k h1 h2 => ?_, fun i hi => cov (.ext i) (h.all i hi), fun i hi => ?_, fun j k i i' h1 h2 h3 h4 => ?_, fun k hk => ?_,
    fun rid => X64Adequacy.openLen_le _ _, fun rid hr hw hlt => ?_⟩
  rotate_right
  · refine cov (.flat rid) ((ho rid hr).resolve_left fun hle => ?_)
    have e : (Q.layout m).opened rid = _ := X64Adequacy.openLen_all hle
    rw [e, hw] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · obtain ⟨A, hA, p, -, e, -⟩ := src k hk
    rw [e]; exact h.home A hA
  · obtain ⟨A, hA, p, hp, e1, e2⟩ := src k hk
    have hb := (ok hA).bounds hp
    have q := (ok hA).pieceOf hp
    rw [e1, e2]
    have hb' : (Q.layout m).base A.home = Q.base A.home := by cases A.home <;> rfl
    rw [hb']
    have hl := A.len_toNat (Q := Q) (h.size A hA)
    refine ⟨q.lo, ?_, ?_, ?_⟩
    · have := q.hi; rw [A.stop_eq (h.size A hA)] at this; exact this
    · have e := (ok hA).entry_vm hp
      have e' : ((A.account Q m).entry p).vmAddr.toNat - (regionOf m A.home).vaddr.toNat = p.lo := by
        rw [e]; exact Nat.add_sub_cancel_left _ _
      rw [e']; rfl
    · show (regionOf m A.home).writable = true ↔ _
      have hd := direct_entry (A := A.account Q m) (p := p)
      have hro := h.ro A hA
      by_cases hdir : p.direct = true
      · refine ⟨fun _ => .inl (hd.mpr hdir), fun _ => ?_⟩
        cases hw : (regionOf m A.home).writable with
        | true => rfl
        | false =>
          exfalso
          have hz := hro hw
          rcases hb.2.2 with hlt | hz0
          · have hm := ((ok hA).pieces (by omega)).marks p hp hdir p.lo (Nat.le_refl _) hlt
            exact absurd hm (by rw [show (A.account Q m).marked = A.marked from rfl, hz]; decide)
          · unfold Account.pieces at hp
            rw [ite_eq_left hz0] at hp
            rw [List.mem_singleton.mp hp] at hdir
            exact absurd hdir (by rw [show (A.account Q m).marked = A.marked from rfl, hz]; decide)
      · have hdir : p.direct = false := by simpa using hdir
        simp only [Account.entry, hdir, Item.account]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact trap_flags _
  · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact Nat.le_refl _
    · rw [ent j (by omega), ent k h2]; exact (srt j k _ _ hlt).1
  · obtain ⟨A, hA, hh⟩ := h.all i hi
    have hne : ∃ p, p ∈ (A.account Q m).pieces := by
      by_cases h0 : (A.account Q m).len.toNat = 0
      · unfold Account.pieces; rw [ite_eq_left h0]; exact ⟨_, List.mem_singleton.mpr rfl⟩
      · obtain ⟨p, hp, -⟩ := ((ok hA).pieces (by omega)).first (by omega); exact ⟨p, hp⟩
    obtain ⟨p, hp⟩ := hne
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem ((mem_pieces (q := (A, p))).mpr ⟨hA, hp⟩)
    have hk' : k < (Q.layout m).count := by show k < Q.count; rw [hc]; simpa [shows] using hk
    exact ⟨k, hk', by rw [hom k hk', e]; exact hh⟩
  · -- two entries of one account: it has bytes
    have ord : (pieces items m).Pairwise fun x y => ∀ i i', x.1.home = .ext i → y.1.home = .ext i' → i < i' ∨ (i = i' ∧ (m.extRegions[i]!).data.size ≠ 0) := by
      refine List.pairwise_flatMap.mpr ⟨fun A hA => ?_, h.ordered.imp fun hAB x hx y hy i i' e1 e2 => ?_⟩
      · refine List.pairwise_map.mpr ?_
        by_cases h0 : (A.account Q m).len.toNat = 0
        · have : (A.account ⟨fun _ => 0, fun _ => 0, 0, fun _ => 0, 0, fun _ => ⟨.table, 0, 0, 0⟩⟩ m).pieces = [⟨0, 0, A.marked 0⟩] := by
            unfold Account.pieces; exact ite_eq_left h0
          rw [this]; exact List.pairwise_singleton _ _
        · refine List.pairwise_of_forall fun p q i i' e1 e2 => .inr ⟨Owner.ext.inj (e1.symm.trans e2), fun hz => h0 ?_⟩
          rw [A.len_toNat (h.size A hA), e1]; exact hz
      · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
        exact .inl (hAB i i' e1 e2)
    have hj : j < (Q.layout m).count := by omega
    rw [hom j hj] at h3
    rw [hom k h2] at h4
    exact List.pairwise_iff_getElem.mp ord j k _ _ h1 i i' h3 h4
  · obtain ⟨A, hA, p, hp, e1, e2⟩ := src k hk
    rw [e1, e2]
    rcases ((ok hA).pieceOf hp).full with hf | hz
    · exact .inl hf
    · rw [A.len_toNat (h.size A hA)] at hz
      rcases h.filled A hA with h5 | ⟨i, hi⟩
      · omega
      · rw [hi] at hz ⊢; exact .inr ⟨i, rfl, hz⟩

end

/-! ## The lists of our hosts -/

/-- What a program may do to an account at once: nothing without asking, everything, or what the marks say. -/
inductive Mark where
  | shut
  | own
  | tracked (chunk cnt : Nat) (marked : Nat → Bool)

/-- A region in one entry: its only chunk is all of it. -/
def whole (m : GuestMem) (o : Owner) (own growable : Bool) : Item :=
  ⟨o, max 8 (regionOf m o).data.size, 1, fun _ => own && (regionOf m o).writable, growable⟩

def Mark.item (m : GuestMem) (i : Nat) (growable : Bool) : Mark → Item
  | .shut => whole m (.ext i) false growable
  | .own => whole m (.ext i) true growable
  | .tracked chunk cnt marked => ⟨.ext i, chunk, cnt, fun c => marked c && (m.extRegions[i]!).writable, growable⟩

/-- What a host decides besides the guest's memory and how far it opens stack and heap (`Choice.Opens`). -/
structure Choice where
  /-- Stack and heap are listed, to ask before a store past their open part. -/
  lead     : Bool
  /-- The flat input region is listed too, and may grow or not. -/
  input    : Option Bool
  mark     : Nat → Mark
  growable : Nat → Bool

/-- **What a host lists**: stack, heap and the flat input region if it wants to, then every account. -/
def Choice.items (C : Choice) (m : GuestMem) : List Item :=
  (if C.lead then [whole m (.flat .stack) false false, whole m (.flat .heap) false false] else []) ++
    ((C.input.toList.map fun g => whole m (.flat .input) true g) ++ (List.range m.extRegions.size).map fun i => (C.mark i).item m i (C.growable i))

/-- `trjitt_refresh_all_regions` and `trjitt_publish_regions` of emberdancer. `bounded`: stores to stack and heap are open up to a limit.
    The first input region is listed with them, unless it is the program's to grow or to copy, and then it is an account. -/
def emberdancer (m : GuestMem) (bounded : Bool) (mark : Nat → Mark) (growable : Nat → Bool) : Choice :=
  ⟨bounded, if bounded && m.input.data.size != 0 then some false else none, mark, growable⟩

/-- `fill_regions` of the Agave adapters. An account is shown whole. The first input region is listed if it may grow. -/
def agave (tracked inputGrows : Bool) (own growable : Nat → Bool) : Choice :=
  ⟨tracked, if inputGrows then some true else none, fun i => if own i then .own else .shut, growable⟩

/-- What the lists need of the guest's memory: what is listed has bytes, chunks cover their account, and the accounts lie behind the input region. -/
structure Choice.Fits (C : Choice) (m : GuestMem) : Prop where
  lead   : C.lead = true → 0 < m.stack.data.size ∧ 0 < m.heap.data.size
  input  : C.input ≠ none → 0 < m.input.data.size
  chunk  : ∀ i, i < m.extRegions.size → ∀ chunk cnt marked, C.mark i = .tracked chunk cnt marked → 8 ≤ chunk ∧ (m.extRegions[i]!).data.size ≤ cnt * chunk
  behind : ∀ i, i < m.extRegions.size → 4 * 2 ^ 32 + m.input.data.size ≤ (m.extRegions[i]!).vaddr.toNat

section
variable {m : GuestMem} {C : Choice}

theorem mark_home (k : Mark) (i : Nat) (g : Bool) : (k.item m i g).home = .ext i := by cases k <;> rfl

theorem mem_items {A : Item} (h : A ∈ C.items m) :
    (C.lead = true ∧ A = whole m (.flat .stack) false false) ∨ (C.lead = true ∧ A = whole m (.flat .heap) false false) ∨
    (∃ g, C.input = some g ∧ A = whole m (.flat .input) true g) ∨ ∃ i, i < m.extRegions.size ∧ A = (C.mark i).item m i (C.growable i) := by
  unfold Choice.items at h
  rcases List.mem_append.mp h with h | h
  · split at h
    · rename_i hl
      rcases List.mem_cons.mp h with e | h
      · exact .inl ⟨hl, e⟩
      · exact .inr (.inl ⟨hl, List.mem_singleton.mp h⟩)
    · cases h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      exact .inr (.inr (.inl ⟨g, by simpa using hg, rfl⟩))
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact .inr (.inr (.inr ⟨i, List.mem_range.mp hi, rfl⟩))

/-- **Every host's list is one that `shows_table` takes.** -/
theorem items_lists (hR : Regions m) (hF : C.Fits m) : Lists (C.items m) m := by
  have vs : m.stack.vaddr.toNat = 2 * 2 ^ 32 := by rw [show m.stack.vaddr = _ from hR.flat_vaddr .stack (by decide)]; rfl
  have vh : m.heap.vaddr.toNat = 3 * 2 ^ 32 := by rw [show m.heap.vaddr = _ from hR.flat_vaddr .heap (by decide)]; rfl
  have vi : m.input.vaddr.toNat = 4 * 2 ^ 32 := by rw [show m.input.vaddr = _ from hR.flat_vaddr .input (by decide)]; rfl
  have zs : m.stack.data.size ≤ 2 ^ 32 := hR.flat_size .stack (by decide)
  have zh : m.heap.data.size ≤ 2 ^ 32 := hR.flat_size .heap (by decide)
  have zi : m.input.data.size ≤ 2 ^ 32 := hR.flat_size .input (by decide)
  have hb := hF.behind
  refine ⟨fun A hA => ?_, fun A hA => ?_, fun A hA => ?_, fun A hA => ?_, fun A hA => ?_, ?_, ?_, fun i hi => ?_⟩
  · rcases mem_items hA with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨g, -, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨trivial, by simp [whole], by simp [whole]⟩
    · exact ⟨trivial, by simp [whole], by simp [whole]⟩
    · exact ⟨trivial, by simp [whole], by simp [whole]⟩
    · rw [mark_home]; exact ⟨hi, by simp, by simp⟩
  · rcases mem_items hA with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨g, -, rfl⟩ | ⟨i, hi, rfl⟩
    · show m.stack.data.size < _; omega
    · show m.heap.data.size < _; omega
    · show m.input.data.size < _; omega
    · rw [mark_home]
      have h1 := hR.ext_nowrap i hi
      have h2 := hb i hi
      show (m.extRegions[i]!).data.size < _; omega
  · rcases mem_items hA with ⟨hl, rfl⟩ | ⟨hl, rfl⟩ | ⟨g, hg, rfl⟩ | ⟨i, hi, rfl⟩
    · exact .inl (hF.lead hl).1
    · exact .inl (hF.lead hl).2
    · exact .inl (hF.input (by rw [hg]; simp))
    · exact .inr ⟨i, mark_home _ _ _⟩
  · have wh : ∀ o a g, 8 ≤ (whole m o a g).chunk ∧ (regionOf m o).data.size ≤ (whole m o a g).cnt * (whole m o a g).chunk := fun o a g => by
      show 8 ≤ max 8 _ ∧ _ ≤ 1 * max 8 _; omega
    rcases mem_items hA with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨g, -, rfl⟩ | ⟨i, hi, rfl⟩
    · exact wh _ _ _
    · exact wh _ _ _
    · exact wh _ _ _
    · cases hk : C.mark i with
      | shut => exact wh _ _ _
      | own => exact wh _ _ _
      | tracked chunk cnt marked => exact hF.chunk i hi chunk cnt marked hk
  · intro hw c
    rcases mem_items hA with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨g, -, rfl⟩ | ⟨i, hi, rfl⟩
    · rfl
    · rfl
    · show (true && (regionOf m (.flat .input)).writable) = false
      rw [show (regionOf m (.flat .input)).writable = false from hw]; rfl
    · rw [mark_home] at hw
      have hw : (m.extRegions[i]!).writable = false := hw
      cases hk : C.mark i with
      | shut => rfl
      | own => show (true && (m.extRegions[i]!).writable) = false; rw [hw]; rfl
      | tracked chunk cnt marked => show (marked c && (m.extRegions[i]!).writable) = false; rw [hw, Bool.and_false]
  · -- address order
    have ext : ∀ {A : Item}, A ∈ (List.range m.extRegions.size).map (fun i => (C.mark i).item m i (C.growable i)) →
        4 * 2 ^ 32 + m.input.data.size ≤ (regionOf m A.home).vaddr.toNat := fun hA => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
      rw [mark_home]; exact hb i (List.mem_range.mp hi)
    have inp : ∀ {A : Item}, A ∈ C.input.toList.map (fun g => whole m (.flat .input) true g) → A.home = .flat .input := fun hA => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hA; rfl
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_append.mpr ⟨?_, ?_, fun A hA B hB => ?_⟩, fun A hA B hB => ?_⟩
    · split
      · refine List.pairwise_cons.mpr ⟨fun B hB => ?_, List.pairwise_singleton _ _⟩
        rw [List.mem_singleton.mp hB]
        show m.stack.vaddr.toNat + m.stack.data.size ≤ m.heap.vaddr.toNat; omega
      · exact List.Pairwise.nil
    · cases C.input with
      | none => exact List.Pairwise.nil
      | some g => exact List.pairwise_singleton _ _
    · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun {i j} _ hj hij => ?_)
      rw [mark_home, mark_home]
      exact hR.ext_sorted i j hij (List.mem_range.mp hj)
    · rw [inp hA]
      have := ext hB
      show m.input.vaddr.toNat + m.input.data.size ≤ _; omega
    · have low : 4 * 2 ^ 32 ≤ (regionOf m B.home).vaddr.toNat := by
        rcases List.mem_append.mp hB with hB | hB
        · rw [inp hB]; exact Nat.le_of_eq vi.symm
        · have := ext hB; omega
      split at hA
      · rcases List.mem_cons.mp hA with rfl | hA
        · show m.stack.vaddr.toNat + m.stack.data.size ≤ _; omega
        · rw [List.mem_singleton.mp hA]
          show m.heap.vaddr.toNat + m.heap.data.size ≤ _; omega
      · cases hA
  · -- the order of the accounts
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_append.mpr ⟨?_, ?_, fun A hA B _ i j e _ => ?_⟩, fun A hA B _ i j e _ => ?_⟩
    · split
      · exact List.pairwise_cons.mpr ⟨fun B _ i j e _ => (by cases e), List.pairwise_singleton _ _⟩
      · exact List.Pairwise.nil
    · cases C.input with
      | none => exact List.Pairwise.nil
      | some g => exact List.pairwise_singleton _ _
    · refine List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {i j} hij i' j' e1 e2 => ?_)
      rw [mark_home] at e1 e2
      cases e1; cases e2; exact hij
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hA; cases e
    · split at hA
      · rcases List.mem_cons.mp hA with rfl | hA
        · cases e
        · rw [List.mem_singleton.mp hA] at e; cases e
      · cases hA
  · exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr hi))), mark_home _ _ _⟩

/-- How far a host opens the flat regions: stack and heap as far as it likes if it lists them, and to the end otherwise. The input region is
    always open to its end. -/
def Choice.Opens (C : Choice) (m : GuestMem) (opened : MemRegionId → Nat) : Prop :=
  ∀ rid, rid ≠ .rodata → (getRegion m rid).data.size ≤ opened rid ∨ (C.lead = true ∧ rid ≠ .input)

/-- Given `Regions` and `Fits`, a table matching `shows` in count and entries
    serves the guest if `Opens` holds. Input must be fully open. Partial stack
    and heap openings require `C.lead = true`, which lists both regions. -/
theorem host_table {Q : TxPlaces} (hR : Regions m) (hF : C.Fits m) (hO : C.Opens m Q.opened) (hc : Q.count = (shows (C.items m) m).length)
    (hs : ∀ k (hk : k < (shows (C.items m) m).length), Q.shows k = (shows (C.items m) m)[k]) : TableOk (Q.layout m) m :=
  shows_table (fun rid hr => (hO rid hr).imp_right fun ⟨hl, hi⟩ => by
    cases rid with
    | rodata => exact absurd rfl hr
    | input => exact absurd rfl hi
    | stack => exact ⟨whole m (.flat .stack) false false, by unfold Choice.items; rw [ite_eq_left hl]; exact List.mem_append_left _ (.head _), rfl⟩
    | heap => exact ⟨whole m (.flat .heap) false false, by unfold Choice.items; rw [ite_eq_left hl]; exact List.mem_append_left _ (.tail _ (.head _)), rfl⟩)
    hR (items_lists hR hF) hc hs

end

#trjitt_verify_axioms shows_table
#trjitt_verify_axioms host_table

end Trjitt.HostGlue
