import Trjitt.Backend.RegionTable

/-!
# Checking a region table that a host built

A host records what it passed: where the guest's regions lie, how far stack, heap and input are open, and the entries of the table, each with the
region it shows. `check` looks at these numbers and at nothing else. `check_table`: if it says yes, the table serves every guest whose regions
lie there (`TableOk`), so the theorems on images hold of a run on that table. It is meant to be run on tables from recorded runs, and it refuses a
table in which one entry is wrong.
-/

namespace Trjitt.Backend.X64HostOracle

open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim
open ZellicX86 (Addr)

/-- Where a region lies, and whether it may be written. -/
structure Extent where
  vaddr    : Nat
  size     : Nat
  writable : Bool
deriving Inhabited

def Extent.stop (e : Extent) : Nat := e.vaddr + e.size

def Extent.of (g : MemRegion) : Extent := ⟨g.vaddr.toNat, g.data.size, g.writable⟩

/-- The regions of a guest, without their contents. -/
structure Shape where
  flat : MemRegionId → Extent
  ext  : Array Extent

/-- `S` says where the regions of `m` are. -/
structure Shape.Of (S : Shape) (m : GuestMem) : Prop where
  flat  : ∀ rid, S.flat rid = .of (getRegion m rid)
  count : S.ext.size = m.extRegions.size
  ext   : ∀ i, i < m.extRegions.size → S.ext[i]! = .of (m.extRegions[i]!)

def stores : List MemRegionId := [.stack, .heap, .input]

theorem mem_stores {rid : MemRegionId} (h : rid ≠ .rodata) : rid ∈ stores := by cases rid <;> first | exact absurd rfl h | simp [stores]

def Shape.region (S : Shape) : Owner → Extent
  | .flat rid => S.flat rid
  | .table => ⟨0, 0, false⟩
  | .ext i => S.ext[i]!

theorem Shape.Of.region {S : Shape} {m : GuestMem} (h : S.Of m) {o : Owner} (ho : o.Valid m) : S.region o = .of (regionOf m o) := by
  cases o with
  | flat rid => exact h.flat rid
  | table => rfl
  | ext i => exact h.ext i ho

def every (n : Nat) (p : Nat → Bool) : Bool := (List.range n).all p

theorem every_iff {n : Nat} {p : Nat → Bool} : every n p = true ↔ ∀ k, k < n → p k = true := by
  unfold every; simp [List.all_eq_true]

/-- The regions lie as a guest's do: the flat ones at their bases, the accounts in order, and nothing overlaps. -/
def Shape.regionsB (S : Shape) : Bool :=
  stores.all (fun rid => (S.flat rid).vaddr == (flatBase rid).toNat && decide ((S.flat rid).size ≤ 2 ^ 32)) &&
  every S.ext.size (fun j => decide ((S.ext[j]!).stop ≤ 2 ^ 64) && every j (fun i => decide ((S.ext[i]!).stop ≤ (S.ext[j]!).vaddr)) &&
    [MemRegionId.rodata, .stack, .heap, .input].all fun rid =>
      decide ((S.ext[j]!).stop ≤ (S.flat rid).vaddr) || decide ((S.flat rid).stop ≤ (S.ext[j]!).vaddr))

theorem Shape.regionsB_sound {S : Shape} {m : GuestMem} (h : S.Of m) (hc : S.regionsB = true) : Regions m := by
  unfold Shape.regionsB at hc
  rw [Bool.and_eq_true, List.all_eq_true, every_iff] at hc
  obtain ⟨h1, h2⟩ := hc
  have f : ∀ rid, rid ≠ .rodata → (getRegion m rid).vaddr.toNat = (flatBase rid).toNat ∧ (getRegion m rid).data.size ≤ 2 ^ 32 := fun rid hr => by
    have := h1 rid (mem_stores hr)
    rw [h.flat rid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact this
  have e : ∀ j, j < m.extRegions.size → _ := fun j hj => by
    have := h2 j (by rw [h.count]; exact hj)
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, every_iff, List.all_eq_true, h.ext j hj] at this
    exact this
  refine ⟨fun rid hr => UInt64.toNat_inj.mp (f rid hr).1, fun rid hr => (f rid hr).2, fun i j hij hj => ?_, fun j hj => (e j hj).1.1, fun j hj rid => ?_⟩
  · have := (e j hj).1.2 i hij
    rw [decide_eq_true_eq, h.ext i (by omega)] at this
    exact this
  · have := (e j hj).2 rid (by cases rid <;> simp)
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, h.flat rid] at this
    exact this

/-- One entry: a piece of a region that may be shown, at the place in host memory where the region has it, with the access right of the region. An
    access that starts before the next entry does and stays in the region stays in the entry. -/
def entryB (S : Shape) (L : HostLayout) (k : Nat) : Bool :=
  let e := L.ext k
  let g := S.region (L.home k)
  let vm := e.vmAddr.toNat
  let next := if k + 1 < L.count then (L.ext (k + 1)).vmAddr.toNat else 2 ^ 64
  (match L.home k with | .flat rid => rid != .rodata | .table => false | .ext i => decide (i < S.ext.size)) &&
  decide (g.vaddr ≤ vm) && decide (vm + e.len.toNat ≤ g.stop) && e.hostPtr == (L.base (L.home k)).add (vm - g.vaddr) &&
  g.writable == (e.flags &&& 3 == 1 || e.flags &&& 3 == 2) &&
  decide (vm ≤ next) && (decide (next ≤ vm) || decide (min g.stop (next + 7) ≤ vm + e.len.toNat)) &&
  (decide (0 < e.len.toNat) || (match L.home k with | .ext _ => g.size == 0 && stores.all (fun rid => vm != (flatBase rid).toNat || (S.flat rid).size == 0) | _ => false)) &&
  every k fun j => match L.home j, L.home k with
    | .ext i, .ext i' => decide (i < i') || (i == i' && g.size != 0)
    | _, _ => true

/-- The region `o` is in the table from its first byte on. -/
def listedB (S : Shape) (L : HostLayout) (o : Owner) : Bool :=
  (List.range L.count).any fun k => decide (L.home k = o) && (L.ext k).vmAddr.toNat == (S.region o).vaddr

/-- **The check.** -/
def tableB (S : Shape) (L : HostLayout) : Bool :=
  S.regionsB && every L.count (entryB S L) && every S.ext.size (fun i => listedB S L (.ext i)) &&
  decide (L.opened .rodata = 0) && stores.all fun rid =>
    decide (L.opened rid ≤ if (S.flat rid).writable then (S.flat rid).size else 0) &&
      (!(S.flat rid).writable || decide ((S.flat rid).size ≤ L.opened rid) || listedB S L (.flat rid))

section
variable {S : Shape} {L : HostLayout} {m : GuestMem}

/-- What `entryB` says of an entry. -/
structure EntryIs (S : Shape) (L : HostLayout) (m : GuestMem) (k : Nat) : Prop where
  home  : (L.home k).Valid m ∧ L.home k ≠ .table ∧ L.home k ≠ .flat .rodata
  piece : Piece (regionOf m (L.home k)) (L.base (L.home k)) (L.ext k)
  next  : k + 1 < L.count → (L.ext k).vmAddr.toNat ≤ (L.ext (k + 1)).vmAddr.toNat
  reach : ∀ a n, n ≤ 8 → (L.ext k).vmAddr.toNat ≤ a → (k + 1 < L.count → a < (L.ext (k + 1)).vmAddr.toNat) → a < 2 ^ 64 →
            a + n ≤ (regionOf m (L.home k)).vaddr.toNat + (regionOf m (L.home k)).data.size → a + n ≤ (L.ext k).vmAddr.toNat + (L.ext k).len.toNat
  full  : 0 < (L.ext k).len.toNat ∨ ∃ i, L.home k = .ext i ∧ (m.extRegions[i]!).data.size = 0 ∧
            ∀ rid, rid ≠ .rodata → (L.ext k).vmAddr.toNat ≠ (flatBase rid).toNat ∨ (getRegion m rid).data.size = 0
  order : ∀ j i i', j < k → L.home j = .ext i → L.home k = .ext i' → i < i' ∨ (i = i' ∧ (m.extRegions[i]!).data.size ≠ 0)

theorem entryB_sound (h : S.Of m) {k : Nat} (hk : k < L.count) (hc : entryB S L k = true) : EntryIs S L m k := by
  unfold entryB at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := hc
  have home : (L.home k).Valid m ∧ L.home k ≠ .table ∧ L.home k ≠ .flat .rodata := by
    cases e : L.home k with
    | table => rw [e] at c1; exact absurd c1 (by simp)
    | flat rid => rw [e] at c1; exact ⟨trivial, by simp, fun x => by cases x; exact absurd c1 (show ¬ ((MemRegionId.rodata != MemRegionId.rodata) = true) by decide)⟩
    | ext i => rw [e] at c1; exact ⟨show i < m.extRegions.size by rw [← h.count]; exact of_decide_eq_true c1, by simp, by simp⟩
  have hg := h.region home.1
  rw [hg] at c2 c3 c4 c5 c7 c8 c9
  have lt := (L.ext k).vmAddr.isLt
  refine ⟨home, ⟨of_decide_eq_true c2, of_decide_eq_true c3, beq_iff_eq.mp c4, ?_⟩, fun hn => ?_, fun a n h1 h2 h3 h4 h5 => ?_, ?_, fun j i i' hj e1 e2 => ?_⟩
  · have c5 : (regionOf m (L.home k)).writable = _ := beq_iff_eq.mp c5
    rw [c5]; simp
  · have := of_decide_eq_true c6
    rwa [ite_eq_left hn] at this
  · have c7 : (if k + 1 < L.count then (L.ext (k + 1)).vmAddr.toNat else 2 ^ 64) ≤ (L.ext k).vmAddr.toNat ∨
        min ((regionOf m (L.home k)).vaddr.toNat + (regionOf m (L.home k)).data.size) ((if k + 1 < L.count then (L.ext (k + 1)).vmAddr.toNat else 2 ^ 64) + 7) ≤
          (L.ext k).vmAddr.toNat + (L.ext k).len.toNat := (Bool.or_eq_true_iff.mp c7).imp of_decide_eq_true of_decide_eq_true
    by_cases hn : k + 1 < L.count
    · rw [ite_eq_left hn] at c7
      have := h3 hn
      omega
    · rw [ite_eq_right hn] at c7
      omega
  · rcases Bool.or_eq_true_iff.mp c8 with c8 | c8
    · exact .inl (of_decide_eq_true c8)
    · refine .inr ?_
      cases e : L.home k with
      | table => rw [e] at c8; exact absurd c8 (by simp)
      | flat rid => rw [e] at c8; exact absurd c8 (by simp)
      | ext i =>
        rw [e] at c8
        dsimp only at c8
        rw [Bool.and_eq_true, List.all_eq_true] at c8
        refine ⟨i, rfl, beq_iff_eq.mp c8.1, fun rid hr => ?_⟩
        have := c8.2 rid (mem_stores hr)
        rw [Bool.or_eq_true, h.flat rid] at this
        exact this.imp (fun x => by simpa using x) (fun x => beq_iff_eq.mp x)
  · have := every_iff.mp c9 j hj
    rw [e1, e2] at this
    dsimp only at this
    rw [Bool.or_eq_true, Bool.and_eq_true] at this
    refine this.imp of_decide_eq_true fun ⟨x, y⟩ => ?_
    have x := beq_iff_eq.mp x
    exact ⟨x, by rw [x]; exact bne_iff_ne.mp y⟩

theorem listedB_sound (h : S.Of m) {o : Owner} (ho : o.Valid m) (hc : listedB S L o = true) :
    ∃ k, k < L.count ∧ L.home k = o ∧ (L.ext k).vmAddr.toNat = (regionOf m o).vaddr.toNat := by
  unfold listedB at hc
  obtain ⟨k, hk, hc⟩ := List.any_eq_true.mp hc
  rw [Bool.and_eq_true, h.region ho] at hc
  exact ⟨k, List.mem_range.mp hk, of_decide_eq_true hc.1, beq_iff_eq.mp hc.2⟩

/-- The last entry at or below an address, when there is one. -/
theorem candidate_exists (a : UInt64) {f : Nat} (hf : f < L.count) (hle : (L.ext f).vmAddr.toNat ≤ a.toNat) : ∃ k, Candidate L a k ∧ f ≤ k := by
  have go : ∀ d, d < L.count → (∀ j, d < j → j < L.count → a.toNat < (L.ext j).vmAddr.toNat) → ∃ k, Candidate L a k := by
    intro d
    induction d with
    | zero =>
      intro h0 h1
      by_cases e : f = 0
      · subst e; exact ⟨0, h0, hle, h1⟩
      · exact absurd (h1 f (by omega) hf) (by omega)
    | succ d ih =>
      intro h0 h1
      by_cases e : (L.ext (d + 1)).vmAddr.toNat ≤ a.toNat
      · exact ⟨d + 1, h0, e, h1⟩
      · refine ih (by omega) fun j h2 h3 => ?_
        by_cases ej : j = d + 1
        · subst ej; omega
        · exact h1 j (by omega) h3
  obtain ⟨k, c⟩ := go (L.count - 1) (by omega) (fun j h1 h2 => by omega)
  exact ⟨k, c, Nat.le_of_not_lt fun h => by have := c.last f h hf; omega⟩

/-- **A table that passes the check serves the guest.** -/
theorem tableB_sound (h : S.Of m) (hc : tableB S L = true) : TableOk L m ∧ Regions m := by
  unfold tableB at hc
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, every_iff, every_iff, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := hc
  have R := Shape.regionsB_sound h c1
  have E : ∀ k, k < L.count → EntryIs S L m k := fun k hk => entryB_sound h hk (c2 k hk)
  have mono : ∀ j k, j ≤ k → k < L.count → (L.ext j).vmAddr.toNat ≤ (L.ext k).vmAddr.toNat := by
    intro j k hjk
    induction hjk with
    | refl => exact fun _ => Nat.le_refl _
    | step _ ih => exact fun hk => Nat.le_trans (ih (by omega)) ((E _ (by omega)).next hk)
  -- an access in a listed region ends in the last entry at or below it, and that entry shows the region
  have cov : ∀ o, Shown m o → (∃ f, f < L.count ∧ L.home f = o ∧ (L.ext f).vmAddr.toNat = (regionOf m o).vaddr.toNat) → ∀ (a : UInt64) (n : Nat), 1 ≤ n → n ≤ 8 →
      (regionOf m o).vaddr.toNat ≤ a.toNat → a.toNat + n ≤ (regionOf m o).vaddr.toNat + (regionOf m o).data.size →
      ∃ k, Candidate L a k ∧ L.home k = o ∧ a.toNat + n ≤ (L.ext k).vmAddr.toNat + (L.ext k).len.toNat := by
    rintro o ho ⟨f, hf, e1, e2⟩ a n h1 h2 h3 h4
    obtain ⟨k, c, hfk⟩ := candidate_exists a hf (by omega)
    have Ek := E k c.lt
    have hv : (regionOf m o).vaddr.toNat ≤ (L.ext k).vmAddr.toNat := by have := mono f k hfk c.lt; omega
    have hle := c.le
    have here : Has (regionOf m o) (L.ext k).vmAddr.toNat := ⟨hv, by omega⟩
    have eh : L.home k = o := by
      rcases Ek.full with hp | ⟨i, hi, hz, hflat⟩
      · refine R.unique Ek.home ho ⟨Ek.piece.lo, ?_⟩ here
        have := Ek.piece.hi; omega
      · -- an empty account inside of the region: only at its start, and then it comes first
        have q := Ek.piece
        rw [hi] at q
        have q1 := q.lo
        have q2 := q.hi
        have vi := Ek.home.1
        rw [hi] at vi
        have vi : i < m.extRegions.size := vi
        simp only [regionOf] at q1 q2
        cases o with
        | table => exact absurd rfl ho.2.1
        | flat rid =>
          exfalso
          have hr : rid ≠ .rodata := fun x => ho.2.2 (by rw [x])
          have d := R.ext_flat_disj i vi rid
          unfold guestDisjoint at d
          simp only [regionOf] at h3 h4 hv
          have hb := congrArg UInt64.toNat (R.flat_vaddr rid hr)
          rcases hflat rid hr with x | x <;> omega
        | ext i' =>
          simp only [regionOf] at h3 h4 hv
          have vi' : i' < m.extRegions.size := ho.1
          rcases Nat.lt_trichotomy i i' with hlt | rfl | hgt
          · rcases Nat.eq_or_lt_of_le hfk with rfl | hfk
            · exact e1
            · rcases Ek.order f i' i hfk e1 hi with x | x <;> omega
          · exact hi
          · have := R.ext_sorted i' i hgt vi; omega
    refine ⟨k, c, eh, Ek.reach a.toNat n h2 hle (fun hn => c.last (k + 1) (Nat.lt_succ_self k) hn) a.toNat_lt (by rw [eh]; exact h4)⟩
  have acc : ∀ i, i < m.extRegions.size → ∃ f, f < L.count ∧ L.home f = .ext i ∧ (L.ext f).vmAddr.toNat = (regionOf m (.ext i)).vaddr.toNat :=
    fun i hi => listedB_sound h (o := .ext i) hi (c3 i (by rw [h.count]; exact hi))
  refine ⟨⟨fun k hk => (E k hk).home, fun k hk => (E k hk).piece, mono, fun i hi => cov (.ext i) ⟨hi, by simp, by simp⟩ (acc i hi),
    fun i hi => let ⟨f, h1, h2, _⟩ := acc i hi; ⟨f, h1, h2⟩, fun j k i i' h1 h2 h3 h4 => (E k h2).order j i i' h1 h3 h4,
    fun k hk => (E k hk).full.imp_right fun ⟨i, h1, h2, _⟩ => ⟨i, h1, h2⟩, fun rid => ?_, fun rid hr hw hlt => ?_⟩, R⟩
  · by_cases hr : rid = .rodata
    · subst hr; rw [c4]; exact Nat.zero_le _
    · have := c5 rid (mem_stores hr)
      rw [Bool.and_eq_true, decide_eq_true_eq, h.flat rid] at this
      exact this.1
  · have := (Bool.and_eq_true_iff.mp (c5 rid (mem_stores hr))).2
    rw [h.flat rid, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    refine cov (.flat rid) ⟨trivial, by simp, by simpa using hr⟩ (listedB_sound h (o := .flat rid) trivial ?_)
    rcases this with (x | x) | x
    · rw [show (Extent.of (getRegion m rid)).writable = true from hw] at x; exact absurd x (by decide)
    · exact absurd (show (getRegion m rid).data.size ≤ L.opened rid from x) (by omega)
    · exact x

end

#trjitt_verify_axioms tableB_sound

end Trjitt.Backend.X64HostOracle
