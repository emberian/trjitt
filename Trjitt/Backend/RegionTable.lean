import Trjitt.Backend.X64HostOracle

/-!
# What the region table says about the guest

`TableOk` lets a table show an account in several pieces that overlap. `TableOk.same`: the table still fixes the accounts.
Two guests that fit the same table and the same flat regions have the same accounts at the same places, and each entry
belongs to the same account in both. So a host that sees the table alone knows whose bytes an entry shows.

The reason is `covers`: an access of two bytes across the end of an account would have to lie in one entry, and an entry
stays inside its account.
-/

namespace Trjitt.Backend.X64HostOracle

open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim Trjitt.Tactics.ZellicX86Sim
open ZellicX86 (Addr)

/-- Where the guest's regions lie. -/
structure Regions (m : GuestMem) : Prop where
  flat_vaddr    : ∀ rid, rid ≠ .rodata → (getRegion m rid).vaddr = flatBase rid
  flat_size     : ∀ rid, rid ≠ .rodata → (getRegion m rid).data.size ≤ 2 ^ 32
  ext_sorted    : ∀ i j, i < j → j < m.extRegions.size →
                    (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤ (m.extRegions[j]!).vaddr.toNat
  ext_nowrap    : ∀ i, i < m.extRegions.size →
                    (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤ 2 ^ 64
  ext_flat_disj : ∀ i, i < m.extRegions.size → ∀ rid, guestDisjoint (m.extRegions[i]!) (getRegion m rid)

/-- The guest address `b` is one of the region's. -/
def Has (g : MemRegion) (b : Nat) : Prop := g.vaddr.toNat ≤ b ∧ b < g.vaddr.toNat + g.data.size

/-- An owner whose bytes an entry may show. -/
def Shown (m : GuestMem) (o : Owner) : Prop := o.Valid m ∧ o ≠ .table ∧ o ≠ .flat .rodata

/-- A byte has at most one table-visible owner. Both `Shown` premises exclude
    rodata and the table itself. Entries for the same owner can overlap. -/
theorem Regions.unique {m : GuestMem} (R : Regions m) {o o' : Owner} (h : Shown m o) (h' : Shown m o') {b : Nat}
    (hb : Has (regionOf m o) b) (hb' : Has (regionOf m o') b) : o = o' := by
  unfold Has at hb hb'
  cases o with
  | table => exact absurd rfl h.2.1
  | flat r =>
    have hr : r ≠ .rodata := fun e => h.2.2 (by rw [e])
    cases o' with
    | table => exact absurd rfl h'.2.1
    | flat r' =>
      have hr' : r' ≠ .rodata := fun e => h'.2.2 (by rw [e])
      simp only [regionOf] at hb hb'
      have s := R.flat_size r hr
      have s' := R.flat_size r' hr'
      rw [R.flat_vaddr r hr] at hb
      rw [R.flat_vaddr r' hr'] at hb'
      have b2 : (flatBase .stack).toNat = 2 * 2 ^ 32 := rfl
      have b3 : (flatBase .heap).toNat = 3 * 2 ^ 32 := rfl
      have b4 : (flatBase .input).toNat = 4 * 2 ^ 32 := rfl
      cases r <;> cases r' <;> first | rfl | exact absurd rfl hr | exact absurd rfl hr' | omega
    | ext i =>
      have := R.ext_flat_disj i h'.1 r
      simp only [regionOf] at hb hb'
      unfold guestDisjoint at this
      omega
  | ext i =>
    cases o' with
    | table => exact absurd rfl h'.2.1
    | flat r =>
      have := R.ext_flat_disj i h.1 r
      simp only [regionOf] at hb hb'
      unfold guestDisjoint at this
      omega
    | ext j =>
      simp only [regionOf] at hb hb'
      rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
      · have := R.ext_sorted i j hlt h'.1; omega
      · rfl
      · have := R.ext_sorted j i hgt h.1; omega

theorem TableOk.opened_le {L : HostLayout} {m : GuestMem} (T : TableOk L m) (rid : MemRegionId) : L.opened rid ≤ (getRegion m rid).data.size := by
  have := T.opened rid
  split at this <;> omega

/-- What is open may be written. -/
theorem TableOk.opened_rw {L : HostLayout} {m : GuestMem} (T : TableOk L m) {rid : MemRegionId} (h : 0 < L.opened rid) :
    (getRegion m rid).writable = true := by
  have := T.opened rid
  split at this
  · assumption
  · omega

/-- An entry with bytes shows its first one. -/
theorem TableOk.first {L : HostLayout} {m : GuestMem} (T : TableOk L m) {k : Nat} (hk : k < L.count) (h : 0 < (L.ext k).len.toNat) :
    Has (regionOf m (L.home k)) (L.ext k).vmAddr.toNat := by
  have := (T.piece k hk).lo
  have := (T.piece k hk).hi
  unfold Has; omega

section
variable {L L' : HostLayout} {m m' : GuestMem}

/-- The candidate of a table is that of a table with the same entries. -/
theorem Candidate.of_eq (hn : L'.count = L.count) (he : ∀ k, k < L.count → L'.ext k = L.ext k) {a : UInt64} {k : Nat}
    (h : Candidate L a k) : Candidate L' a k :=
  ⟨by rw [hn]; exact h.lt, by rw [he k h.lt]; exact h.le, fun j h1 h2 => by
    rw [hn] at h2; rw [he j h2]; exact h.last j h1 h2⟩

theorem word {n : Nat} (h : n < 2 ^ 64) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt h

/-- What two guests on one table have in common to begin with. -/
structure OneTable (L : HostLayout) (m : GuestMem) (L' : HostLayout) (m' : GuestMem) : Prop where
  T     : TableOk L m
  T'    : TableOk L' m'
  R     : Regions m
  R'    : Regions m'
  count : L'.count = L.count
  ext   : ∀ k, k < L.count → L'.ext k = L.ext k
  flat  : ∀ rid, rid ≠ .rodata → (getRegion m' rid).data.size = (getRegion m rid).data.size

theorem OneTable.symm (h : OneTable L m L' m') : OneTable L' m' L m :=
  ⟨h.T', h.T, h.R', h.R, h.count.symm, fun k hk => (h.ext k (by rw [← h.count]; exact hk)).symm, fun rid hr => (h.flat rid hr).symm⟩

/-- An account of the one that shares a byte with an account of the other ends no later. -/
theorem OneTable.stop_le (h : OneTable L m L' m') {i i' : Nat} (hi : i < m.extRegions.size) (hi' : i' < m'.extRegions.size) {b : Nat}
    (hb : Has (m.extRegions[i]!) b) (hb' : Has (m'.extRegions[i']!) b) :
    (m'.extRegions[i']!).vaddr.toNat + (m'.extRegions[i']!).data.size ≤ (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size := by
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨b1, b2⟩ := hb
  obtain ⟨b3, b4⟩ := hb'
  have nw := h.R'.ext_nowrap i' hi'
  have ea := word (n := (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size - 1) (by omega)
  obtain ⟨k, c, hk, -⟩ := h.T.covers i hi (UInt64.ofNat _) 1 (by omega) (by omega) (by rw [ea]; omega) (by rw [ea]; omega)
  obtain ⟨k', c', -, he⟩ := h.T'.covers i' hi' (UInt64.ofNat ((m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size - 1)) 2 (by omega) (by omega)
    (by rw [ea]; omega) (by rw [ea]; omega)
  have e := (c.of_eq h.count h.ext).unique c'
  subst e
  rw [h.ext k c.lt, ea] at he
  have := (h.T.piece k c.lt).hi
  rw [hk] at this
  simp only [regionOf] at this
  omega

/-- And begins no later. -/
theorem OneTable.start_le (h : OneTable L m L' m') {i i' : Nat} (hi : i < m.extRegions.size) (hi' : i' < m'.extRegions.size) {b : Nat}
    (hb : Has (m.extRegions[i]!) b) (hb' : Has (m'.extRegions[i']!) b) :
    (m.extRegions[i]!).vaddr.toNat ≤ (m'.extRegions[i']!).vaddr.toNat := by
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨b1, b2⟩ := hb
  obtain ⟨b3, b4⟩ := hb'
  have nw := h.R'.ext_nowrap i' hi'
  have ea := word (n := (m.extRegions[i]!).vaddr.toNat - 1) (by omega)
  obtain ⟨k, c', -, he⟩ := h.T'.covers i' hi' (UInt64.ofNat ((m.extRegions[i]!).vaddr.toNat - 1)) 2 (by omega) (by omega) (by rw [ea]; omega) (by rw [ea]; omega)
  have hk : k < L.count := by rw [← h.count]; exact c'.lt
  have hle := c'.le
  rw [h.ext k hk, ea] at he hle
  have hlo := (h.T.piece k hk).lo
  have hhi := (h.T.piece k hk).hi
  have e : L.home k = .ext i := h.R.unique (h.T.home k hk) ⟨hi, by simp, by simp⟩ (b := (m.extRegions[i]!).vaddr.toNat)
    ⟨by omega, by omega⟩ (by simp only [regionOf]; exact ⟨Nat.le_refl _, by omega⟩)
  rw [e] at hlo
  simp only [regionOf] at hlo
  omega

/-- So the two are at the same place. -/
theorem OneTable.place (h : OneTable L m L' m') {i i' : Nat} (hi : i < m.extRegions.size) (hi' : i' < m'.extRegions.size) {b : Nat}
    (hb : Has (m.extRegions[i]!) b) (hb' : Has (m'.extRegions[i']!) b) :
    (m'.extRegions[i']!).vaddr.toNat = (m.extRegions[i]!).vaddr.toNat ∧ (m'.extRegions[i']!).data.size = (m.extRegions[i]!).data.size := by
  have h1 := h.stop_le hi hi' hb hb'
  have h2 := h.symm.stop_le hi' hi hb' hb
  have h3 := h.start_le hi hi' hb hb'
  have h4 := h.symm.start_le hi' hi hb' hb
  omega

theorem OneTable.flat_has (h : OneTable L m L' m') {rid : MemRegionId} (hr : rid ≠ .rodata) {b : Nat} (hb : Has (getRegion m rid) b) : Has (getRegion m' rid) b := by
  unfold Has at hb ⊢
  rw [h.R'.flat_vaddr rid hr, h.flat rid hr, ← h.R.flat_vaddr rid hr]; exact hb

/-- An entry that shows an account in the one shows an account in the other. -/
theorem OneTable.kind (h : OneTable L m L' m') {k i : Nat} (hk : k < L.count) (hi : L.home k = .ext i) : ∃ i', L'.home k = .ext i' := by
  have hk' : k < L'.count := by rw [h.count]; exact hk
  rcases h.T'.full k hk' with hp | ⟨i', e, -⟩
  · have f' := h.T'.first hk' hp
    cases e : L'.home k with
    | ext i' => exact ⟨i', rfl⟩
    | table => exact absurd e (h.T'.home k hk').2.1
    | flat rid =>
      exfalso
      have hr : rid ≠ .rodata := fun x => (h.T'.home k hk').2.2 (by rw [e, x])
      rw [e, h.ext k hk] at f'
      rw [h.ext k hk] at hp
      have f := h.T.first hk hp
      have := h.R.unique (h.T.home k hk) (o' := .flat rid) ⟨trivial, by simp, by simpa using hr⟩ f (h.symm.flat_has hr f')
      rw [hi] at this
      cases this
  · exact ⟨i', e⟩

/-- One step of `OneTable.home`: an entry's account has no smaller number in the other. -/
theorem OneTable.home_le (h : OneTable L m L' m') {k i i' : Nat} (hk : k < L.count) (ih : ∀ j, j < k → L'.home j = L.home j)
    (hi : L.home k = .ext i) (hi' : L'.home k = .ext i') : i ≤ i' := by
  refine Nat.le_of_not_lt fun hlt => ?_
  have hk' : k < L'.count := by rw [h.count]; exact hk
  have vi : i < m.extRegions.size := by have := (h.T.home k hk).1; rw [hi] at this; exact this
  have vi' : i' < m'.extRegions.size := by have := (h.T'.home k hk').1; rw [hi'] at this; exact this
  obtain ⟨j, hj, ej⟩ := h.T.seen i' (by omega)
  have hjk : j < k := by
    rcases Nat.lt_trichotomy j k with h1 | rfl | h1
    · exact h1
    · rw [hi] at ej; injection ej; omega
    · rcases h.T.order k j i i' h1 hj hi ej with h2 | h2 <;> omega
  have ej' : L'.home j = .ext i' := (ih j hjk).trans ej
  have hz : (m'.extRegions[i']!).data.size ≠ 0 := by
    rcases h.T'.order j k i' i' hjk hk' ej' hi' with h2 | h2
    · omega
    · exact h2.2
  have len : ∀ x, x < L.count → L'.home x = .ext i' → 0 < (L.ext x).len.toNat := fun x hx ex => by
    rcases h.T'.full x (by rw [h.count]; exact hx) with h1 | ⟨y, h1, h2⟩
    · rw [h.ext x hx] at h1; exact h1
    · rw [ex] at h1; injection h1 with h1; subst h1; exact absurd h2 hz
  have fk := h.T.first hk (len k hk hi')
  have fj := h.T.first hj (len j hj ej')
  have fk' := h.T'.first hk' (by rw [h.ext k hk]; exact len k hk hi')
  have fj' := h.T'.first (by rw [h.count]; exact hj) (by rw [h.ext j hj]; exact len j hj ej')
  rw [hi] at fk; rw [ej] at fj; rw [hi', h.ext k hk] at fk'; rw [ej', h.ext j hj] at fj'
  simp only [regionOf] at fk fj fk' fj'
  have p1 := h.place vi vi' fk fk'
  have p2 := h.place (by omega) vi' fj fj'
  have : Owner.ext i = .ext i' := h.R.unique ⟨vi, by simp, by simp⟩ ⟨show i' < m.extRegions.size by omega, by simp, by simp⟩ (b := (m.extRegions[i]!).vaddr.toNat)
    (by simp only [regionOf]; exact ⟨Nat.le_refl _, by omega⟩) (by simp only [regionOf]; exact ⟨by omega, by omega⟩)
  injection this; omega

/-- **An entry shows the same region in both.** -/
theorem OneTable.home (h : OneTable L m L' m') : ∀ k, k < L.count → L'.home k = L.home k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have hk' : k < L'.count := by rw [h.count]; exact hk
    have ih' : ∀ j, j < k → L'.home j = L.home j := fun j hj => ih j hj (by omega)
    cases e : L.home k with
    | table => exact absurd e (h.T.home k hk).2.1
    | ext i =>
      obtain ⟨i', e'⟩ := h.kind hk e
      have h1 := h.home_le hk ih' e e'
      have h2 := h.symm.home_le hk' (fun j hj => (ih' j hj).symm) e' e
      rw [e', Nat.le_antisymm h1 h2]
    | flat rid =>
      have hr : rid ≠ .rodata := fun x => (h.T.home k hk).2.2 (by rw [e, x])
      cases e' : L'.home k with
      | table => exact absurd e' (h.T'.home k hk').2.1
      | ext i' => obtain ⟨i, x⟩ := h.symm.kind hk' e'; rw [e] at x; cases x
      | flat rid' =>
        have hr' : rid' ≠ .rodata := fun x => (h.T'.home k hk').2.2 (by rw [e', x])
        have hp : 0 < (L.ext k).len.toNat := by
          rcases h.T.full k hk with h1 | ⟨i, h1, -⟩
          · exact h1
          · rw [e] at h1; cases h1
        have f := h.T.first hk hp
        have f' := h.T'.first hk' (by rw [h.ext k hk]; exact hp)
        rw [e] at f
        rw [e', h.ext k hk] at f'
        exact h.R'.unique (o := .flat rid') (o' := .flat rid) ⟨trivial, by simp, by simpa using hr'⟩ ⟨trivial, by simp, by simpa using hr⟩ f' (h.flat_has hr f)

theorem OneTable.flat_le (h : OneTable L m L' m') {rid : MemRegionId} (hr : rid ≠ .rodata) (ho : L'.opened rid = L.opened rid)
    (hz : (getRegion m rid).data.size ≠ 0) (hw : (getRegion m rid).writable = true) : (getRegion m' rid).writable = true := by
  by_cases h0 : L.opened rid = 0
  · have nw : (getRegion m rid).vaddr.toNat + (getRegion m rid).data.size ≤ 2 ^ 64 := by
      have h1 := h.R.flat_size rid hr
      have h2 : (flatBase rid).toNat ≤ 4 * 2 ^ 32 := by cases rid <;> decide
      rw [h.R.flat_vaddr rid hr]; omega
    obtain ⟨k, c, hk, -⟩ := h.T.shut rid hr hw (by omega) (getRegion m rid).vaddr 1 (by omega) (by omega) (Nat.le_refl _) (by omega)
    have p := h.T.piece k c.lt
    have p' := h.T'.piece k (by rw [h.count]; exact c.lt)
    rw [h.home k c.lt, hk, h.ext k c.lt] at p'
    rw [hk] at p
    exact p'.writable_iff.mpr (p.writable_iff.mp hw)
  · exact h.T'.opened_rw (by omega)

/-- **A flat region with bytes has one access right in both**: it is open, or the table tells. -/
theorem OneTable.flat_rw (h : OneTable L m L' m') {rid : MemRegionId} (hr : rid ≠ .rodata) (ho : L'.opened rid = L.opened rid)
    (hz : (getRegion m rid).data.size ≠ 0) : (getRegion m' rid).writable = (getRegion m rid).writable := by
  have h1 := h.flat_le hr ho hz
  have h2 := h.symm.flat_le hr ho.symm (by rw [h.flat rid hr]; exact hz)
  cases x : (getRegion m rid).writable with
  | true => exact h1 x
  | false =>
    cases y : (getRegion m' rid).writable with
    | false => rfl
    | true => exact absurd (h2 y) (by rw [x]; decide)

theorem OneTable.size (h : OneTable L m L' m') : m'.extRegions.size = m.extRegions.size := by
  have key : ∀ {L L' : HostLayout} {m m' : GuestMem}, OneTable L m L' m' → m.extRegions.size ≤ m'.extRegions.size := by
    intro L L' m m' h
    refine Nat.le_of_not_lt fun hlt => ?_
    obtain ⟨k, hk, e⟩ := h.T.seen _ hlt
    have v := (h.T'.home k (by rw [h.count]; exact hk)).1
    rw [h.home k hk, e] at v
    exact absurd v (Nat.lt_irrefl _)
  exact Nat.le_antisymm (key h.symm) (key h)

/-- **The accounts are the same**, in address, size, access right and place in host memory. -/
theorem OneTable.same (h : OneTable L m L' m') {i : Nat} (hi : i < m.extRegions.size) :
    (m'.extRegions[i]!).vaddr = (m.extRegions[i]!).vaddr ∧ (m'.extRegions[i]!).data.size = (m.extRegions[i]!).data.size ∧
      (m'.extRegions[i]!).writable = (m.extRegions[i]!).writable ∧ L'.acct i = L.acct i := by
  have hi' : i < m'.extRegions.size := by rw [h.size]; exact hi
  obtain ⟨k, hk, e⟩ := h.T.seen i hi
  have hk' : k < L'.count := by rw [h.count]; exact hk
  have e' : L'.home k = .ext i := (h.home k hk).trans e
  have p := h.T.piece k hk
  have p' := h.T'.piece k hk'
  rw [e] at p
  rw [e', h.ext k hk] at p'
  simp only [regionOf, HostLayout.base] at p p'
  have at_ : (m'.extRegions[i]!).vaddr.toNat = (m.extRegions[i]!).vaddr.toNat ∧ (m'.extRegions[i]!).data.size = (m.extRegions[i]!).data.size := by
    by_cases hp : 0 < (L.ext k).len.toNat
    · have f := h.T.first hk hp
      have f' := h.T'.first hk' (by rw [h.ext k hk]; exact hp)
      rw [e] at f
      rw [e', h.ext k hk] at f'
      exact h.place hi hi' f f'
    · have z : (m.extRegions[i]!).data.size = 0 := by
        rcases h.T.full k hk with h1 | ⟨j, h1, h2⟩
        · exact absurd h1 hp
        · rw [e] at h1; injection h1 with h1; subst h1; exact h2
      have z' : (m'.extRegions[i]!).data.size = 0 := by
        rcases h.T'.full k hk' with h1 | ⟨j, h1, h2⟩
        · rw [h.ext k hk] at h1; exact absurd h1 hp
        · rw [e'] at h1; injection h1 with h1; subst h1; exact h2
      have h1 := p.lo; have h2 := p.hi; have h3 := p'.lo; have h4 := p'.hi
      omega
  refine ⟨UInt64.toNat_inj.mp at_.1, at_.2, ?_, ?_⟩
  · have w := p.writable_iff
    have w' := p'.writable_iff
    cases x : (m.extRegions[i]!).writable <;> cases y : (m'.extRegions[i]!).writable
    · rfl
    · exact absurd (w.mpr (w'.mp y)) (by rw [x]; decide)
    · exact absurd (w'.mpr (w.mp x)) (by rw [y]; decide)
    · rfl
  · have q := p.host
    have q' := p'.host
    rw [at_.1] at q'
    have := q.symm.trans q'
    unfold Addr.add at this
    generalize BitVec.ofNat 64 _ = z at this
    generalize L.acct i = x at this ⊢
    generalize L'.acct i = y at this ⊢
    bv_omega

end

/-- The host address of a guest byte does not depend on the entry that shows it. -/
theorem Piece.at_ {g : MemRegion} {p : Addr} {e : ExtEntry} (h : Piece g p e) {a : Nat} (ha : e.vmAddr.toNat ≤ a) :
    e.hostPtr.add (a - e.vmAddr.toNat) = p.add (a - g.vaddr.toNat) := by
  have := h.lo
  rw [h.host, addr_add_add]
  congr 1; omega

/-- The span of a region is where its bytes start, and as long as the region. -/
theorem span_of_ne {L : HostLayout} {m : GuestMem} {o : Owner} (h : o ≠ .table) : span L m o = ⟨L.base o, (regionOf m o).data.size⟩ := by
  cases o <;> first | rfl | exact absurd rfl h

theorem owns_of_valid {L : HostLayout} {m : GuestMem} {o : Owner} (h : o.Valid m) : L.Owns m (span L m o) := by
  cases o with
  | flat rid => exact .flat rid
  | table => exact .table
  | ext i => exact .ext i h

/-- What an entry shows is in the region's own span. -/
theorem TableOk.owned {L : HostLayout} {m : GuestMem} (T : TableOk L m) {k : Nat} (hk : k < L.count) {a n : Nat}
    (hle : (L.ext k).vmAddr.toNat ≤ a) (hb : a - (L.ext k).vmAddr.toNat + n ≤ (L.ext k).len.toNat) :
    L.Owns m (span L m (L.home k)) ∧ Addr.add (L.ext k).hostPtr (a - (L.ext k).vmAddr.toNat) =
        Addr.add (span L m (L.home k)).base (a - (regionOf m (L.home k)).vaddr.toNat) ∧
      a - (regionOf m (L.home k)).vaddr.toNat + n ≤ (span L m (L.home k)).len := by
  have h := T.home k hk
  have p := T.piece k hk
  refine ⟨owns_of_valid h.1, ?_, ?_⟩ <;> rw [span_of_ne h.2.1]
  · exact p.at_ hle
  · have := p.lo; have := p.hi; show _ ≤ (regionOf m (L.home k)).data.size; omega

/-- The physical table facts used by both load helpers, independently of how
a host records the remaining readable extent. -/
class ReadableTable (P : HostLayout → GuestMem → Prop) : Prop where
  home : ∀ {L m}, P L m → ∀ k, k < L.count →
    (L.home k).Valid m ∧ L.home k ≠ .table ∧ L.home k ≠ .flat .rodata
  piece : ∀ {L m}, P L m → ∀ k, k < L.count →
    Piece (regionOf m (L.home k)) (L.base (L.home k)) (L.ext k)
  mono : ∀ {L m}, P L m → ∀ j k, j ≤ k → k < L.count →
    (L.ext j).vmAddr.toNat ≤ (L.ext k).vmAddr.toNat
  covers : ∀ {L m}, P L m → ∀ i, i < m.extRegions.size → ∀ (a : UInt64) (n : Nat), 1 ≤ n → n ≤ 8 →
    (m.extRegions[i]!).vaddr.toNat ≤ a.toNat →
    a.toNat + n ≤ (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size →
    ∃ k, Candidate L a k ∧ L.home k = .ext i ∧
      (a.toNat + n ≤ (L.ext k).vmAddr.toNat + (L.ext k).len.toNat ∨ (L.ext k).flags &&& 8 ≠ 0)

instance : ReadableTable TableOk where
  home h := h.home
  piece h := h.piece
  mono h := h.mono
  covers h i hi a n h1 h8 lo stop :=
    let ⟨k, c, e, b⟩ := h.covers i hi a n h1 h8 lo stop
    ⟨k, c, e, .inl b⟩

theorem ReadableTable.owned {P : HostLayout → GuestMem → Prop} [ReadableTable P] {L : HostLayout} {m : GuestMem} (T : P L m) {k : Nat} (hk : k < L.count) {a n : Nat}
    (hle : (L.ext k).vmAddr.toNat ≤ a) (hb : a - (L.ext k).vmAddr.toNat + n ≤ (L.ext k).len.toNat) :
    L.Owns m (span L m (L.home k)) ∧ Addr.add (L.ext k).hostPtr (a - (L.ext k).vmAddr.toNat) =
        Addr.add (span L m (L.home k)).base (a - (regionOf m (L.home k)).vaddr.toNat) ∧
      a - (regionOf m (L.home k)).vaddr.toNat + n ≤ (span L m (L.home k)).len := by
  have h := ReadableTable.home T k hk
  have p := ReadableTable.piece T k hk
  refine ⟨owns_of_valid h.1, ?_, ?_⟩ <;> rw [span_of_ne h.2.1]
  · exact p.at_ hle
  · have := p.lo; have := p.hi; show _ ≤ (regionOf m (L.home k)).data.size; omega

/-- An empty table serves a guest without accounts whose flat regions are open. -/
theorem TableOk.empty {L : HostLayout} {m : GuestMem} (hc : L.count = 0) (hm : m.extRegions.size = 0)
    (ho : ∀ rid, L.opened rid = if (getRegion m rid).writable then (getRegion m rid).data.size else 0) : TableOk L m where
  home k hk := absurd hk (by omega)
  piece k hk := absurd hk (by omega)
  mono _ k _ hk := absurd hk (by omega)
  covers i hi := absurd hi (by omega)
  seen i hi := absurd hi (by omega)
  order _ k _ _ _ hk := absurd hk (by omega)
  full k hk := absurd hk (by omega)
  opened rid := Nat.le_of_eq (ho rid)
  shut rid hr hw h := by rw [ho rid, hw] at h; exact absurd h (Nat.lt_irrefl _)

/-! ## What a store leaves alone -/

/-- Two regions at the same place, with the same access right. -/
def SameSpot (g g' : MemRegion) : Prop := g'.vaddr = g.vaddr ∧ g'.data.size = g.data.size ∧ g'.writable = g.writable

/-- Two guests with the same regions, whatever is in them. -/
structure SameShape (m m' : GuestMem) : Prop where
  flat  : ∀ rid, SameSpot (getRegion m rid) (getRegion m' rid)
  count : m'.extRegions.size = m.extRegions.size
  ext   : ∀ i, i < m.extRegions.size → SameSpot (m.extRegions[i]!) (m'.extRegions[i]!)

theorem SameShape.symm {m m' : GuestMem} (h : SameShape m m') : SameShape m' m :=
  ⟨fun rid => ⟨(h.flat rid).1.symm, (h.flat rid).2.1.symm, (h.flat rid).2.2.symm⟩, h.count.symm, fun i hi => by
    have := h.ext i (by rw [← h.count]; exact hi)
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩⟩

theorem SameShape.valid {m m' : GuestMem} (h : SameShape m m') {o : Owner} : o.Valid m' ↔ o.Valid m := by
  cases o with
  | ext i => show i < _ ↔ i < _; rw [h.count]
  | _ => exact Iff.rfl

theorem SameShape.region {m m' : GuestMem} (h : SameShape m m') {o : Owner} (ho : o.Valid m) : SameSpot (regionOf m o) (regionOf m' o) := by
  cases o with
  | flat rid => exact h.flat rid
  | table => exact ⟨rfl, rfl, rfl⟩
  | ext i => exact h.ext i ho

theorem Piece.congr {g g' : MemRegion} {p : Addr} {e : ExtEntry} (h : Piece g p e) (s : SameSpot g g') : Piece g' p e :=
  ⟨by rw [s.1]; exact h.lo, by rw [s.1, s.2.1]; exact h.hi, by rw [s.1]; exact h.host, by rw [s.2.2]; exact h.writable_iff⟩

/-- **A table serves every guest of the same shape.** -/
theorem TableOk.congr {L : HostLayout} {m m' : GuestMem} (T : TableOk L m) (h : SameShape m m') : TableOk L m' where
  home k hk := by have := T.home k hk; exact ⟨h.valid.mpr this.1, this.2⟩
  piece k hk := (T.piece k hk).congr (h.region (T.home k hk).1)
  mono := T.mono
  covers i hi a n h1 h2 h3 h4 := by
    have hi' : i < m.extRegions.size := by rw [← h.count]; exact hi
    have s := h.ext i hi'
    rw [s.1] at h3 h4; rw [s.2.1] at h4
    exact T.covers i hi' a n h1 h2 h3 h4
  seen i hi := T.seen i (by rw [← h.count]; exact hi)
  order j k i i' h1 h2 h3 h4 := by
    have v := (T.home j (by omega)).1
    rw [h3] at v
    rw [(h.ext i v).2.1]; exact T.order j k i i' h1 h2 h3 h4
  full k hk := (T.full k hk).imp_right fun ⟨i, h1, h2⟩ => by
    have v := (T.home k hk).1
    rw [h1] at v
    exact ⟨i, h1, by rw [(h.ext i v).2.1]; exact h2⟩
  opened rid := by rw [(h.flat rid).2.1, (h.flat rid).2.2]; exact T.opened rid
  shut rid hr h1 h2 a n h3 h4 h5 h6 := by
    have s := h.flat rid
    rw [s.1] at h5 h6; rw [s.2.1] at h6 h2; rw [s.2.2] at h1
    exact T.shut rid hr h1 h2 a n h3 h4 h5 h6

theorem Regions.congr {m m' : GuestMem} (R : Regions m) (h : SameShape m m') : Regions m' where
  flat_vaddr rid hr := (h.flat rid).1.trans (R.flat_vaddr rid hr)
  flat_size rid hr := by rw [(h.flat rid).2.1]; exact R.flat_size rid hr
  ext_sorted i j h1 h2 := by
    have hj : j < m.extRegions.size := by rw [← h.count]; exact h2
    rw [(h.ext i (by omega)).1, (h.ext i (by omega)).2.1, (h.ext j hj).1]; exact R.ext_sorted i j h1 hj
  ext_nowrap i hi := by
    have hi' : i < m.extRegions.size := by rw [← h.count]; exact hi
    rw [(h.ext i hi').1, (h.ext i hi').2.1]; exact R.ext_nowrap i hi'
  ext_flat_disj i hi rid := by
    have hi' : i < m.extRegions.size := by rw [← h.count]; exact hi
    have := R.ext_flat_disj i hi' rid
    unfold guestDisjoint at this ⊢
    rw [(h.ext i hi').1, (h.ext i hi').2.1, (h.flat rid).1, (h.flat rid).2.1]; exact this

#trjitt_verify_axioms TableOk.congr
/-! ## Opening a flat region -/

/-- `L` with the first `n` bytes of flat region `rid` open to stores. -/
def openAll (L : HostLayout) (rid : MemRegionId) (n : Nat) : HostLayout := { L with opened := fun r => if r = rid then n else L.opened r }

section
variable {L : HostLayout} {m : GuestMem} {rid : MemRegionId} {n : Nat}

theorem openAll_owns {sp : HostSpan} (h : (openAll L rid n).Owns m sp) : L.Owns m sp := by
  cases h with
  | flat r => exact .flat r
  | table => exact .table
  | ext i hi => exact .ext i hi

theorem openAll_table (T : TableOk L m) (hr : rid ≠ .rodata) (hw : (getRegion m rid).writable = true) (hn : n = (getRegion m rid).data.size) :
    TableOk (openAll L rid n) m := by
  have cand : ∀ {a k}, Candidate L a k → Candidate (openAll L rid n) a k := fun c => Candidate.of_eq (L := L) (L' := openAll L rid n) rfl (fun _ _ => rfl) c
  refine ⟨T.home, T.piece, T.mono, fun i hi a w h1 h2 h3 h4 => ?_, T.seen, T.order, T.full, fun r => ?_, fun r hr' hw' h a w h1 h2 h3 h4 => ?_⟩
  · obtain ⟨k, c, h5, h6⟩ := T.covers i hi a w h1 h2 h3 h4
    exact ⟨k, cand c, h5, h6⟩
  · show (if r = rid then n else L.opened r) ≤ _
    split
    · next e => subst e; rw [hw, hn]; exact Nat.le_refl _
    · exact T.opened r
  · have h : (if r = rid then n else L.opened r) < (getRegion m r).data.size := h
    by_cases e : r = rid
    · rw [ite_eq_left e, hn, e] at h; exact absurd h (Nat.lt_irrefl _)
    · rw [ite_eq_right e] at h
      obtain ⟨k, c, h5, h6⟩ := T.shut r hr' hw' h a w h1 h2 h3 h4
      exact ⟨k, cand c, h5, h6⟩

end

#trjitt_verify_axioms openAll_table

/-! ## Reading the accounts off the table -/

/-- **The host holds the accounts of `m`**, as the layout `L` has them: `entry k e` says that entry `k` of the table in host memory is `e`,
    `byte a` is the byte at `a`, and `count` is the number of entries. An entry shows a piece of an account, at the host address it names; every
    byte of an account is in some entry (`AccountsAt.shown`). -/
structure AccountsAt (entry : Nat → ExtEntry → Prop) (byte : Addr → BitVec 8) (count : BitVec 64) (m : GuestMem) (L : HostLayout) : Prop where
  count   : count = BitVec.ofNat 64 L.count
  small   : L.count < 2 ^ 64
  entries : ∀ k, k < L.count → entry k (L.ext k)
  table   : TableOk L m
  regions : Regions m
  bytes   : ∀ i, i < m.extRegions.size → ∀ k, k < (m.extRegions[i]!).data.size → byte ((L.acct i).add k) = ((m.extRegions[i]!).data.get! k).toBitVec

section
variable {entry : Nat → ExtEntry → Prop} {byte : Addr → BitVec 8} {count : BitVec 64} {m m' : GuestMem} {L L' : HostLayout}

/-- Byte `j` of account `i` is behind an entry of the table that holds its guest address. -/
theorem AccountsAt.shown (h : AccountsAt entry byte count m L) {i j : Nat} (hi : i < m.extRegions.size) (hj : j < (m.extRegions[i]!).data.size) :
    ∃ k e, k < L.count ∧ entry k e ∧ e.vmAddr.toNat ≤ (m.extRegions[i]!).vaddr.toNat + j ∧
      (m.extRegions[i]!).vaddr.toNat + j < e.vmAddr.toNat + e.len.toNat ∧
      byte (e.hostPtr.add ((m.extRegions[i]!).vaddr.toNat + j - e.vmAddr.toNat)) = ((m.extRegions[i]!).data.get! j).toBitVec := by
  have nw := h.regions.ext_nowrap i hi
  have ea := word (n := (m.extRegions[i]!).vaddr.toNat + j) (by omega)
  obtain ⟨k, c, hh, he⟩ := h.table.covers i hi (UInt64.ofNat ((m.extRegions[i]!).vaddr.toNat + j)) 1 (by omega) (by omega) (by omega) (by omega)
  have hle := c.le
  rw [ea] at hle he
  refine ⟨k, L.ext k, c.lt, h.entries k c.lt, hle, by omega, ?_⟩
  have p := h.table.piece k c.lt
  rw [hh] at p
  rw [p.at_ hle]
  simp only [regionOf, HostLayout.base, Nat.add_sub_cancel_left]
  exact h.bytes i hi j hj

theorem bytes_ext {x y : ByteArray} (hs : y.size = x.size) (hb : ∀ i, i < x.size → (x.get! i).toBitVec = (y.get! i).toBitVec) : x = y := by
  refine ByteArray.ext (Array.ext hs.symm fun i h1 h2 => ?_)
  have e := UInt8.toBitVec_inj.mp (hb i h1)
  have e1 : x.get! i = x.data[i] := getElem!_pos x.data i h1
  have e2 : y.get! i = y.data[i] := getElem!_pos y.data i h2
  rw [← e1, ← e2]; exact e

/-- **What is read is one memory**: two guests that a host state holds have the same accounts. -/
theorem AccountsAt.unique (one : ∀ k e e', entry k e → entry k e' → e = e') (h : AccountsAt entry byte count m L) (h' : AccountsAt entry byte count m' L')
    (flat : ∀ rid, rid ≠ .rodata → (getRegion m' rid).data.size = (getRegion m rid).data.size) : m'.extRegions = m.extRegions := by
  have hn : L'.count = L.count := by
    have e := congrArg BitVec.toNat (h'.count.symm.trans h.count)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h'.small, Nat.mod_eq_of_lt h.small] at e
    exact e
  have o : OneTable L m L' m' := ⟨h.table, h'.table, h.regions, h'.regions, hn,
    fun k hk => one k _ _ (h'.entries k (by rw [hn]; exact hk)) (h.entries k hk), flat⟩
  refine Array.ext o.size fun i h1 h2 => ?_
  obtain ⟨e1, e2, e3, e4⟩ := o.same h2
  have b := h.bytes i h2
  have b' := h'.bytes i h1
  rw [e4] at b'
  rw [getElem!_pos m.extRegions i h2] at e1 e2 e3 b
  rw [getElem!_pos m'.extRegions i h1] at e1 e2 e3 b'
  have e5 : m'.extRegions[i].data = m.extRegions[i].data := (bytes_ext e2 fun k hk => (b k hk).symm.trans (b' k (by rw [e2]; exact hk))).symm
  cases hx : m'.extRegions[i]; cases hy : m.extRegions[i]
  rw [hx, hy] at e1 e3 e5
  cases e1; cases e3; cases e5; rfl

end

#trjitt_verify_axioms AccountsAt.shown
#trjitt_verify_axioms AccountsAt.unique
#trjitt_verify_axioms Regions.unique
#trjitt_verify_axioms OneTable.home
#trjitt_verify_axioms OneTable.flat_rw
#trjitt_verify_axioms OneTable.same

end Trjitt.Backend.X64HostOracle
