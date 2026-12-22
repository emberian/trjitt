import Trjitt.Backend.X64StoreFaultGuest

/-!
# Guest stores from the region layout alone

Which region decides a guest store depends only on where the guest's regions lie, not on the host.
`GuestRegions` is that layout; both backends' memory mappings imply it.
-/

namespace Trjitt.Backend.GuestStore

open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim Trjitt.Ir
open Trjitt.Backend.X64HostOracle (flatBase guestDisjoint GuestExtStoreOk)
open Trjitt.Backend.X64StoreFaultGuest (Within offsetOf_eq_some_iff offsetOf_eq_none_iff offsetOf_of_within
  flatTag flatBase_toNat storeWithCfg_eq_store findExtRegionIdxGo_none findExtRegionIdx_none_of_not_within)

/-- Where the guest's regions lie. -/
structure GuestRegions (m : GuestMem) : Prop where
  flat_vaddr    : ∀ rid, rid ≠ .rodata → (getRegion m rid).vaddr = flatBase rid
  flat_size     : ∀ rid, rid ≠ .rodata → (getRegion m rid).data.size ≤ 2 ^ 32
  ext_sorted    : ∀ i j, i < j → j < m.extRegions.size →
                    (m.extRegions[i]!).vaddr.toNat + (m.extRegions[i]!).data.size ≤
                      (m.extRegions[j]!).vaddr.toNat
  ext_flat_disj : ∀ i, i < m.extRegions.size → ∀ rid,
                    guestDisjoint (m.extRegions[i]!) (getRegion m rid)

variable {m : GuestMem} {cfg : AgaveConfig}

/-- For a flat region with a store view, containment is the native test: the tag matches and
    the low 32 bits of the address fit. -/
theorem flat_within_iff (hm : GuestRegions m) {rid : MemRegionId}
    (hrid : rid ≠ .rodata) {addr : UInt64} {len : Nat} (hlen : 1 ≤ len) :
    Within (getRegion m rid) addr len ↔
      addr.toNat / 2 ^ 32 = flatTag rid ∧
      addr.toNat % 2 ^ 32 + len ≤ (getRegion m rid).data.size := by
  have hv := hm.flat_vaddr rid hrid
  have hs := hm.flat_size rid hrid
  have hb := flatBase_toNat rid
  unfold Within
  rw [hv, hb]
  constructor
  · rintro ⟨h1, h2⟩
    have hlt : addr.toNat - flatTag rid * 2 ^ 32 < 2 ^ 32 := by omega
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    have := Nat.div_add_mod addr.toNat (2 ^ 32)
    constructor <;> omega

/-- Two distinct flat regions with a store view never contain the same access. -/
theorem flat_within_unique (hm : GuestRegions m) {rid rid' : MemRegionId}
    (hrid : rid ≠ .rodata) (hrid' : rid' ≠ .rodata) (hne : rid ≠ rid') {addr : UInt64}
    {len : Nat} (hlen : 1 ≤ len) (h : Within (getRegion m rid) addr len) :
    ¬ Within (getRegion m rid') addr len := by
  intro h'
  have h1 := ((flat_within_iff hm hrid hlen).mp h).1
  have h2 := ((flat_within_iff hm hrid' hlen).mp h').1
  rw [h1] at h2
  cases rid <;> cases rid' <;> simp_all [flatTag]

/-- An access inside an ext region is inside no flat region, `rodata` included. -/
theorem ext_within_not_flat (hm : GuestRegions m) {i : Nat}
    (hi : i < m.extRegions.size) {addr : UInt64} {len : Nat} (hlen : 1 ≤ len)
    (h : Within (m.extRegions[i]!) addr len) (rid : MemRegionId) :
    ¬ Within (getRegion m rid) addr len := by
  intro h'
  have hd := hm.ext_flat_disj i hi rid
  unfold guestDisjoint at hd
  obtain ⟨a1, a2⟩ := h
  obtain ⟨b1, b2⟩ := h'
  omega

/-- At most one ext region contains an access. -/
theorem ext_within_unique (hm : GuestRegions m) {i j : Nat}
    (hi : i < m.extRegions.size) (hj : j < m.extRegions.size) {addr : UInt64} {len : Nat}
    (hlen : 1 ≤ len) (h : Within (m.extRegions[i]!) addr len)
    (h' : Within (m.extRegions[j]!) addr len) : i = j := by
  obtain ⟨a1, a2⟩ := h
  obtain ⟨b1, b2⟩ := h'
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · have := hm.ext_sorted i j hlt hj; omega
  · exact heq
  · have := hm.ext_sorted j i hgt hi; omega

/-- The linear scan of the guest semantics finds the region that contains the access. -/
theorem findExtRegionIdx_of_within (hm : GuestRegions m) {i : Nat}
    (hi : i < m.extRegions.size) {addr len : UInt64} (hlen : 1 ≤ len.toNat)
    (h : Within (m.extRegions[i]!) addr len.toNat) :
    findExtRegionIdx m.extRegions addr len =
      some (i, addr.toNat - (m.extRegions[i]!).vaddr.toNat) := by
  cases hf : findExtRegionIdx m.extRegions addr len with
  | none =>
    have := findExtRegionIdxGo_none m.extRegions addr len 0 hf i (Nat.zero_le _) hi
    exact absurd h (offsetOf_eq_none_iff.mp this)
  | some p =>
    obtain ⟨idx, off⟩ := p
    obtain ⟨hlt, hhit, _⟩ := findExtRegionIdx_bounds hf
    obtain ⟨hw, hoff⟩ := offsetOf_eq_some_iff.mp hhit
    have heq := ext_within_unique hm hlt hi hlen hw h
    subst heq; subst hoff; rfl

/-- A store inside a flat region with a store view is decided by that region alone. -/
theorem store_flat (hm : GuestRegions m)
    (hcfg : cfg.enableStackFrameGaps = false) {rid : MemRegionId} (hrid : rid ≠ .rodata)
    {w : MemWidth} {addr : UInt64} (v : UInt64)
    (hin : Within (getRegion m rid) addr w.bytes.toNat) :
    m.storeWithCfg cfg w addr v =
      if (getRegion m rid).writable then
        some (writeRegionBytes m rid (addr.toNat - (getRegion m rid).vaddr.toNat) w v)
      else none := by
  rw [storeWithCfg_eq_store hcfg]
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  have hself := offsetOf_of_within hin
  have hother : ∀ rid', rid' ≠ .rodata → rid ≠ rid' →
      (getRegion m rid').offsetOf addr w.bytes = none := fun rid' h1 h2 =>
    offsetOf_eq_none_iff.mpr (flat_within_unique hm hrid h1 h2 hpos hin)
  cases rid with
  | rodata => exact absurd rfl hrid
  | stack =>
    simp only [getRegion] at hself ⊢
    simp only [GuestMem.store, hself]
    rfl
  | input =>
    have h1 := hother .stack (by decide) (by decide)
    simp only [getRegion] at hself h1 ⊢
    simp only [GuestMem.store, hself, h1]
    rfl
  | heap =>
    have h1 := hother .stack (by decide) (by decide)
    have h2 := hother .input (by decide) (by decide)
    simp only [getRegion] at hself h1 h2 ⊢
    simp only [GuestMem.store, hself, h1, h2]
    rfl

/-- A store inside an ext region is decided by that region alone. -/
theorem store_ext (hm : GuestRegions m)
    (hcfg : cfg.enableStackFrameGaps = false) {i : Nat} (hi : i < m.extRegions.size)
    {w : MemWidth} {addr : UInt64} (v : UInt64)
    (hin : Within (m.extRegions[i]!) addr w.bytes.toNat) :
    m.storeWithCfg cfg w addr v =
      if (m.extRegions[i]!).writable then
        some (writeExtRegionBytes m i (addr.toNat - (m.extRegions[i]!).vaddr.toNat) w v)
      else none := by
  rw [storeWithCfg_eq_store hcfg]
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  have hnf : ∀ rid, (getRegion m rid).offsetOf addr w.bytes = none := fun rid =>
    offsetOf_eq_none_iff.mpr (ext_within_not_flat hm hi hpos hin rid)
  have h1 := hnf .stack
  have h2 := hnf .input
  have h3 := hnf .heap
  have h4 := hnf .rodata
  have hfind := findExtRegionIdx_of_within hm hi hpos hin
  have hne : m.extRegions.isEmpty = false := by
    simp only [Array.isEmpty_eq_false_iff]
    intro h0; rw [h0] at hi; exact absurd hi (by simp)
  simp only [getRegion] at h1 h2 h3 h4
  simp only [GuestMem.store, h1, h2, h3, h4, hne, storeExtRegions, hfind, Bool.false_eq_true,
    ↓reduceIte]
  by_cases hw : (m.extRegions[i]!).writable = true
  · simp only [ite_eq_left hw]; rfl
  · simp only [ite_eq_right hw]

/-- A store fails when every flat region with a store view that contains it is read-only and
    no ext region contains it. -/
theorem store_none (hm : GuestRegions m)
    (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {addr : UInt64} (v : UInt64)
    (hflat : ∀ rid, rid ≠ .rodata → Within (getRegion m rid) addr w.bytes.toNat →
      (getRegion m rid).writable = false)
    (hext : ∀ i, i < m.extRegions.size → ¬ Within (m.extRegions[i]!) addr w.bytes.toNat) :
    m.storeWithCfg cfg w addr v = none := by
  by_cases hex : ∃ rid, rid ≠ .rodata ∧ Within (getRegion m rid) addr w.bytes.toNat
  · obtain ⟨rid, hrid, hin⟩ := hex
    rw [store_flat hm hcfg hrid v hin, hflat rid hrid hin]
    rfl
  · have hnf : ∀ rid, rid ≠ .rodata → (getRegion m rid).offsetOf addr w.bytes = none :=
      fun rid hrid => offsetOf_eq_none_iff.mpr (fun hin => hex ⟨rid, hrid, hin⟩)
    have h1 := hnf .stack (by decide)
    have h2 := hnf .input (by decide)
    have h3 := hnf .heap (by decide)
    have hfind := findExtRegionIdx_none_of_not_within (m := m) (addr := addr) (len := w.bytes) hext
    rw [storeWithCfg_eq_store hcfg]
    simp only [getRegion] at h1 h2 h3
    simp only [GuestMem.store, h1, h2, h3, storeExtRegions, hfind]
    split
    · rfl
    · split <;> simp

/-- A guest store succeeds exactly when a writable flat region or a writable ext region
    contains it. -/
theorem store_isSome_iff (hm : GuestRegions m)
    (hcfg : cfg.enableStackFrameGaps = false) (w : MemWidth) (addr v : UInt64) :
    (m.storeWithCfg cfg w addr v).isSome = true ↔
      ((∃ rid, rid ≠ .rodata ∧ (getRegion m rid).writable = true ∧
          Within (getRegion m rid) addr w.bytes.toNat) ∨
        GuestExtStoreOk m addr w.bytes.toNat) := by
  constructor
  · intro h
    by_cases hf : ∃ rid, rid ≠ .rodata ∧ Within (getRegion m rid) addr w.bytes.toNat
    · obtain ⟨rid, hrid, hin⟩ := hf
      rw [store_flat hm hcfg hrid v hin] at h
      cases hw : (getRegion m rid).writable
      · rw [hw] at h; simp at h
      · exact Or.inl ⟨rid, hrid, hw, hin⟩
    · by_cases he : ∃ i, i < m.extRegions.size ∧ Within (m.extRegions[i]!) addr w.bytes.toNat
      · obtain ⟨i, hi, hin⟩ := he
        rw [store_ext hm hcfg hi v hin] at h
        cases hw : (m.extRegions[i]!).writable
        · rw [hw] at h; simp at h
        · exact Or.inr ⟨i, hi, hw, hin.1, hin.2⟩
      · rw [store_none hm hcfg v (fun rid hrid hin => absurd ⟨rid, hrid, hin⟩ hf)
          (fun i hi hin => he ⟨i, hi, hin⟩)] at h
        simp at h
  · rintro (⟨rid, hrid, hw, hin⟩ | ⟨i, hi, hw, h1, h2⟩)
    · rw [store_flat hm hcfg hrid v hin, hw]; rfl
    · rw [store_ext hm hcfg hi v ⟨h1, h2⟩, hw]; rfl

#trjitt_verify_axioms store_flat
#trjitt_verify_axioms store_ext
#trjitt_verify_axioms store_none
#trjitt_verify_axioms store_isSome_iff

end Trjitt.Backend.GuestStore
