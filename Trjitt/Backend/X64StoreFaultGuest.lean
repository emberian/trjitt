import Trjitt.Backend.X64HostOracle

/-!
# Guest side of the store slow path

Pure facts about `GuestMem.storeWithCfg` under `GuestMapped`, in the arithmetic the native
translate helper computes:

* which region a store lands in (`store_flat`, `store_ext`, `store_none`, `store_isSome_iff`),
  and that 64-bit wrap is always a fault (`store_wrap`);
* what each decision of the ext-table path means for the guest (`HostLayout.Candidate` and the
  `candidate_*` lemmas, `storeHit_candidate`);
* the binary search as a step function on `(lo, hi)` (`bsStep`, `BsInv`, `bsRun_spec`);
* that the host store at the translated address re-establishes `GuestMapped` for the guest
  result (`guestMapped_store_flat`, `guestMapped_store_ext`).
-/

namespace Trjitt.Backend.X64StoreFaultGuest

open ZellicX86 Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64HostOracle

/-! ## 1. Region containment -/

/-- The `len` bytes at `addr` lie inside the guest region `r`. -/
def Within (r : MemRegion) (addr : UInt64) (len : Nat) : Prop :=
  r.vaddr.toNat ≤ addr.toNat ∧ addr.toNat - r.vaddr.toNat + len ≤ r.data.size

theorem offsetOf_eq_some_iff {r : MemRegion} {addr len : UInt64} {o : Nat} :
    r.offsetOf addr len = some o ↔ Within r addr len.toNat ∧ o = addr.toNat - r.vaddr.toNat := by
  unfold MemRegion.offsetOf Within
  by_cases h : addr ≥ r.vaddr
  · have hle : r.vaddr.toNat ≤ addr.toNat := UInt64.le_iff_toNat_le.mp h
    have hsub : (addr - r.vaddr).toNat = addr.toNat - r.vaddr.toNat :=
      UInt64.toNat_sub_of_le _ _ h
    simp only [h, ↓reduceIte, hsub]
    by_cases hb : addr.toNat - r.vaddr.toNat + len.toNat ≤ r.data.size
    · simp only [hb, ↓reduceIte, Option.some.injEq, hle, true_and]
      exact eq_comm
    · simp [hb]
  · have hle : ¬ r.vaddr.toNat ≤ addr.toNat := fun hc => h (UInt64.le_iff_toNat_le.mpr hc)
    simp [h, hle]

theorem offsetOf_eq_none_iff {r : MemRegion} {addr len : UInt64} :
    r.offsetOf addr len = none ↔ ¬ Within r addr len.toNat := by
  constructor
  · intro h hw
    have := (offsetOf_eq_some_iff (o := addr.toNat - r.vaddr.toNat)).mpr ⟨hw, rfl⟩
    rw [h] at this; cases this
  · intro h
    cases ho : r.offsetOf addr len with
    | none => rfl
    | some o => exact absurd (offsetOf_eq_some_iff.mp ho).1 h

theorem offsetOf_of_within {r : MemRegion} {addr len : UInt64} (h : Within r addr len.toNat) :
    r.offsetOf addr len = some (addr.toNat - r.vaddr.toNat) :=
  offsetOf_eq_some_iff.mpr ⟨h, rfl⟩

theorem memWidth_bytes_pos (w : MemWidth) : 1 ≤ w.bytes.toNat := by cases w <;> decide

theorem memWidth_bytes_le (w : MemWidth) : w.bytes.toNat ≤ 8 := by cases w <;> decide

/-- An access inside a region that does not wrap does not wrap either. -/
theorem within_nowrap {r : MemRegion} {addr : UInt64} {len : Nat} (h : Within r addr len)
    (hr : r.vaddr.toNat + r.data.size ≤ 2 ^ 64) (hlen : 1 ≤ len) :
    addr.toNat + (len - 1) < 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := h; omega

/-- Region tag the native code compares `vaddr >>> 32` with. -/
def flatTag : MemRegionId → Nat
  | .rodata => 0 | .stack => 2 | .heap => 3 | .input => 4

theorem flatBase_toNat (rid : MemRegionId) : (flatBase rid).toNat = flatTag rid * 2 ^ 32 := by
  cases rid <;> decide

section Mapped

variable {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout} {m : GuestMem}
  {s : State}

/-- For a flat region with a store view, containment is the native test: the tag matches and
    the low 32 bits of the address fit. -/
theorem flat_within_iff (hm : GuestMapped ver feat env L m s) {rid : MemRegionId}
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

/-- The offset of a contained access in a flat region is the low 32 bits of the address. -/
theorem flat_within_off (hm : GuestMapped ver feat env L m s) {rid : MemRegionId}
    (hrid : rid ≠ .rodata) {addr : UInt64} {len : Nat} (hlen : 1 ≤ len)
    (h : Within (getRegion m rid) addr len) :
    addr.toNat - (getRegion m rid).vaddr.toNat = addr.toNat % 2 ^ 32 := by
  have h' := (flat_within_iff hm hrid hlen).mp h
  rw [hm.flat_vaddr rid hrid, flatBase_toNat rid]
  have := Nat.div_add_mod addr.toNat (2 ^ 32)
  omega

/-- The native flat-region hit test, against `ctx.*_wlen`, in guest terms. -/
theorem flat_native_hit_iff (hm : GuestMapped ver feat env L m s) {rid : MemRegionId}
    (hrid : rid ≠ .rodata) {addr : UInt64} {len : Nat} (hlen : 1 ≤ len) :
    (addr.toNat / 2 ^ 32 = flatTag rid ∧
      addr.toNat % 2 ^ 32 + len ≤
        (if (getRegion m rid).writable then (getRegion m rid).data.size else 0)) ↔
      (Within (getRegion m rid) addr len ∧ (getRegion m rid).writable = true) := by
  rw [flat_within_iff hm hrid hlen]
  cases hw : (getRegion m rid).writable
  · simp only [Bool.false_eq_true, ↓reduceIte, and_false, iff_false]
    omega
  · simp only [↓reduceIte, and_true]

/-- Two distinct flat regions with a store view never contain the same access. -/
theorem flat_within_unique (hm : GuestMapped ver feat env L m s) {rid rid' : MemRegionId}
    (hrid : rid ≠ .rodata) (hrid' : rid' ≠ .rodata) (hne : rid ≠ rid') {addr : UInt64}
    {len : Nat} (hlen : 1 ≤ len) (h : Within (getRegion m rid) addr len) :
    ¬ Within (getRegion m rid') addr len := by
  intro h'
  have h1 := ((flat_within_iff hm hrid hlen).mp h).1
  have h2 := ((flat_within_iff hm hrid' hlen).mp h').1
  rw [h1] at h2
  cases rid <;> cases rid' <;> simp_all [flatTag]

/-- An access inside an ext region is inside no flat region, `rodata` included. -/
theorem ext_within_not_flat (hm : GuestMapped ver feat env L m s) {i : Nat}
    (hi : i < m.extRegions.size) {addr : UInt64} {len : Nat} (hlen : 1 ≤ len)
    (h : Within (m.extRegions[i]!) addr len) (rid : MemRegionId) :
    ¬ Within (getRegion m rid) addr len := by
  intro h'
  have hd := hm.ext_flat_disj i hi rid
  unfold guestDisjoint at hd
  obtain ⟨a1, a2⟩ := h
  obtain ⟨b1, b2⟩ := h'
  omega

/-- An access inside a flat region is inside no ext region. -/
theorem flat_within_not_ext (hm : GuestMapped ver feat env L m s) {rid : MemRegionId}
    {addr : UInt64} {len : Nat} (hlen : 1 ≤ len) (h : Within (getRegion m rid) addr len)
    (i : Nat) (hi : i < m.extRegions.size) : ¬ Within (m.extRegions[i]!) addr len :=
  fun h' => ext_within_not_flat hm hi hlen h' rid h

/-- At most one ext region contains an access. -/
theorem ext_within_unique (hm : GuestMapped ver feat env L m s) {i j : Nat}
    (hi : i < m.extRegions.size) (hj : j < m.extRegions.size) {addr : UInt64} {len : Nat}
    (hlen : 1 ≤ len) (h : Within (m.extRegions[i]!) addr len)
    (h' : Within (m.extRegions[j]!) addr len) : i = j := by
  obtain ⟨a1, a2⟩ := h
  obtain ⟨b1, b2⟩ := h'
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · have := hm.ext_sorted i j hlt hj; omega
  · exact heq
  · have := hm.ext_sorted j i hgt hi; omega

/-- The ext region containing an access is the last one that starts at or below it. -/
theorem ext_within_last (hm : GuestMapped ver feat env L m s) {i : Nat}
    (hi : i < m.extRegions.size) {addr : UInt64} {len : Nat} (hlen : 1 ≤ len)
    (h : Within (m.extRegions[i]!) addr len) (j : Nat) (hj : j < m.extRegions.size) :
    (m.extRegions[j]!).vaddr.toNat ≤ addr.toNat ↔ j ≤ i := by
  obtain ⟨a1, a2⟩ := h
  constructor
  · intro hle
    by_cases hji : j ≤ i
    · exact hji
    · have := hm.ext_sorted i j (by omega) hj; omega
  · intro hji
    rcases Nat.lt_or_eq_of_le hji with hlt | heq
    · have := hm.ext_sorted j i hlt hi; omega
    · subst heq; exact a1

/-! ## 2. Where a guest store lands -/

theorem storeWithCfg_eq_store {cfg : AgaveConfig} (hcfg : cfg.enableStackFrameGaps = false)
    (m : GuestMem) (w : MemWidth) (addr v : UInt64) :
    m.storeWithCfg cfg w addr v = m.store w addr v := by
  simp [GuestMem.storeWithCfg, hcfg]

theorem findExtRegionIdxGo_none (exts : Array MemRegion) (vaddr len : UInt64) :
    ∀ (start : Nat), findExtRegionIdxGo exts vaddr len start = none →
      ∀ j, start ≤ j → j < exts.size → (exts[j]!).offsetOf vaddr len = none := by
  intro start h
  fun_induction findExtRegionIdxGo exts vaddr len start with
  | case1 i hi off hmatch => cases h
  | case2 i hi hnone ih =>
    intro j hj1 hj2
    by_cases hjeq : j = i
    · subst hjeq; simpa [getElem!_pos, hi] using hnone
    · exact ih h j (by omega) hj2
  | case3 i hni => intro j hj1 hj2; omega

/-- The linear scan of the guest semantics finds the region that contains the access. -/
theorem findExtRegionIdx_of_within (hm : GuestMapped ver feat env L m s) {i : Nat}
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

theorem findExtRegionIdx_none_of_not_within {addr len : UInt64}
    (h : ∀ i, i < m.extRegions.size → ¬ Within (m.extRegions[i]!) addr len.toNat) :
    findExtRegionIdx m.extRegions addr len = none := by
  cases hf : findExtRegionIdx m.extRegions addr len with
  | none => rfl
  | some p =>
    obtain ⟨idx, off⟩ := p
    obtain ⟨hlt, hhit, _⟩ := findExtRegionIdx_bounds hf
    exact absurd (offsetOf_eq_some_iff.mp hhit).1 (h idx hlt)

variable {cfg : AgaveConfig}

/-- A store inside a flat region with a store view is decided by that region alone. -/
theorem store_flat (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {rid : MemRegionId} (hrid : rid ≠ .rodata)
    {w : MemWidth} {addr : UInt64} (v : UInt64)
    (hin : Within (getRegion m rid) addr w.bytes.toNat) :
    m.storeWithCfg cfg w addr v =
      if (getRegion m rid).writable then
        some (writeRegionBytes m rid (addr.toNat - (getRegion m rid).vaddr.toNat) w v)
      else none := by
  rw [storeWithCfg_eq_store hcfg]
  have hpos := memWidth_bytes_pos w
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
theorem store_ext (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {i : Nat} (hi : i < m.extRegions.size)
    {w : MemWidth} {addr : UInt64} (v : UInt64)
    (hin : Within (m.extRegions[i]!) addr w.bytes.toNat) :
    m.storeWithCfg cfg w addr v =
      if (m.extRegions[i]!).writable then
        some (writeExtRegionBytes m i (addr.toNat - (m.extRegions[i]!).vaddr.toNat) w v)
      else none := by
  rw [storeWithCfg_eq_store hcfg]
  have hpos := memWidth_bytes_pos w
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
theorem store_none (hm : GuestMapped ver feat env L m s)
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
theorem store_isSome_iff (hm : GuestMapped ver feat env L m s)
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

/-- An access that wraps past `2 ^ 64` is in no region, so the store fails. -/
theorem store_wrap (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {addr : UInt64} (v : UInt64)
    (hwrap : 2 ^ 64 ≤ addr.toNat + (w.bytes.toNat - 1)) :
    m.storeWithCfg cfg w addr v = none := by
  have hpos := memWidth_bytes_pos w
  apply store_none hm hcfg v
  · intro rid hrid hin
    have hv := hm.flat_vaddr rid hrid
    have hs := hm.flat_size rid hrid
    have hb := flatBase_toNat rid
    have := within_nowrap hin (by
      rw [hv, hb]
      have : flatTag rid ≤ 4 := by cases rid <;> decide
      omega) hpos
    omega
  · intro i hi hin
    have := within_nowrap hin (hm.ext_nowrap i hi) hpos
    omega

/-! ## 3. The ext-table path -/

/-- `c` is the last ext-table index whose `vm_addr` is at most `addr`: the entry the native
    binary search selects. -/
structure Candidate (L : HostLayout) (m : GuestMem) (addr : UInt64) (c : Nat) : Prop where
  lt   : c < m.extRegions.size
  le   : (L.ext c).vmAddr.toNat ≤ addr.toNat
  last : ∀ j, c < j → j < m.extRegions.size → addr.toNat < (L.ext j).vmAddr.toNat

theorem Candidate.unique {addr : UInt64} {c c' : Nat} (h : Candidate L m addr c)
    (h' : Candidate L m addr c') : c = c' := by
  rcases Nat.lt_trichotomy c c' with hlt | heq | hgt
  · have := h.last c' hlt h'.lt; have := h'.le; omega
  · exact heq
  · have := h'.last c hgt h.lt; have := h.le; omega

theorem ext_vmAddr (hm : GuestMapped ver feat env L m s) {i : Nat} (hi : i < m.extRegions.size) :
    (L.ext i).vmAddr.toNat = (m.extRegions[i]!).vaddr.toNat := by
  rw [(hm.ext_rel i hi).vaddr_eq]; rfl

/-- The ext table fits below `2 ^ 47`, so it has fewer than `2 ^ 42` entries. -/
theorem ext_table_bound (hm : GuestMapped ver feat env L m s) :
    L.extPtr.toNat + 32 * m.extRegions.size < 2 ^ 47 :=
  hm.owned_canon _ .table

/-- The search keys are nondecreasing. -/
theorem ext_key_mono (hm : GuestMapped ver feat env L m s) {i j : Nat} (hij : i ≤ j)
    (hj : j < m.extRegions.size) : (L.ext i).vmAddr.toNat ≤ (L.ext j).vmAddr.toNat := by
  rw [ext_vmAddr hm (by omega), ext_vmAddr hm hj]
  rcases Nat.lt_or_eq_of_le hij with hlt | heq
  · have := hm.ext_sorted i j hlt hj; omega
  · subst heq; exact Nat.le_refl _

/-- The index the search returns, as the count `lo` of keys at most `addr`. -/
theorem candidate_of_count {addr : UInt64} {lo : Nat} (hlo : lo ≤ m.extRegions.size)
    (hcount : ∀ i, i < m.extRegions.size → ((L.ext i).vmAddr.toNat ≤ addr.toNat ↔ i < lo))
    (hpos : 0 < lo) : Candidate L m addr (lo - 1) where
  lt := by omega
  le := (hcount (lo - 1) (by omega)).mpr (by omega)
  last := fun j hj1 hj2 => by
    have := hcount j hj2
    by_cases h : (L.ext j).vmAddr.toNat ≤ addr.toNat
    · have := this.mp h; omega
    · omega

theorem no_candidate_of_count {addr : UInt64}
    (hcount : ∀ i, i < m.extRegions.size → ((L.ext i).vmAddr.toNat ≤ addr.toNat ↔ i < 0))
    (j : Nat) (hj : j < m.extRegions.size) : addr.toNat < (L.ext j).vmAddr.toNat := by
  have := hcount j hj
  by_cases h : (L.ext j).vmAddr.toNat ≤ addr.toNat
  · have := this.mp h; omega
  · omega

/-- Only the candidate can contain the access. -/
theorem candidate_within (hm : GuestMapped ver feat env L m s) {addr : UInt64} {c : Nat}
    (hc : Candidate L m addr c) {len : Nat} (hlen : 1 ≤ len) {i : Nat}
    (hi : i < m.extRegions.size) (h : Within (m.extRegions[i]!) addr len) : i = c := by
  have hlast := ext_within_last hm hi hlen h
  have hci : c ≤ i := (hlast c hc.lt).mp (by rw [← ext_vmAddr hm hc.lt]; exact hc.le)
  rcases Nat.lt_or_eq_of_le hci with hlt | heq
  · have h1 := hc.last i hlt hi
    rw [ext_vmAddr hm hi] at h1
    have := h.1; omega
  · exact heq.symm

/-- Inside the host length of the candidate is inside its guest region. -/
theorem candidate_within_host (hm : GuestMapped ver feat env L m s) {addr : UInt64} {c : Nat}
    (hc : Candidate L m addr c) {len : Nat}
    (hb : addr.toNat - (L.ext c).vmAddr.toNat + len ≤ (L.ext c).len.toNat) :
    Within (m.extRegions[c]!) addr len := by
  have hle := hc.le
  have hlen := (hm.ext_rel c hc.lt).len_le
  rw [ext_vmAddr hm hc.lt] at hle hb
  exact ⟨hle, by omega⟩

/-- With a candidate, the guest accepts an ext store exactly when the candidate's region is
    writable and contains it. -/
theorem candidate_extStoreOk_iff (hm : GuestMapped ver feat env L m s) {addr : UInt64} {c : Nat}
    (hc : Candidate L m addr c) {len : Nat} (hlen : 1 ≤ len) :
    GuestExtStoreOk m addr len ↔
      ((m.extRegions[c]!).writable = true ∧ Within (m.extRegions[c]!) addr len) := by
  constructor
  · rintro ⟨i, hi, hw, h1, h2⟩
    have := candidate_within hm hc hlen hi ⟨h1, h2⟩
    subst this
    exact ⟨hw, h1, h2⟩
  · rintro ⟨hw, h1, h2⟩
    exact ⟨c, hc.lt, hw, h1, h2⟩

/-- In host bounds, `flags &&& 3 = 1` or `2`: the guest store succeeds in the candidate's region
    at offset `addr - vm_addr`. With `1` the native code returns `host_ptr + (addr - vm_addr)`;
    with `2` it asks the host first. -/
theorem candidate_writable (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {addr : UInt64} {c : Nat}
    (hc : Candidate L m addr c) (v : UInt64)
    (hb : addr.toNat - (L.ext c).vmAddr.toNat + w.bytes.toNat ≤ (L.ext c).len.toNat)
    (hf : (L.ext c).flags &&& 3 = 1 ∨ (L.ext c).flags &&& 3 = 2) :
    m.storeWithCfg cfg w addr v =
      some (writeExtRegionBytes m c (addr.toNat - (L.ext c).vmAddr.toNat) w v) := by
  have hin := candidate_within_host hm hc hb
  rw [store_ext hm hcfg hc.lt v hin, ((hm.ext_rel c hc.lt).writable_iff).mpr hf,
    ext_vmAddr hm hc.lt]
  rfl

/-- In host bounds and `flags &&& 3` neither `1` nor `2`: the guest region is read-only. -/
theorem candidate_readonly (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {addr : UInt64} {c : Nat}
    (hc : Candidate L m addr c) (v : UInt64)
    (hb : addr.toNat - (L.ext c).vmAddr.toNat + w.bytes.toNat ≤ (L.ext c).len.toNat)
    (hf1 : (L.ext c).flags &&& 3 ≠ 1) (hf2 : (L.ext c).flags &&& 3 ≠ 2) :
    m.storeWithCfg cfg w addr v = none := by
  have hin := candidate_within_host hm hc hb
  have hw : (m.extRegions[c]!).writable = false := by
    cases h : (m.extRegions[c]!).writable
    · rfl
    · rcases ((hm.ext_rel c hc.lt).writable_iff).mp h with h1 | h1
      · exact absurd h1 hf1
      · exact absurd h1 hf2
  rw [store_ext hm hcfg hc.lt v hin, hw]
  rfl

/-- Past the host length of a candidate that is neither `COW` nor `GROWABLE`, after the flat
    tries missed: the guest store fails. -/
theorem candidate_oob_fixed (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {addr : UInt64} {c : Nat}
    (hc : Candidate L m addr c) (v : UInt64)
    (hflat : ∀ rid, rid ≠ .rodata → Within (getRegion m rid) addr w.bytes.toNat →
      (getRegion m rid).writable = false)
    (hnb : (L.ext c).len.toNat < addr.toNat - (L.ext c).vmAddr.toNat + w.bytes.toNat)
    (hf : (L.ext c).flags &&& 6 = 0) :
    m.storeWithCfg cfg w addr v = none := by
  apply store_none hm hcfg v hflat
  intro i hi hin
  have := candidate_within hm hc (memWidth_bytes_pos w) hi hin
  subst this
  have hlen := (hm.ext_rel i hi).len_eq (by
    have h4 : (4 : BitVec 32) = 6 &&& 4 := by decide
    rw [h4, ← BitVec.and_assoc, hf]; decide)
  rw [ext_vmAddr hm hi] at hnb
  have := hin.2
  omega

/-- No entry starts at or below `addr` (an empty table included), after the flat tries missed:
    the guest store fails. -/
theorem no_candidate_none (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {addr : UInt64} (v : UInt64)
    (hflat : ∀ rid, rid ≠ .rodata → Within (getRegion m rid) addr w.bytes.toNat →
      (getRegion m rid).writable = false)
    (hnc : ∀ j, j < m.extRegions.size → addr.toNat < (L.ext j).vmAddr.toNat) :
    m.storeWithCfg cfg w addr v = none := by
  apply store_none hm hcfg v hflat
  intro i hi hin
  have h1 := hnc i hi
  rw [ext_vmAddr hm hi] at h1
  have := hin.1
  omega

/-- A `StoreHit` entry is the candidate, in host bounds, with `flags &&& 3 = 1`. -/
theorem storeHit_candidate (hm : GuestMapped ver feat env L m s) {addr : UInt64} {len : Nat}
    (hlen : 1 ≤ len) (h : L.StoreHit m addr len) :
    ∃ c, Candidate L m addr c ∧ (L.ext c).flags &&& 3 = 1 ∧
      addr.toNat - (L.ext c).vmAddr.toNat + len ≤ (L.ext c).len.toNat := by
  obtain ⟨i, hi, hf, h1, h2⟩ := h
  have hle := (hm.ext_rel i hi).len_le
  have hin : Within (m.extRegions[i]!) addr len := by
    rw [ext_vmAddr hm hi] at h1 h2
    exact ⟨h1, by omega⟩
  refine ⟨i, ⟨hi, h1, fun j hj1 hj2 => ?_⟩, hf, h2⟩
  have hlast := (ext_within_last hm hi hlen hin j hj2)
  rw [ext_vmAddr hm hj2]
  by_cases hc : (m.extRegions[j]!).vaddr.toNat ≤ addr.toNat
  · have := hlast.mp hc; omega
  · omega

/-- After a successful fault callback the guest store succeeds, in the entry the retry finds. -/
theorem storeHit_store (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {addr : UInt64} (v : UInt64)
    (h : L.StoreHit m addr w.bytes.toNat) :
    ∃ c, Candidate L m addr c ∧ (L.ext c).flags &&& 3 = 1 ∧
      addr.toNat - (L.ext c).vmAddr.toNat + w.bytes.toNat ≤ (L.ext c).len.toNat ∧
      m.storeWithCfg cfg w addr v =
        some (writeExtRegionBytes m c (addr.toNat - (L.ext c).vmAddr.toNat) w v) := by
  obtain ⟨c, hc, hf, hb⟩ := storeHit_candidate hm (memWidth_bytes_pos w) h
  exact ⟨c, hc, hf, hb, candidate_writable hm hcfg hc v hb (Or.inl hf)⟩

theorem storeHit_extStoreOk (hm : GuestMapped ver feat env L m s) {addr : UInt64} {len : Nat}
    (h : L.StoreHit m addr len) : GuestExtStoreOk m addr len := by
  obtain ⟨i, hi, hf, h1, h2⟩ := h
  have hle := (hm.ext_rel i hi).len_le
  rw [ext_vmAddr hm hi] at h1 h2
  exact ⟨i, hi, ((hm.ext_rel i hi).writable_iff).mpr (Or.inl hf), h1, by omega⟩

end Mapped

#trjitt_verify_axioms flat_within_iff
#trjitt_verify_axioms flat_native_hit_iff
#trjitt_verify_axioms store_flat
#trjitt_verify_axioms store_ext
#trjitt_verify_axioms store_none
#trjitt_verify_axioms store_isSome_iff
#trjitt_verify_axioms store_wrap
#trjitt_verify_axioms candidate_within
#trjitt_verify_axioms candidate_extStoreOk_iff
#trjitt_verify_axioms candidate_writable
#trjitt_verify_axioms candidate_readonly
#trjitt_verify_axioms candidate_oob_fixed
#trjitt_verify_axioms no_candidate_none
#trjitt_verify_axioms storeHit_candidate
#trjitt_verify_axioms storeHit_store

/-! ## 4. The binary search -/

/-- One iteration of the search loop on `(lo, hi)`: `mid = lo + (hi - lo) / 2`, then
    `hi := mid` when `x < key mid`, else `lo := mid + 1`. -/
def bsStep (key : Nat → Nat) (x : Nat) (p : Nat × Nat) : Nat × Nat :=
  if x < key (p.1 + (p.2 - p.1) / 2) then (p.1, p.1 + (p.2 - p.1) / 2)
  else (p.1 + (p.2 - p.1) / 2 + 1, p.2)

/-- Loop invariant: keys below `lo` are at most `x`, keys from `hi` on exceed `x`. -/
structure BsInv (key : Nat → Nat) (x n : Nat) (p : Nat × Nat) : Prop where
  le   : p.1 ≤ p.2
  hi   : p.2 ≤ n
  low  : ∀ i, i < p.1 → key i ≤ x
  high : ∀ i, p.2 ≤ i → i < n → x < key i

theorem bsInv_init (key : Nat → Nat) (x n : Nat) : BsInv key x n (0, n) :=
  ⟨Nat.zero_le _, Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _),
    fun i h1 h2 => absurd h2 (by show ¬ i < n; omega)⟩

/-- The probed index is inside the table. -/
theorem bsMid_lt {p : Nat × Nat} (h : p.1 < p.2) : p.1 + (p.2 - p.1) / 2 < p.2 := by omega

theorem bsInv_step {key : Nat → Nat} {x n : Nat} {p : Nat × Nat}
    (hmono : ∀ i j, i ≤ j → j < n → key i ≤ key j) (h : BsInv key x n p) (hlt : p.1 < p.2) :
    BsInv key x n (bsStep key x p) := by
  obtain ⟨lo, hi⟩ := p
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4 hlt
  have hmid : lo + (hi - lo) / 2 < hi := by omega
  unfold bsStep
  simp only
  split
  · rename_i hx
    refine ⟨by show lo ≤ lo + (hi - lo) / 2; omega, by show lo + (hi - lo) / 2 ≤ n; omega, h3, ?_⟩
    intro i hi1 hi2
    exact Nat.lt_of_lt_of_le hx (hmono _ i hi1 hi2)
  · rename_i hx
    refine ⟨by show lo + (hi - lo) / 2 + 1 ≤ hi; omega, h2, ?_, h4⟩
    intro i hi1
    have hi1' : i ≤ lo + (hi - lo) / 2 := by
      have : i < lo + (hi - lo) / 2 + 1 := hi1
      omega
    exact Nat.le_trans (hmono i _ hi1' (by omega)) (by omega)

/-- Each iteration at least halves the interval. -/
theorem bsStep_width (key : Nat → Nat) (x : Nat) {p : Nat × Nat} (hlt : p.1 < p.2) :
    (bsStep key x p).2 - (bsStep key x p).1 ≤ (p.2 - p.1) / 2 := by
  obtain ⟨lo, hi⟩ := p
  simp only at hlt
  unfold bsStep
  simp only
  split
  · show lo + (hi - lo) / 2 - lo ≤ (hi - lo) / 2; omega
  · show hi - (lo + (hi - lo) / 2 + 1) ≤ (hi - lo) / 2; omega

/-- At exit `lo` is the number of keys at most `x`: exactly the indices below `lo` have one. -/
theorem bsInv_done {key : Nat → Nat} {x n : Nat} {p : Nat × Nat} (h : BsInv key x n p)
    (hge : ¬ p.1 < p.2) :
    p.1 = p.2 ∧ p.1 ≤ n ∧ ∀ i, i < n → (key i ≤ x ↔ i < p.1) := by
  have heq : p.1 = p.2 := by have := h.le; omega
  refine ⟨heq, by have := h.hi; omega, fun i hi => ⟨fun hk => ?_, fun hk => h.low i hk⟩⟩
  by_cases hc : i < p.1
  · exact hc
  · have := h.high i (by omega) hi; omega

/-- The loop, run for at most `fuel` iterations. -/
def bsRun (key : Nat → Nat) (x : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | fuel + 1, p => if p.1 < p.2 then bsRun key x fuel (bsStep key x p) else p

theorem bsRun_spec {key : Nat → Nat} {x n : Nat}
    (hmono : ∀ i j, i ≤ j → j < n → key i ≤ key j) :
    ∀ (fuel : Nat) (p : Nat × Nat), BsInv key x n p → p.2 - p.1 < 2 ^ fuel →
      (bsRun key x fuel p).1 = (bsRun key x fuel p).2 ∧ (bsRun key x fuel p).1 ≤ n ∧
      ∀ i, i < n → (key i ≤ x ↔ i < (bsRun key x fuel p).1)
  | 0, p, h, hf => by
    have : ¬ p.1 < p.2 := by
      have : p.2 - p.1 < 1 := hf
      omega
    exact bsInv_done h this
  | fuel + 1, p, h, hf => by
    unfold bsRun
    split
    · rename_i hlt
      have hw := bsStep_width key x hlt
      have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
      exact bsRun_spec hmono fuel _ (bsInv_step hmono h hlt) (by omega)
    · rename_i hge
      exact bsInv_done h hge

/-- From `(0, n)` the search needs at most `n` iterations. -/
theorem bsRun_search {key : Nat → Nat} {x n : Nat}
    (hmono : ∀ i j, i ≤ j → j < n → key i ≤ key j) :
    (bsRun key x n (0, n)).1 = (bsRun key x n (0, n)).2 ∧ (bsRun key x n (0, n)).1 ≤ n ∧
      ∀ i, i < n → (key i ≤ x ↔ i < (bsRun key x n (0, n)).1) :=
  bsRun_spec hmono n (0, n) (bsInv_init key x n) (by
    show n - 0 < 2 ^ n
    have := Nat.lt_two_pow_self (n := n)
    omega)

/-- The exit state of the search over the ext table names the candidate, or shows there is
    none. -/
theorem candidate_of_bsInv {L : HostLayout} {m : GuestMem} {addr : UInt64} {p : Nat × Nat}
    (h : BsInv (fun i => (L.ext i).vmAddr.toNat) addr.toNat m.extRegions.size p)
    (hge : ¬ p.1 < p.2) :
    (0 < p.1 → Candidate L m addr (p.1 - 1)) ∧
    (p.1 = 0 → ∀ j, j < m.extRegions.size → addr.toNat < (L.ext j).vmAddr.toNat) := by
  obtain ⟨_, hle, hcount⟩ := bsInv_done h hge
  refine ⟨fun hpos => candidate_of_count hle hcount hpos, fun h0 j hj => ?_⟩
  rw [h0] at hcount
  exact no_candidate_of_count hcount j hj

#trjitt_verify_axioms bsInv_step
#trjitt_verify_axioms bsStep_width
#trjitt_verify_axioms bsInv_done
#trjitt_verify_axioms bsRun_spec
#trjitt_verify_axioms bsRun_search
#trjitt_verify_axioms candidate_of_bsInv

/-! ## 5. The host store -/

theorem owns_span {L : HostLayout} {m : GuestMem} {o : Owner} (h : o.Valid m) :
    L.Owns m (span L m o) := by
  cases o with
  | flat rid => exact .flat rid
  | table => exact .table
  | ext i => exact .ext i h

theorem toBytesLE_getElem_u64 (val : UInt64) (n k : Nat) (hk : k < n) (hn : n ≤ 8) :
    (ZellicX86.toBytesLE val.toBitVec n)[k]'(by rw [zellicX86_toBytesLE_length]; exact hk) =
      (u64ByteLE val k).toBitVec := by
  rw [u64ByteLE_toBitVec val k (by omega)]
  simp only [ZellicX86.toBytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    hj, decide_true, Bool.true_and]
  have hcomm : 8 * k + j = k * 8 + j := by omega
  rw [hcomm]

/-- Writing the `w` low bytes of `val` (as the byte list `bs`) at host offset `off` keeps the
    first `N` host bytes in step with the guest bytes after `writeBytesLE`. -/
theorem synced_write {hostPtr : Addr} {data : ByteArray} {mem : ZellicX86.Memory} {N off : Nat}
    (w : MemWidth) (val : UInt64) {bs : List Byte} (hlen : bs.length = w.bytes.toNat)
    (hbs : ∀ k (hk : k < bs.length), bs[k] = (u64ByteLE val k).toBitVec)
    (hna : X86PrivNoAlias mem)
    (hcan : (HostSpan.mk hostPtr N).canonicalLa48) (hN : N ≤ data.size)
    (hb : off + w.bytes.toNat ≤ N)
    (hsync : ∀ i, i < N → mem.readByte (Addr.add hostPtr i) = (data.get! i).toBitVec)
    (hmapped : ∀ k, k < w.bytes.toNat →
      (mem.map (pageOf (Addr.add (Addr.add hostPtr off) k))).isSome = true)
    (i : Nat) (hi : i < N) :
    (writeBytes mem (Addr.add hostPtr off) bs).readByte (Addr.add hostPtr i) =
      ((writeBytesLE data off w val).get! i).toBitVec := by
  rw [byteArray_get!_writeBytesLE data off w val (by omega) i]
  unfold HostSpan.canonicalLa48 la48UserLimit at hcan
  dsimp only at hcan
  have hw8 := memWidth_bytes_le w
  have hbase_nat : (Addr.add hostPtr off).toNat = hostPtr.toNat + off := by
    simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hnowrap : (Addr.add hostPtr off).toNat + bs.length ≤ 2 ^ 64 := by
    rw [hlen]; omega
  by_cases hin : off ≤ i ∧ i < off + w.bytes.toNat
  · have hlt : i - off < w.bytes.toNat := by omega
    simp only [hin, _root_.and_self, ↓reduceIte]
    have hsub : off + (i - off) = i := by omega
    have haddr : Addr.add hostPtr i = Addr.add (Addr.add hostPtr off) (i - off) := by
      rw [addr_add_add hostPtr off (i - off), hsub]
    rw [haddr, x86_readByte_writeBytes_hit mem (Addr.add hostPtr off) bs (i - off)
      (by rw [hlen]; exact hlt) hna hnowrap (hmapped (i - off) hlt)]
    exact hbs (i - off) (by rw [hlen]; exact hlt)
  · simp only [hin, ↓reduceIte]
    rw [x86_readByte_writeBytes_other mem (Addr.add hostPtr off) (Addr.add hostPtr i) bs hna]
    · exact hsync i hi
    · intro k hk heq
      rw [hlen] at hk
      rw [addr_add_add hostPtr off k] at heq
      have hnat := congrArg BitVec.toNat heq
      simp only [Addr.add, BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      omega

/-- `s'` is `s` after `bs` was written at offset `off` of the span `sp`. -/
structure WroteIn (s s' : State) (sp : HostSpan) (off : Nat) (bs : List Byte) : Prop where
  mem  : s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add sp.base off) bs
  pkru : s'.cpu.pkru = s.cpu.pkru
  fits : off + bs.length ≤ sp.len

section Wrote

variable {feat : Features} {env : HostEnv} {s s' : State} {sp : HostSpan} {off : Nat}
  {bs : List Byte}

theorem WroteIn.check (h : WroteIn s s' sp off bs) (hna : X86PrivNoAlias s.proc.mm.mem)
    (feat : Features) (pkru : BitVec 32) (acc : Access) (a : Addr) :
    s'.proc.mm.mem.check feat pkru acc a = s.proc.mm.mem.check feat pkru acc a := by
  rw [h.mem]; exact x86_writeBytes_preserves_check _ _ _ _ _ _ _ hna

/-- A write inside `sp` leaves every disjoint span alone. -/
theorem WroteIn.other (h : WroteIn s s' sp off bs) (hna : X86PrivNoAlias s.proc.mm.mem)
    (hcan : sp.canonicalLa48) {sp' : HostSpan} (hcan' : sp'.canonicalLa48)
    (hd : sp.disjoint sp') (i : Nat) (hi : i < sp'.len) :
    s'.proc.mm.mem.readByte (Addr.add sp'.base i) =
      s.proc.mm.mem.readByte (Addr.add sp'.base i) := by
  rw [h.mem]
  exact x86_writeBytes_preserves_disjoint_span _ sp sp' off bs hna hcan hcan' hd h.fits i hi

theorem WroteIn.envOk (h : WroteIn s s' sp off bs) (henv : EnvOk feat env s) :
    EnvOk feat env s' :=
  { ctx_canon := henv.ctx_canon
    stack_canon := henv.stack_canon
    code_canon := henv.code_canon
    ctx_stack := henv.ctx_stack
    ctx_code := henv.ctx_code
    stack_code := henv.stack_code
    ctx_read := spanPerm_frame h.pkru (h.check henv.noalias) henv.ctx_read
    ctx_write := spanPerm_frame h.pkru (h.check henv.noalias) henv.ctx_write
    stack_read := spanPerm_frame h.pkru (h.check henv.noalias) henv.stack_read
    stack_write := spanPerm_frame h.pkru (h.check henv.noalias) henv.stack_write
    noalias := by rw [h.mem]; exact x86_writeBytes_preserves_noAlias _ _ _ henv.noalias }

theorem WroteIn.field64 (h : WroteIn s s' sp off bs) (henv : EnvOk feat env s)
    (hcan : sp.canonicalLa48) (hd : sp.disjoint env.ctxSpan) (o : Nat) (ho : o + 8 ≤ 0x918) :
    env.field64 s'.proc.mm.mem o = env.field64 s.proc.mm.mem o := by
  unfold HostEnv.field64
  apply rd64_congr
  intro k hk
  rw [addr_add_add]
  exact h.other henv.noalias hcan henv.ctx_canon hd (o + k) (by show o + k < 0x918; omega)

theorem WroteIn.extAt (h : WroteIn s s' sp off bs) (hna : X86PrivNoAlias s.proc.mm.mem)
    (hcan : sp.canonicalLa48) {tab : HostSpan} (hcanT : tab.canonicalLa48)
    (hd : sp.disjoint tab) {e : ExtEntry} {o : Nat} (ho : o + 32 ≤ tab.len)
    (hat : e.At s.proc.mm.mem (Addr.add tab.base o)) :
    e.At s'.proc.mm.mem (Addr.add tab.base o) := by
  obtain ⟨h1, h2, h3, h4⟩ := hat
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1]; apply rd64_congr; intro k hk
    rw [addr_add_add]; exact h.other hna hcan hcanT hd (o + k) (by omega)
  · rw [← h2]; apply rd64_congr; intro k hk
    rw [addr_add_add, addr_add_add]; exact h.other hna hcan hcanT hd (o + (8 + k)) (by omega)
  · rw [← h3]; apply rd64_congr; intro k hk
    rw [addr_add_add, addr_add_add]; exact h.other hna hcan hcanT hd (o + (16 + k)) (by omega)
  · rw [← h4]; apply rd32_congr; intro k hk
    rw [addr_add_add, addr_add_add]; exact h.other hna hcan hcanT hd (o + (24 + k)) (by omega)

end Wrote

section Store

variable {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout} {m m' : GuestMem}
  {s s' : State}

/-- A write inside the span of one data owner re-establishes `GuestMapped` for any guest memory
    with the same layout whose other owners kept their bytes and whose written owner is back in
    step with the host. -/
theorem guestMapped_of_write {o₀ : Owner} {off : Nat} {bs : List Byte}
    (hm : GuestMapped ver feat env L m s) (henv : EnvOk feat env s)
    (hv : o₀.Valid m) (hne : o₀ ≠ .table) (hw : WroteIn s s' (span L m o₀) off bs)
    (hflatL : ∀ rid, (getRegion m' rid).vaddr = (getRegion m rid).vaddr ∧
      (getRegion m' rid).data.size = (getRegion m rid).data.size ∧
      (getRegion m' rid).writable = (getRegion m rid).writable)
    (hextSz : m'.extRegions.size = m.extRegions.size)
    (hextL : ∀ i, i < m.extRegions.size →
      (m'.extRegions[i]!).vaddr = (m.extRegions[i]!).vaddr ∧
      (m'.extRegions[i]!).data.size = (m.extRegions[i]!).data.size ∧
      (m'.extRegions[i]!).writable = (m.extRegions[i]!).writable)
    (hflatD : ∀ rid, Owner.flat rid ≠ o₀ → (getRegion m' rid).data = (getRegion m rid).data)
    (hextD : ∀ i, i < m.extRegions.size → Owner.ext i ≠ o₀ →
      (m'.extRegions[i]!).data = (m.extRegions[i]!).data)
    (hflatS : ∀ rid, Owner.flat rid = o₀ →
      X86RegionBytesSynced (L.flatPtr rid) (getRegion m' rid) s'.proc.mm.mem)
    (hextS : ∀ i, i < m.extRegions.size → Owner.ext i = o₀ →
      (∀ k, k < (L.ext i).len.toNat →
        s'.proc.mm.mem.readByte ((L.ext i).hostPtr.add k) =
          ((m'.extRegions[i]!).data.get! k).toBitVec) ∧
      (∀ k, (L.ext i).len.toNat ≤ k → k < (m'.extRegions[i]!).data.size →
        (m'.extRegions[i]!).data.get! k = 0)) :
    GuestMapped ver feat env L m' s' := by
  have hap := hm.apart
  have hna := henv.noalias
  have hcan₀ := hm.owned_canon _ (owns_span hv)
  have hsep₀ := hm.owned_sep _ (owns_span hv)
  have hf : ∀ o, o + 8 ≤ 0x918 → env.field64 s'.proc.mm.mem o = env.field64 s.proc.mm.mem o :=
    fun o ho => hw.field64 henv hcan₀ hsep₀.1 o ho
  have hchk := hw.check hna
  have hspan : ∀ o, span L m' o = span L m o := by
    intro o
    cases o with
    | flat rid => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [(hflatL rid).2.1]
    | table => show HostSpan.mk _ _ = HostSpan.mk _ _; rw [hextSz]
    | ext i => rfl
  have hvalid : ∀ o : Owner, o.Valid m' ↔ o.Valid m := by
    intro o
    cases o with
    | flat rid => exact Iff.rfl
    | table => exact Iff.rfl
    | ext i => show i < m'.extRegions.size ↔ i < m.extRegions.size; rw [hextSz]
  have hOwns : ∀ sp, L.Owns m' sp → L.Owns m sp := by
    intro sp h
    cases h with
    | flat rid => rw [(hflatL rid).2.1]; exact .flat rid
    | table => rw [hextSz]; exact .table
    | ext i h => exact .ext i (by rw [← hextSz]; exact h)
  have hother : ∀ o, o.Valid m → o ≠ o₀ → ∀ k, k < (span L m o).len →
      s'.proc.mm.mem.readByte (Addr.add (span L m o).base k) =
        s.proc.mm.mem.readByte (Addr.add (span L m o).base k) := fun o ho hno k hk =>
    hw.other hna hcan₀ (hm.owned_canon _ (owns_span ho)) (hap o₀ o hv ho (Ne.symm hno)) k hk
  refine
    { flat_vaddr := fun rid hr => (hflatL rid).1.trans (hm.flat_vaddr rid hr)
      flat_size := fun rid hr => by rw [(hflatL rid).2.1]; exact hm.flat_size rid hr
      rodata_vaddr := ?_
      rodata_ro := (hflatL .rodata).2.2.trans hm.rodata_ro
      rodata_nowrap := ?_
      rodata_low := by
        have hvv : m'.rodata.vaddr = m.rodata.vaddr := (hflatL .rodata).1
        have hss : m'.rodata.data.size = m.rodata.data.size := (hflatL .rodata).2.1
        rw [hvv, hss]; exact hm.rodata_low
      rodata_size := Nat.le_trans (Nat.le_of_eq (hflatL .rodata).2.1) hm.rodata_size
      leave := fun e => hm.leave ((hf _ (by decide)).symm.trans e)
      flat_ptr := fun rid => (hf _ (by cases rid <;> decide)).trans (hm.flat_ptr rid)
      flat_len := fun rid => by
        rw [hf _ (by cases rid <;> decide), (hflatL rid).2.1]; exact hm.flat_len rid
      flat_wptr := fun rid hr => (hf _ (by cases rid <;> decide)).trans (hm.flat_wptr rid hr)
      flat_wlen := fun rid hr => by
        rw [hf _ (by cases rid <;> decide), (hflatL rid).2.1, (hflatL rid).2.2]
        exact hm.flat_wlen rid hr
      flat_sync := ?_
      flat_write := fun rid hwr => by
        rw [(hflatL rid).2.1]
        exact spanPerm_frame hw.pkru hchk (hm.flat_write rid (by rw [← (hflatL rid).2.2]; exact hwr))
      ext_count := by rw [hf _ (by decide), hextSz]; exact hm.ext_count
      ext_ptr := (hf _ (by decide)).trans hm.ext_ptr
      ext_ptr_ne := fun h => hm.ext_ptr_ne (by rw [← hextSz]; exact h)
      ext_at := ?_
      ext_rel := ?_
      ext_sorted := ?_
      ext_nowrap := ?_
      ext_flat_disj := ?_
      owned_canon := fun sp h => hm.owned_canon sp (hOwns sp h)
      owned_read := fun sp h => spanPerm_frame hw.pkru hchk (hm.owned_read sp (hOwns sp h))
      owned_sep := fun sp h => hm.owned_sep sp (hOwns sp h)
      owned_nonnull := fun sp h => hm.owned_nonnull sp (hOwns sp h)
      apart := ?_ }
  · have h0 := hm.rodata_vaddr
    have hvv : m'.rodata.vaddr = m.rodata.vaddr := (hflatL .rodata).1
    split
    · rename_i hc; rw [hvv]; simpa [hc] using h0
    · rename_i hc; rw [hvv, hf _ (by decide)]; simpa [hc] using h0
  · have hvv : m'.rodata.vaddr = m.rodata.vaddr := (hflatL .rodata).1
    have hss : m'.rodata.data.size = m.rodata.data.size := (hflatL .rodata).2.1
    rw [hvv, hss]; exact hm.rodata_nowrap
  · intro rid
    by_cases h : Owner.flat rid = o₀
    · exact hflatS rid h
    · intro k hk
      have hk' : k < (getRegion m rid).data.size := by rw [← (hflatL rid).2.1]; exact hk
      rw [hflatD rid h]
      exact (hother (.flat rid) trivial h k hk').trans (hm.flat_sync rid k hk')
  · intro i hi
    have hi' : i < m.extRegions.size := by rw [← hextSz]; exact hi
    exact hw.extAt hna hcan₀ (hm.owned_canon _ .table) (hap o₀ .table hv trivial hne)
      (tab := ⟨L.extPtr, 32 * m.extRegions.size⟩) (o := 32 * i)
      (by show 32 * i + 32 ≤ 32 * m.extRegions.size; omega) (hm.ext_at i hi')
  · intro i hi
    have hi' : i < m.extRegions.size := by rw [← hextSz]; exact hi
    have hr := hm.ext_rel i hi'
    obtain ⟨hvv, hss, hww⟩ := hextL i hi'
    refine
      { vaddr_eq := by rw [hvv]; exact hr.vaddr_eq
        writable_iff := by rw [hww]; exact hr.writable_iff
        len_le := by rw [hss]; exact hr.len_le
        len_eq := fun h => by rw [hss]; exact hr.len_eq h
        synced := ?_
        tail_zero := ?_
        write := fun h => spanPerm_frame hw.pkru hchk (hr.write h) }
    · by_cases h : Owner.ext i = o₀
      · exact (hextS i hi' h).1
      · intro k hk
        rw [hextD i hi' h]
        exact (hother (.ext i) hi' h k hk).trans (hr.synced k hk)
    · by_cases h : Owner.ext i = o₀
      · exact (hextS i hi' h).2
      · intro k h1 h2
        rw [hextD i hi' h]
        exact hr.tail_zero k h1 (by rw [← hss]; exact h2)
  · intro i j hij hj
    have hj' : j < m.extRegions.size := by rw [← hextSz]; exact hj
    rw [(hextL i (by omega)).1, (hextL i (by omega)).2.1, (hextL j hj').1]
    exact hm.ext_sorted i j hij hj'
  · intro i hi
    have hi' : i < m.extRegions.size := by rw [← hextSz]; exact hi
    rw [(hextL i hi').1, (hextL i hi').2.1]
    exact hm.ext_nowrap i hi'
  · intro i hi rid
    have hi' : i < m.extRegions.size := by rw [← hextSz]; exact hi
    have hd := hm.ext_flat_disj i hi' rid
    unfold guestDisjoint at hd ⊢
    rw [(hextL i hi').1, (hextL i hi').2.1, (hflatL rid).1, (hflatL rid).2.1]
    exact hd
  · intro o o' ho ho' hoo
    rw [hspan o, hspan o']
    exact hap o o' ((hvalid o).mp ho) ((hvalid o').mp ho') hoo

theorem getElem!_set!_self (xs : Array MemRegion) (i : Nat) (x : MemRegion) (hi : i < xs.size) :
    (xs.set! i x)[i]! = x := by
  rw [Array.set!_eq_setIfInBounds]
  simp [getElem!_pos, hi]

theorem getElem!_set!_ne (xs : Array MemRegion) (i j : Nat) (x : MemRegion) (h : j ≠ i) :
    (xs.set! i x)[j]! = xs[j]! := by
  rw [Array.set!_eq_setIfInBounds]
  by_cases hj : j < xs.size
  · by_cases hi : i < xs.size
    · simp [getElem!_pos, hj, Ne.symm h]
    · simp [Array.setIfInBounds, hi]
  · simp [getElem!_neg, hj]

/-- The host store of a guest store into a flat region keeps the relation. `s'` is any state
    whose memory is `s`'s after `bs`, the `w` low bytes of `v`, was written at
    `L.flatPtr rid + o`. -/
theorem guestMapped_store_flat_bytes (hm : GuestMapped ver feat env L m s)
    (henv : EnvOk feat env s) {rid : MemRegionId} (hrid : rid ≠ .rodata)
    {w : MemWidth} {o : Nat} (v : UInt64) {bs : List Byte} (hlen : bs.length = w.bytes.toNat)
    (hbs : ∀ k (hk : k < bs.length), bs[k] = (u64ByteLE v k).toBitVec)
    (hb : o + w.bytes.toNat ≤ (getRegion m rid).data.size)
    (hmem : s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add (L.flatPtr rid) o) bs)
    (hpk : s'.cpu.pkru = s.cpu.pkru) :
    GuestMapped ver feat env L (writeRegionBytes m rid o w v) s' ∧ EnvOk feat env s' := by
  have hw : WroteIn s s' (span L m (.flat rid)) o bs := ⟨hmem, hpk, by rw [hlen]; exact hb⟩
  have hself : getRegion (writeRegionBytes m rid o w v) rid =
      { getRegion m rid with data := writeBytesLE (getRegion m rid).data o w v } := by
    cases rid with
    | rodata => exact absurd rfl hrid
    | stack => rfl
    | input => rfl
    | heap => rfl
  have hoth : ∀ rid', rid' ≠ rid →
      getRegion (writeRegionBytes m rid o w v) rid' = getRegion m rid' := by
    intro rid' hne
    cases rid <;> cases rid' <;> first | rfl | exact absurd rfl hne
  have hexts : (writeRegionBytes m rid o w v).extRegions = m.extRegions := by
    cases rid <;> rfl
  have hres := guestMapped_of_write (m' := writeRegionBytes m rid o w v) (o₀ := .flat rid) hm henv
    trivial (by intro h; cases h) hw
    (by
      intro rid'
      by_cases h : rid' = rid
      · subst h; rw [hself]; exact ⟨rfl, writeBytesLE_size _ _ _ _, rfl⟩
      · rw [hoth rid' h]; exact ⟨rfl, rfl, rfl⟩)
    (by rw [hexts])
    (by intro i _; rw [hexts]; exact ⟨rfl, rfl, rfl⟩)
    (by
      intro rid' h
      have hne : rid' ≠ rid := fun he => h (by rw [he])
      rw [hoth rid' hne])
    (by intro i _ _; rw [hexts])
    (by
      intro rid' h
      have he : rid' = rid := by injection h
      subst he
      rw [hself]
      intro k hk
      have hk' : k < (getRegion m rid').data.size := by
        rw [← writeBytesLE_size (getRegion m rid').data o w v]; exact hk
      rw [hmem]
      exact synced_write w v hlen hbs henv.noalias (hm.owned_canon _ (.flat rid')) (Nat.le_refl _) hb
        (hm.flat_sync rid') (fun j hj => by
          rw [addr_add_add]
          exact x86_mapped_of_check_none ((hm.owned_read _ (.flat rid')) (o + j)
            (by show o + j < (getRegion m rid').data.size; omega)).2) k hk')
    (by intro i _ h; cases h)
  exact ⟨hres, hw.envOk henv⟩

/-- The host store of a guest store into an ext region, inside the host length of its entry,
    keeps the relation. -/
theorem guestMapped_store_ext_bytes (hm : GuestMapped ver feat env L m s)
    (henv : EnvOk feat env s) {i : Nat} (hi : i < m.extRegions.size)
    {w : MemWidth} {o : Nat} (v : UInt64) {bs : List Byte} (hlen : bs.length = w.bytes.toNat)
    (hbs : ∀ k (hk : k < bs.length), bs[k] = (u64ByteLE v k).toBitVec)
    (hb : o + w.bytes.toNat ≤ (L.ext i).len.toNat)
    (hmem : s'.proc.mm.mem = writeBytes s.proc.mm.mem (Addr.add (L.ext i).hostPtr o) bs)
    (hpk : s'.cpu.pkru = s.cpu.pkru) :
    GuestMapped ver feat env L (writeExtRegionBytes m i o w v) s' ∧ EnvOk feat env s' := by
  have hw : WroteIn s s' (span L m (.ext i)) o bs := ⟨hmem, hpk, by rw [hlen]; exact hb⟩
  have hr := hm.ext_rel i hi
  have hflat : ∀ rid, getRegion (writeExtRegionBytes m i o w v) rid = getRegion m rid := by
    intro rid; cases rid <;> rfl
  have hexts : (writeExtRegionBytes m i o w v).extRegions =
      m.extRegions.set! i
        { m.extRegions[i]! with data := writeBytesLE (m.extRegions[i]!).data o w v } := rfl
  have hres := guestMapped_of_write (m' := writeExtRegionBytes m i o w v) (o₀ := .ext i) hm henv
    hi (by intro h; cases h) hw
    (by intro rid; rw [hflat rid]; exact ⟨rfl, rfl, rfl⟩)
    (by rw [hexts]; simp [Array.set!_eq_setIfInBounds])
    (by
      intro j hj
      rw [hexts]
      by_cases h : j = i
      · subst h; rw [getElem!_set!_self _ _ _ hj]; exact ⟨rfl, writeBytesLE_size _ _ _ _, rfl⟩
      · rw [getElem!_set!_ne _ _ _ _ h]; exact ⟨rfl, rfl, rfl⟩)
    (by intro rid _; rw [hflat rid])
    (by
      intro j hj h
      have hne : j ≠ i := fun he => h (by rw [he])
      rw [hexts, getElem!_set!_ne _ _ _ _ hne])
    (by intro rid h; cases h)
    (by
      intro j hj h
      have he : j = i := by injection h
      subst he
      rw [hexts, getElem!_set!_self _ _ _ hj]
      refine ⟨fun k hk => ?_, fun k h1 h2 => ?_⟩
      · rw [hmem]
        exact synced_write w v hlen hbs henv.noalias (hm.owned_canon _ (.ext j hj)) hr.len_le hb
          hr.synced
          (fun q hq => by
            rw [addr_add_add]
            exact x86_mapped_of_check_none ((hm.owned_read _ (.ext j hj)) (o + q)
              (by show o + q < (L.ext j).len.toNat; omega)).2) k hk
      · have hle := hr.len_le
        rw [writeBytesLE_size] at h2
        rw [byteArray_get!_writeBytesLE _ o w v (by omega) k,
          ite_eq_right (by omega : ¬ (o ≤ k ∧ k < o + w.bytes.toNat))]
        exact hr.tail_zero k h1 h2)
  exact ⟨hres, hw.envOk henv⟩

/-- `guestMapped_store_flat_bytes` for the byte list `toBytesLE v.toBitVec w.bytes.toNat`. -/
theorem guestMapped_store_flat (hm : GuestMapped ver feat env L m s) (henv : EnvOk feat env s)
    {rid : MemRegionId} (hrid : rid ≠ .rodata) {w : MemWidth} {o : Nat}
    (v : UInt64) (hb : o + w.bytes.toNat ≤ (getRegion m rid).data.size)
    (hmem : s'.proc.mm.mem =
      writeBytes s.proc.mm.mem (Addr.add (L.flatPtr rid) o)
        (ZellicX86.toBytesLE v.toBitVec w.bytes.toNat))
    (hpk : s'.cpu.pkru = s.cpu.pkru) :
    GuestMapped ver feat env L (writeRegionBytes m rid o w v) s' ∧ EnvOk feat env s' :=
  guestMapped_store_flat_bytes hm henv hrid v (zellicX86_toBytesLE_length _ _)
    (fun k hk => toBytesLE_getElem_u64 v w.bytes.toNat k
      (by rw [zellicX86_toBytesLE_length] at hk; exact hk) (memWidth_bytes_le w)) hb hmem hpk

/-- `guestMapped_store_ext_bytes` for the byte list `toBytesLE v.toBitVec w.bytes.toNat`. -/
theorem guestMapped_store_ext (hm : GuestMapped ver feat env L m s) (henv : EnvOk feat env s)
    {i : Nat} (hi : i < m.extRegions.size) {w : MemWidth} {o : Nat}
    (v : UInt64) (hb : o + w.bytes.toNat ≤ (L.ext i).len.toNat)
    (hmem : s'.proc.mm.mem =
      writeBytes s.proc.mm.mem (Addr.add (L.ext i).hostPtr o)
        (ZellicX86.toBytesLE v.toBitVec w.bytes.toNat))
    (hpk : s'.cpu.pkru = s.cpu.pkru) :
    GuestMapped ver feat env L (writeExtRegionBytes m i o w v) s' ∧ EnvOk feat env s' :=
  guestMapped_store_ext_bytes hm henv hi v (zellicX86_toBytesLE_length _ _)
    (fun k hk => toBytesLE_getElem_u64 v w.bytes.toNat k
      (by rw [zellicX86_toBytesLE_length] at hk; exact hk) (memWidth_bytes_le w)) hb hmem hpk

end Store

#trjitt_verify_axioms synced_write
#trjitt_verify_axioms guestMapped_of_write
#trjitt_verify_axioms guestMapped_store_flat_bytes
#trjitt_verify_axioms guestMapped_store_ext_bytes
#trjitt_verify_axioms guestMapped_store_flat
#trjitt_verify_axioms guestMapped_store_ext

end Trjitt.Backend.X64StoreFaultGuest
