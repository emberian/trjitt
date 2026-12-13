import Trjitt.AxiomGate
import Trjitt.SbpfSem

/-!
# Mechanized Multi-Region `direct_mapping` Guest Memory Semantics (`Trjitt.DiscreteExtRegions`)

Formalizes non-contiguous multi-region Solana `direct_mapping` accounts (`0x4_0000_0000 + account_off_i`)
as first-class subregions inside `Trjitt.Sbpf.GuestMem.extRegions`, closing the semantic gap between
the Lean operational model and the native C/ARM64/x86-64 `TrjittExtRegion` table.

Provides (`#trjitt_verify_axioms`-gated, zero `sorry`, zero custom axioms):
1. **Regional Non-Overlap (`MemRegion.disjoint`, `ExtRegionsPairwiseDisjoint`,
   `ExtRegionsDisjointFromCanonical`)** and layout/store preservation.
2. **Order-Independent Lookup & Native Scan Equivalence**:
   - `findExtRegionIdx_unique_of_disjoint`
   - `guestMem_load_extRegion_of_disjoint`
   - `guestMem_store_extRegion_writable_of_disjoint` / `guestMem_store_extRegion_readonly_of_disjoint`
   - `storeExtRegions_eq_findWritable_of_disjoint` (proves Lean `storeExtRegions` equals the
     C/ARM64/x86-64 writable-flag scan on every pairwise-disjoint `direct_mapping`).
3. **Cross-Region Non-Interference & Read-After-Write Roundtrip** across `extRegions` and canonical
   regions (`stack`, `input`, `heap`, `rodata`).
4. **First-Class Multi-Region Window Capabilities (`ExtLiveWindow`, `ExtWinValid`)**:
   - `extWinValid_of_extMemLayoutEq`
   - `extWinValid_of_disjoint`
   - `extWin_load_subsumes` & `extWin_store_subsumes` (universal 64-bit wrap-safe window subsumption)
   - `winValid_preserved_by_extStore` (canonical `WinValid` preserved across `extRegions` stores).
5. **Concrete Non-Vacuous `direct_mapping` Witness** with unaligned account subregions at
   `0x4_0000_0000 + account_off_i`.
-/

namespace Trjitt.DiscreteExtRegions

open Trjitt.Sbpf
open Trjitt.ElfReloc

/-! ## 1. Regional Non-Overlap & Canonical Disjointness -/

/-- Two `MemRegion`s are virtually disjoint when their `[vaddr, vaddr + data.size)` spans do not
    overlap in `Nat`. -/
def MemRegion.disjoint (r1 r2 : MemRegion) : Prop :=
  r1.vaddr.toNat + r1.data.size ≤ r2.vaddr.toNat ∨
  r2.vaddr.toNat + r2.data.size ≤ r1.vaddr.toNat

theorem memRegion_disjoint_symm {r1 r2 : MemRegion} (h : MemRegion.disjoint r1 r2) :
    MemRegion.disjoint r2 r1 :=
  h.symm

theorem memRegion_offsetOf_nat_bounds {r : MemRegion} {vaddr len : UInt64} {off : Nat}
    (h : r.offsetOf vaddr len = some off) :
    r.vaddr.toNat ≤ vaddr.toNat ∧
    off = vaddr.toNat - r.vaddr.toNat ∧
    off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  by_cases hge : vaddr ≥ r.vaddr
  · simp only [hge, ↓reduceIte] at h
    have hge_nat : r.vaddr.toNat ≤ vaddr.toNat := UInt64.le_iff_toNat_le.mp hge
    have hsub : (vaddr - r.vaddr).toNat = vaddr.toNat - r.vaddr.toNat :=
      uint64_sub_toNat_of_le hge
    split at h
    · rename_i hb
      injection h with hoff
      refine ⟨hge_nat, by omega, by omega⟩
    · cases h
  · simp [hge] at h

/-- If two regions are virtually disjoint and a positive-length access succeeds in `r1`,
    then it must miss `r2`. -/
theorem memRegion_offsetOf_none_of_disjoint {r1 r2 : MemRegion} {vaddr len : UInt64} {off : Nat}
    (hdisj : MemRegion.disjoint r1 r2)
    (hpos : 0 < len.toNat)
    (h1 : r1.offsetOf vaddr len = some off) :
    r2.offsetOf vaddr len = none := by
  obtain ⟨hge1, hoff1, hb1⟩ := memRegion_offsetOf_nat_bounds h1
  unfold MemRegion.offsetOf
  by_cases hge2 : vaddr ≥ r2.vaddr
  · have hge2_nat : r2.vaddr.toNat ≤ vaddr.toNat := UInt64.le_iff_toNat_le.mp hge2
    have hsub2 : (vaddr - r2.vaddr).toNat = vaddr.toNat - r2.vaddr.toNat :=
      uint64_sub_toNat_of_le hge2
    simp only [hge2, ↓reduceIte, hsub2]
    have hnot : ¬ (vaddr.toNat - r2.vaddr.toNat + len.toNat ≤ r2.data.size) := by
      rcases hdisj with h12 | h21 <;> omega
    simp only [hnot, ↓reduceIte]
  · simp [hge2]

/-- A window `[winStart, winStart + span)` inside `r1` is `regionDisjoint` from any `r2` that is
    virtually disjoint from `r1`. -/
theorem regionDisjoint_of_subwindow_disjoint {r1 r2 : MemRegion} {winStart : UInt64}
    {span baseOff : Nat}
    (hdisj : MemRegion.disjoint r1 r2)
    (hspan : span < UInt64.size)
    (hwin : r1.offsetOf winStart (UInt64.ofNat span) = some baseOff) :
    regionDisjoint r2 winStart span = true := by
  obtain ⟨hge1, hoff1, hb1⟩ := memRegion_offsetOf_nat_bounds hwin
  have hsp : (UInt64.ofNat span).toNat = span := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hspan]
  rw [hsp] at hb1
  unfold regionDisjoint
  simp only [decide_eq_true_eq]
  rcases hdisj with h12 | h21
  · left; omega
  · right; omega

/-- Every distinct pair of subregions in `exts` is virtually disjoint (matching `solana-sbpf`'s
    `UnalignedMemoryMapping::initialize` sorted non-overlap invariant). -/
def ExtRegionsPairwiseDisjoint (exts : Array MemRegion) : Prop :=
  ∀ (i j : Nat), (hi : i < exts.size) → (hj : j < exts.size) → i ≠ j →
    MemRegion.disjoint exts[i] exts[j]

/-- Every subregion in `m.extRegions` is disjoint from all four canonical flat regions
    (`stack`, `input`, `heap`, `rodata`) and pairwise disjoint from all sibling `extRegions`. -/
def ExtRegionsDisjointFromCanonical (m : GuestMem) : Prop :=
  ExtRegionsPairwiseDisjoint m.extRegions ∧
  ∀ (i : Nat), (hi : i < m.extRegions.size) →
    MemRegion.disjoint m.extRegions[i] m.stack ∧
    MemRegion.disjoint m.extRegions[i] m.input ∧
    MemRegion.disjoint m.extRegions[i] m.heap ∧
    MemRegion.disjoint m.extRegions[i] m.rodata

theorem memRegion_disjoint_congr {a1 a2 b1 b2 : MemRegion}
    (ha1 : a1.vaddr = a2.vaddr) (ha2 : a1.data.size = a2.data.size)
    (hb1 : b1.vaddr = b2.vaddr) (hb2 : b1.data.size = b2.data.size)
    (h : MemRegion.disjoint a1 b1) :
    MemRegion.disjoint a2 b2 := by
  unfold MemRegion.disjoint at h ⊢
  rw [← ha1, ← ha2, ← hb1, ← hb2]
  exact h

/-- `ExtRegionsLayoutEq` preserves pairwise disjointness across arbitrary mutations. -/
theorem extRegionsPairwiseDisjoint_of_layoutEq {e1 e2 : Array MemRegion}
    (hlay : ExtRegionsLayoutEq e1 e2) (hd : ExtRegionsPairwiseDisjoint e1) :
    ExtRegionsPairwiseDisjoint e2 := by
  intro i j hi2 hj2 hne
  have hi1 : i < e1.size := hlay.1.symm ▸ hi2
  have hj1 : j < e1.size := hlay.1.symm ▸ hj2
  obtain ⟨vi, si, _⟩ := hlay.2 i hi1 hi2
  obtain ⟨vj, sj, _⟩ := hlay.2 j hj1 hj2
  exact memRegion_disjoint_congr vi si vj sj (hd i j hi1 hj1 hne)

/-- `ExtMemLayoutEq` preserves `ExtRegionsDisjointFromCanonical` across arbitrary stores/syscalls. -/
theorem extRegionsDisjointFromCanonical_of_extMemLayoutEq {m1 m2 : GuestMem}
    (hlay : ExtMemLayoutEq m1 m2) (hd : ExtRegionsDisjointFromCanonical m1) :
    ExtRegionsDisjointFromCanonical m2 := by
  refine ⟨extRegionsPairwiseDisjoint_of_layoutEq hlay.2 hd.1, fun i hi2 => ?_⟩
  have hi1 : i < m1.extRegions.size := hlay.2.1.symm ▸ hi2
  obtain ⟨vi, si, _⟩ := hlay.2.2 i hi1 hi2
  obtain ⟨s1, s2, _, in1, in2, _, hp1, hp2, _, ro1, ro2, _⟩ := hlay.1
  obtain ⟨ds, di, dh, dr⟩ := hd.2 i hi1
  exact ⟨memRegion_disjoint_congr vi si s1 s2 ds,
         memRegion_disjoint_congr vi si in1 in2 di,
         memRegion_disjoint_congr vi si hp1 hp2 dh,
         memRegion_disjoint_congr vi si ro1 ro2 dr⟩

/-- Any succeeding `GuestMem.store` preserves `ExtRegionsDisjointFromCanonical`. -/
theorem guestMem_store_preserves_disjoint {m m' : GuestMem} {w : MemWidth} {vaddr val : UInt64}
    (hd : ExtRegionsDisjointFromCanonical m)
    (h : m.store w vaddr val = some m') :
    ExtRegionsDisjointFromCanonical m' :=
  extRegionsDisjointFromCanonical_of_extMemLayoutEq (extMemLayoutEq_guestMem_store h) hd

/-- Any succeeding `GuestMem.storeWithCfg` preserves `ExtRegionsDisjointFromCanonical`. -/
theorem guestMem_storeWithCfg_preserves_disjoint {cfg : AgaveConfig} {m m' : GuestMem}
    {w : MemWidth} {vaddr val : UInt64}
    (hd : ExtRegionsDisjointFromCanonical m)
    (h : m.storeWithCfg cfg w vaddr val = some m') :
    ExtRegionsDisjointFromCanonical m' :=
  extRegionsDisjointFromCanonical_of_extMemLayoutEq (extMemLayoutEq_guestMem_storeWithCfg h) hd

/-! ## 2. Exact Lookup, Native Scan Equivalence & `GuestMem` Load/Store Theorems -/

private theorem findExtRegionIdxGo_hit_of_prior_none (exts : Array MemRegion)
    (vaddr len : UInt64) (idx off : Nat) (hidx : idx < exts.size)
    (hhit : (exts[idx]).offsetOf vaddr len = some off) :
    ∀ start, start ≤ idx →
      (∀ j, (hj : j < exts.size) → start ≤ j → j < idx → (exts[j]).offsetOf vaddr len = none) →
      findExtRegionIdxGo exts vaddr len start = some (idx, off) := by
  intro start hle hprior
  fun_induction findExtRegionIdxGo exts vaddr len start with
  | case1 i hi off' hmatch =>
    by_cases heq : i = idx
    · subst heq
      rw [hhit] at hmatch
      injection hmatch with hoff
      subst hoff
      rfl
    · have hlt : i < idx := by omega
      have hnone := hprior i hi (Nat.le_refl i) hlt
      rw [hnone] at hmatch
      cases hmatch
  | case2 i hi hnone ih =>
    by_cases heq : i = idx
    · subst heq
      rw [hhit] at hnone
      cases hnone
    · exact ih (by omega) (fun j hj h1 h2 => hprior j hj (by omega) h2)
  | case3 i hni =>
    omega

/-- **Unique Lookup Theorem (`findExtRegionIdx_unique_of_disjoint`):**
    Under `ExtRegionsPairwiseDisjoint exts`, any positive-length access inside `exts[idx]`
    uniquely resolves to `some (idx, off)` regardless of array ordering. -/
theorem findExtRegionIdx_unique_of_disjoint {exts : Array MemRegion}
    (hd : ExtRegionsPairwiseDisjoint exts) {vaddr len : UInt64} {idx off : Nat}
    (hpos : 0 < len.toNat) (hidx : idx < exts.size)
    (hhit : (exts[idx]).offsetOf vaddr len = some off) :
    findExtRegionIdx exts vaddr len = some (idx, off) := by
  apply findExtRegionIdxGo_hit_of_prior_none exts vaddr len idx off hidx hhit 0 (Nat.zero_le idx)
  intro j hj _ hlt
  exact memRegion_offsetOf_none_of_disjoint (hd idx j hidx hj (by omega)) hpos hhit

/-- Exact model of the native C (`ffi/trjitt_ffi.c:414`), ARM64 (`Arm64Emit.lean:785`), and
    x86-64 (`X64EmitOps.lean:1244`) extended-region store loop, which skips non-writable entries
    while scanning for a matching writable subregion. -/
def findWritableExtRegionIdxGo (exts : Array MemRegion) (vaddr len : UInt64) (idx : Nat) :
    Option (Nat × Nat) :=
  if h : idx < exts.size then
    let r := exts[idx]
    if r.writable then
      match r.offsetOf vaddr len with
      | some off => some (idx, off)
      | none => findWritableExtRegionIdxGo exts vaddr len (idx + 1)
    else
      findWritableExtRegionIdxGo exts vaddr len (idx + 1)
  else none
termination_by exts.size - idx

@[inline] def findWritableExtRegionIdx (exts : Array MemRegion) (vaddr len : UInt64) :
    Option (Nat × Nat) :=
  findWritableExtRegionIdxGo exts vaddr len 0

private theorem array_isEmpty_false_of_lt {α : Type} {a : Array α} {i : Nat} (h : i < a.size) :
    a.isEmpty = false := by
  have hne : a.size ≠ 0 := by omega
  simp [Array.isEmpty, hne]

private theorem findWritableExtRegionIdxGo_none_of_all_none (exts : Array MemRegion)
    (vaddr len : UInt64) :
    ∀ start, (∀ j, (hj : j < exts.size) → start ≤ j → (exts[j]).offsetOf vaddr len = none) →
      findWritableExtRegionIdxGo exts vaddr len start = none := by
  intro start hall
  fun_induction findWritableExtRegionIdxGo exts vaddr len start with
  | case1 i hi r hwr off hmatch =>
    have hnone := hall i hi (Nat.le_refl i)
    change exts[i].offsetOf vaddr len = some off at hmatch
    rw [hnone] at hmatch; cases hmatch
  | case2 i hi r hwr hnone ih =>
    exact ih (fun j hj hge => hall j hj (by omega))
  | case3 i hi r hnwr ih =>
    exact ih (fun j hj hge => hall j hj (by omega))
  | case4 i hni => rfl

private theorem findWritableExtRegionIdxGo_eq_of_disjoint (exts : Array MemRegion)
    (hd : ExtRegionsPairwiseDisjoint exts) (vaddr len : UInt64) (hpos : 0 < len.toNat) :
    ∀ start,
      findWritableExtRegionIdxGo exts vaddr len start =
        match findExtRegionIdxGo exts vaddr len start with
        | none => none
        | some (idx, off) => if (exts[idx]!).writable then some (idx, off) else none := by
  intro start
  fun_induction findExtRegionIdxGo exts vaddr len start with
  | case1 i hi off hmatch =>
    conv => lhs; unfold findWritableExtRegionIdxGo
    simp only [hi, ↓reduceDIte]
    have hbang : exts[i]! = exts[i] := getElem!_pos exts i hi
    rw [hbang]
    by_cases hwr : (exts[i]).writable = true
    · simp only [hwr, ↓reduceIte, hmatch]
    · simp only [hwr]
      change findWritableExtRegionIdxGo exts vaddr len (i + 1) = none
      apply findWritableExtRegionIdxGo_none_of_all_none
      intro j hj hge
      exact memRegion_offsetOf_none_of_disjoint (hd i j hi hj (by omega)) hpos hmatch
  | case2 i hi hnone ih =>
    conv => lhs; unfold findWritableExtRegionIdxGo
    simp only [hi, ↓reduceDIte]
    by_cases hwr : (exts[i]).writable = true
    · simp only [hwr, ↓reduceIte, hnone]; exact ih
    · simp only [hwr]; exact ih
  | case3 i hni =>
    conv => lhs; unfold findWritableExtRegionIdxGo
    simp only [hni, ↓reduceDIte]

/-- **Native Store-Loop Equivalence Theorem (`storeExtRegions_eq_findWritable_of_disjoint`):**
    On every pairwise-disjoint `extRegions` table, Lean's `storeExtRegions` (stop at first match
    and check `writable`) is 100% identical to the native C/ARM64/x86-64 `findWritableExtRegionIdx`
    loop! -/
theorem storeExtRegions_eq_findWritable_of_disjoint {exts : Array MemRegion}
    (hd : ExtRegionsPairwiseDisjoint exts) (w : MemWidth) (vaddr val : UInt64) :
    storeExtRegions exts w vaddr val =
      match findWritableExtRegionIdx exts vaddr w.bytes with
      | none => none
      | some (idx, off) =>
        let r := exts[idx]!
        some (exts.set! idx { r with data := writeBytesLE r.data off w val }) := by
  have hpos : 0 < w.bytes.toNat := by have := (memWidth_bytes_pos w).1; omega
  have heq := findWritableExtRegionIdxGo_eq_of_disjoint exts hd vaddr w.bytes hpos 0
  unfold storeExtRegions findWritableExtRegionIdx findExtRegionIdx
  rw [heq]
  by_cases hemp : exts.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hsz : exts.size = 0 := by simpa [Array.isEmpty] using hemp
    have hgo : findExtRegionIdxGo exts vaddr w.bytes 0 = none := by
      unfold findExtRegionIdxGo; simp [hsz]
    rw [hgo]
  · simp only [hemp]
    cases hf : findExtRegionIdxGo exts vaddr w.bytes 0 with
    | none => rfl
    | some p =>
      rcases p with ⟨idx, off⟩
      dsimp only
      by_cases hwr : (exts[idx]!).writable = true
      · simp [hwr]
      · simp [hwr]

/-- **Multi-Region `direct_mapping` Load Theorem (`guestMem_load_extRegion_of_disjoint`):**
    Under `ExtRegionsDisjointFromCanonical m`, loading from an address inside `m.extRegions[idx]`
    bypasses the 4 canonical regions and reads directly from `m.extRegions[idx]` at `off`. -/
theorem guestMem_load_extRegion_of_disjoint {m : GuestMem}
    (hd : ExtRegionsDisjointFromCanonical m) (w : MemWidth) (vaddr : UInt64)
    {idx off : Nat} (hidx : idx < m.extRegions.size)
    (hhit : (m.extRegions[idx]).offsetOf vaddr w.bytes = some off) :
    m.load w vaddr = some (readRegionBytes m.extRegions[idx] w off) := by
  have hpos : 0 < w.bytes.toNat := by have := (memWidth_bytes_pos w).1; omega
  obtain ⟨ds, di, dh, dr⟩ := hd.2 idx hidx
  have hns := memRegion_offsetOf_none_of_disjoint ds hpos hhit
  have hni := memRegion_offsetOf_none_of_disjoint di hpos hhit
  have hnh := memRegion_offsetOf_none_of_disjoint dh hpos hhit
  have hnr := memRegion_offsetOf_none_of_disjoint dr hpos hhit
  have hne : m.extRegions.isEmpty = false := array_isEmpty_false_of_lt hidx
  have hfind := findExtRegionIdx_unique_of_disjoint hd.1 hpos hidx hhit
  unfold GuestMem.load loadExtRegions
  simp only [hns, hni, hnh, hnr, hne, Bool.false_eq_true, ↓reduceIte, hfind]
  have hbang : m.extRegions[idx]! = m.extRegions[idx] := getElem!_pos m.extRegions idx hidx
  rw [hbang]
  unfold readRegionBytes
  cases w <;> rfl

/-- **Multi-Region `direct_mapping` Writable Store Theorem:**
    Under `ExtRegionsDisjointFromCanonical m`, storing into a writable subregion `m.extRegions[idx]`
    updates exactly `m.extRegions[idx]` at `off`. -/
theorem guestMem_store_extRegion_writable_of_disjoint {m : GuestMem}
    (hd : ExtRegionsDisjointFromCanonical m) (w : MemWidth) (vaddr val : UInt64)
    {idx off : Nat} (hidx : idx < m.extRegions.size)
    (hhit : (m.extRegions[idx]).offsetOf vaddr w.bytes = some off)
    (hwr : (m.extRegions[idx]).writable = true) :
    m.store w vaddr val = some (writeExtRegionBytes m idx off w val) := by
  have hpos : 0 < w.bytes.toNat := by have := (memWidth_bytes_pos w).1; omega
  obtain ⟨ds, di, dh, dr⟩ := hd.2 idx hidx
  have hns := memRegion_offsetOf_none_of_disjoint ds hpos hhit
  have hni := memRegion_offsetOf_none_of_disjoint di hpos hhit
  have hnh := memRegion_offsetOf_none_of_disjoint dh hpos hhit
  have hnr := memRegion_offsetOf_none_of_disjoint dr hpos hhit
  have hne : m.extRegions.isEmpty = false := array_isEmpty_false_of_lt hidx
  have hfind := findExtRegionIdx_unique_of_disjoint hd.1 hpos hidx hhit
  have hbang : m.extRegions[idx]! = m.extRegions[idx] := getElem!_pos m.extRegions idx hidx
  unfold GuestMem.store storeExtRegions writeExtRegionBytes
  simp only [hns, hni, hnh, hnr, hne, Bool.false_eq_true, ↓reduceIte, hfind, hbang, hwr]

/-- **Multi-Region `direct_mapping` Read-Only / Pending-COW Store Rejection:**
    Under `ExtRegionsDisjointFromCanonical m`, storing into a non-writable subregion
    `m.extRegions[idx]` always faults (`none`). -/
theorem guestMem_store_extRegion_readonly_of_disjoint {m : GuestMem}
    (hd : ExtRegionsDisjointFromCanonical m) (w : MemWidth) (vaddr val : UInt64)
    {idx off : Nat} (hidx : idx < m.extRegions.size)
    (hhit : (m.extRegions[idx]).offsetOf vaddr w.bytes = some off)
    (hro : (m.extRegions[idx]).writable = false) :
    m.store w vaddr val = none := by
  have hpos : 0 < w.bytes.toNat := by have := (memWidth_bytes_pos w).1; omega
  obtain ⟨ds, di, dh, dr⟩ := hd.2 idx hidx
  have hns := memRegion_offsetOf_none_of_disjoint ds hpos hhit
  have hni := memRegion_offsetOf_none_of_disjoint di hpos hhit
  have hnh := memRegion_offsetOf_none_of_disjoint dh hpos hhit
  have hnr := memRegion_offsetOf_none_of_disjoint dr hpos hhit
  have hne : m.extRegions.isEmpty = false := array_isEmpty_false_of_lt hidx
  have hfind := findExtRegionIdx_unique_of_disjoint hd.1 hpos hidx hhit
  have hbang : m.extRegions[idx]! = m.extRegions[idx] := getElem!_pos m.extRegions idx hidx
  unfold GuestMem.store storeExtRegions
  simp only [hns, hni, hnh, hnr, hne, Bool.false_eq_true, ↓reduceIte, hfind, hbang, hro,
             Bool.false_eq_true]

/-! ## 3. Cross-Account Non-Interference & Read-After-Write Roundtrip -/

/-- Writing to `extRegions[i]` does not alter reads from any distinct account `extRegions[j]`. -/
theorem guestMem_load_writeExtRegionBytes_other_ext {m : GuestMem}
    (hd : ExtRegionsDisjointFromCanonical m) {i j off1 off2 : Nat}
    {w1 w2 : MemWidth} {vaddr2 val1 : UInt64}
    (_hi : i < m.extRegions.size) (hj : j < m.extRegions.size) (hne : i ≠ j)
    (hhit2 : (m.extRegions[j]).offsetOf vaddr2 w2.bytes = some off2) :
    (writeExtRegionBytes m i off1 w1 val1).load w2 vaddr2 = m.load w2 vaddr2 := by
  have hlay := extMemLayoutEq_writeExtRegionBytes m i off1 w1 val1
  have hd' := extRegionsDisjointFromCanonical_of_extMemLayoutEq hlay hd
  have hj' : j < (writeExtRegionBytes m i off1 w1 val1).extRegions.size :=
    hlay.2.1 ▸ hj
  have hget : (writeExtRegionBytes m i off1 w1 val1).extRegions[j] = m.extRegions[j] := by
    have hb1 : (writeExtRegionBytes m i off1 w1 val1).extRegions[j] =
        (writeExtRegionBytes m i off1 w1 val1).extRegions[j]! := (getElem!_pos _ j hj').symm
    have hb2 : m.extRegions[j] = m.extRegions[j]! := (getElem!_pos _ j hj).symm
    rw [hb1, hb2]
    exact getElem_bang_set_bang_ne m.extRegions i j _ hne
  have hhit2' : ((writeExtRegionBytes m i off1 w1 val1).extRegions[j]).offsetOf vaddr2 w2.bytes =
      some off2 := by
    rw [hget]; exact hhit2
  rw [guestMem_load_extRegion_of_disjoint hd' w2 vaddr2 hj' hhit2',
      guestMem_load_extRegion_of_disjoint hd w2 vaddr2 hj hhit2, hget]

/-- Writing to `extRegions[i]` leaves all 4 canonical flat regions (`stack`, `input`, `heap`,
    `rodata`) byte-for-byte identical. -/
theorem writeExtRegionBytes_preserves_canonical (m : GuestMem) (i off : Nat)
    (w : MemWidth) (val : UInt64) (rid : MemRegionId) :
    getRegion (writeExtRegionBytes m i off w val) rid = getRegion m rid := by
  cases rid <;> rfl

/-- Exact 8-byte write-then-read roundtrip on `extRegions` (matches `readU64LE_writeU64LE_self`). -/
theorem writeBytesLE_b8_eq_writeU64LE (b : ByteArray) (off : Nat) (val : UInt64) :
    writeBytesLE b off .b8 val = writeU64LE b off val := by
  unfold writeBytesLE writeU64LE writeU32LE
  have hbyte : ∀ (k : Nat), k < 4 →
      ((val >>> (UInt64.ofNat (8 * k))) &&& 0xFF).toUInt8 =
      ((val.toUInt32 >>> (UInt32.ofNat (8 * k))) &&& 0xFF).toUInt8 := by
    intro k hk
    apply UInt8.eq_of_toBitVec_eq
    ext i hi
    have hm64 : 8 * k % 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
    have hm32 : 8 * k % 32 = 8 * k := Nat.mod_eq_of_lt (by omega)
    have hlt32 : 8 * k + i < 32 := by omega
    simp [UInt64.toBitVec_toUInt8, UInt32.toBitVec_toUInt8, UInt64.toBitVec_toUInt32,
          UInt64.toBitVec_shiftRight, UInt32.toBitVec_shiftRight,
          hm64, hm32, hlt32]
  have hbyteHi : ∀ (k : Nat), k < 4 →
      ((val >>> (UInt64.ofNat (32 + 8 * k))) &&& 0xFF).toUInt8 =
      (((val >>> 32).toUInt32 >>> (UInt32.ofNat (8 * k))) &&& 0xFF).toUInt8 := by
    intro k hk
    apply UInt8.eq_of_toBitVec_eq
    ext i hi
    have hm64 : (32 + 8 * k) % 64 = 32 + 8 * k := Nat.mod_eq_of_lt (by omega)
    have hm32 : 8 * k % 32 = 8 * k := Nat.mod_eq_of_lt (by omega)
    have hlt32 : 8 * k + i < 32 := by omega
    have hadd : 32 + 8 * k + i = 32 + (8 * k + i) := by omega
    simp [UInt64.toBitVec_toUInt8, UInt32.toBitVec_toUInt8, UInt64.toBitVec_toUInt32,
          UInt64.toBitVec_shiftRight, UInt32.toBitVec_shiftRight,
          hm64, hm32, hlt32, hadd]
  have hb0 : (val &&& 0xFF).toUInt8 = (val.toUInt32 &&& 0xFF).toUInt8 := by
    simp
  have hb1 : ((val >>> 8) &&& 0xFF).toUInt8 = ((val.toUInt32 >>> 8) &&& 0xFF).toUInt8 :=
    hbyte 1 (by omega)
  have hb2 : ((val >>> 16) &&& 0xFF).toUInt8 = ((val.toUInt32 >>> 16) &&& 0xFF).toUInt8 :=
    hbyte 2 (by omega)
  have hb3 : ((val >>> 24) &&& 0xFF).toUInt8 = ((val.toUInt32 >>> 24) &&& 0xFF).toUInt8 :=
    hbyte 3 (by omega)
  have hb4 : ((val >>> 32) &&& 0xFF).toUInt8 = ((val >>> 32).toUInt32 &&& 0xFF).toUInt8 := by
    simp
  have hb5 : ((val >>> 40) &&& 0xFF).toUInt8 = (((val >>> 32).toUInt32 >>> 8) &&& 0xFF).toUInt8 :=
    hbyteHi 1 (by omega)
  have hb6 : ((val >>> 48) &&& 0xFF).toUInt8 = (((val >>> 32).toUInt32 >>> 16) &&& 0xFF).toUInt8 :=
    hbyteHi 2 (by omega)
  have hb7 : ((val >>> 56) &&& 0xFF).toUInt8 = (((val >>> 32).toUInt32 >>> 24) &&& 0xFF).toUInt8 :=
    hbyteHi 3 (by omega)
  simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]

theorem sbpf_readU64LE_eq_elfReloc (b : ByteArray) (i : Nat) :
    Sbpf.readU64LE b i = ElfReloc.readU64LE b i := rfl

/-- 8-byte write-then-read roundtrip on `extRegions` (for arbitrary `m.extRegions`, no disjointness
    required!). -/
theorem loadExtRegions_storeExtRegions_b8_self {exts exts' : Array MemRegion}
    {vaddr val : UInt64} (h : storeExtRegions exts .b8 vaddr val = some exts') :
    loadExtRegions exts' .b8 vaddr = some val := by
  have hlay := storeExtRegions_layout h
  unfold storeExtRegions at h
  split at h
  · cases h
  · cases hf : findExtRegionIdx exts vaddr MemWidth.b8.bytes with
    | none => simp only [hf] at h; cases h
    | some p =>
      rcases p with ⟨idx, off⟩
      simp only [hf] at h
      split at h
      · injection h with h'; subst h'
        obtain ⟨hidx, hhit, _⟩ := findExtRegionIdx_bounds hf
        have hbounds := (memRegion_offsetOf_nat_bounds hhit).2.2
        have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
        have hidx' : idx < (exts.set! idx { exts[idx]! with data := writeBytesLE (exts[idx]!).data off .b8 val }).size := by
          rw [array_set_bang_size]; exact hidx
        have hne' : (exts.set! idx { exts[idx]! with data := writeBytesLE (exts[idx]!).data off .b8 val }).isEmpty = false :=
          array_isEmpty_false_of_lt hidx'
        unfold loadExtRegions
        simp only [hne', Bool.false_eq_true, ↓reduceIte]
        rw [← findExtRegionIdx_congr_layout hlay, hf]
        dsimp only
        rw [getElem_bang_set_bang_self exts idx _ hidx]
        dsimp only
        rw [writeBytesLE_b8_eq_writeU64LE, sbpf_readU64LE_eq_elfReloc,
            readU64LE_writeU64LE_self _ off val (by omega)]
      · cases h

/-! ## 4. Multi-Region Window Capabilities (`ExtLiveWindow` / `ExtWinValid`) & Subsumption -/

/-- Verified live memory window capability covering `[baseVal + minOff, baseVal + minOff + span)`
    inside `vm.mem.extRegions[extIdx]` (mirroring `LiveWindow` and native `WindowGuardPlan`
    `ext_regions` fast-path slots). -/
structure ExtLiveWindow where
  extIdx   : Nat
  baseReg  : Reg
  baseVal  : UInt64
  minOff   : Int
  span     : Nat
  hostOff  : Nat
  writable : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Validity predicate for an `ExtLiveWindow`: the window does not wrap 64-bit address space,
    lies completely inside `vm.mem.extRegions[w.extIdx]`, respects writability, and is disjoint
    from all 4 canonical regions and all earlier `extRegions[j]` (`j < w.extIdx`). -/
def ExtWinValid (vm : VmState) (w : ExtLiveWindow) : Prop :=
  w.baseVal = vm.getReg w.baseReg ∧
  w.span < UInt64.size ∧
  (w.baseVal + sextInt64 w.minOff).toNat + w.span < UInt64.size ∧
  w.extIdx < vm.mem.extRegions.size ∧
  (vm.mem.extRegions[w.extIdx]!).offsetOf (w.baseVal + sextInt64 w.minOff) (UInt64.ofNat w.span) =
    some w.hostOff ∧
  (w.writable = true → (vm.mem.extRegions[w.extIdx]!).writable = true) ∧
  regionDisjoint vm.mem.stack  (w.baseVal + sextInt64 w.minOff) w.span = true ∧
  regionDisjoint vm.mem.input  (w.baseVal + sextInt64 w.minOff) w.span = true ∧
  regionDisjoint vm.mem.heap   (w.baseVal + sextInt64 w.minOff) w.span = true ∧
  regionDisjoint vm.mem.rodata (w.baseVal + sextInt64 w.minOff) w.span = true ∧
  ∀ j, j < w.extIdx →
    regionDisjoint (vm.mem.extRegions[j]!) (w.baseVal + sextInt64 w.minOff) w.span = true

private theorem regionDisjoint_congr_layout {r1 r2 : MemRegion} {winStart : UInt64} {span : Nat}
    (hv : r1.vaddr = r2.vaddr) (hsz : r1.data.size = r2.data.size) :
    regionDisjoint r1 winStart span = regionDisjoint r2 winStart span := by
  unfold regionDisjoint; rw [hv, hsz]

/-- **Layout Preservation of `ExtWinValid`:** any mutation preserving `ExtMemLayoutEq` and
    `lw.baseReg` preserves `ExtWinValid` across arbitrary stores/syscalls. -/
theorem extWinValid_of_extMemLayoutEq {vm1 vm2 : VmState} {lw : ExtLiveWindow}
    (hv : ExtWinValid vm1 lw)
    (hreg : vm2.getReg lw.baseReg = vm1.getReg lw.baseReg)
    (hlay : ExtMemLayoutEq vm1.mem vm2.mem) :
    ExtWinValid vm2 lw := by
  obtain ⟨h1, h2, h3, hidx, hoff, hwr, hs, hi, hh, hr, hprior⟩ := hv
  obtain ⟨⟨s1, s2, _, in1, in2, _, hp1, hp2, _, ro1, ro2, _⟩, ⟨hesz, helem⟩⟩ := hlay
  have hidx2 : lw.extIdx < vm2.mem.extRegions.size := hesz ▸ hidx
  obtain ⟨ev, esz, ewr⟩ := helem lw.extIdx hidx hidx2
  have hb1 : vm1.mem.extRegions[lw.extIdx]! = vm1.mem.extRegions[lw.extIdx] :=
    getElem!_pos vm1.mem.extRegions lw.extIdx hidx
  have hb2 : vm2.mem.extRegions[lw.extIdx]! = vm2.mem.extRegions[lw.extIdx] :=
    getElem!_pos vm2.mem.extRegions lw.extIdx hidx2
  refine ⟨h1.trans hreg.symm, h2, h3, hidx2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hb2]; rw [hb1] at hoff
    exact (memRegion_offsetOf_congr_layout ev esz).symm.trans hoff
  · intro hw; rw [hb2]; rw [hb1] at hwr; exact ewr.symm.trans (hwr hw)
  · exact (regionDisjoint_congr_layout s1 s2).symm.trans hs
  · exact (regionDisjoint_congr_layout in1 in2).symm.trans hi
  · exact (regionDisjoint_congr_layout hp1 hp2).symm.trans hh
  · exact (regionDisjoint_congr_layout ro1 ro2).symm.trans hr
  · intro j hj
    have hj1 : j < vm1.mem.extRegions.size := by omega
    have hj2 : j < vm2.mem.extRegions.size := by omega
    obtain ⟨jv, jsz, _⟩ := helem j hj1 hj2
    have hjb1 : vm1.mem.extRegions[j]! = vm1.mem.extRegions[j] :=
      getElem!_pos vm1.mem.extRegions j hj1
    have hjb2 : vm2.mem.extRegions[j]! = vm2.mem.extRegions[j] :=
      getElem!_pos vm2.mem.extRegions j hj2
    rw [hjb2]
    have hp := hprior j hj; rw [hjb1] at hp
    exact (regionDisjoint_congr_layout jv jsz).symm.trans hp

/-- **Single-Guard Constructor for `ExtWinValid`:** under `ExtRegionsDisjointFromCanonical vm.mem`,
    a single runtime `offsetOf` check against `extRegions[extIdx]` (matching native
    `WindowGuardPlan`'s `ext_regions` lookup) establishes full `ExtWinValid`! -/
theorem extWinValid_of_disjoint {vm : VmState} {lw : ExtLiveWindow}
    (hd : ExtRegionsDisjointFromCanonical vm.mem)
    (hbase : lw.baseVal = vm.getReg lw.baseReg)
    (hspan : lw.span < UInt64.size)
    (hnowrap : (lw.baseVal + sextInt64 lw.minOff).toNat + lw.span < UInt64.size)
    (hidx : lw.extIdx < vm.mem.extRegions.size)
    (hwin : (vm.mem.extRegions[lw.extIdx]).offsetOf (lw.baseVal + sextInt64 lw.minOff)
              (UInt64.ofNat lw.span) = some lw.hostOff)
    (hwr : lw.writable = true → (vm.mem.extRegions[lw.extIdx]).writable = true) :
    ExtWinValid vm lw := by
  have hb : vm.mem.extRegions[lw.extIdx]! = vm.mem.extRegions[lw.extIdx] :=
    getElem!_pos vm.mem.extRegions lw.extIdx hidx
  obtain ⟨ds, di, dh, dr⟩ := hd.2 lw.extIdx hidx
  refine ⟨hbase, hspan, hnowrap, hidx, by rw [hb]; exact hwin, by rw [hb]; exact hwr,
          regionDisjoint_of_subwindow_disjoint ds hspan hwin,
          regionDisjoint_of_subwindow_disjoint di hspan hwin,
          regionDisjoint_of_subwindow_disjoint dh hspan hwin,
          regionDisjoint_of_subwindow_disjoint dr hspan hwin, ?_⟩
  intro j hj
  have hjlt : j < vm.mem.extRegions.size := by omega
  have hjb : vm.mem.extRegions[j]! = vm.mem.extRegions[j] :=
    getElem!_pos vm.mem.extRegions j hjlt
  rw [hjb]
  exact regionDisjoint_of_subwindow_disjoint (hd.1 lw.extIdx j hidx hjlt (by omega)) hspan hwin

/-- **Universal 64-Bit `extRegions` Window Load Subsumption (`extWin_load_subsumes`):**
    If `ExtWinValid vm lw`, then EVERY inner access `[off, off + w.bytes) ⊆ [lw.minOff, lw.minOff + lw.span)`
    reads directly from `vm.mem.extRegions[lw.extIdx]!` at `lw.hostOff + (off - lw.minOff).toNat`
    with zero 64-bit wraparound hazards! -/
theorem extWin_load_subsumes {vm : VmState} {lw : ExtLiveWindow}
    (hv : ExtWinValid vm lw) (w : MemWidth) (off : Int)
    (hlo : lw.minOff ≤ off)
    (hhi : off + (w.bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int)) :
    vm.mem.load w (vm.getReg lw.baseReg + sextInt64 off) =
      some (readRegionBytes (vm.mem.extRegions[lw.extIdx]!) w (lw.hostOff + (off - lw.minOff).toNat)) := by
  obtain ⟨h1, hspan, hnowrap, hidx, hwin, _, hs, hi, hh, hr, hprior⟩ := hv
  rw [← h1]
  have hns := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal lw.minOff off lw.span w hnowrap hs hlo hhi
  have hni := memRegion_disjoint_offsetOf_none vm.mem.input lw.baseVal lw.minOff off lw.span w hnowrap hi hlo hhi
  have hnh := memRegion_disjoint_offsetOf_none vm.mem.heap lw.baseVal lw.minOff off lw.span w hnowrap hh hlo hhi
  have hnr := memRegion_disjoint_offsetOf_none vm.mem.rodata lw.baseVal lw.minOff off lw.span w hnowrap hr hlo hhi
  have hsub := memRegion_window_subsumes (vm.mem.extRegions[lw.extIdx]!) lw.baseVal lw.minOff off lw.span w
                 lw.hostOff hspan hnowrap hwin hlo hhi
  have hb : vm.mem.extRegions[lw.extIdx]! = vm.mem.extRegions[lw.extIdx] :=
    getElem!_pos vm.mem.extRegions lw.extIdx hidx
  have hfind : findExtRegionIdx vm.mem.extRegions (lw.baseVal + sextInt64 off) w.bytes =
      some (lw.extIdx, lw.hostOff + (off - lw.minOff).toNat) := by
    apply findExtRegionIdxGo_hit_of_prior_none vm.mem.extRegions _ _ lw.extIdx _ hidx (by rw [← hb]; exact hsub)
      0 (Nat.zero_le _)
    intro j hj _ hlt
    have hjb : vm.mem.extRegions[j]! = vm.mem.extRegions[j] :=
      getElem!_pos vm.mem.extRegions j hj
    rw [← hjb]
    exact memRegion_disjoint_offsetOf_none _ lw.baseVal lw.minOff off lw.span w hnowrap (hprior j hlt) hlo hhi
  have hne : vm.mem.extRegions.isEmpty = false := array_isEmpty_false_of_lt hidx
  unfold GuestMem.load loadExtRegions
  simp only [hns, hni, hnh, hnr, hne, Bool.false_eq_true, ↓reduceIte, hfind]
  unfold readRegionBytes
  cases w <;> rfl

/-- **Universal 64-Bit `extRegions` Window Store Subsumption (`extWin_store_subsumes`):**
    If `ExtWinValid vm lw` and `lw.writable = true`, then EVERY inner store
    `[off, off + w.bytes) ⊆ [lw.minOff, lw.minOff + lw.span)` writes directly to
    `vm.mem.extRegions[lw.extIdx]!` at `lw.hostOff + (off - lw.minOff).toNat`! -/
theorem extWin_store_subsumes {vm : VmState} {lw : ExtLiveWindow}
    (hv : ExtWinValid vm lw) (hwrW : lw.writable = true) (w : MemWidth) (off : Int) (val : UInt64)
    (hlo : lw.minOff ≤ off)
    (hhi : off + (w.bytes.toNat : Int) ≤ lw.minOff + (lw.span : Int)) :
    vm.mem.store w (vm.getReg lw.baseReg + sextInt64 off) val =
      some (writeExtRegionBytes vm.mem lw.extIdx (lw.hostOff + (off - lw.minOff).toNat) w val) := by
  obtain ⟨h1, hspan, hnowrap, hidx, hwin, hwr, hs, hi, hh, hr, hprior⟩ := hv
  rw [← h1]
  have hns := memRegion_disjoint_offsetOf_none vm.mem.stack lw.baseVal lw.minOff off lw.span w hnowrap hs hlo hhi
  have hni := memRegion_disjoint_offsetOf_none vm.mem.input lw.baseVal lw.minOff off lw.span w hnowrap hi hlo hhi
  have hnh := memRegion_disjoint_offsetOf_none vm.mem.heap lw.baseVal lw.minOff off lw.span w hnowrap hh hlo hhi
  have hnr := memRegion_disjoint_offsetOf_none vm.mem.rodata lw.baseVal lw.minOff off lw.span w hnowrap hr hlo hhi
  have hsub := memRegion_window_subsumes (vm.mem.extRegions[lw.extIdx]!) lw.baseVal lw.minOff off lw.span w
                 lw.hostOff hspan hnowrap hwin hlo hhi
  have hb : vm.mem.extRegions[lw.extIdx]! = vm.mem.extRegions[lw.extIdx] :=
    getElem!_pos vm.mem.extRegions lw.extIdx hidx
  have hfind : findExtRegionIdx vm.mem.extRegions (lw.baseVal + sextInt64 off) w.bytes =
      some (lw.extIdx, lw.hostOff + (off - lw.minOff).toNat) := by
    apply findExtRegionIdxGo_hit_of_prior_none vm.mem.extRegions _ _ lw.extIdx _ hidx (by rw [← hb]; exact hsub)
      0 (Nat.zero_le _)
    intro j hj _ hlt
    have hjb : vm.mem.extRegions[j]! = vm.mem.extRegions[j] :=
      getElem!_pos vm.mem.extRegions j hj
    rw [← hjb]
    exact memRegion_disjoint_offsetOf_none _ lw.baseVal lw.minOff off lw.span w hnowrap (hprior j hlt) hlo hhi
  have hne : vm.mem.extRegions.isEmpty = false := array_isEmpty_false_of_lt hidx
  have hregWr : (vm.mem.extRegions[lw.extIdx]!).writable = true := hwr hwrW
  unfold GuestMem.store storeExtRegions writeExtRegionBytes
  simp only [hns, hni, hnh, hnr, hne, Bool.false_eq_true, ↓reduceIte, hfind, hregWr]

/-- Canonical 4-region `WinValid` is preserved across ANY succeeding `GuestMem.store`
    (including stores into `extRegions` subregions). -/
theorem winValid_preserved_by_extStore {vm : VmState} {lw : LiveWindow} {m' : GuestMem}
    {w : MemWidth} {vaddr val : UInt64}
    (hv : WinValid vm lw) (hstore : vm.mem.store w vaddr val = some m') :
    WinValid { vm with mem := m' } lw := by
  have hlay := memLayoutEq_guestMem_store hstore
  unfold WinValid at hv ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
  obtain ⟨s1, s2, s3, i1, i2, i3, p1, p2, p3, r1, r2, r3⟩ := hlay
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · cases hr : lw.region
    · rw [hr] at h4; exact (memRegion_offsetOf_congr_layout s1 s2).symm.trans h4
    · rw [hr] at h4; exact (memRegion_offsetOf_congr_layout i1 i2).symm.trans h4
    · rw [hr] at h4; exact (memRegion_offsetOf_congr_layout p1 p2).symm.trans h4
    · rw [hr] at h4; exact (memRegion_offsetOf_congr_layout r1 r2).symm.trans h4
  · intro hw
    obtain ⟨hw1, hw2⟩ := h5 hw
    refine ⟨?_, hw2⟩
    cases hr : lw.region
    · rw [hr] at hw1; exact s3.symm.trans hw1
    · rw [hr] at hw1; exact i3.symm.trans hw1
    · rw [hr] at hw1; exact p3.symm.trans hw1
    · rw [hr] at hw1; exact r3.symm.trans hw1
  · cases hr : lw.region
    · trivial
    · rw [hr] at h6; exact (regionDisjoint_congr_layout s1 s2).symm.trans h6
    · rw [hr] at h6
      exact ⟨(regionDisjoint_congr_layout s1 s2).symm.trans h6.1,
             (regionDisjoint_congr_layout i1 i2).symm.trans h6.2⟩
    · rw [hr] at h6
      exact ⟨(regionDisjoint_congr_layout s1 s2).symm.trans h6.1,
             (regionDisjoint_congr_layout i1 i2).symm.trans h6.2.1,
             (regionDisjoint_congr_layout p1 p2).symm.trans h6.2.2⟩

/-! ## 5. Concrete Non-Vacuous `direct_mapping` Multi-Account Witness (`0x400000000 + account_off_i`) -/

private def dmHdrRegion : MemRegion :=
  { vaddr := 0x400000000, data := Sbpf.zeroByteArray 24, writable := false }

private def dmAcct0Region : MemRegion :=
  -- Unaligned odd prime offset (`+24 + 137 = +161 = 0xA1`), writable 64B account data
  { vaddr := 0x4000000A1, data := Sbpf.zeroByteArray 64, writable := true }

private def dmAcct1Region : MemRegion :=
  -- Second unaligned account (`+161 + 64 + 149 = +374 = 0x176`), read-only (COW) 64B account
  { vaddr := 0x400000176, data := Sbpf.zeroByteArray 64, writable := false }

private def dmGuestMem : GuestMem :=
  { rodata := { vaddr := 0x0,         data := Sbpf.zeroByteArray 64, writable := false }
    stack  := { vaddr := 0x200000000, data := Sbpf.zeroByteArray 64, writable := true  }
    heap   := { vaddr := 0x300000000, data := Sbpf.zeroByteArray 64, writable := true  }
    input  := { vaddr := 0x400000000, data := ByteArray.empty,       writable := false }
    extRegions := #[dmHdrRegion, dmAcct0Region, dmAcct1Region] }

private def dmVmState : VmState :=
  { regs   := #[0, 0x4000000A1, 0x400000176, 0, 0, 0, 0, 0, 0, 0, 0x200000040]
    pc     := 0
    cu     := 10000
    frames := #[]
    mem    := dmGuestMem }

private def dmAcct0Win : ExtLiveWindow :=
  { extIdx   := 1
    baseReg  := 1
    baseVal  := 0x4000000A1
    minOff   := 0
    span     := 64
    hostOff  := 0
    writable := true }

/-- Concrete non-vacuous witness certifying `ExtRegionsDisjointFromCanonical`, `ExtWinValid`,
    windowed store+load roundtrip on unaligned account 0 (`0x4000000A1 + 8`), read-only rejection
    on account 1 (`0x400000176`), and cross-account non-interference. -/
theorem direct_mapping_multi_region_witness :
    ExtRegionsDisjointFromCanonical dmGuestMem ∧
    ExtWinValid dmVmState dmAcct0Win ∧
    (∃ m', dmGuestMem.store .b8 (0x4000000A1 + 8) 0xDEADBEEFCAFEBABE = some m' ∧
           m'.load .b8 (0x4000000A1 + 8) = some 0xDEADBEEFCAFEBABE ∧
           m'.load .b8 0x400000176 = dmGuestMem.load .b8 0x400000176 ∧
           ExtMemLayoutEq dmGuestMem m') ∧
    dmGuestMem.store .b8 0x400000176 42 = none := by
  have hdisj : ExtRegionsDisjointFromCanonical dmGuestMem := by
    refine ⟨?_, ?_⟩
    · intro i j hi hj hne
      have hi3 : i < 3 := hi
      have hj3 : j < 3 := hj
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hne
      | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 =>
        simp [MemRegion.disjoint, dmGuestMem, dmHdrRegion, dmAcct0Region, dmAcct1Region]
      | _ + 3, _ => omega
      | _, _ + 3 => omega
    · intro i hi
      have hi3 : i < 3 := hi
      match i with
      | 0 | 1 | 2 =>
        simp [MemRegion.disjoint, dmGuestMem, dmHdrRegion, dmAcct0Region, dmAcct1Region]
      | _ + 3 => omega
  have hidx1 : dmAcct0Win.extIdx < dmVmState.mem.extRegions.size := by
    simp [dmAcct0Win, dmVmState, dmGuestMem]
  have hwinOff : (dmVmState.mem.extRegions[dmAcct0Win.extIdx]'hidx1).offsetOf
      (dmAcct0Win.baseVal + sextInt64 dmAcct0Win.minOff) (UInt64.ofNat dmAcct0Win.span) =
      some dmAcct0Win.hostOff := by
    simp [MemRegion.offsetOf, dmVmState, dmGuestMem, dmAcct0Region, dmAcct0Win, sextInt64]; decide
  have hbaseEq : dmAcct0Win.baseVal = dmVmState.getReg dmAcct0Win.baseReg := by
    simp [dmAcct0Win, dmVmState, VmState.getReg]
  have hwin : ExtWinValid dmVmState dmAcct0Win :=
    extWinValid_of_disjoint hdisj hbaseEq (by decide) (by decide) hidx1 hwinOff (fun _ => rfl)
  refine ⟨hdisj, hwin, ?_, ?_⟩
  · have hst := extWin_store_subsumes hwin rfl .b8 8 0xDEADBEEFCAFEBABE (by decide) (by decide)
    have haddr : dmVmState.getReg dmAcct0Win.baseReg + sextInt64 8 = (0x4000000A1 : UInt64) + 8 := by
      simp [dmVmState, dmAcct0Win, VmState.getReg, sextInt64]; decide
    rw [haddr] at hst
    let m' := writeExtRegionBytes dmGuestMem 1 8 .b8 0xDEADBEEFCAFEBABE
    have hst' : dmGuestMem.store .b8 (0x4000000A1 + 8) 0xDEADBEEFCAFEBABE = some m' := hst
    have hlay := extMemLayoutEq_guestMem_store hst'
    have hwin' : ExtWinValid { dmVmState with mem := m' } dmAcct0Win :=
      extWinValid_of_extMemLayoutEq hwin rfl hlay
    have hld := extWin_load_subsumes hwin' .b8 8 (by decide) (by decide)
    have haddr' : ({ dmVmState with mem := m' } : VmState).getReg dmAcct0Win.baseReg + sextInt64 8 =
        (0x4000000A1 : UInt64) + 8 := by
      simp [dmVmState, dmAcct0Win, VmState.getReg, sextInt64]; decide
    rw [haddr'] at hld
    have hldVal : readRegionBytes (m'.extRegions[dmAcct0Win.extIdx]!) .b8
        (dmAcct0Win.hostOff + (8 - dmAcct0Win.minOff).toNat) = 0xDEADBEEFCAFEBABE := by
      have hm'1 : m'.extRegions[1]! =
          { dmAcct0Region with data := writeBytesLE dmAcct0Region.data 8 .b8 0xDEADBEEFCAFEBABE } := by
        simp [m', writeExtRegionBytes, dmGuestMem]
      change readRegionBytes (m'.extRegions[1]!) .b8 8 = 0xDEADBEEFCAFEBABE
      rw [hm'1]
      unfold readRegionBytes
      dsimp only
      rw [writeBytesLE_b8_eq_writeU64LE]
      exact readU64LE_writeU64LE_self _ 8 0xDEADBEEFCAFEBABE (by simp [dmAcct0Region])
    rw [hldVal] at hld
    have hidx2 : 2 < dmGuestMem.extRegions.size := by simp [dmGuestMem]
    have hhit1 : (dmGuestMem.extRegions[2]'hidx2).offsetOf 0x400000176 MemWidth.b8.bytes =
        some 0 := by
      simp [MemRegion.offsetOf, dmGuestMem, dmAcct1Region, MemWidth.bytes]
    have hiso := guestMem_load_writeExtRegionBytes_other_ext hdisj (i := 1) (j := 2)
      (off1 := 8) (w1 := .b8) (val1 := 0xDEADBEEFCAFEBABE) hidx1 hidx2 (by decide) hhit1
    exact ⟨m', hst', hld, hiso, hlay⟩
  · have hidx2 : 2 < dmGuestMem.extRegions.size := by simp [dmGuestMem]
    have hhit1 : (dmGuestMem.extRegions[2]'hidx2).offsetOf 0x400000176 MemWidth.b8.bytes =
        some 0 := by
      simp [MemRegion.offsetOf, dmGuestMem, dmAcct1Region, MemWidth.bytes]
    exact guestMem_store_extRegion_readonly_of_disjoint hdisj .b8 0x400000176 42 hidx2 hhit1 rfl

/-! ## 6. Mandatory `#trjitt_verify_axioms` Kernel Gate -/

#trjitt_verify_axioms Trjitt.Sbpf.memLayoutEq_guestMem_store
#trjitt_verify_axioms Trjitt.Sbpf.extMemLayoutEq_guestMem_store
#trjitt_verify_axioms Trjitt.Sbpf.extMemLayoutEq_guestMem_storeWithCfg
#trjitt_verify_axioms Trjitt.Sbpf.guestMem_store_preserves_rodata_all
#trjitt_verify_axioms memRegion_offsetOf_none_of_disjoint
#trjitt_verify_axioms extRegionsDisjointFromCanonical_of_extMemLayoutEq
#trjitt_verify_axioms guestMem_store_preserves_disjoint
#trjitt_verify_axioms guestMem_storeWithCfg_preserves_disjoint
#trjitt_verify_axioms findExtRegionIdx_unique_of_disjoint
#trjitt_verify_axioms storeExtRegions_eq_findWritable_of_disjoint
#trjitt_verify_axioms guestMem_load_extRegion_of_disjoint
#trjitt_verify_axioms guestMem_store_extRegion_writable_of_disjoint
#trjitt_verify_axioms guestMem_store_extRegion_readonly_of_disjoint
#trjitt_verify_axioms guestMem_load_writeExtRegionBytes_other_ext
#trjitt_verify_axioms loadExtRegions_storeExtRegions_b8_self
#trjitt_verify_axioms extWinValid_of_extMemLayoutEq
#trjitt_verify_axioms extWinValid_of_disjoint
#trjitt_verify_axioms extWin_load_subsumes
#trjitt_verify_axioms extWin_store_subsumes
#trjitt_verify_axioms winValid_preserved_by_extStore
#trjitt_verify_axioms direct_mapping_multi_region_witness

end Trjitt.DiscreteExtRegions
