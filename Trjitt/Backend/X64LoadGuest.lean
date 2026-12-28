import Trjitt.Backend.X64StoreFaultGuest

/-!
# Guest side of a load

`GuestMem.loadWithCfg` under `GuestMapped`, without stack-frame gaps: which region a load reads
(`load_flat`, `load_ext`, `load_none`) and the value it returns, `readRegionBytes`.
-/

namespace Trjitt.Backend.X64StoreFaultGuest
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open ZellicX86 Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64HostOracle

/-- The load without stack-frame gaps, one region after the other. -/
theorem loadWithCfg_eq {cfg : AgaveConfig} (hcfg : cfg.enableStackFrameGaps = false)
    (m : GuestMem) (w : MemWidth) (addr : UInt64) :
    m.loadWithCfg cfg w addr =
      match m.stack.offsetOf addr w.bytes with
      | some o => some (readRegionBytes m.stack w o)
      | none =>
        match m.input.offsetOf addr w.bytes with
        | some o => some (readRegionBytes m.input w o)
        | none =>
          match m.heap.offsetOf addr w.bytes with
          | some o => some (readRegionBytes m.heap w o)
          | none =>
            match m.rodata.offsetOf addr w.bytes with
            | some o => some (readRegionBytes m.rodata w o)
            | none =>
              match findExtRegionIdx m.extRegions addr w.bytes with
              | some (i, o) => some (readRegionBytes (m.extRegions[i]!) w o)
              | none => none := by
  have hempty : m.extRegions.isEmpty = true →
      findExtRegionIdx m.extRegions addr w.bytes = none := by
    intro h
    refine findExtRegionIdx_none_of_not_within fun i hi => ?_
    rw [Array.isEmpty_iff.mp h] at hi
    exact absurd hi (by simp)
  simp only [GuestMem.loadWithCfg, hcfg, Bool.not_false, ↓reduceIte, GuestMem.load,
    loadExtRegions]
  cases m.stack.offsetOf addr w.bytes with
  | some o => cases w <;> rfl
  | none =>
    cases m.input.offsetOf addr w.bytes with
    | some o => cases w <;> rfl
    | none =>
      cases m.heap.offsetOf addr w.bytes with
      | some o => cases w <;> rfl
      | none =>
        cases m.rodata.offsetOf addr w.bytes with
        | some o => cases w <;> rfl
        | none =>
          cases he : m.extRegions.isEmpty with
          | true => rw [hempty he]; rfl
          | false =>
            cases findExtRegionIdx m.extRegions addr w.bytes with
            | none => rfl
            | some p => obtain ⟨i, o⟩ := p; cases w <;> rfl

section Mapped

variable {ver : Version} {feat : Features} {env : HostEnv} {L : HostLayout} {m : GuestMem}
  {s : State} {cfg : AgaveConfig}

/-- `rodata` ends below the other flat regions, so an access inside it is inside none of
    them. -/
theorem rodata_within_not_flat {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver feat env L m s P) {addr : UInt64} {len : Nat}
    (hlen : 1 ≤ len) (hin : Within (getRegion m .rodata) addr len) {rid' : MemRegionId}
    (hr : rid' ≠ .rodata) : ¬ Within (getRegion m rid') addr len := by
  intro hw
  have h := ((flat_within_iff hm hr hlen).mp hw).1
  have ht : 2 ≤ flatTag rid' := by
    cases rid' with
    | rodata => exact absurd rfl hr
    | stack => decide
    | heap => decide
    | input => decide
  have hlow := hm.rodata_low
  have h1 : m.rodata.vaddr.toNat ≤ addr.toNat := hin.1
  have h2 : addr.toNat - m.rodata.vaddr.toNat + len ≤ m.rodata.data.size := hin.2
  omega

/-- A load inside a flat region reads that region. -/
theorem load_flat {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver feat env L m s P) (hcfg : cfg.enableStackFrameGaps = false)
    {rid : MemRegionId} {w : MemWidth} {addr : UInt64}
    (hin : Within (getRegion m rid) addr w.bytes.toNat) :
    m.loadWithCfg cfg w addr =
      some (readRegionBytes (getRegion m rid) w
        (addr.toNat - (getRegion m rid).vaddr.toNat)) := by
  have hpos := memWidth_bytes_pos w
  have hself := offsetOf_of_within hin
  have hother : ∀ rid', rid' ≠ .rodata → rid ≠ rid' →
      (getRegion m rid').offsetOf addr w.bytes = none := by
    intro rid' h1 h2
    refine offsetOf_eq_none_iff.mpr ?_
    by_cases hr : rid = .rodata
    · subst hr; exact rodata_within_not_flat hm hpos hin h1
    · exact flat_within_unique hm hr h1 h2 hpos hin
  rw [loadWithCfg_eq hcfg]
  cases rid with
  | stack =>
    simp only [getRegion] at hself ⊢
    simp only [hself]
  | input =>
    have h1 := hother .stack (by decide) (by decide)
    simp only [getRegion] at hself h1 ⊢
    simp only [hself, h1]
  | heap =>
    have h1 := hother .stack (by decide) (by decide)
    have h2 := hother .input (by decide) (by decide)
    simp only [getRegion] at hself h1 h2 ⊢
    simp only [hself, h1, h2]
  | rodata =>
    have h1 := hother .stack (by decide) (by decide)
    have h2 := hother .input (by decide) (by decide)
    have h3 := hother .heap (by decide) (by decide)
    simp only [getRegion] at hself h1 h2 h3 ⊢
    simp only [hself, h1, h2, h3]

/-- A load inside an ext region reads that region. -/
theorem load_ext {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver feat env L m s P) (hcfg : cfg.enableStackFrameGaps = false)
    {i : Nat} (hi : i < m.extRegions.size) {w : MemWidth} {addr : UInt64}
    (hin : Within (m.extRegions[i]!) addr w.bytes.toNat) :
    m.loadWithCfg cfg w addr =
      some (readRegionBytes (m.extRegions[i]!) w
        (addr.toNat - (m.extRegions[i]!).vaddr.toNat)) := by
  have hpos := memWidth_bytes_pos w
  have hnf : ∀ rid, (getRegion m rid).offsetOf addr w.bytes = none := fun rid =>
    offsetOf_eq_none_iff.mpr (ext_within_not_flat hm hi hpos hin rid)
  have h1 := hnf .stack
  have h2 := hnf .input
  have h3 := hnf .heap
  have h4 := hnf .rodata
  simp only [getRegion] at h1 h2 h3 h4
  rw [loadWithCfg_eq hcfg]
  simp only [h1, h2, h3, h4, findExtRegionIdx_of_within hm hi hpos hin]

/-- A load inside any owner's region reads that region. -/
theorem load_owner {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver feat env L m s P) (hcfg : cfg.enableStackFrameGaps = false)
    {o : Owner} (ho : o.Valid m) (hne : o ≠ .table) {w : MemWidth} {addr : UInt64}
    (hin : Within (regionOf m o) addr w.bytes.toNat) :
    m.loadWithCfg cfg w addr =
      some (readRegionBytes (regionOf m o) w (addr.toNat - (regionOf m o).vaddr.toNat)) := by
  cases o with
  | flat rid => exact load_flat hm hcfg hin
  | table => exact absurd rfl hne
  | ext i => exact load_ext hm hcfg ho hin

/-- A load in no region fails. -/
theorem load_none (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {addr : UInt64}
    (hflat : ∀ rid, ¬ Within (getRegion m rid) addr w.bytes.toNat)
    (hext : ∀ i, i < m.extRegions.size → ¬ Within (m.extRegions[i]!) addr w.bytes.toNat) :
    m.loadWithCfg cfg w addr = none := by
  have hnf : ∀ rid, (getRegion m rid).offsetOf addr w.bytes = none := fun rid =>
    offsetOf_eq_none_iff.mpr (hflat rid)
  have h1 := hnf .stack
  have h2 := hnf .input
  have h3 := hnf .heap
  have h4 := hnf .rodata
  simp only [getRegion] at h1 h2 h3 h4
  rw [loadWithCfg_eq hcfg]
  simp only [h1, h2, h3, h4, findExtRegionIdx_none_of_not_within hext]

end Mapped

#trjitt_verify_axioms load_flat
#trjitt_verify_axioms load_ext
#trjitt_verify_axioms load_none

#trjitt_verify_axioms loadWithCfg_eq
#trjitt_verify_axioms rodata_within_not_flat

end Trjitt.Backend.X64StoreFaultGuest
