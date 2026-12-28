-- SPDX-License-Identifier: Apache-2.0
import Trjitt.RunReads
import Trjitt.Backend.TargetCfgSim
import Trjitt.Backend.X64HostOracle
import Trjitt.Backend.SkewTable

/-!
# Sound read-touched superset foundations (target-independent)

Two small, target-independent tools shared by the ARM64 and x86-64 whole-image lazy-read
soundness theorems:

1. `live_det_unique_return`: any two runs of a `HostMachine` that is deterministic on `Live`
   states and cannot stay `Live` past a `Stop` state reach the same `Stop` state in the same
   number of steps.
2. `runFuel_trunc_not_ok`: truncating an external account `i` to `#[]` (`truncExt m i`) leaves
   every non-`i` memory access identical and turns the first read (or write) of account `i` into a
   non-`.ok` halt (`.accessViolation` for `ldx`/`stx`/`stImm`). Combined with
   `live_det_unique_return` and `image_*_skew_lazy_ends`, this shows that any deterministic lazy
   host run returning `.ok` from soft-closed (`ro_len = 0`) rows must have opened a sound superset
   of all read-touched external accounts.
-/

set_option autoImplicit false

namespace Trjitt.SkewReadTouched

open Trjitt.Sbpf Trjitt.Ir Trjitt.Analysis Trjitt.RunReads Trjitt.Backend Trjitt.Backend.TargetCfgSim
open Trjitt.Backend.X64HostOracle (Regions ExtEntry HostLayout Capacity SkewTableOk regionOf guestDisjoint)

/-! ## 1. Determinism up to dead ends -/

theorem stepN_dead {S : Type} {M : HostMachine S} {Live : S → Prop}
    (hdead : ∀ s t, ¬ Live s → M.step s t → ¬ Live t)
    {k : Nat} {s t : S} (hd : ¬ Live s) (r : StepN M k s t) : ¬ Live t := by
  induction r with
  | zero => exact hd
  | succ hstep _ ih => exact ih (hdead _ _ hd hstep)

theorem stepN_live_of_end {S : Type} {M : HostMachine S} {Live : S → Prop}
    (hdead : ∀ s t, ¬ Live s → M.step s t → ¬ Live t)
    {k : Nat} {s t : S} (r : StepN M k s t) (hl : Live t) : Live s :=
  Classical.byContradiction fun hd => stepN_dead hdead hd r hl

/-- Two runs of a `Live`-deterministic machine from the same start state to `Stop` end at the
    same state and step count. -/
theorem live_det_unique_return {S : Type} (M : HostMachine S) (Live Stop : S → Prop)
    (hdead : ∀ s t, ¬ Live s → M.step s t → ¬ Live t)
    (hdet : ∀ s t₁ t₂, Live s → Live t₁ → Live t₂ → M.step s t₁ → M.step s t₂ → t₁ = t₂)
    (hstop_live : ∀ s, Stop s → Live s)
    (hstop_end : ∀ s t, Stop s → M.step s t → ¬ Live t)
    {k₁ k₂ : Nat} {s t₁ t₂ : S}
    (r₁ : StepN M k₁ s t₁) (r₂ : StepN M k₂ s t₂)
    (h₁ : Stop t₁) (h₂ : Stop t₂) : t₁ = t₂ ∧ k₁ = k₂ := by
  induction r₁ generalizing k₂ t₂ with
  | zero =>
    cases r₂ with
    | zero => exact ⟨rfl, rfl⟩
    | succ hstep r₂' =>
      exact absurd (stepN_live_of_end hdead r₂' (hstop_live _ h₂)) (hstop_end _ _ h₁ hstep)
  | @succ n a b c hstep₁ r₁' ih =>
    have hLb : Live b := stepN_live_of_end hdead r₁' (hstop_live _ h₁)
    have hLa : Live a := stepN_live_of_end hdead (.succ hstep₁ r₁') (hstop_live _ h₁)
    cases r₂ with
    | zero => exact absurd hLb (hstop_end _ _ h₂ hstep₁)
    | @succ m _ d _ hstep₂ r₂' =>
      have hLd : Live d := stepN_live_of_end hdead r₂' (hstop_live _ h₂)
      have heq : b = d := hdet a b d hLa hLb hLd hstep₁ hstep₂
      subst heq
      obtain ⟨ht, hk⟩ := ih r₂' h₁ h₂
      exact ⟨ht, congrArg Nat.succ hk⟩

#trjitt_verify_axioms live_det_unique_return

/-! ## 2. Truncating one external account -/

/-- Replace external account `i` with an empty region at the same virtual address and writability. -/
def truncExt (m : GuestMem) (i : Nat) : GuestMem :=
  { m with extRegions := m.extRegions.modify i fun r => { r with data := ByteArray.empty } }

theorem truncExt_size (m : GuestMem) (i : Nat) : (truncExt m i).extRegions.size = m.extRegions.size := by
  simp [truncExt]

theorem truncExt_get_eq (m : GuestMem) {i : Nat} (hi : i < m.extRegions.size) :
    (truncExt m i).extRegions[i]! = { m.extRegions[i]! with data := ByteArray.empty } := by
  unfold truncExt
  rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i hi]
  simp [Array.getElem_modify]

theorem truncExt_get_ne (m : GuestMem) {i j : Nat} (hne : j ≠ i) :
    (truncExt m i).extRegions[j]! = m.extRegions[j]! := by
  unfold truncExt
  by_cases hj : j < m.extRegions.size
  · rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj]
    simp [Array.getElem_modify, Ne.symm hne]
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg _ j hj]

theorem truncExt_regions {m : GuestMem} (hR : Regions m) (i : Nat) : Regions (truncExt m i) where
  flat_vaddr := hR.flat_vaddr
  flat_size := hR.flat_size
  ext_sorted := by
    intro a b hab hb
    rw [truncExt_size] at hb
    have h1 : (truncExt m i).extRegions[a]!.vaddr = m.extRegions[a]!.vaddr ∧
        (truncExt m i).extRegions[a]!.data.size ≤ m.extRegions[a]!.data.size := by
      by_cases ha : a = i
      · subst ha; rw [truncExt_get_eq m (by omega)]; exact ⟨rfl, Nat.zero_le _⟩
      · rw [truncExt_get_ne m ha]; exact ⟨rfl, Nat.le_refl _⟩
    have h2 : (truncExt m i).extRegions[b]!.vaddr = m.extRegions[b]!.vaddr := by
      by_cases hbi : b = i
      · subst hbi; rw [truncExt_get_eq m hb]
      · rw [truncExt_get_ne m hbi]
    have hs := hR.ext_sorted a b hab hb
    rw [h1.1, h2]; omega
  ext_nowrap := by
    intro a ha
    rw [truncExt_size] at ha
    have hn := hR.ext_nowrap a ha
    by_cases hai : a = i
    · subst hai; rw [truncExt_get_eq m ha]; simp only [ByteArray.size_empty, Nat.add_zero]; omega
    · rw [truncExt_get_ne m hai]; exact hn
  ext_flat_disj := by
    intro a ha rid
    rw [truncExt_size] at ha
    have hd := hR.ext_flat_disj a ha rid
    by_cases hai : a = i
    · subst hai
      unfold Trjitt.Backend.X64HostOracle.guestDisjoint at hd ⊢
      rw [truncExt_get_eq m ha]
      have hgr : getRegion (truncExt m a) rid = getRegion m rid := by cases rid <;> rfl
      rw [hgr]
      simp only [ByteArray.size_empty, Nat.add_zero]
      omega
    · rw [truncExt_get_ne m hai]
      have hgr : getRegion (truncExt m i) rid = getRegion m rid := by cases rid <;> rfl
      rw [hgr]; exact hd

theorem offsetOf_empty {r : MemRegion} {a len : UInt64} (hpos : 0 < len.toNat) (hsz : r.data.size = 0) :
    r.offsetOf a len = none := by
  unfold MemRegion.offsetOf
  by_cases h1 : a ≥ r.vaddr
  · rw [ite_eq_left h1, ite_eq_right (by omega)]
  · rw [ite_eq_right h1]

theorem offsetOf_some_bounds {r : MemRegion} {a len : UInt64} {off : Nat}
    (h : r.offsetOf a len = some off) :
    r.vaddr.toNat ≤ a.toNat ∧ off = a.toNat - r.vaddr.toNat ∧ off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  by_cases hge : a ≥ r.vaddr
  · rw [ite_eq_left hge] at h
    have hle : r.vaddr.toNat ≤ a.toNat := hge
    have hsub : (a - r.vaddr).toNat = a.toNat - r.vaddr.toNat := by
      show (a.toBitVec - r.vaddr.toBitVec).toNat = _
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]; rfl
    by_cases hfit : (a - r.vaddr).toNat + len.toNat ≤ r.data.size
    · rw [ite_eq_left hfit] at h
      injection h with h
      exact ⟨hle, h.symm.trans hsub, by omega⟩
    · rw [ite_eq_right hfit] at h; cases h
  · rw [ite_eq_right hge] at h; cases h

theorem findExtRegionIdxGo_none_of_after {exts : Array MemRegion} {a len : UInt64} {k : Nat}
    (hpos : 0 < len.toNat) (hhi : ∀ j, k ≤ j → j < exts.size → a.toNat < exts[j]!.vaddr.toNat) :
    findExtRegionIdxGo exts a len k = none := by
  unfold findExtRegionIdxGo
  split
  · rename_i hlt
    have hk := hhi k (Nat.le_refl k) hlt
    rw [getElem!_pos exts k hlt] at hk
    have hnone : exts[k].offsetOf a len = none := by
      unfold MemRegion.offsetOf
      have hnge : ¬ a ≥ exts[k].vaddr := fun hge => by
        have : exts[k].vaddr.toNat ≤ a.toNat := hge
        omega
      rw [ite_eq_right hnge]
    rw [hnone]
    exact findExtRegionIdxGo_none_of_after hpos (fun j hj hjl => hhi j (by omega) hjl)
  · rfl
termination_by exts.size - k

theorem findExtRegionIdxGo_trunc {m : GuestMem} (hR : Regions m) (i : Nat)
    {a len : UInt64} (hpos : 0 < len.toNat) (k : Nat) :
    findExtRegionIdxGo (truncExt m i).extRegions a len k =
      match findExtRegionIdxGo m.extRegions a len k with
      | some (j, o) => if j = i then none else some (j, o)
      | none => none := by
  unfold findExtRegionIdxGo
  by_cases hlt : k < m.extRegions.size
  · have hlt' : k < (truncExt m i).extRegions.size := by rw [truncExt_size]; exact hlt
    simp only [hlt, hlt', ↓reduceDIte]
    by_cases hki : k = i
    · subst hki
      have heq : (truncExt m k).extRegions[k] = { m.extRegions[k]! with data := ByteArray.empty } := by
        rw [← getElem!_pos _ k hlt']; exact truncExt_get_eq m hlt
      rw [heq, offsetOf_empty hpos (by simp)]
      cases hmk : m.extRegions[k].offsetOf a len with
      | none => exact findExtRegionIdxGo_trunc hR k hpos (k + 1)
      | some o =>
        simp only [↓reduceIte]
        obtain ⟨hlo, hoff, hfit⟩ := offsetOf_some_bounds hmk
        refine findExtRegionIdxGo_none_of_after hpos fun j hj hjl => ?_
        rw [truncExt_size] at hjl
        have hne : j ≠ k := by omega
        rw [truncExt_get_ne m hne]
        have hs := hR.ext_sorted k j (by omega) hjl
        rw [getElem!_pos m.extRegions k hlt] at hs
        omega
    · have heq : (truncExt m i).extRegions[k] = m.extRegions[k] := by
        rw [← getElem!_pos _ k hlt', truncExt_get_ne m hki, getElem!_pos _ k hlt]
      rw [heq]
      cases m.extRegions[k].offsetOf a len with
      | some o => simp [hki]
      | none => exact findExtRegionIdxGo_trunc hR i hpos (k + 1)
  · have hlt' : ¬ k < (truncExt m i).extRegions.size := by rw [truncExt_size]; exact hlt
    simp only [hlt, hlt', ↓reduceDIte]
termination_by m.extRegions.size - k

theorem spotOf_trunc {cfg : AgaveConfig} {m : GuestMem} (hR : Regions m) (i : Nat)
    {len a : UInt64} (hpos : 0 < len.toNat) :
    spotOf cfg (truncExt m i) len a =
      match spotOf cfg m len a with
      | some (.ext j o) => if j = i then none else some (.ext j o)
      | other => other := by
  have hgo := findExtRegionIdxGo_trunc (a := a) hR i hpos 0
  unfold spotOf restOf
  simp only [findExtRegionIdx] at hgo ⊢
  rw [hgo]
  have hs : (truncExt m i).stack = m.stack := rfl
  have hi' : (truncExt m i).input = m.input := rfl
  have hh : (truncExt m i).heap = m.heap := rfl
  have hr : (truncExt m i).rodata = m.rodata := rfl
  rw [hs, hi', hh, hr]
  cases cfg.enableStackFrameGaps <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte]
  · cases m.stack.offsetOf a len <;> try rfl
    cases m.input.offsetOf a len <;> try rfl
    cases m.heap.offsetOf a len <;> try rfl
    cases m.rodata.offsetOf a len <;> try rfl
    cases findExtRegionIdxGo m.extRegions a len 0 with
    | none => rfl
    | some p => obtain ⟨j, o⟩ := p; by_cases hj : j = i <;> simp [hj]
  · cases m.stack.offsetOfGapped cfg.stackFrameSize a len <;> try rfl
    cases m.stack.isStackGapFault cfg a len <;> try rfl
    cases m.input.offsetOf a len <;> try rfl
    cases m.heap.offsetOf a len <;> try rfl
    cases m.rodata.offsetOf a len <;> try rfl
    cases findExtRegionIdxGo m.extRegions a len 0 with
    | none => rfl
    | some p => obtain ⟨j, o⟩ := p; by_cases hj : j = i <;> simp [hj]

theorem load_trunc {cfg : AgaveConfig} {m : GuestMem} (hR : Regions m) (i : Nat) (w : MemWidth) (a : UInt64) :
    (truncExt m i).loadWithCfg cfg w a =
      match spotOf cfg m w.bytes a with
      | some (.ext j o) => if j = i then none else some (readAt m w (.ext j o))
      | some (.flat r o) => some (readAt m w (.flat r o))
      | none => none := by
  have hpos : 0 < w.bytes.toNat := by cases w <;> decide
  rw [load_eq, spotOf_trunc hR i hpos]
  cases hsp : spotOf cfg m w.bytes a with
  | none => rfl
  | some q =>
    cases q with
    | flat r o => rfl
    | ext j o =>
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, readAt, regionAt, truncExt_get_ne m hj]

theorem putAt_trunc {m : GuestMem} {i : Nat} {w : MemWidth} {v : UInt64} {q : Spot}
    (hq : ∀ o, q ≠ .ext i o) :
    putAt (truncExt m i) w v q = (putAt m w v q).map (fun m' => truncExt m' i) := by
  cases q with
  | flat r o =>
    cases r with
    | rodata => rfl
    | stack =>
      by_cases hw : m.stack.writable = true <;> simp [putAt, Trjitt.Ir.SlotSpec.storeAt, truncExt, hw]
    | input =>
      by_cases hw : m.input.writable = true <;> simp [putAt, Trjitt.Ir.SlotSpec.storeAt, truncExt, hw]
    | heap =>
      by_cases hw : m.heap.writable = true <;> simp [putAt, Trjitt.Ir.SlotSpec.storeAt, truncExt, hw]
  | ext j o =>
    have hne : j ≠ i := fun h => hq o (by rw [h])
    simp only [putAt, truncExt_get_ne m hne]
    by_cases hw : (m.extRegions[j]!).writable = true
    · simp only [hw, ↓reduceIte, Option.map_some, truncExt]
      congr 2
      apply Array.ext
      · simp
      · intro k h1 h2
        by_cases hj : j < m.extRegions.size
        · by_cases hki : k = i
          · subst hki
            simp only [Array.set!, Array.setIfInBounds, hj, Array.size_modify, ↓reduceDIte,
              Array.getElem_set, Array.getElem_modify, hne, Ne.symm hne, ↓reduceIte]
          · by_cases hkj : k = j
            · subst hkj
              simp only [Array.set!, Array.setIfInBounds, hj, Array.size_modify, ↓reduceDIte,
                Array.getElem_set, Array.getElem_modify, hki, Ne.symm hki, ↓reduceIte]
            · simp only [Array.set!, Array.setIfInBounds, hj, Array.size_modify, ↓reduceDIte,
                Array.getElem_set, Array.getElem_modify, hki, Ne.symm hki, hkj, Ne.symm hkj, ↓reduceIte]
        · simp only [Array.set!, Array.setIfInBounds, hj, Array.size_modify, ↓reduceDIte]
    · simp [hw]

theorem store_trunc {cfg : AgaveConfig} {m : GuestMem} (hR : Regions m) (i : Nat) (w : MemWidth) (a v : UInt64) :
    (truncExt m i).storeWithCfg cfg w a v =
      match spotOf cfg m w.bytes a with
      | some (.ext j o) => if j = i then none else (putAt m w v (.ext j o)).map (fun m' => truncExt m' i)
      | some (.flat r o) => (putAt m w v (.flat r o)).map (fun m' => truncExt m' i)
      | none => none := by
  have hpos : 0 < w.bytes.toNat := by cases w <;> decide
  rw [store_eq, spotOf_trunc hR i hpos]
  cases spotOf cfg m w.bytes a with
  | none => rfl
  | some q =>
    cases q with
    | flat r o =>
      dsimp only [Option.bind_some]
      exact putAt_trunc (fun _ h => nomatch h)
    | ext j o =>
      by_cases hj : j = i
      · simp [hj]
      · simp only [hj, ↓reduceIte, Option.bind_some]
        exact putAt_trunc (fun _ h => hj (by injection h))

theorem regions_putAt {m m' : GuestMem} (hR : Regions m) {w : MemWidth} {v : UInt64} {q : Spot}
    (hin : ∀ j o, q = .ext j o → j < m.extRegions.size)
    (hp : putAt m w v q = some m') : Regions m' := by
  have hlay : SameLayout m m' := by
    rw [putAt_set] at hp
    by_cases hc : (q.isRodata || !(regionAt m q).writable) = true
    · rw [ite_eq_left hc] at hp; cases hp
    · rw [ite_eq_right hc] at hp
      injection hp with hm'
      subst hm'
      have hsz := writeBytesLE_size (regionAt m q).data q.off w v
      cases q with
      | flat r o =>
        cases r with
        | rodata => exact absurd rfl hc
        | stack =>
          refine ⟨fun r' => by cases r' <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, hsz.symm, rfl⟩,
            ⟨rfl, fun j _ _ => ⟨rfl, rfl, rfl⟩⟩⟩
        | input =>
          refine ⟨fun r' => by cases r' <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, hsz.symm, rfl⟩,
            ⟨rfl, fun j _ _ => ⟨rfl, rfl, rfl⟩⟩⟩
        | heap =>
          refine ⟨fun r' => by cases r' <;> first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨rfl, hsz.symm, rfl⟩,
            ⟨rfl, fun j _ _ => ⟨rfl, rfl, rfl⟩⟩⟩
      | ext x o =>
        have hx := hin x o rfl
        refine ⟨fun r' => by cases r' <;> exact ⟨rfl, rfl, rfl⟩, ⟨by simp [setAt], fun j hj1 hj2 => ?_⟩⟩
        simp only [setAt, Array.set!, Array.setIfInBounds, hx, ↓reduceDIte, Array.getElem_set]
        by_cases hxj : x = j
        · subst hxj
          simp only [regionAt, Spot.off, getElem!_pos m.extRegions x hx] at hsz ⊢
          simp [hsz.symm]
        · simp [hxj]
  exact
    { flat_vaddr := fun rid hr => (hlay.flat rid).vaddr.symm.trans (hR.flat_vaddr rid hr)
      flat_size := fun rid hr => (hlay.flat rid).size ▸ hR.flat_size rid hr
      ext_sorted := fun a b hab hb => by
        rw [← hlay.ext.1] at hb
        have ha := ext_shape hlay.ext a
        have hb' := ext_shape hlay.ext b
        rw [← ha.vaddr, ← ha.size, ← hb'.vaddr]
        exact hR.ext_sorted a b hab hb
      ext_nowrap := fun a ha => by
        rw [← hlay.ext.1] at ha
        have hs := ext_shape hlay.ext a
        rw [← hs.vaddr, ← hs.size]
        exact hR.ext_nowrap a ha
      ext_flat_disj := fun a ha rid => by
        rw [← hlay.ext.1] at ha
        have hs := ext_shape hlay.ext a
        have hf := hlay.flat rid
        unfold Trjitt.Backend.X64HostOracle.guestDisjoint
        rw [← hs.vaddr, ← hs.size, ← hf.vaddr, ← hf.size]
        exact hR.ext_flat_disj a ha rid }

/-! ## 3. Syscall compatibility with account truncation & `runFuel_trunc_not_ok` -/

/-- Syscall behavior when external account `i` is truncated to `#[]`:
    - preserving `Regions` across continuing calls;
    - agreeing modulo `truncExt _ i` when `V.rd` does not touch account `i` (or halting non-`.ok`
      if `V.wr` touches `i`);
    - halting with `code ≠ .ok ∧ code ≠ .outOfCompute` whenever `V.rd` touches account `i`. -/
structure TruncSys (i : Nat) (V : SysView) (sys : SyscallHandler) : Prop where
  preserves_regions : ∀ h st st', Regions st.mem → sys h st = .cont st' → Regions st'.mem
  step_trunc : ∀ h st, Regions st.mem →
    ((∃ o, V.rd h st (.ext i o)) →
      ∃ c t', sys h (withMem st (truncExt st.mem i)) = .halt c t' ∧ c ≠ .ok ∧ c ≠ .outOfCompute) ∧
    ((¬ ∃ o, V.rd h st (.ext i o)) → ∀ st', sys h st = .cont st' →
      sys h (withMem st (truncExt st.mem i)) = .cont (withMem st' (truncExt st'.mem i)) ∨
      ∃ c t', sys h (withMem st (truncExt st.mem i)) = .halt c t' ∧ c ≠ .ok ∧ c ≠ .outOfCompute)

/-- Empty syscall read/write view. -/
def emptyView : SysView := ⟨fun _ _ _ => False, fun _ _ _ => False⟩

/-- The default syscall handler always aborts with `.syscallAbort` and satisfies `TruncSys`. -/
theorem defaultSyscallHandler_truncSys (i : Nat) :
    TruncSys i emptyView defaultSyscallHandler where
  preserves_regions := fun _ _ _ _ h => nomatch h
  step_trunc := fun _ _ _ => ⟨fun ⟨_, hf⟩ => hf.elim, fun _ _ h => nomatch h⟩

/-- Syscall behavior when external account `i` is neither read nor written (`UnusedSys`):
    - preserves `Regions` across continuing calls;
    - never halts with `.ok`;
    - commutes with `truncExt _ i` whenever neither `V.rd` nor `V.wr` touches account `i`. -/
structure UnusedSys (i : Nat) (V : SysView) (sys : SyscallHandler) : Prop where
  preserves_regions : ∀ h st st', Regions st.mem → sys h st = .cont st' → Regions st'.mem
  no_halt_ok : ∀ h st st', sys h st ≠ .halt .ok st'
  step_unused : ∀ h st st', Regions st.mem →
    (¬ ∃ o, V.rd h st (.ext i o)) → (¬ ∃ o, V.wr h st (.ext i o)) →
    sys h st = .cont st' →
    sys h (withMem st (truncExt st.mem i)) = .cont (withMem st' (truncExt st'.mem i))

theorem defaultSyscallHandler_unusedSys (i : Nat) :
    UnusedSys i emptyView defaultSyscallHandler where
  preserves_regions := fun _ _ _ _ h => nomatch h
  no_halt_ok := fun _ _ _ h => nomatch h
  step_unused := fun _ _ _ _ _ _ h => nomatch h

theorem defaultSyscallHandler_sysLike :
    SysLike emptyView defaultSyscallHandler defaultSyscallHandler := by
  intro h s t ha _
  exact ⟨rfl, ha.rest, Follow.still ha.layout⟩

/-- A concrete continuing register-only syscall handler (`r0 := 42`, `r1..r10` and guest memory
    untouched) witnessing that `TruncSys`, `UnusedSys`, `SysLike emptyView`, and
    `RegisterSyscalls` are inhabited by handlers that actually continue (not only aborting ones). -/
def constRetSyscall : SyscallHandler := fun _ st =>
  .cont { st with regs := #[42, st.regs[1]!, st.regs[2]!, st.regs[3]!, st.regs[4]!,
    st.regs[5]!, st.regs[6]!, st.regs[7]!, st.regs[8]!, st.regs[9]!, st.regs[10]!] }

theorem constRetSyscall_truncSys (i : Nat) :
    TruncSys i emptyView constRetSyscall where
  preserves_regions := fun _ _ _ hR h => by cases h; exact hR
  step_trunc := fun _ _ _ =>
    ⟨fun ⟨_, hf⟩ => hf.elim,
     fun _ _ h => by cases h; exact .inl rfl⟩

theorem constRetSyscall_unusedSys (i : Nat) :
    UnusedSys i emptyView constRetSyscall where
  preserves_regions := fun _ _ _ hR h => by cases h; exact hR
  no_halt_ok := fun _ _ _ h => nomatch h
  step_unused := fun _ _ _ _ _ _ h => by cases h; rfl

theorem constRetSyscall_sysLike :
    SysLike emptyView constRetSyscall constRetSyscall := by
  intro _ s t ha _
  obtain ⟨hrest, hlay⟩ := ha
  unfold constRetSyscall Goes
  refine ⟨?_, Follow.still hlay⟩
  rw [hrest]
  rfl

theorem constRetSyscall_registerSyscalls : RegisterSyscalls constRetSyscall where
  quiet := fun _ _ => ⟨rfl, rfl, rfl⟩
  visible := fun _ _ _ hr hc => by
    refine ⟨fun i hi => ?_, hc⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => exact hr 1 (by decide)
    | 2, _ => exact hr 2 (by decide)
    | 3, _ => exact hr 3 (by decide)
    | 4, _ => exact hr 4 (by decide)
    | 5, _ => exact hr 5 (by decide)
    | 6, _ => exact hr 6 (by decide)
    | 7, _ => exact hr 7 (by decide)
    | 8, _ => exact hr 8 (by decide)
    | 9, _ => exact hr 9 (by decide)
    | 10, _ => exact hr 10 (by decide)

theorem withMem_getReg (vm : VmState) (m : GuestMem) (r : Reg) :
    (withMem vm m).getReg r = vm.getReg r := rfl

theorem withMem_mem (vm : VmState) (m : GuestMem) :
    (withMem vm m).mem = m := rfl

theorem setReg_mem (vm : VmState) (r : Reg) (v : UInt64) :
    (vm.setReg r v).mem = vm.mem := rfl

/-- **If a run halts `.ok` and reads external account `i`, then running the exact same program with
    account `i` truncated to `#[]` halts with `code ≠ .ok ∧ code ≠ .outOfCompute`.** -/
theorem runFuel_trunc_not_ok {prog : VerifiedProgram} {V : SysView} {sys : SyscallHandler} {i : Nat}
    (hsys : TruncSys i V sys) :
    ∀ (fuel : Nat) {vm vmF : VmState},
      Regions vm.mem →
      (∃ o, runReads prog V sys fuel vm (.ext i o)) →
      Sbpf.runFuel prog sys fuel vm = .halt .ok vmF →
      ∃ code vm', Sbpf.runFuel prog sys fuel (withMem vm (truncExt vm.mem i)) = .halt code vm' ∧
        code ≠ .ok ∧ code ≠ .outOfCompute
  | 0, _, _, _, ⟨_, hr⟩, _ => hr.elim
  | n + 1, vm, vmF, hR, ⟨o, hr⟩, hok => by
    unfold Sbpf.runFuel at hok ⊢
    by_cases hcu : vm.cu ≤ 0
    · simp only [runReads, stepReads, hcu, not_true_eq_false, false_and, false_or] at hr
      have hst : stepInsn prog sys vm = .halt .outOfCompute vm := by
        simp [stepInsn, hcu]
      rw [hst] at hok; cases hok
    · by_cases hpc : vm.pc ≥ prog.numSlots
      · simp [stepInsn, hcu, hpc] at hok
      · cases hi : prog.insns[vm.pc]! with
        | none =>
          simp [stepInsn, hcu, hpc, hi] at hok
        | some insn =>
          cases hmf : memFree insn with
          | true =>
            have hno : ¬ stepReads prog V vm (.ext i o) := by
              unfold stepReads; rw [hi]; intro ⟨_, _, h⟩
              cases insn <;> simp [memFree] at hmf <;> exact h
            have hstep := step_memFree prog sys sys vm (truncExt vm.mem i) insn hcu hpc hi hmf
            have hmem : ∀ s', stepInsn prog sys vm = .cont s' → s'.mem = vm.mem := by
              intro s' hs
              have h0 := step_memFree prog sys sys vm vm.mem insn hcu hpc hi hmf
              rw [hs] at h0
              have : withMem vm vm.mem = vm := rfl
              rw [this, hs] at h0
              injection h0 with h0
              simpa [mapVm, withMem] using congrArg VmState.mem h0
            cases hs : stepInsn prog sys vm with
            | halt c s' =>
              rw [hs] at hok; cases hok
              simp only [runReads, hs, or_false] at hr
              exact (hno hr).elim
            | cont s' =>
              rw [hs] at hok hstep
              simp only [runReads, hs] at hr
              have hr' : runReads prog V sys n s' (.ext i o) := hr.resolve_left hno
              rw [hstep]
              dsimp only [mapVm]
              have hm' : s'.mem = vm.mem := hmem s' hs
              rw [← hm']
              exact runFuel_trunc_not_ok hsys n (hm'.symm ▸ hR) ⟨o, hr'⟩ hok
          | false =>
            cases insn with
            | ldx w dst src off =>
              have h1 := stepInsn_ldx prog sys vm w dst src off hcu hpc hi
              have h2 := stepInsn_ldx prog sys (withMem vm (truncExt vm.mem i)) w dst src off hcu hpc hi
              rw [h1] at hok
              rw [h2]
              simp only [withMem_getReg, withMem_mem]
              have hl1 := load_eq prog.cfg vm.mem w (vm.getReg src + sextOff off)
              have hl2 := load_trunc (cfg := prog.cfg) hR i w (vm.getReg src + sextOff off)
              cases hsp : spotOf prog.cfg vm.mem w.bytes (vm.getReg src + sextOff off) with
              | none =>
                rw [hsp] at hl1; simp only [Option.map_none] at hl1
                rw [hl1] at hok; cases hok
              | some q =>
                rw [hsp] at hl1 hl2
                cases q with
                | ext j off0 =>
                  by_cases hji : j = i
                  · subst hji
                    simp only [↓reduceIte] at hl2
                    rw [hl2]
                    exact ⟨.accessViolation, _, rfl, by decide, by decide⟩
                  · simp only [hji, ↓reduceIte] at hl2
                    simp only [Option.map_some] at hl1
                    rw [hl1] at hok
                    rw [hl2]
                    have hno : ¬ stepReads prog V vm (.ext i o) := by
                      unfold stepReads; rw [hi]; rintro ⟨_, _, ⟨q', hq', hc⟩⟩
                      rw [hsp] at hq'; cases hq'
                      obtain ⟨k, _, he⟩ := hc
                      simp [Spot.plus] at he; exact hji he.1.symm
                    simp only [runReads, h1, hl1] at hr
                    have hr' := hr.resolve_left hno
                    dsimp only at hok hr' ⊢
                    exact runFuel_trunc_not_ok
                      (vm := { ({ vm with cu := vm.cu - 1 }.setReg dst (readAt vm.mem w (.ext j off0))) with pc := vm.pc + 1 })
                      hsys n hR ⟨o, hr'⟩ hok
                | flat r off0 =>
                  simp only [Option.map_some] at hl1
                  rw [hl1] at hok
                  rw [hl2]
                  have hno : ¬ stepReads prog V vm (.ext i o) := by
                    unfold stepReads; rw [hi]; rintro ⟨_, _, ⟨q', hq', hc⟩⟩
                    rw [hsp] at hq'; cases hq'
                    obtain ⟨k, _, he⟩ := hc
                    simp [Spot.plus] at he
                  simp only [runReads, h1, hl1] at hr
                  have hr' := hr.resolve_left hno
                  dsimp only at hok hr' ⊢
                  exact runFuel_trunc_not_ok
                    (vm := { ({ vm with cu := vm.cu - 1 }.setReg dst (readAt vm.mem w (.flat r off0))) with pc := vm.pc + 1 })
                    hsys n hR ⟨o, hr'⟩ hok
            | stx w dst src off =>
              have h1 := stepInsn_stx prog sys vm w dst src off hcu hpc hi
              have h2 := stepInsn_stx prog sys (withMem vm (truncExt vm.mem i)) w dst src off hcu hpc hi
              rw [h1] at hok; rw [h2]
              unfold storeOutcome at hok ⊢
              simp only [withMem_getReg, withMem_mem]
              have hs1 := store_eq prog.cfg vm.mem w (vm.getReg dst + sextOff off) (vm.getReg src)
              have hs2 := store_trunc (cfg := prog.cfg) hR i w (vm.getReg dst + sextOff off) (vm.getReg src)
              cases hsp : spotOf prog.cfg vm.mem w.bytes (vm.getReg dst + sextOff off) with
              | none =>
                rw [hsp] at hs1; simp only [Option.bind_none] at hs1
                rw [hs1] at hok; cases hok
              | some q =>
                rw [hsp] at hs1 hs2
                simp only [Option.bind_some] at hs1
                cases q with
                | ext j off0 =>
                  by_cases hji : j = i
                  · subst hji; simp only [↓reduceIte] at hs2; rw [hs2]
                    exact ⟨.accessViolation, _, rfl, by decide, by decide⟩
                  · simp only [hji, ↓reduceIte] at hs2
                    cases hp : putAt vm.mem w (vm.getReg src) (.ext j off0) with
                    | none => rw [hp] at hs1; rw [hs1] at hok; cases hok
                    | some m' =>
                      rw [hp] at hs1 hs2; simp only [Option.map_some] at hs2
                      rw [hs1] at hok; rw [hs2]
                      have hno : ¬ stepReads prog V vm (.ext i o) := by
                        unfold stepReads; rw [hi]; exact fun ⟨_, _, h⟩ => h
                      simp only [runReads, h1, storeOutcome, hs1] at hr
                      have hr' := hr.resolve_left hno
                      have hR' := regions_putAt hR (fun _ _ e => spotOf_ext (e ▸ hsp)) hp
                      dsimp only [withMem] at hok hr' ⊢
                      exact runFuel_trunc_not_ok hsys n hR' ⟨o, hr'⟩ hok
                | flat r off0 =>
                  dsimp only at hs2
                  cases hp : putAt vm.mem w (vm.getReg src) (.flat r off0) with
                  | none => rw [hp] at hs1; rw [hs1] at hok; cases hok
                  | some m' =>
                    rw [hp] at hs1 hs2; simp only [Option.map_some] at hs2
                    rw [hs1] at hok; rw [hs2]
                    have hno : ¬ stepReads prog V vm (.ext i o) := by
                      unfold stepReads; rw [hi]; exact fun ⟨_, _, h⟩ => h
                    simp only [runReads, h1, storeOutcome, hs1] at hr
                    have hr' := hr.resolve_left hno
                    have hR' := regions_putAt hR (fun _ _ e => by cases e) hp
                    dsimp only [withMem] at hok hr' ⊢
                    exact runFuel_trunc_not_ok hsys n hR' ⟨o, hr'⟩ hok
            | stImm w dst off imm =>
              have h1 := stepInsn_stImm prog sys vm w dst off imm hcu hpc hi
              have h2 := stepInsn_stImm prog sys (withMem vm (truncExt vm.mem i)) w dst off imm hcu hpc hi
              rw [h1] at hok; rw [h2]
              unfold storeOutcome at hok ⊢
              simp only [withMem_getReg, withMem_mem]
              have hs1 := store_eq prog.cfg vm.mem w (vm.getReg dst + sextOff off) (sext32To64 imm)
              have hs2 := store_trunc (cfg := prog.cfg) hR i w (vm.getReg dst + sextOff off) (sext32To64 imm)
              cases hsp : spotOf prog.cfg vm.mem w.bytes (vm.getReg dst + sextOff off) with
              | none =>
                rw [hsp] at hs1; simp only [Option.bind_none] at hs1
                rw [hs1] at hok; cases hok
              | some q =>
                rw [hsp] at hs1 hs2
                simp only [Option.bind_some] at hs1
                cases q with
                | ext j off0 =>
                  by_cases hji : j = i
                  · subst hji; simp only [↓reduceIte] at hs2; rw [hs2]
                    exact ⟨.accessViolation, _, rfl, by decide, by decide⟩
                  · simp only [hji, ↓reduceIte] at hs2
                    cases hp : putAt vm.mem w (sext32To64 imm) (.ext j off0) with
                    | none => rw [hp] at hs1; rw [hs1] at hok; cases hok
                    | some m' =>
                      rw [hp] at hs1 hs2; simp only [Option.map_some] at hs2
                      rw [hs1] at hok; rw [hs2]
                      have hno : ¬ stepReads prog V vm (.ext i o) := by
                        unfold stepReads; rw [hi]; exact fun ⟨_, _, h⟩ => h
                      simp only [runReads, h1, storeOutcome, hs1] at hr
                      have hr' := hr.resolve_left hno
                      have hR' := regions_putAt hR (fun _ _ e => spotOf_ext (e ▸ hsp)) hp
                      dsimp only [withMem] at hok hr' ⊢
                      exact runFuel_trunc_not_ok hsys n hR' ⟨o, hr'⟩ hok
                | flat r off0 =>
                  dsimp only at hs2
                  cases hp : putAt vm.mem w (sext32To64 imm) (.flat r off0) with
                  | none => rw [hp] at hs1; rw [hs1] at hok; cases hok
                  | some m' =>
                    rw [hp] at hs1 hs2; simp only [Option.map_some] at hs2
                    rw [hs1] at hok; rw [hs2]
                    have hno : ¬ stepReads prog V vm (.ext i o) := by
                      unfold stepReads; rw [hi]; exact fun ⟨_, _, h⟩ => h
                    simp only [runReads, h1, storeOutcome, hs1] at hr
                    have hr' := hr.resolve_left hno
                    have hR' := regions_putAt hR (fun _ _ e => by cases e) hp
                    dsimp only [withMem] at hok hr' ⊢
                    exact runFuel_trunc_not_ok hsys n hR' ⟨o, hr'⟩ hok
            | callSyscall h =>
              have e1 : stepInsn prog sys vm = (match sys h (atCall vm) with | .cont x => .cont x | .halt c x => .halt c { x with pc := vm.pc }) := by
                simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots]; rfl
              have hcu' : ¬ (withMem vm (truncExt vm.mem i)).cu ≤ 0 := hcu
              have hpc' : ¬ (withMem vm (truncExt vm.mem i)).pc ≥ prog.numSlots := hpc
              have e2 : stepInsn prog sys (withMem vm (truncExt vm.mem i)) =
                  (match sys h (withMem (atCall vm) (truncExt vm.mem i)) with | .cont x => .cont x | .halt c x => .halt c { x with pc := vm.pc }) := by
                have hi' : prog.insns[(withMem vm (truncExt vm.mem i)).pc]! = some (.callSyscall h) := hi
                simp only [stepInsn, hcu', hpc', hi', ↓reduceIte, Insn.slots]
                rfl
              rw [e1] at hok; rw [e2]
              obtain ⟨hR_rd, hR_no⟩ := hsys.step_trunc h (atCall vm) hR
              by_cases hrd : ∃ o', V.rd h (atCall vm) (.ext i o')
              · obtain ⟨c, t', ht, hc1, hc2⟩ := hR_rd hrd
                change sys h (withMem (atCall vm) (truncExt vm.mem i)) = _ at ht
                rw [ht]
                exact ⟨c, _, rfl, hc1, hc2⟩
              · have hno : ¬ stepReads prog V vm (.ext i o) := by
                  unfold stepReads; rw [hi]; intro ⟨_, _, h⟩; exact hrd ⟨o, h⟩
                cases hs : sys h (atCall vm) with
                | halt c st' =>
                  rw [hs] at hok
                  cases hok
                  simp only [runReads, e1, hs, or_false] at hr
                  exact (hno hr).elim
                | cont st' =>
                  rw [hs] at hok
                  simp only [runReads, e1, hs] at hr
                  have hr' := hr.resolve_left hno
                  rcases hR_no hrd st' hs with hc | ⟨c, t', ht, hc1, hc2⟩
                  · change sys h (withMem (atCall vm) (truncExt vm.mem i)) = _ at hc
                    rw [hc]
                    have hR' := hsys.preserves_regions h (atCall vm) st' hR hs
                    exact runFuel_trunc_not_ok hsys n hR' ⟨o, hr'⟩ hok
                  · change sys h (withMem (atCall vm) (truncExt vm.mem i)) = _ at ht
                    rw [ht]
                    exact ⟨c, _, rfl, hc1, hc2⟩
            | _ => cases hmf

#trjitt_verify_axioms runFuel_trunc_not_ok

/-- **Converse for unused accounts**: if a run halts `.ok` and neither reads nor writes external
    account `i`, then truncating account `i` to `#[]` still halts `.ok` with the exact same
    registers, meter, pc, return data, and non-`i` memory (and account `i` empty). -/
theorem runFuel_trunc_of_unused {prog : VerifiedProgram} {V : SysView} {sys : SyscallHandler} {i : Nat}
    (hsys : UnusedSys i V sys) :
    ∀ (fuel : Nat) {vm vmF : VmState},
      Regions vm.mem →
      (¬ ∃ o, runReads prog V sys fuel vm (.ext i o)) →
      (¬ ∃ o, runWrites prog V sys fuel vm (.ext i o)) →
      Sbpf.runFuel prog sys fuel vm = .halt .ok vmF →
      Sbpf.runFuel prog sys fuel (withMem vm (truncExt vm.mem i)) =
        .halt .ok (withMem vmF (truncExt vmF.mem i))
  | 0, _, _, _, _, _, hok => by cases hok
  | n + 1, vm, vmF, hR, hnr, hnw, hok => by
    unfold Sbpf.runFuel at hok ⊢
    by_cases hcu : vm.cu ≤ 0
    · have hst : stepInsn prog sys vm = .halt .outOfCompute vm := by simp [stepInsn, hcu]
      rw [hst] at hok; cases hok
    · by_cases hpc : vm.pc ≥ prog.numSlots
      · simp [stepInsn, hcu, hpc] at hok
      · cases hi : prog.insns[vm.pc]! with
        | none => simp [stepInsn, hcu, hpc, hi] at hok
        | some insn =>
          cases hmf : memFree insn with
          | true =>
            have hstep := step_memFree prog sys sys vm (truncExt vm.mem i) insn hcu hpc hi hmf
            have hmem_cont : ∀ s', stepInsn prog sys vm = .cont s' → s'.mem = vm.mem := by
              intro s' hs
              have h0 := step_memFree prog sys sys vm vm.mem insn hcu hpc hi hmf
              have hwm : withMem vm vm.mem = vm := rfl
              rw [hwm, hs] at h0
              dsimp only [mapVm] at h0
              injection h0 with h0
              simpa [withMem] using congrArg VmState.mem h0
            have hmem_halt : ∀ c s', stepInsn prog sys vm = .halt c s' → s'.mem = vm.mem := by
              intro c s' hs
              have h0 := step_memFree prog sys sys vm vm.mem insn hcu hpc hi hmf
              have hwm : withMem vm vm.mem = vm := rfl
              rw [hwm, hs] at h0
              dsimp only [mapVm] at h0
              injection h0 with _ h0
              simpa [withMem] using congrArg VmState.mem h0
            cases hs : stepInsn prog sys vm with
            | halt c s' =>
              rw [hs] at hok hstep
              injection hok with hc hs'
              subst hc hs'
              rw [hstep]
              dsimp only [mapVm]
              rw [hmem_halt .ok s' hs]
            | cont s' =>
              rw [hs] at hok hstep
              have hnr' : ¬ ∃ o, runReads prog V sys n s' (.ext i o) := fun ⟨o, ho⟩ =>
                hnr ⟨o, by unfold runReads; rw [hs]; exact .inr ho⟩
              have hnw' : ¬ ∃ o, runWrites prog V sys n s' (.ext i o) := fun ⟨o, ho⟩ =>
                hnw ⟨o, by unfold runWrites; rw [hs]; exact .inr ho⟩
              rw [hstep]
              dsimp only [mapVm]
              have hm' := hmem_cont s' hs
              rw [← hm']
              exact runFuel_trunc_of_unused hsys n (hm'.symm ▸ hR) hnr' hnw' hok
          | false =>
            cases insn with
            | ldx w dst src off =>
              have h1 := stepInsn_ldx prog sys vm w dst src off hcu hpc hi
              have h2 := stepInsn_ldx prog sys (withMem vm (truncExt vm.mem i)) w dst src off hcu hpc hi
              rw [h1] at hok
              rw [h2]
              simp only [withMem_getReg, withMem_mem]
              have hl1 := load_eq prog.cfg vm.mem w (vm.getReg src + sextOff off)
              have hl2 := load_trunc (cfg := prog.cfg) hR i w (vm.getReg src + sextOff off)
              cases hsp : spotOf prog.cfg vm.mem w.bytes (vm.getReg src + sextOff off) with
              | none =>
                rw [hsp] at hl1; simp only [Option.map_none] at hl1
                rw [hl1] at hok; cases hok
              | some q =>
                rw [hsp] at hl1 hl2
                cases q with
                | ext j off0 =>
                  by_cases hji : j = i
                  · subst hji
                    exfalso
                    exact hnr ⟨off0, .inl ⟨hcu, hpc, by
                      rw [hi]
                      exact ⟨.ext j off0, hsp, 0, by cases w <;> decide, by simp [Spot.plus]⟩⟩⟩
                  · simp only [hji, ↓reduceIte] at hl2
                    simp only [Option.map_some] at hl1
                    rw [hl1] at hok
                    rw [hl2]
                    have hnr' : ¬ ∃ o, runReads prog V sys n
                        { ({ vm with cu := vm.cu - 1 }.setReg dst (readAt vm.mem w (.ext j off0))) with pc := vm.pc + 1 }
                        (.ext i o) := fun ⟨o, ho⟩ =>
                      hnr ⟨o, by unfold runReads; rw [h1, hl1]; exact .inr ho⟩
                    have hnw' : ¬ ∃ o, runWrites prog V sys n
                        { ({ vm with cu := vm.cu - 1 }.setReg dst (readAt vm.mem w (.ext j off0))) with pc := vm.pc + 1 }
                        (.ext i o) := fun ⟨o, ho⟩ =>
                      hnw ⟨o, by unfold runWrites; rw [h1, hl1]; exact .inr ho⟩
                    dsimp only at hok hnr' hnw' ⊢
                    exact runFuel_trunc_of_unused
                      (vm := { ({ vm with cu := vm.cu - 1 }.setReg dst (readAt vm.mem w (.ext j off0))) with pc := vm.pc + 1 })
                      hsys n hR hnr' hnw' hok
                | flat r off0 =>
                  simp only [Option.map_some] at hl1
                  rw [hl1] at hok
                  rw [hl2]
                  have hnr' : ¬ ∃ o, runReads prog V sys n
                      { ({ vm with cu := vm.cu - 1 }.setReg dst (readAt vm.mem w (.flat r off0))) with pc := vm.pc + 1 }
                      (.ext i o) := fun ⟨o, ho⟩ =>
                    hnr ⟨o, by unfold runReads; rw [h1, hl1]; exact .inr ho⟩
                  have hnw' : ¬ ∃ o, runWrites prog V sys n
                      { ({ vm with cu := vm.cu - 1 }.setReg dst (readAt vm.mem w (.flat r off0))) with pc := vm.pc + 1 }
                      (.ext i o) := fun ⟨o, ho⟩ =>
                    hnw ⟨o, by unfold runWrites; rw [h1, hl1]; exact .inr ho⟩
                  dsimp only at hok hnr' hnw' ⊢
                  exact runFuel_trunc_of_unused
                    (vm := { ({ vm with cu := vm.cu - 1 }.setReg dst (readAt vm.mem w (.flat r off0))) with pc := vm.pc + 1 })
                    hsys n hR hnr' hnw' hok
            | stx w dst src off =>
              have h1 := stepInsn_stx prog sys vm w dst src off hcu hpc hi
              have h2 := stepInsn_stx prog sys (withMem vm (truncExt vm.mem i)) w dst src off hcu hpc hi
              rw [h1] at hok; rw [h2]
              unfold storeOutcome at hok ⊢
              simp only [withMem_getReg, withMem_mem]
              have hs1 := store_eq prog.cfg vm.mem w (vm.getReg dst + sextOff off) (vm.getReg src)
              have hs2 := store_trunc (cfg := prog.cfg) hR i w (vm.getReg dst + sextOff off) (vm.getReg src)
              cases hsp : spotOf prog.cfg vm.mem w.bytes (vm.getReg dst + sextOff off) with
              | none =>
                rw [hsp] at hs1; simp only [Option.bind_none] at hs1
                rw [hs1] at hok; cases hok
              | some q =>
                rw [hsp] at hs1 hs2
                simp only [Option.bind_some] at hs1
                cases q with
                | ext j off0 =>
                  by_cases hji : j = i
                  · subst hji
                    cases hp : putAt vm.mem w (vm.getReg src) (.ext j off0) with
                    | none => rw [hp] at hs1; rw [hs1] at hok; cases hok
                    | some m' =>
                      exfalso
                      exact hnw ⟨off0, .inl ⟨hcu, hpc, by
                        rw [hi]
                        exact ⟨.ext j off0, hsp, by rw [hp]; rfl, 0, by cases w <;> decide, by simp [Spot.plus]⟩⟩⟩
                  · simp only [hji, ↓reduceIte] at hs2
                    cases hp : putAt vm.mem w (vm.getReg src) (.ext j off0) with
                    | none => rw [hp] at hs1; rw [hs1] at hok; cases hok
                    | some m' =>
                      rw [hp] at hs1 hs2; simp only [Option.map_some] at hs2
                      rw [hs1] at hok; rw [hs2]
                      have hnr' : ¬ ∃ o, runReads prog V sys n
                          { vm with mem := m', cu := vm.cu - 1, pc := vm.pc + 1 } (.ext i o) := fun ⟨o, ho⟩ =>
                        hnr ⟨o, by unfold runReads; rw [h1]; unfold storeOutcome; rw [hs1]; exact .inr ho⟩
                      have hnw' : ¬ ∃ o, runWrites prog V sys n
                          { vm with mem := m', cu := vm.cu - 1, pc := vm.pc + 1 } (.ext i o) := fun ⟨o, ho⟩ =>
                        hnw ⟨o, by unfold runWrites; rw [h1]; unfold storeOutcome; rw [hs1]; exact .inr ho⟩
                      have hR' := regions_putAt hR (fun _ _ e => spotOf_ext (e ▸ hsp)) hp
                      dsimp only [withMem] at hok hnr' hnw' ⊢
                      exact runFuel_trunc_of_unused hsys n hR' hnr' hnw' hok
                | flat r off0 =>
                  dsimp only at hs2
                  cases hp : putAt vm.mem w (vm.getReg src) (.flat r off0) with
                  | none => rw [hp] at hs1; rw [hs1] at hok; cases hok
                  | some m' =>
                    rw [hp] at hs1 hs2; simp only [Option.map_some] at hs2
                    rw [hs1] at hok; rw [hs2]
                    have hnr' : ¬ ∃ o, runReads prog V sys n
                        { vm with mem := m', cu := vm.cu - 1, pc := vm.pc + 1 } (.ext i o) := fun ⟨o, ho⟩ =>
                      hnr ⟨o, by unfold runReads; rw [h1]; unfold storeOutcome; rw [hs1]; exact .inr ho⟩
                    have hnw' : ¬ ∃ o, runWrites prog V sys n
                        { vm with mem := m', cu := vm.cu - 1, pc := vm.pc + 1 } (.ext i o) := fun ⟨o, ho⟩ =>
                      hnw ⟨o, by unfold runWrites; rw [h1]; unfold storeOutcome; rw [hs1]; exact .inr ho⟩
                    have hR' := regions_putAt hR (fun _ _ e => by cases e) hp
                    dsimp only [withMem] at hok hnr' hnw' ⊢
                    exact runFuel_trunc_of_unused hsys n hR' hnr' hnw' hok
            | stImm w dst off imm =>
              have h1 := stepInsn_stImm prog sys vm w dst off imm hcu hpc hi
              have h2 := stepInsn_stImm prog sys (withMem vm (truncExt vm.mem i)) w dst off imm hcu hpc hi
              rw [h1] at hok; rw [h2]
              unfold storeOutcome at hok ⊢
              simp only [withMem_getReg, withMem_mem]
              have hs1 := store_eq prog.cfg vm.mem w (vm.getReg dst + sextOff off) (sext32To64 imm)
              have hs2 := store_trunc (cfg := prog.cfg) hR i w (vm.getReg dst + sextOff off) (sext32To64 imm)
              cases hsp : spotOf prog.cfg vm.mem w.bytes (vm.getReg dst + sextOff off) with
              | none =>
                rw [hsp] at hs1; simp only [Option.bind_none] at hs1
                rw [hs1] at hok; cases hok
              | some q =>
                rw [hsp] at hs1 hs2
                simp only [Option.bind_some] at hs1
                cases q with
                | ext j off0 =>
                  by_cases hji : j = i
                  · subst hji
                    cases hp : putAt vm.mem w (sext32To64 imm) (.ext j off0) with
                    | none => rw [hp] at hs1; rw [hs1] at hok; cases hok
                    | some m' =>
                      exfalso
                      exact hnw ⟨off0, .inl ⟨hcu, hpc, by
                        rw [hi]
                        exact ⟨.ext j off0, hsp, by rw [hp]; rfl, 0, by cases w <;> decide, by simp [Spot.plus]⟩⟩⟩
                  · simp only [hji, ↓reduceIte] at hs2
                    cases hp : putAt vm.mem w (sext32To64 imm) (.ext j off0) with
                    | none => rw [hp] at hs1; rw [hs1] at hok; cases hok
                    | some m' =>
                      rw [hp] at hs1 hs2; simp only [Option.map_some] at hs2
                      rw [hs1] at hok; rw [hs2]
                      have hnr' : ¬ ∃ o, runReads prog V sys n
                          { vm with mem := m', cu := vm.cu - 1, pc := vm.pc + 1 } (.ext i o) := fun ⟨o, ho⟩ =>
                        hnr ⟨o, by unfold runReads; rw [h1]; unfold storeOutcome; rw [hs1]; exact .inr ho⟩
                      have hnw' : ¬ ∃ o, runWrites prog V sys n
                          { vm with mem := m', cu := vm.cu - 1, pc := vm.pc + 1 } (.ext i o) := fun ⟨o, ho⟩ =>
                        hnw ⟨o, by unfold runWrites; rw [h1]; unfold storeOutcome; rw [hs1]; exact .inr ho⟩
                      have hR' := regions_putAt hR (fun _ _ e => spotOf_ext (e ▸ hsp)) hp
                      dsimp only [withMem] at hok hnr' hnw' ⊢
                      exact runFuel_trunc_of_unused hsys n hR' hnr' hnw' hok
                | flat r off0 =>
                  dsimp only at hs2
                  cases hp : putAt vm.mem w (sext32To64 imm) (.flat r off0) with
                  | none => rw [hp] at hs1; rw [hs1] at hok; cases hok
                  | some m' =>
                    rw [hp] at hs1 hs2; simp only [Option.map_some] at hs2
                    rw [hs1] at hok; rw [hs2]
                    have hnr' : ¬ ∃ o, runReads prog V sys n
                        { vm with mem := m', cu := vm.cu - 1, pc := vm.pc + 1 } (.ext i o) := fun ⟨o, ho⟩ =>
                      hnr ⟨o, by unfold runReads; rw [h1]; unfold storeOutcome; rw [hs1]; exact .inr ho⟩
                    have hnw' : ¬ ∃ o, runWrites prog V sys n
                        { vm with mem := m', cu := vm.cu - 1, pc := vm.pc + 1 } (.ext i o) := fun ⟨o, ho⟩ =>
                      hnw ⟨o, by unfold runWrites; rw [h1]; unfold storeOutcome; rw [hs1]; exact .inr ho⟩
                    have hR' := regions_putAt hR (fun _ _ e => by cases e) hp
                    dsimp only [withMem] at hok hnr' hnw' ⊢
                    exact runFuel_trunc_of_unused hsys n hR' hnr' hnw' hok
            | callSyscall h =>
              have e1 : stepInsn prog sys vm = (match sys h (atCall vm) with | .cont x => .cont x | .halt c x => .halt c { x with pc := vm.pc }) := by
                simp only [stepInsn, hcu, hpc, hi, ↓reduceIte, Insn.slots]; rfl
              have hcu' : ¬ (withMem vm (truncExt vm.mem i)).cu ≤ 0 := hcu
              have hpc' : ¬ (withMem vm (truncExt vm.mem i)).pc ≥ prog.numSlots := hpc
              have e2 : stepInsn prog sys (withMem vm (truncExt vm.mem i)) =
                  (match sys h (withMem (atCall vm) (truncExt vm.mem i)) with | .cont x => .cont x | .halt c x => .halt c { x with pc := vm.pc }) := by
                have hi' : prog.insns[(withMem vm (truncExt vm.mem i)).pc]! = some (.callSyscall h) := hi
                simp only [stepInsn, hcu', hpc', hi', ↓reduceIte, Insn.slots]
                rfl
              rw [e1] at hok; rw [e2]
              cases hs : sys h (atCall vm) with
              | halt c st' =>
                rw [hs] at hok
                cases hok
                exact absurd hs (hsys.no_halt_ok h (atCall vm) st')
              | cont st' =>
                rw [hs] at hok
                have hnrd : ¬ ∃ o, V.rd h (atCall vm) (.ext i o) := fun ⟨o, ho⟩ =>
                  hnr ⟨o, .inl ⟨hcu, hpc, by rw [hi]; exact ho⟩⟩
                have hnwr : ¬ ∃ o, V.wr h (atCall vm) (.ext i o) := fun ⟨o, ho⟩ =>
                  hnw ⟨o, .inl ⟨hcu, hpc, by rw [hi]; exact ho⟩⟩
                have hsc := hsys.step_unused h (atCall vm) st' hR hnrd hnwr hs
                change sys h (withMem (atCall vm) (truncExt vm.mem i)) = _ at hsc
                rw [hsc]
                have hnr' : ¬ ∃ o, runReads prog V sys n st' (.ext i o) := fun ⟨o, ho⟩ =>
                  hnr ⟨o, by unfold runReads; rw [e1, hs]; exact .inr ho⟩
                have hnw' : ¬ ∃ o, runWrites prog V sys n st' (.ext i o) := fun ⟨o, ho⟩ =>
                  hnw ⟨o, by unfold runWrites; rw [e1, hs]; exact .inr ho⟩
                have hR' := hsys.preserves_regions h (atCall vm) st' hR hs
                exact runFuel_trunc_of_unused hsys n hR' hnr' hnw' hok
            | _ => cases hmf

/-- Replace external account `i`'s byte payload with `bs`, keeping its virtual address and writability. -/
def replaceExt (m : GuestMem) (i : Nat) (bs : ByteArray) : GuestMem :=
  { m with extRegions := m.extRegions.modify i fun r => { r with data := bs } }

theorem replaceExt_size (m : GuestMem) (i : Nat) (bs : ByteArray) :
    (replaceExt m i bs).extRegions.size = m.extRegions.size := by
  simp [replaceExt]

theorem replaceExt_get_eq (m : GuestMem) {i : Nat} (bs : ByteArray) (hi : i < m.extRegions.size) :
    (replaceExt m i bs).extRegions[i]! = { m.extRegions[i]! with data := bs } := by
  unfold replaceExt
  rw [getElem!_pos _ i (by simpa using hi), getElem!_pos _ i hi]
  simp [Array.getElem_modify]

theorem replaceExt_get_ne (m : GuestMem) {i j : Nat} (bs : ByteArray) (hne : j ≠ i) :
    (replaceExt m i bs).extRegions[j]! = m.extRegions[j]! := by
  unfold replaceExt
  by_cases hj : j < m.extRegions.size
  · rw [getElem!_pos _ j (by simpa using hj), getElem!_pos _ j hj]
    simp [Array.getElem_modify, Ne.symm hne]
  · rw [getElem!_neg _ j (by simpa using hj), getElem!_neg _ j hj]

theorem sameLayout_replaceExt {m : GuestMem} {i : Nat} {bs : ByteArray}
    (hi : i < m.extRegions.size) (hsz : bs.size = (m.extRegions[i]!).data.size) :
    SameLayout m (replaceExt m i bs) := by
  refine ⟨fun r => by cases r <;> exact ⟨rfl, rfl, rfl⟩, ⟨by simp [replaceExt], fun j hj1 hj2 => ?_⟩⟩
  by_cases hji : j = i
  · subst hji
    have e1 := replaceExt_get_eq m bs hj1
    rw [getElem!_pos _ j hj2, getElem!_pos _ j hj1] at e1
    rw [e1]
    exact ⟨rfl, by rw [← getElem!_pos _ j hj1]; exact hsz.symm, rfl⟩
  · have e1 := replaceExt_get_ne m bs hji
    rw [getElem!_pos _ j hj2, getElem!_pos _ j hj1] at e1
    rw [e1]
    exact ⟨rfl, rfl, rfl⟩

theorem byteAt_replaceExt_ne (m : GuestMem) {i : Nat} (bs : ByteArray) {p : Spot}
    (hne : ∀ o, p ≠ .ext i o) : byteAt (replaceExt m i bs) p = byteAt m p := by
  cases p with
  | flat r o => cases r <;> rfl
  | ext j o =>
    have hji : j ≠ i := fun e => hne o (by rw [e])
    simp only [byteAt, regionAt, replaceExt_get_ne m bs hji]

/-- **Byte-independence for unread accounts**: replacing an unread external account `i`'s payload
    with ANY equal-size `ByteArray` `bs` leaves `Sbpf.runFuel` halting `.ok` with the exact same
    registers, compute units, pc, frames, return data, and non-`i` memory bytes (and if account `i`
    is also unwritten, `bs` is preserved verbatim in the final memory). -/
theorem runFuel_replaceExt_of_unused {prog : VerifiedProgram} {V : SysView} {sys : SyscallHandler}
    (hsys : SysLike V sys sys) {i : Nat} {fuel : Nat} {vm vmF : VmState} {bs : ByteArray}
    (hi : i < vm.mem.extRegions.size) (hsz : bs.size = (vm.mem.extRegions[i]!).data.size)
    (hnr : ¬ ∃ o, runReads prog V sys fuel vm (.ext i o))
    (hok : Sbpf.runFuel prog sys fuel vm = .halt .ok vmF) :
    ∃ vmF', Sbpf.runFuel prog sys fuel (withMem vm (replaceExt vm.mem i bs)) = .halt .ok vmF' ∧
      Alike vmF vmF' ∧
      Follow (runWrites prog V sys fuel vm) vm.mem (replaceExt vm.mem i bs) vmF.mem vmF'.mem := by
  have ha : Alike vm (withMem vm (replaceExt vm.mem i bs)) :=
    ⟨rfl, sameLayout_replaceExt hi hsz⟩
  have hagree : ∀ p, runReads prog V sys fuel vm p →
      byteAt vm.mem p = byteAt (withMem vm (replaceExt vm.mem i bs)).mem p := by
    intro p hp
    have hne : ∀ o, p ≠ .ext i o := fun o heq => hnr ⟨o, heq ▸ hp⟩
    exact (byteAt_replaceExt_ne vm.mem bs hne).symm
  have hg := run_reads hsys fuel ha hagree
  rw [hok] at hg
  cases h2 : Sbpf.runFuel prog sys fuel (withMem vm (replaceExt vm.mem i bs)) with
  | cont _ => rw [h2] at hg; exact hg.elim
  | halt c vmF' =>
    rw [h2] at hg
    obtain ⟨hc, hrest, hfol⟩ := hg
    subst hc
    exact ⟨vmF', rfl, ⟨hrest, hfol.layout⟩, hfol⟩

#trjitt_verify_axioms constRetSyscall_truncSys
#trjitt_verify_axioms constRetSyscall_unusedSys
#trjitt_verify_axioms constRetSyscall_sysLike
#trjitt_verify_axioms constRetSyscall_registerSyscalls
#trjitt_verify_axioms runFuel_trunc_of_unused
#trjitt_verify_axioms runFuel_replaceExt_of_unused

/-! ## 4. Capacity cutting and soft-closed account truncation for `SkewTableOk` -/

/-- Zero out lazy-read capacity on addresses satisfying `P`. -/
noncomputable def cutCap (C : Capacity) (P : BitVec 64 → Prop) : Capacity :=
  open Classical in fun va => if P va then 0#64 else C va

theorem reveal_cutCap_le (e : ExtEntry) (C : Capacity) (P : BitVec 64 → Prop) :
    (e.reveal (cutCap C P)).len.toNat ≤ (e.reveal C).len.toNat := by
  unfold ExtEntry.reveal cutCap
  by_cases hP : P e.vmAddr
  · simp only [hP, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.not_lt_zero, and_false]
    split
    · next h => exact Nat.le_of_lt h.2
    · exact Nat.le_refl _
  · simp only [hP, ↓reduceIte]
    exact Nat.le_refl _

/-- Soft-closed entry condition: external account `i` is represented by a single table row
    starting at `vmAddr = extRegions[i].vaddr.toBitVec` with physical `ro_len = 0`. -/
def SoftClosedRow (L : HostLayout) (m : GuestMem) (i : Nat) : Prop :=
  (∀ k, k < L.count → L.home k = .ext i →
    (L.ext k).vmAddr = (m.extRegions[i]!).vaddr.toBitVec ∧ (L.ext k).len = 0#64) ∧
  (∀ j k, j < k → k < L.count → L.home j = .ext i → L.home k ≠ .ext i)

theorem tableOk_truncExt {C : Capacity} {L : HostLayout} {m : GuestMem} {i : Nat}
    (T : SkewTableOk C L m) (hR : Regions m) (hi : i < m.extRegions.size)
    (hpos : 0 < (m.extRegions[i]!).data.size) (hclosed : SoftClosedRow L m i) :
    SkewTableOk (cutCap C (· = (m.extRegions[i]!).vaddr.toBitVec)) L (truncExt m i) := by
  let P : BitVec 64 → Prop := fun va => va = (m.extRegions[i]!).vaddr.toBitVec
  let C' := cutCap C P
  change SkewTableOk C' L (truncExt m i)
  have hrev_eq : ∀ k, k < L.count → L.home k ≠ .ext i → (L.ext k).reveal C' = (L.ext k).reveal C := by
    intro k hk hne
    have hp := T.logical.piece k hk
    have hh := T.logical.home k hk
    dsimp only [HostLayout.reveal] at hp hh
    have hvm : ((L.ext k).reveal C).vmAddr = (L.ext k).vmAddr := rfl
    by_cases hP : P (L.ext k).vmAddr
    · have hlen0 : ((L.ext k).reveal C).len.toNat = 0 := by
        cases ho : L.home k with
        | table => exact absurd ho hh.2.1
        | flat rid =>
          have hd := hR.ext_flat_disj i hi rid
          unfold guestDisjoint at hd
          rw [ho] at hp
          simp only [regionOf] at hp
          have hlo := hp.lo
          have hhi := hp.hi
          rw [hvm] at hlo hhi
          have hva : (L.ext k).vmAddr.toNat = (m.extRegions[i]!).vaddr.toNat := congrArg BitVec.toNat hP
          omega
        | ext j =>
          have hji : j ≠ i := fun e => hne (by rw [ho, e])
          have hj : j < m.extRegions.size := by rw [ho] at hh; exact hh.1
          rw [ho] at hp
          simp only [regionOf] at hp
          have hlo := hp.lo
          have hhi := hp.hi
          rw [hvm] at hlo hhi
          have hva : (L.ext k).vmAddr.toNat = (m.extRegions[i]!).vaddr.toNat := congrArg BitVec.toNat hP
          rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
          · have hs := hR.ext_sorted j i hlt hi; omega
          · have hs := hR.ext_sorted i j hgt hj; omega
      have hlen0' : ((L.ext k).reveal C').len.toNat = 0 := by
        dsimp only [C']
        have := reveal_cutCap_le (L.ext k) C P; omega
      unfold ExtEntry.reveal
      congr 1
      exact BitVec.eq_of_toNat_eq (hlen0'.trans hlen0.symm)
    · dsimp only [C', ExtEntry.reveal, cutCap]; simp [hP]
  have hrev_i : ∀ k, k < L.count → L.home k = .ext i → (L.ext k).reveal C' = L.ext k := by
    intro k hk hhi
    obtain ⟨hva, _⟩ := hclosed.1 k hk hhi
    have hc0 : C' (L.ext k).vmAddr = 0#64 := by dsimp only [C', P, cutCap]; simp [hva]
    unfold ExtEntry.reveal
    simp only [hc0, BitVec.toNat_ofNat, Nat.zero_mod, Nat.not_lt_zero, and_false, ↓reduceIte]
  have hbaseC' : ∀ o, (L.reveal C').base o = L.base o := fun o => by cases o <;> rfl
  have hbaseC : ∀ o, (L.reveal C).base o = L.base o := fun o => by cases o <;> rfl
  refine ⟨{
    home := by
      intro k hk
      dsimp only [HostLayout.reveal] at hk ⊢
      have hh := T.logical.home k hk
      dsimp only [HostLayout.reveal] at hh
      refine ⟨?_, hh.2.1, hh.2.2⟩
      cases ho : L.home k with
      | flat r => trivial
      | table => exact absurd ho hh.2.1
      | ext j => rw [ho] at hh; show j < (truncExt m i).extRegions.size; rw [truncExt_size]; exact hh.1
    piece := by
      intro k hk
      have hp := T.logical.piece k hk
      rw [hbaseC']
      rw [hbaseC] at hp
      dsimp only [HostLayout.reveal] at hk hp ⊢
      by_cases hhi : L.home k = .ext i
      · rw [hrev_i k hk hhi, hhi]
        obtain ⟨hva, hlen⟩ := hclosed.1 k hk hhi
        simp only [regionOf, truncExt_get_eq m hi]
        rw [hhi] at hp
        simp only [regionOf] at hp
        have hvan : (L.ext k).vmAddr.toNat = (m.extRegions[i]!).vaddr.toNat := congrArg BitVec.toNat hva
        refine ⟨by dsimp only; omega, by rw [hlen]; simp [hvan], ?_, ?_⟩
        · exact hp.host
        · exact hp.writable_iff
      · rw [hrev_eq k hk hhi]
        have hreg : regionOf (truncExt m i) (L.home k) = regionOf m (L.home k) := by
          cases ho : L.home k with
          | flat r => rfl
          | table => rfl
          | ext j =>
            have hne : j ≠ i := fun e => hhi (by rw [ho, e])
            exact truncExt_get_ne m hne
        rw [hreg]; exact hp
    mono := fun j k hjk hk => T.logical.mono j k hjk hk
    covers := by
      intro j hj v n h1 h8 lo stop
      rw [truncExt_size] at hj
      by_cases hji : j = i
      · subst hji
        rw [truncExt_get_eq m hi] at lo stop
        simp only [ByteArray.size_empty, Nat.add_zero] at stop
        dsimp only at lo stop
        omega
      · rw [truncExt_get_ne m hji] at lo stop
        obtain ⟨k, hc, hh, hreach⟩ := T.logical.covers j hj v n h1 h8 lo stop
        dsimp only [HostLayout.reveal] at hh
        have hne : L.home k ≠ .ext i := by rw [hh]; intro e; exact hji (by injection e)
        refine ⟨k, ⟨hc.lt, hc.le, hc.last⟩, hh, ?_⟩
        change v.toNat + n ≤ (L.ext k).vmAddr.toNat + ((L.ext k).reveal C').len.toNat
        rw [hrev_eq k hc.lt hne]
        exact hreach
    seen := by
      intro j hj
      rw [truncExt_size] at hj
      exact T.logical.seen j hj
    order := by
      intro j k i₁ i₂ hjk hk hj hk'
      dsimp only [HostLayout.reveal] at hk hj hk'
      rcases T.logical.order j k i₁ i₂ hjk hk hj hk' with hlt | ⟨rfl, hne0⟩
      · exact .inl hlt
      · right
        have hne : i₁ ≠ i := fun e => by subst e; exact hclosed.2 j k hjk hk hj hk'
        refine ⟨rfl, ?_⟩
        rw [truncExt_get_ne m hne]
        exact hne0
    full := by
      intro k hk
      dsimp only [HostLayout.reveal] at hk ⊢
      by_cases hhi : L.home k = .ext i
      · right
        exact ⟨i, hhi, by simp [truncExt_get_eq m hi]⟩
      · change 0 < ((L.ext k).reveal C').len.toNat ∨ _
        rw [hrev_eq k hk hhi]
        rcases T.logical.full k hk with hgt | ⟨j, hhj, hsz⟩
        · exact .inl hgt
        · dsimp only [HostLayout.reveal] at hhj
          have hji : j ≠ i := fun e => hhi (hhj.trans (by rw [e]))
          exact .inr ⟨j, hhj, by rw [truncExt_get_ne m hji]; exact hsz⟩
    opened := by
      intro rid
      cases rid <;> exact T.logical.opened _
    shut := by
      intro rid hr hw hlt v n h1 h8 lo stop
      obtain ⟨k, hc, hh, hreach⟩ := T.logical.shut rid hr hw hlt v n h1 h8 lo stop
      dsimp only [HostLayout.reveal] at hh
      have hne : L.home k ≠ .ext i := by rw [hh]; intro e; cases e
      refine ⟨k, ⟨hc.lt, hc.le, hc.last⟩, hh, ?_⟩
      change v.toNat + n ≤ (L.ext k).vmAddr.toNat + ((L.ext k).reveal C').len.toNat
      rw [hrev_eq k hc.lt hne]
      exact hreach
  }⟩

#trjitt_verify_axioms tableOk_truncExt

end Trjitt.SkewReadTouched
