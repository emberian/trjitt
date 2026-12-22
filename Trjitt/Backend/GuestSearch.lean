import Trjitt.AxiomGate
import Trjitt.SbpfSem

/-!
# A guest load as a first-match search

`GuestMem.load` tries stack, input, heap, rodata and then the ext regions. `load_eq_first` states
it as one search over a list, the form the native translation helpers are compared against.
-/

namespace Trjitt.Backend.GuestSearch

open Trjitt.Sbpf

/-- Load from the first region that holds the access. -/
def firstLoad (w : MemWidth) (v : UInt64) : List MemRegion → Option UInt64
  | [] => none
  | r :: rs =>
    match r.offsetOf v w.bytes with
    | some off => some (readRegionBytes r w off)
    | none => firstLoad w v rs

theorem findExt_go (exts : Array MemRegion) (w : MemWidth) (v : UInt64) :
    ∀ (rs : List MemRegion) (i : Nat), exts.toList.drop i = rs →
      (match findExtRegionIdxGo exts v w.bytes i with
       | none => none
       | some (idx, off) => some (readRegionBytes exts[idx]! w off)) = firstLoad w v rs := by
  intro rs
  induction rs with
  | nil =>
    intro i h
    have hi : exts.size ≤ i := by simpa using List.drop_eq_nil_iff.mp h
    unfold findExtRegionIdxGo
    simp only [Nat.not_lt.mpr hi, ↓reduceDIte, firstLoad]
  | cons r rs ih =>
    intro i h
    have hi : i < exts.size := by
      apply Nat.lt_of_not_le
      intro hle
      rw [List.drop_eq_nil_of_le (by simpa using hle)] at h
      exact absurd h (by simp)
    have h' := h
    rw [List.drop_eq_getElem_cons (by simpa using hi)] at h'
    injection h' with h1 h2
    have hget : exts[i]! = r := by
      rw [getElem!_pos exts i hi, ← h1, Array.getElem_toList]
    have hg : exts[i] = r := by rw [← h1, Array.getElem_toList]
    unfold findExtRegionIdxGo
    simp only [hi, ↓reduceDIte, firstLoad, hg]
    cases ho : r.offsetOf v w.bytes with
    | some off => simp only [hget]
    | none => exact ih (i + 1) h2

theorem firstLoad_cons (w : MemWidth) (v : UInt64) (r : MemRegion) (rs : List MemRegion) :
    firstLoad w v (r :: rs) = match r.offsetOf v w.bytes with
      | some off => some (readRegionBytes r w off)
      | none => firstLoad w v rs := rfl

/-- `GuestMem.load` reads from the first region, in priority order, that holds the access. -/
theorem load_eq_first (m : GuestMem) (w : MemWidth) (v : UInt64) :
    m.load w v = firstLoad w v (m.stack :: m.input :: m.heap :: m.rodata :: m.extRegions.toList) := by
  have hext : (if m.extRegions.isEmpty then none else loadExtRegions m.extRegions w v) =
      firstLoad w v m.extRegions.toList := by
    rw [← findExt_go m.extRegions w v m.extRegions.toList 0 (by simp)]
    unfold loadExtRegions findExtRegionIdx
    cases he : m.extRegions.isEmpty with
    | true =>
      have : m.extRegions = #[] := Array.isEmpty_iff.mp he
      simp [this, findExtRegionIdxGo]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases findExtRegionIdxGo m.extRegions v w.bytes 0 with
      | none => rfl
      | some p => cases w <;> rfl
  unfold GuestMem.load
  rw [firstLoad_cons, firstLoad_cons, firstLoad_cons, firstLoad_cons, ← hext]
  dsimp only
  -- one region at a time, so each step has two cases
  cases m.stack.offsetOf v w.bytes with
  | some _ => cases w <;> rfl
  | none =>
  cases m.input.offsetOf v w.bytes with
  | some _ => cases w <;> rfl
  | none =>
  cases m.heap.offsetOf v w.bytes with
  | some _ => cases w <;> rfl
  | none =>
  cases m.rodata.offsetOf v w.bytes with
  | some _ => cases w <;> rfl
  | none => rfl

#trjitt_verify_axioms load_eq_first

end Trjitt.Backend.GuestSearch
