-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewTable

/-! A minimal in-place load callback. Only the candidate length changes. -/
namespace Trjitt.Backend.X64HostOracle
open Sbpf Emit.MemAndCallSim

def HostLayout.openRow (L : HostLayout) (C : Capacity) (k : Nat) : HostLayout :=
  { L with ext := fun j => { L.ext j with
      len := if j = k then ((L.ext j).reveal C).len else (L.ext j).len } }

variable {C : Capacity} {L L' : HostLayout} {m : GuestMem} {v : UInt64} {n k : Nat}

theorem HostLayout.openRow_same (L : HostLayout) (C : Capacity) (k : Nat) :
    (L.openRow C k).reveal C = L.reveal C := by
  suffices e : ((L.openRow C k).reveal C).ext = (L.reveal C).ext from
    congrArg (fun f => {L with ext := f}) e
  funext j
  change ((L.openRow C k).ext j).reveal C = (L.ext j).reveal C
  by_cases h : j = k
  · simp only [openRow, ite_eq_left h]
    exact (L.ext j).reveal_idem C
  · simp only [openRow, ite_eq_right h]

theorem SkewTableOk.openRow (T : SkewTableOk C L m) (k : Nat) : SkewTableOk C (L.openRow C k) m :=
  ⟨by rw [HostLayout.openRow_same]; exact T.logical⟩

theorem HostLayout.openRow_owns {sp : HostSpan} (h : (L.openRow C k).Owns m sp) : L.Owns m sp := by
  cases h with
  | flat r => exact .flat r
  | table => exact .table
  | ext i hi => exact .ext i hi

/-- Everything required to fulfill the load is fixed by the physical table,
the request, and the capacity known to this host. -/
structure Opens (C : Capacity) (L : HostLayout) (v : UInt64) (n k : Nat) : Prop where
  cand : Candidate L v k
  fits : v.toNat - (L.ext k).vmAddr.toNat + n ≤ ((L.ext k).reveal C).len.toNat

theorem SkewTableOk.opens (T : SkewTableOk C L m) (miss : ¬ L.LoadHit m v n)
    (ok : GuestLoadOk m v n) : ∃ k, Opens C L v n k := by
  rcases T.logical.loadHit ok with h | ⟨k, c, fits⟩
  · exact absurd (.inl h) miss
  · exact ⟨k, c.physical, fits⟩

theorem Opens.hit (o : Opens C L v n k) (m : GuestMem) : (L.openRow C k).LoadHit m v n := by
  refine .inr ⟨k, ⟨o.cand.lt, o.cand.le, o.cand.last⟩, ?_⟩
  simp only [HostLayout.openRow, ↓reduceIte]
  exact o.fits

theorem Opens.transfer (o : Opens C L v n k) (hn : L'.count = L.count)
    (he : ∀ j, j < L.count → L'.ext j = L.ext j) : Opens C L' v n k :=
  ⟨o.cand.of_eq hn he, by rw [he k o.cand.lt]; exact o.fits⟩

#trjitt_verify_axioms Opens.hit
#trjitt_verify_axioms SkewTableOk.openRow
end Trjitt.Backend.X64HostOracle
