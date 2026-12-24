import Trjitt.Backend.RegionTable
import Trjitt.Ir.MemorySyscalls

/-!
# One table, two readings of an empty region

A host state does not say whether an empty region is writable (`SameMem`). The region table does not care.
-/

namespace Trjitt.Backend.X64HostOracle

open Trjitt.Sbpf Trjitt.Ir Trjitt.Emit.MemAndCallSim

/-- A table serves a guest that differs in the access right of empty regions only: no entry shows an empty flat region. -/
theorem TableOk.same {L : HostLayout} {m n : GuestMem} (T : TableOk L m) (e : SameMem m n) : TableOk L n where
  home k hk := by
    have := T.home k hk
    refine ⟨?_, this.2⟩
    cases h : L.home k with
    | ext i => have v := this.1; rw [h] at v; show i < n.extRegions.size; rw [← e.ext]; exact v
    | flat rid => trivial
    | table => trivial
  piece k hk := by
    have p := T.piece k hk
    cases h : L.home k with
    | ext i => rw [h] at p; show Piece (n.extRegions[i]!) _ _; rw [← e.ext]; exact p
    | table => exact absurd h (T.home k hk).2.1
    | flat rid =>
      rw [h] at p
      have q := e.region rid
      refine p.congr ⟨q.vaddr.symm, congrArg ByteArray.size q.data.symm, (q.writable fun hz => ?_).symm⟩
      rcases T.full k hk with h1 | ⟨i, h1, -⟩
      · have h2 := p.lo; have h3 := p.hi
        have hz : (regionOf m (.flat rid)).data.size = 0 := hz
        omega
      · rw [h] at h1; cases h1
  mono := T.mono
  covers := by rw [← e.ext]; exact T.covers
  seen := by rw [← e.ext]; exact T.seen
  order := by rw [← e.ext]; exact T.order
  full := by rw [← e.ext]; exact T.full

#trjitt_verify_axioms TableOk.same

end Trjitt.Backend.X64HostOracle
