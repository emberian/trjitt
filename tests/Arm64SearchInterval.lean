import Trjitt.Backend.Arm64ExtFastSim

/-! Exercise the actual loop words on a table of four starts, 16, 32, 48 and 64. -/
namespace Trjitt.Backend.Arm64SlowMem.SearchExample

open Trjitt.Backend.Arm64IsaLemmas Trjitt.Backend.Arm64ExtStepper
open BitVec Trjitt.Tactics.LnsymSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder Trjitt.Emit.Arm64Stepper Trjitt.Emit.MemAndCallSim
open Trjitt.Emit.Arm64BranchFrames Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ProofBase

set_option maxRecDepth 4096

def key (k : Nat) := BitVec.ofNat 64 (16 * (k + 1))

def initial (lo size v : Nat) : ArmState :=
  let s := { ArmState.default with mem := fun a =>
    if a.toNat % 32 = 0 then BitVec.ofNat 8 (16 * ((a.toNat - 4096) / 32 + 1)) else 0 }
  let s := w (.GPR xTmp3) 4096#64 (w (.GPR xTmp1) (BitVec.ofNat 64 v) s)
  let s := w (.GPR xCallDepth) (BitVec.ofNat 64 lo) (w (.GPR xFrameTop) (BitVec.ofNat 64 size) s)
  w .PC 128#64 s

def start (lo size v : Nat) : ArmState :=
  set_program (initial lo size v) (wordsToProgram 128#64 searchLoop)

theorem words (lo size v : Nat) : HasWords 128#64 0 (start lo size v) searchLoop := by
  intro i hi
  rw [Nat.zero_add]
  exact programLoadedAt_set_program (initial lo size v) 128#64 searchLoop (by decide) i hi

-- All four memory reads are closed computations. Register writes do not
-- change the memory, so the same table supplies Keys for every initial cursor.
private theorem tableKeys : Keys (start 0 4 0) 4096#64 4 key := by
  refine ⟨?_, ?_, by decide⟩
  · intro k hk
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel
    | k + 4, hk => omega
  · intro j k hj hk
    simp only [key, BitVec.toNat_ofNat]
    omega

theorem keys (lo size v : Nat) : Keys (start lo size v) 4096#64 4 key :=
  tableKeys.keep (by with_unfolding_all rfl)

-- Both discarded ends are nonempty. Index 2 qualifies and index 3 does not.
example : ∃ t, Cur 128#64 fastMask (start 1 2 56) 10 t ∧
    r (.GPR xCallDepth) t = 2#64 ∧ EndsAt key 4 56#64 2 := by
  obtain ⟨t, k, run, _, hi, idx, _, _, endAt⟩ :=
    search_interval 128#64 0 4 (by decide) 2 1 (start 1 2 56) (by decide +kernel) (by decide +kernel)
      (words 1 2 56) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  rw [show r (.GPR xTmp3) (start 1 2 56) = 4096#64 by decide +kernel,
      show r (.GPR xTmp1) (start 1 2 56) = 56#64 by decide +kernel] at endAt
  have h : EndsAt key 4 56#64 k := endAt key (keys 1 2 56) (.inr (by decide)) (by
    intro j hj hj'
    obtain rfl : j = 3 := by omega
    decide)
  have ge : ¬ k < 2 := fun lt => absurd (h.2.2 2 lt (by decide)) (by decide)
  obtain rfl : k = 2 := by omega
  exact ⟨t, run, idx, h⟩

-- The query is below the table. Selecting index zero still requires a range check.
example : ∃ t, Cur 128#64 fastMask (start 0 4 7) 10 t ∧
    r (.GPR xCallDepth) t = 0#64 ∧ 7 < (key 0).toNat := by
  obtain ⟨t, k, run, _, idx, _, _, endAt⟩ :=
    search 128#64 0 4 (by decide) 4 0 (start 0 4 7) (by decide +kernel) (by decide +kernel)
      (words 0 4 7) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  rw [show r (.GPR xTmp3) (start 0 4 7) = 4096#64 by decide +kernel,
      show r (.GPR xTmp1) (start 0 4 7) = 7#64 by decide +kernel] at endAt
  have h : EndsAt key 4 7#64 k := endAt key (keys 0 4 7) (.inl rfl) (by intro j hj hj'; omega)
  obtain ⟨hk, h | h, _⟩ := h
  · subst k
    exact ⟨t, run, idx, by decide⟩
  · simp only [key, BitVec.toNat_ofNat] at h
    omega

-- In each negative example exactly one interval condition fails.
example : (key 1).toNat ≤ 64 ∧ ¬ 64 < (key 3).toNat := by decide
example : ¬ (key 1).toNat ≤ 16 ∧ 16 < (key 3).toNat := by decide

-- Dropping the last start when it equals the query breaks the suffix condition.
example : Keys (start 1 2 64) 4096#64 4 key ∧
    ∃ t k, Cur 128#64 fastMask (start 1 2 64) 10 t ∧
      r (.GPR xCallDepth) t = BitVec.ofNat 64 k ∧ ¬ EndsAt key 4 64#64 k := by
  obtain ⟨t, k, run, _, hi, idx, _⟩ :=
    search_interval 128#64 0 4 (by decide) 2 1 (start 1 2 64) (by decide +kernel) (by decide +kernel)
      (words 1 2 64) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨keys _ _ _, t, k, run, idx, fun h => absurd (h.2.2 3 hi (by decide)) (by decide)⟩

-- A suffix above the query cannot rescue a nonzero left endpoint above it.
example : Keys (start 1 2 16) 4096#64 4 key ∧
    ∃ t k, Cur 128#64 fastMask (start 1 2 16) 10 t ∧
      r (.GPR xCallDepth) t = BitVec.ofNat 64 k ∧ ¬ EndsAt key 4 16#64 k := by
  obtain ⟨t, k, run, lo, hi, idx, _⟩ :=
    search_interval 128#64 0 4 (by decide) 2 1 (start 1 2 16) (by decide +kernel) (by decide +kernel)
      (words 1 2 16) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  refine ⟨keys _ _ _, t, k, run, idx, fun h => ?_⟩
  have hle := h.2.1.resolve_left (by omega)
  simp only [key, BitVec.toNat_ofNat] at hle
  omega

-- The store helper uses a pointer cursor and the same below-first convention.
def storeEntry := w (.GPR xWin0) 7#64 (initial 4096 4 7)

def storeState := set_program storeEntry (wordsToProgram 128#64 storeSearchWords)

example : ∃ t, Cur 128#64 restMask storeState 10 t ∧
    r (.GPR xCallDepth) t = 4096#64 ∧ 7 < (key 0).toNat := by
  have hw : HasWords 128#64 0 storeState storeSearchWords := by
    intro j hj
    rw [Nat.zero_add]
    exact programLoadedAt_set_program storeEntry 128#64 storeSearchWords (by decide) j hj
  have hk : Keys storeState 4096#64 4 key := (keys 0 4 7).keep (by
    with_unfolding_all rfl)
  obtain ⟨t, k, run, h, cursor⟩ := storeSearch 128#64 0 (s := storeState)
    (by decide +kernel) (by decide +kernel) hw hk (by decide) (by decide +kernel) (by decide +kernel)
  rw [show r (.GPR xWin0) storeState = 7#64 by decide +kernel] at h
  obtain ⟨hk, h | h, _⟩ := h
  · subst k
    exact ⟨t, run, cursor, by decide⟩
  · simp only [key, BitVec.toNat_ofNat] at h
    omega

end Trjitt.Backend.Arm64SlowMem.SearchExample
