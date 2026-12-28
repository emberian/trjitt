import Trjitt.Backend.Arm64ColdLeave

/-!
# The listed ARM64 cold stepper, taken apart

`core_parts` splits a placed `coreL` into its entry, the pieces the simulation of a word asks for, and the halts; `core_mid` finds the
part that runs from slot to slot.
-/

namespace Trjitt.Backend.Arm64Cold
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open BitVec
open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit Trjitt.Backend.Arm64ColdStepper Trjitt.Backend.TargetCfgSim Trjitt.Backend.Arm64Relocation

set_option maxHeartbeats 200000
set_option autoImplicit false

section
variable {base : BitVec 64} {img : ByteArray} {T : UInt32 → Nat} {n k : Nat} {P : Par}

theorem fetch_len (l : Nat → UInt32) (P : Par) : len (fetchL l P) = 9 := by kernel_rfl
theorem decode_len (l : Nat → UInt32) : len (decodeL l) = 15 := by kernel_rfl

theorem fetch_lab (C : LAt base img T n k (fetchL (lid n) P)) : T (lid n 0) = k := by pieces [fetchL] at C; exact C.1.1
theorem meter_lab (C : LAt base img T n k (meterL (lid n) P)) : T (lid n 25) = k := by pieces [meterL] at C; exact C.1.1
theorem decode_lab (C : LAt base img T n k (decodeL (lid n))) : T (lid n 3) = k ∧ T (lid n 5) = k + 14 := by
  pieces [decodeL] at C
  obtain ⟨c0, -, -, -, -, -, c6, -⟩ := C
  exact ⟨c0.1, c6.1⟩

/-- **The listed stepper, taken apart.** -/
theorem core_parts (C : LAt base img T n k (coreL n P)) :
    LAt base img T n k (startL (lid n) P) ∧ T (lid n 0) = k + len (startL (lid n) P) ∧ CoreAt base img T n P ∧ HaltAt base img T n P ∧
    ∀ mc, P.mid = some mc → ∃ k1 k2, LAt base img T n k1 (midL n 81 mc (lid n)) ∧ LAt base img T n k2 (takenL (lid n) ++ (jumpL (lid n) P mc (81 + midCount mc (lid n)) ++
      (callL mc ++ (dispL (lid n) P mc (81 + midCount mc (lid n) + 2) ++ haltsL mc)))) ∧
      k1 = T (lid n 5) + 1 + len (casesL n 28 (alu64 (lid n 7) (lid n 11) (lid n 12))) + len (casesL n 49 (alu32 (lid n 6) (lid n 11) (lid n 12))) +
        len (casesL n 65 (memL (lid n 27) (lid n 7) (lid n 8) (lid n 14) P.tl P.ts)) := by
  unfold coreL headL at C
  obtain ⟨C0, c5⟩ := lat_append.mp C
  rw [len_append, len_append, len_append, len_append, show len (List.replicate 28 L.al) = 0 from rfl, decode_len] at c5
  obtain ⟨-, C⟩ := lat_append.mp C0
  rw [show len (List.replicate 28 L.al) = 0 from rfl, Nat.add_zero] at C
  obtain ⟨c1, C⟩ := lat_append.mp C
  obtain ⟨c2, C⟩ := lat_append.mp C
  obtain ⟨c3, c4⟩ := lat_append.mp C
  have e0 := fetch_lab c2
  have e25 := meter_lab c3
  obtain ⟨e3, e5⟩ := decode_lab c4
  rw [fetch_len] at e25 e3 e5 c3 c4 c5
  have ep : k + (0 + (len (startL (lid n) P) + (9 + (len (meterL (lid n) P) + 15)))) = T (lid n 5) + 1 := by omega
  rw [ep] at c5
  obtain ⟨a1, C⟩ := lat_append.mp c5
  obtain ⟨a2, C⟩ := lat_append.mp C
  obtain ⟨a3, C⟩ := lat_append.mp C
  have core : ∀ j, LAt base img T n j (tailL (lid n) P) → CoreAt base img T n P ∧ HaltAt base img T n P := by
    intro j tl
    unfold tailL at tl
    obtain ⟨t1, C⟩ := lat_append.mp tl
    obtain ⟨t2, C⟩ := lat_append.mp C
    obtain ⟨t3, C⟩ := lat_append.mp C
    obtain ⟨t4, t5⟩ := lat_append.mp C
    exact ⟨⟨by rw [e0]; exact c2, by rw [e25, e0], by rw [e25]; exact c3, by rw [e3, e25], by rw [e3]; exact c4, a1, a2, a3, ⟨_, t1⟩⟩, ⟨⟨_, t3⟩, ⟨_, t4⟩, ⟨_, t5⟩, ⟨_, t2⟩⟩⟩
  revert C
  cases hm : P.mid with
  | none => intro C; obtain ⟨x, y⟩ := core _ C; exact ⟨c1, e0, x, y, fun _ h => by cases h⟩
  | some mc =>
    intro C
    obtain ⟨m1, C⟩ := lat_append.mp C
    obtain ⟨t, C⟩ := lat_append.mp C
    obtain ⟨x, y⟩ := core _ t
    exact ⟨c1, e0, x, y, fun mc' h => by cases h; exact ⟨_, _, m1, C, rfl⟩⟩

end

#trjitt_verify_axioms core_parts

end Trjitt.Backend.Arm64Cold
