-- SPDX-License-Identifier: Apache-2.0
import Trjitt.CallReads

/-!
# A run that does not read everything

The premises of `run_reads_builtin` (`CallReads.lean`) on a program of three instructions: a byte that the run stores to and a byte that it never touches were others by the turn, and the run is the same.
-/

namespace Trjitt.RunReads
open Sbpf Analysis Ir.SlotSpec SvmSyscalls

namespace Witness

/-- Loads byte 0 of the input, stores a 7 to byte 1, and ends. -/
def prog : VerifiedProgram where
  version := .v0
  entryPc := 0
  numSlots := 3
  insns := #[some (.ldx .b1 0 1 0), some (.stImm .b1 1 1 7), some .exit]
  isLeader := #[true, false, false]
  blocks := #[]
  pcToBlock := #[]

def at_ (r0 : UInt64) (pc : Nat) (cu : Int64) (a b : UInt8) : VmState where
  regs := #[r0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  pc := pc
  cu := cu
  frames := #[]
  mem := { rodata := ⟨0x100000000, .empty, false⟩, stack := ⟨0x200000000, .empty, true⟩, heap := ⟨0x300000000, .empty, true⟩, input := ⟨0x400000000, ⟨#[5, a, b]⟩, true⟩ }

abbrev sys : SyscallHandler := solanaBuiltinSyscallHandler (.ofProgram prog)

theorem reads (p : Spot) (h : runReads prog (builtinView (.ofProgram prog)) sys 3 (at_ 0 0 9 1 2) p) : p = .flat .input 0 := by
  have e1 : stepInsn prog sys (at_ 0 0 9 1 2) = .cont (at_ 5 1 8 1 2) := by with_unfolding_all rfl
  have e2 : stepInsn prog sys (at_ 5 1 8 1 2) = .cont (at_ 5 2 7 7 2) := by with_unfolding_all rfl
  have q1 : spotOf prog.cfg (at_ 0 0 9 1 2).mem (MemWidth.b1).bytes ((at_ 0 0 9 1 2).getReg 1 + sextOff 0) = some (.flat .input 0) := by decide +kernel
  simp only [runReads, e1, e2] at h
  rcases h with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | h
  · obtain ⟨q, h1, k, hk, h2⟩ := h
    have h1 := q1.symm.trans h1
    cases h1
    have : k = 0 := by have : k < 1 := hk; omega
    subst this; exact h2
  · exact (h : False).elim
  · exact (h : False).elim
  · revert h; cases stepInsn prog sys (at_ 5 2 7 7 2) <;> exact False.elim

/-- Bytes 1 and 2 were others by the turn. The run is the same: it leaves 7 in byte 1, which it stored, and in byte 2 what is there now. -/
theorem same : ∃ x y, runFuel prog sys 3 (at_ 0 0 9 1 2) = .halt .ok x ∧ runFuel prog sys 3 (at_ 0 0 9 3 4) = .halt .ok y ∧ y = withMem x y.mem ∧
    Follow (runWrites prog (builtinView (.ofProgram prog)) sys 3 (at_ 0 0 9 1 2)) (at_ 0 0 9 1 2).mem (at_ 0 0 9 3 4).mem x.mem y.mem := by
  have hl : SameLayout (at_ 0 0 9 1 2).mem (at_ 0 0 9 3 4).mem := ⟨fun r => by cases r <;> exact ⟨rfl, rfl, rfl⟩, extRegionsLayoutEq_refl _⟩
  have b0 : byteAt (at_ 0 0 9 1 2).mem (.flat .input 0) = byteAt (at_ 0 0 9 3 4).mem (.flat .input 0) := by decide +kernel
  have h := run_reads_builtin (prog := prog) (c := .ofProgram prog) crypto_default_sized 3 (s := at_ 0 0 9 1 2) (t := at_ 0 0 9 3 4) ⟨rfl, hl⟩ fun p hp => by rw [reads p hp]; exact b0
  have e1 : runFuel prog sys 3 (at_ 0 0 9 1 2) = .halt .ok (at_ 5 2 6 7 2) := by with_unfolding_all rfl
  have e2 : runFuel prog sys 3 (at_ 0 0 9 3 4) = .halt .ok (at_ 5 2 6 7 4) := by with_unfolding_all rfl
  rw [e1, e2] at h
  exact ⟨_, _, e1, e2, h.2⟩

end Witness

#trjitt_verify_axioms Witness.same

end Trjitt.RunReads
