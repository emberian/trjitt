-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Backend.SkewStore

/-! Small executable checks for the growth guard and the retry meter.
Use a four-byte reserve so the kernel need not reduce a 10 KiB array. -/
namespace Trjitt.Backend.SkewGrowthView.Example
open Sbpf

def reserve : Reserve := ⟨0, 4⟩
def addr : UInt64 := 0x400000200
def initial : VmState :=
  { (default : VmState) with
    regs := #[0, addr, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    pc := 0, cu := 3, frames := #[]
    mem := { (default : GuestMem) with extRegions := #[⟨addr, ⟨#[1, 2, 3, 4]⟩, true⟩] } }

/-- Both accesses start two bytes before the old end and straddle it. -/
def test (storeFirst : Bool) : VerifiedProgram :=
  let load := Insn.ldx .b4 0 1 2
  let store := Insn.stImm .b4 1 2 0x12345678
  { (default : VerifiedProgram) with
    version := .v3, numSlots := 3
    insns := if storeFirst then #[some store, some load, some .exit] else #[some load, some store, some .exit] }

def result : Bool × StepOutcome → Bool × ExitCode × Int64 × UInt64 × Nat
  | (b, .halt c s) => (b, c, s.cu, s.getReg 0, s.mem.extRegions[0]!.data.size)
  | (b, .cont _) => (b, .invalidCallTarget, 0, 0, 0)

theorem crosses :
    result (runGrow reserve (test true) defaultSyscallHandler 3 initial) = (true, .ok, 0, 0x12345678, 8) ∧
    result (runGrow reserve (test false) defaultSyscallHandler 3 initial) = (false, .accessViolation, 2, 0, 4) ∧
    result (false, runFuel (test false) defaultSyscallHandler 3 (expand reserve initial)) =
      (false, .ok, 0, 0x0403, 8) := by decide +kernel

theorem agreement :
    observe reserve (runGrow reserve (test true) defaultSyscallHandler 3 initial) =
      runFuel (test true) defaultSyscallHandler 3 (expand reserve initial) :=
  run_agrees (default_respects _) _ (by
    rw [Safe, show touch reserve (test true) (expand reserve initial) = .write by decide +kernel]
    change (expand reserve initial).mem.extRegions[reserve.index]!.writable = true
    decide +kernel)

theorem premature : ¬ Safe reserve (test false) defaultSyscallHandler 3 (expand reserve initial) :=
  by
    rw [Safe, show touch reserve (test false) (expand reserve initial) = .read by decide +kernel]
    exact fun h => h

#trjitt_verify_axioms crosses
#trjitt_verify_axioms agreement
#trjitt_verify_axioms premature
end Trjitt.Backend.SkewGrowthView.Example
