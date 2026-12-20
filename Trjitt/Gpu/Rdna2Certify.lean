import Trjitt.Gpu.Rdna2.CertSound
namespace Trjitt.Gpu.Rdna2

def guardWords : List UInt32 :=
  [0xb0038000, 0xf4080001, 0xfa000000, 0x34000084, 0xbf8cc07f,
   0xe0381000, 0x80000400, 0xbf8c3f70, 0x7dec0d04, 0xbf880015,
   0xd7106a01, 0x00020d04, 0x52100f05, 0x7e140301, 0x7e160308,
   0x7dc20d0a, 0x02120906, 0x02180b07, 0xbe84246a, 0x3a020901,
   0x3a100b08, 0xd70f6a04, 0x00020d01, 0x500a0f08, 0xd700000a,
   0x00020880, 0xbefe0404, 0x3a04130a, 0x3a06190b, 0xd7000004,
   0x00020480, 0xbefe04c1, 0xe0741000, 0x80000400, 0xbbfd0000,
   0xbf810000]

open Sbpf

/-- r1 = balance, r2 = threshold. Below threshold keep r1. Otherwise
debit r2, then apply one of two mixes according to the remainder. -/
def guardText : ByteArray := ⟨#[
  0xbf, 0x10, 0, 0, 0, 0, 0, 0, -- mov64 r0,r1
  0x3d, 0x21, 1, 0, 0, 0, 0, 0, -- jge r1,r2,+1
  0x95, 0,    0, 0, 0, 0, 0, 0,
  0x1f, 0x20, 0, 0, 0, 0, 0, 0, -- sub64 r0,r2
  0xad, 0x20, 2, 0, 0, 0, 0, 0, -- jlt r0,r2,+2
  0xaf, 0x20, 0, 0, 0, 0, 0, 0, -- xor64 r0,r2
  0x95, 0,    0, 0, 0, 0, 0, 0,
  0xaf, 0x10, 0, 0, 0, 0, 0, 0, -- xor64 r0,r1
  0x0f, 0x20, 0, 0, 0, 0, 0, 0, -- add64 r0,r2
  0xaf, 0x10, 0, 0, 0, 0, 0, 0, -- xor64 r0,r1
  0x95, 0,    0, 0, 0, 0, 0, 0]⟩

def guardProg := (verifyProgram .v0 guardText).toOption.getD default

section
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem guard_verified : verifyProgram .v0 guardText = .ok guardProg := by
  have h : (verifyProgram .v0 guardText).toOption.isSome = true := by decide +kernel
  unfold guardProg
  cases hv : verifyProgram .v0 guardText <;> rw [hv] at h <;> first | rfl | contradiction

theorem guard_certified : certifySbpfRdna2Dump guardProg guardWords {} = true := by
  decide +kernel

theorem guard_correct :
    ∃ code, decode guardWords = some code ∧ checkWaitcnt code = true ∧
      ∀ (batch : Batch) (raw : Scratch), let out := Semantics.run {} code (initial {} batch raw)
        out.err = none ∧ ∀ i : Lane, ∃ final,
          runFuel guardProg defaultSyscallHandler guardProg.numSlots (vmInput guardProg (batch i)) =
            .halt .ok final ∧ Stored out i (final.getReg 0) :=
  (certifySbpfRdna2Dump_sound _ _ _ guard_certified).2

def checkedWaits (ws : List UInt32) := (decode ws).map checkWaitcnt

/-- Remove VM wait at dword 7. The stream still parses. -/
theorem missing_wait :
    let bad := guardWords.set 7 0xbf800000
    checkedWaits bad = some false ∧ certifySbpfRdna2Dump guardProg bad {} = false := by
  decide +kernel

/-- A single source-register bit in the final low XOR changes v10 to v11.
This one still passes decode *and* the hazard checker. -/
theorem changed_xor :
    let bad := guardWords.set 27 (guardWords[27]! ^^^ 1)
    checkedWaits bad = some true ∧ certifySbpfRdna2Dump guardProg bad {} = false := by
  decide +kernel

theorem missing_store_wait :
    let bad := guardWords.set 34 0xbf800000
    checkedWaits bad = some false ∧ certifySbpfRdna2Dump guardProg bad {} = false := by
  decide +kernel

end
#trjitt_verify_axioms guard_verified
#trjitt_verify_axioms guard_certified
#trjitt_verify_axioms guard_correct
#trjitt_verify_axioms missing_wait
#trjitt_verify_axioms changed_xor
#trjitt_verify_axioms missing_store_wait
end Trjitt.Gpu.Rdna2
