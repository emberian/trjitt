import Trjitt.SbpfSem

/-! # Shared input for concrete native execution proofs -/

namespace Trjitt.EndToEnd

open Trjitt.Sbpf

/-- Real 16-byte sBPF v3 bytecode for `mov64 r0, 42; exit`. -/
def nonVacSbpfV3Text : ByteArray :=
  ByteArray.mk #[
    0xb7, 0x00, 0x00, 0x00, 0x2a, 0x00, 0x00, 0x00,
    0x95, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00
  ]

/-- Concrete architectural entry state for `nonVacSbpfV3Text` (`pc = 0`, `cu = 100`, `frames = #[]`). -/
def nonVacSbpfVm0 : VmState where
  regs   := #[0, 0x400000000, 0, 0, 0, 0, 0, 0, 0, 0, 0x200001000]
  pc     := 0
  cu     := 100
  frames := #[]
  mem    := {
    rodata := { vaddr := 0, data := ByteArray.empty, writable := false }
    stack  := { vaddr := 0x200000000, data := ByteArray.empty, writable := true }
    heap   := { vaddr := 0x300000000, data := ByteArray.empty, writable := true }
    input  := { vaddr := 0x400000000, data := ByteArray.empty, writable := true }
  }

end Trjitt.EndToEnd
