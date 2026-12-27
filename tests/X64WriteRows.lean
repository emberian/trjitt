import Trjitt.Backend.X64RefreshProofs
import Trjitt.Backend.X64Machine

/-! Nonempty write rows with limits of one, two and three bytes. -/
namespace Trjitt.Backend.X64Adequacy.WriteRowsExample

open BitVec Trjitt.Sbpf Trjitt.Emit.MemAndCallSim Trjitt.Backend.X64EmitOps
open Trjitt.Backend.IndexedWinGuard (X64IndexedTableLoaded)

def vm : VmState :=
  { regs := Array.replicate 11 0, pc := 0, cu := 10, frames := #[]
    mem := { rodata := ⟨canonicalTagVaddr (rodataTagOf .v3), .empty, false⟩
             stack := ⟨canonicalTagVaddr 2, ⟨#[10]⟩, true⟩
             heap := ⟨canonicalTagVaddr 3, ⟨#[20, 21]⟩, true⟩
             input := ⟨canonicalTagVaddr 4, ⟨#[30, 31, 32]⟩, true⟩ } }

def abi : X64Abi :=
  { codeBase := 0x100000, codeLen := 4096, ctx := 0x200000, stackBase := 0x400000
    stackDepth := 264, retAddr := 0x500000, saved := ⟨0, 0, 0, 0, 0, 0⟩
    rodataPtr := vm.mem.rodata.vaddr.toBitVec, stackPtr := vm.mem.stack.vaddr.toBitVec
    heapPtr := vm.mem.heap.vaddr.toBitVec, inputPtr := vm.mem.input.vaddr.toBitVec
    syscallTramp := 0x600000, userData := 0
    opened := fun | .rodata => 0 | .stack => 1 | .heap => 2 | .input => 3 }

-- Host and guest bases coincide, so the adjustments are zero. Place the two
-- tables' lengths directly at the little-endian offsets in the mapped data page.
def memory : ZellicX86.Memory :=
  let data := Array.replicate 216 (0 : UInt8)
  let data := ((data.set! 96 1).set! 112 2).set! 128 3
  let data := ((data.set! 176 1).set! 192 2).set! 208 3
  (X64Machine.loadImage .empty .empty ⟨data⟩).proc.mm.mem

set_option maxRecDepth 8192 in
theorem rows : TableRows abi .v3 {} vm memory := by
  constructor <;> intro tag h <;>
    match tag, h with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide +kernel
    | tag + 5, h => omega

example : ¬ (∀ rid, 2 ^ 32 ≤ abi.opened rid) ∧
    X64IndexedTableLoaded .v3 {} (abi.arena vm.mem) vm.mem true (abi.stackDepth - 264) 136 memory := by
  refine ⟨fun h => absurd (h .rodata) (by decide), rows.indexedWr_open ?_ ?_ ?_ ?_ ?_⟩
  · constructor <;> first | decide | (intro; decide)
  · constructor <;> first | decide | (intro; decide)
  · intro; decide
  · decide
  · decide

end Trjitt.Backend.X64Adequacy.WriteRowsExample
