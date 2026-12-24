import Trjitt.Backend.RegionTableCheck

/-!
# A region table from a mainnet block

What emberdancer told native code about memory in one run of a program of mainnet block 484,198,448, as `EMBERDANCER_LAYOUT_LOG` wrote it: ten accounts, one of
them in two overlapping pieces, one that may grow, stack and heap listed a second time and the stack open to stores in its first 64 of 256 KiB only.
`recorded_table`: it serves every guest whose regions lie there. `mem` is such a guest, so the statement is about something.
`tests/HostLayout.lean` checks all tables of a recording in this way.
-/

set_option autoImplicit false

namespace Trjitt.HostGlue.Recorded

open Trjitt.Sbpf Trjitt.Emit.MemAndCallSim Trjitt.Backend.X64HostOracle

/-- Address, size, may be written, place in host memory. -/
def accounts : List (Nat × Nat × Bool × Nat) := [
  (0x400000060, 0x7028, true, 0x7b5c8ce0f420),
  (0x400009888, 0x60, true, 0x7b5f6abb0068),
  (0x4000098e8, 0x7408, false, 0x7b5c24b71020),
  (0x4000134f0, 0x60, true, 0x7b5f6abb00d0),
  (0x400013550, 0x54048, true, 0x7b5c8600f160),
  (0x400069d98, 0x60, true, 0x7b5f6abb0138),
  (0x400069df8, 0x176b, false, 0x71813df14478),
  (0x40006dd63, 0x65, true, 0x7b5f6abb019b),
  (0x40006ddc8, 0x24, false, 0x7b5c1d438b20),
  (0x4000705ec, 0xa4, true, 0x7b5f6abb0204)]

/-- Address, length, place in host memory, flags, region. -/
def entries : List (Nat × Nat × Nat × Nat × Owner) := [
  (0x200000000, 0x40000, 0x7181946bb000, 2, .flat .stack),
  (0x300000000, 0x8000, 0x71819467b000, 2, .flat .heap),
  (0x400000000, 0x60, 0x7b5f6abb0000, 1, .flat .input),
  (0x400000060, 0x7028, 0x7b5c8ce0f420, 5, .ext 0),
  (0x400009888, 0x60, 0x7b5f6abb0068, 1, .ext 1),
  (0x4000098e8, 0x7408, 0x7b5c24b71020, 0, .ext 2),
  (0x4000134f0, 0x60, 0x7b5f6abb00d0, 1, .ext 3),
  (0x400013550, 0x1000, 0x7b5c8600f160, 1, .ext 4),
  (0x400014549, 0x5304f, 0x7b5c86010159, 2, .ext 4),
  (0x400069d98, 0x60, 0x7b5f6abb0138, 1, .ext 5),
  (0x400069df8, 0x176b, 0x71813df14478, 0, .ext 6),
  (0x40006dd63, 0x65, 0x7b5f6abb019b, 1, .ext 7),
  (0x40006ddc8, 0x24, 0x7b5c1d438b20, 0, .ext 8),
  (0x4000705ec, 0xa4, 0x7b5f6abb0204, 1, .ext 9)]

def shape : Shape where
  flat := fun
    | .rodata => ⟨0x100000000, 0x121378, false⟩
    | .stack => ⟨0x200000000, 0x40000, true⟩
    | .heap => ⟨0x300000000, 0x8000, true⟩
    | .input => ⟨0x400000000, 0x60, true⟩
  ext := (accounts.map fun a => ⟨a.1, a.2.1, a.2.2.1⟩).toArray

def layout : HostLayout where
  flatPtr := fun | .rodata => 0x7b5ebf361598 | .stack => 0x7181946bb000 | .heap => 0x71819467b000 | .input => 0x7b5f6abb0000
  opened := fun | .rodata => 0 | .stack => 0x10000 | .heap => 0x8000 | .input => 0x60
  acct := fun i => BitVec.ofNat 64 (accounts[i]?.getD default).2.2.2
  extPtr := 0x7ffea72d5d40
  count := 14
  ext := fun k => let e := entries[k]?.getD (0, 0, 0, 0, .table); ⟨BitVec.ofNat 64 e.1, BitVec.ofNat 64 e.2.1, BitVec.ofNat 64 e.2.2.1, BitVec.ofNat 32 e.2.2.2.1⟩
  home := fun k => (entries[k]?.getD (0, 0, 0, 0, .table)).2.2.2.2

theorem recorded_check : tableB shape layout = true := by decide +kernel

/-- **The recorded table serves every guest whose regions lie there.** -/
theorem recorded_table {m : GuestMem} (h : shape.Of m) : TableOk layout m ∧ Regions m := tableB_sound h recorded_check

def region (e : Extent) : MemRegion := { vaddr := UInt64.ofNat e.vaddr, data := zeroByteArray e.size, writable := e.writable }

/-- A guest whose regions lie there. -/
def mem : GuestMem where
  rodata := region (shape.flat .rodata)
  stack := region (shape.flat .stack)
  heap := region (shape.flat .heap)
  input := region (shape.flat .input)
  extRegions := shape.ext.map region

theorem region_of {e : Extent} (h : e.vaddr < 2 ^ 64) : .of (region e) = e := by
  unfold Extent.of region
  rw [zeroByteArray_size]
  show Extent.mk (UInt64.ofNat e.vaddr).toNat _ _ = _
  rw [UInt64.toNat_ofNat_of_lt' h]

theorem mem_shape : shape.Of mem where
  flat := fun rid => by cases rid <;> exact (region_of (by decide)).symm
  count := (Array.size_map ..).symm
  ext := fun i hi => by
    have hi' : i < shape.ext.size := by simpa [mem] using hi
    have e : mem.extRegions[i]! = region (shape.ext[i]!) := by
      rw [getElem!_pos _ i hi, getElem!_pos _ i hi']; exact Array.getElem_map ..
    rw [e, region_of]
    have : ∀ j, j < shape.ext.size → (shape.ext[j]!).vaddr < 2 ^ 64 := by decide +kernel
    exact this i hi'

/-- The premise holds of a guest: the recorded table is one that the theorems about images allow. -/
theorem recorded_serves : TableOk layout mem := (recorded_table mem_shape).1

#trjitt_verify_axioms recorded_table
#trjitt_verify_axioms recorded_serves

end Trjitt.HostGlue.Recorded
