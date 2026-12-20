import Trjitt.SimdBatch

/-! Run after building Trjitt.SimdBatch with lake env lean --run tests/SimdBatch.lean. -/
open Trjitt.Sbpf Trjitt.SimdBatch

private def program : VerifiedProgram :=
  { version := .v3, entryPc := 0, numSlots := 7, blocks := #[], pcToBlock := #[], isLeader := #[]
    insns := #[some (.alu64Reg .add 0 1), some (.alu64Imm .xor 0 0x55),
      some (.jcc64Reg .eq 0 2 2), some (.alu64Reg .div 0 3),
      some (.jcc64Imm .ne 0 (-5) 0), some (.stx .b8 4 0 0), some .exit] }

private def seed (i : Lane) : VmState :=
  let x := i.val.toUInt64
  let mem : GuestMem := { (default : GuestMem) with
    input := ⟨0x400000000, (ByteArray.emptyWithCapacity 8).append ⟨#[0,0,0,0,0,0,0,0]⟩, true⟩ }
  { pc := 0, cu := if i == 3 then 2 else 500, frames := #[], mem
    regs := #[x,1,0x54,if i == 1 then 0 else 1,0x400000000,0,0,0,0,0,0] }

def main : IO Unit := do
  let batch := pack fun i => .cont (seed i)
  let start ← IO.monoNanosNow
  for n in [:101] do
    let state := runSimd4 program defaultSyscallHandler n batch
    for i in List.finRange 4 do
      let .halt c x := project state i | throw (IO.userError "active after fuel exhaustion")
      let .halt d y := runFuel program defaultSyscallHandler n (seed i)
        | throw (IO.userError "reference did not halt")
      unless c == d && x.pc == y.pc && x.cu == y.cu && x.regs == y.regs &&
          x.faultKind == y.faultKind && x.mem.input.data == y.mem.input.data do
        throw (IO.userError s!"mismatch at fuel {n}, lane {i}")
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"404 projections passed in {elapsed / 1000000} ms (including scalar reference)"
