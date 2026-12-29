-- SPDX-License-Identifier: Apache-2.0
import Trjitt.CAbiExportsProofs

/-! `Full`'s optimizer against the passes it took the place of: the same slots and leaders on real programs, and on programs made from them by putting operations of the same program in other places.
The optimizer is proved sound by itself; this says that it does no less than the passes did. `tests/run_lean.sh tests/FullAgainstPasses.lean ELF...` -/
open Trjitt Trjitt.Backend Trjitt.Sbpf Trjitt.Ir

private def next (x : UInt64) : UInt64 := let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 7); x ^^^ (x <<< 17)

/-- One slot of the operation, no way out but the next slot. -/
private def straight : IrOpView → Bool
  | .alu64Imm .. | .alu64Reg .. | .alu32Imm .. | .alu32Reg .. | .endian .. | .ldx .. | .stx .. | .stImm .. => true
  | _ => false

/-- About one slot in `every` gets an operation from elsewhere in the program. -/
private def mix (p : PackedIrProg) (seed : UInt64) (every : Nat) : PackedIrProg := Id.run do
  let mut q := p; let mut x := seed
  for i in [0:p.numSlots] do
    x := next x
    if x.toNat % every == 0 && straight (p.getSlot i) then
      let op := p.getSlot ((next x >>> 20).toNat % p.numSlots)
      if straight op then q := q.setSlot i op
  return q

private def differ (a b : PackedIrProg) : Option Nat :=
  if a.slots == b.slots && a.leaders.bytes == b.leaders.bytes && a.entryPc == b.entryPc then none
  else some (((List.range a.numSlots).find? fun i => a.getSlot i != b.getSlot i).getD a.numSlots)

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw <| IO.userError "pass one or more ELF files"
  for path in paths do
    let .ok rel := ElfReloc.loadRelocatedElf (← IO.FS.readBinFile path) | throw <| IO.userError s!"{path} invalid ELF"
    let some ver := Version.ofFlags rel.eFlags | throw <| IO.userError "unsupported version"
    let .ok p := FastFrontend.verifyAndLiftPacked ver { textVaddr := rel.textVaddr } rel.text rel.entryPc | throw <| IO.userError s!"{path} verification failed"
    let mut changed := 0
    for (every, seed) in [(0, 0), (50, 1), (12, 2), (4, 3), (2, 4)] do
      let q := if every == 0 then p else mix p (next (seed.toUInt64 + 88172645463325252)) every
      let new := if every == 0 then FlatOptimizer.run q else FlatOptimizer.full.run q
      if let some i := differ new (FusedPipeline.optimizePackedFusedFull.run q) then
        throw <| IO.userError s!"{path}, one slot in {every} changed: slot {i} of {q.numSlots} is {repr (new.getSlot i)}, the passes gave {repr ((FusedPipeline.optimizePackedFusedFull.run q).getSlot i)}"
      changed := changed + ((List.range q.numSlots).filter fun i => new.getSlot i != q.getSlot i).length
    if changed == 0 then throw <| IO.userError s!"{path}: the optimizer changed nothing"
    IO.println s!"{path}: five programs, {changed} slots rewritten, the same as by the passes"
