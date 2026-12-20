import Trjitt.Ir.FusedPipeline
import Trjitt.Ir.FastFrontend
import Trjitt.Backend.Arm64Emit

/-! Exercise the production pass on scalar memory operations. The C replay
    suite executes these patterns at all CU and partial-access boundaries. -/
open Trjitt.Ir Trjitt.Sbpf Trjitt.Backend Trjitt.Backend.Arm64Emit

private def optimize (ops : List IrOpView) (leaders : List Nat := [0]) : PackedIrProg :=
  let n := ops.length
  let p : PackedIrProg := {
    version := .v3, cfg := {}, entryPc := 0, numSlots := n
    slots := zeroByteArray (16*n), rawText := zeroByteArray (8*n)
    leaders := leaders.foldl (fun b pc => b.set pc) (BitSet.empty n) }
  FusedPipeline.optimizePackedFusedFull.run
    (ops.zipIdx.foldl (fun p (op, pc) => p.setSlot pc op) p)

private def firstSlice (p : PackedIrProg) : MachSlice :=
  (buildMachPlan p (FastFrontend.buildBlockBoundsCfg p)).blocks[0]!.slices[0]!

def main : IO Unit := do
  let p := optimize [
    .ldx .b8 4 1 0, .ldx .b8 5 1 8, .stx .b8 1 5 16, .stx .b8 1 4 24,
    .alu64Reg .mov 0 5, .exit]
  let .macroOp .winLoadPair64 2 2 2 ws 4 5 _ 0 _ := p.getSlot 0
    | throw <| IO.userError s!"load pair: {repr (p.getSlot 0)}"
  let .macroOp .winStorePair64 2 2 2 wt 5 4 _ 16 _ := p.getSlot 2
    | throw <| IO.userError s!"store pair: {repr (p.getSlot 2)}"
  let .guarded1 g := (firstSlice p).kind | throw <| IO.userError "expected one guard"
  unless g.winSlot == ws && ws == wt && g.writable && g.baseReg == 1 && g.minOff == 0 && g.span == 32 do
    throw <| IO.userError s!"guard: {repr g}"
  let q := optimize [
    .ldx .b8 3 1 0, .ldx .b8 4 2 0, .alu64Reg .xor 3 4,
    .ldx .b8 5 1 8, .ldx .b8 4 2 8, .alu64Reg .xor 5 4, .alu64Reg .or 3 5,
    .ldx .b8 5 1 16, .ldx .b8 4 2 16, .alu64Reg .xor 5 4, .alu64Reg .or 3 5,
    .ldx .b8 5 1 24, .ldx .b8 4 2 24, .alu64Reg .xor 5 4, .alu64Reg .or 3 5,
    .jcc64Imm .eq 3 2 0, .alu64Imm .mov 0 11, .exit, .alu64Imm .mov 0 17, .exit] [0,16,18]
  let .macroOp .pubkeyEqBranch 16 0 0 a b 0 _ 0 2 := q.getSlot 0
    | throw <| IO.userError s!"pubkey: {repr ((List.range 16).map q.getSlot)}"
  let .guarded2 ga gb := (firstSlice q).kind | throw <| IO.userError "expected two guards"
  unless a != b && ga.winSlot == a && gb.winSlot == b && ga.baseReg == 1 && gb.baseReg == 2 &&
      ga.span == 32 && gb.span == 32 && linearDeoptEnd q 0 16 == 15 do
    throw <| IO.userError s!"guards: {repr ga}, {repr gb}"
  let some r := adjacent64 true 20#5 2 3 8 0 | throw <| IO.userError "descending pair"
  unless r.lo == 3 && r.hi == 2 && (adjacent64 true 20#5 2 2 8 0).isNone &&
      (adjacent64 false 20#5 2 3 512 520).isNone do
    throw <| IO.userError "pair constraints"
  IO.println "Inferred load, store, pubkey and descending frame pairs passed"
