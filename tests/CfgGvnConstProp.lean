-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.CfgGvnConstProp

/-! Run with `tests/run_lean.sh tests/CfgGvnConstProp.lean`.
    Exercise the entire RPO pass, including value availability at block boundaries. -/
open Trjitt.Sbpf Trjitt.Ir Trjitt.Ir.FusedPipeline

private def checkSlots (label : String) (version : Version) (ops : Array IrOpView)
    (want : List (Nat × IrOpView)) (heads : List Nat := [0]) : IO Unit := do
  let n := ops.size
  let mut p : PackedIrProg :=
    ⟨version, .forVersion version, 0, n, zeroByteArray (16*n),
      heads.foldl bitSetSetLinear (BitSet.empty n), zeroByteArray (8*n)⟩
  for i in [:n] do p := setSlotLinear p i ops[i]!
  let q := cfgGvnConstPropPass.run p
  unless operandWfBool p && operandWfBool q && p.numSlots == q.numSlots do
    throw (IO.userError s!"{label} has invalid operands or length")
  for (pc, op) in want do
    let actual := q.getSlot pc
    unless pc < n && actual == op do
      throw (IO.userError s!"{label} at {pc} expected {repr op}, found {repr actual}")

def main : IO Unit := do
  checkSlots "live copy through overwrite" .v0
    #[.alu64Reg .mov 4 1, .alu64Reg .add 4 2, .alu64Reg .mov 5 4,
      .alu64Imm .mov 4 0, .alu64Reg .mov 6 2, .alu64Reg .add 6 1,
      .alu64Imm .mov 5 1, .alu64Imm .mov 6 2, .alu64Reg .mov 7 2,
      .alu64Reg .add 7 1, .exit]
    [(5,.alu64Reg .mov 6 5), (9,.alu64Reg .add 7 1)]
  checkSlots "copy from high register and later clobber" .v0
    #[.ldx .b8 8 1 0, .alu64Reg .mov 2 8, .alu64Reg .add 3 2,
      .ldx .b8 8 1 8, .alu64Reg .add 4 2, .exit]
    [(2,.alu64Reg .add 3 8), (4,.alu64Reg .add 4 2)]
  checkSlots "non-encodable constant CSE" .v0
    #[.alu64Imm .mov 1 1, .alu64Imm .lsh 1 40, .alu64Imm .mov 2 1,
      .alu64Imm .lsh 2 40, .exit]
    [(3,.alu64Reg .mov 2 1)]
  checkSlots "dominating branch" .v3
    #[.alu64Imm .mov 3 8, .jcc64Imm .eq 3 2 8, .alu64Reg .mul 1 3, .exit,
      .alu64Reg .div 2 3, .alu64Reg .mod 4 3, .jcc32Reg .ne 3 3 1, .exit, .exit]
    [(1,.ja 2), (2,.alu64Imm .lsh 1 3), (4,.alu64Imm .rsh 2 3),
     (5,.alu64Imm .and 4 7), (6,.ja 0)] [0,2,4,7,8]
  checkSlots "join" .v0
    #[.jcc64Imm .eq 1 2 9, .alu64Imm .mov 2 8, .ja 1, .alu64Imm .mov 2 16,
      .alu64Reg .div 3 2, .exit]
    [(4,.alu64Reg .div 3 2)] [0,1,3,4]
  checkSlots "loop" .v0
    #[.alu64Imm .mov 2 8, .alu64Reg .div 3 2, .alu64Imm .add 2 1,
      .jcc64Imm .ne 2 (-3) 17, .exit]
    [(1,.alu64Reg .div 3 2)] [0,1,4]
  checkSlots "large intermediate and traps" .v0
    #[.alu64Imm .mov 1 1, .alu64Imm .lsh 1 40, .alu64Reg .div 2 1,
      .alu64Reg .mod 3 1, .alu64Imm .rsh 1 36, .endian .be16 1,
      .alu64Imm .neg 1 0, .alu64Imm .div 1 0, .alu64Imm .mod 1 0, .exit]
    [(1,.alu64Imm .lsh 1 40), (2,.alu64Imm .rsh 2 40), (3,.alu64Reg .mod 3 1),
     (4,.alu64Imm .mov 1 16), (5,.alu64Imm .mov 1 4096), (6,.alu64Imm .mov 1 (-4096)),
     (7,.alu64Imm .div 1 0), (8,.alu64Imm .mod 1 0)]
  checkSlots "wide masks" .v0
    #[.lddw 1 0x80000000, .empty, .alu64Reg .mod 2 1,
      .lddw 1 0x8000000000000000, .empty, .alu64Reg .mul 3 1,
      .alu64Reg .div 4 1, .alu64Reg .mod 5 1, .alu64Imm .sdiv 1 (-1), .exit]
    [(2,.alu64Imm .and 2 2147483647), (5,.alu64Imm .lsh 3 63),
     (6,.alu64Imm .rsh 4 63), (7,.alu64Reg .mod 5 1), (8,.alu64Imm .sdiv 1 (-1))]
  checkSlots "sign extension" .v0
    #[.alu32Imm .mul 2 8, .alu32Imm .mul 3 1, .alu32Imm .div 4 1,
      .alu32Imm .mod 5 8, .alu32Reg .and 6 6, .alu32Reg .sub 7 7,
      .alu32Imm .mov 8 (-1), .alu32Imm .add 8 0, .exit]
    [(0,.alu32Imm .mul 2 8), (1,.alu32Imm .add 3 0), (2,.endian .le32 4),
     (3,.alu32Imm .and 5 7), (4,.endian .le32 6), (5,.alu64Imm .mov 7 0),
     (6,.alu32Imm .mov 8 (-1)), (7,.alu64Imm .mov 8 (-1))]
  checkSlots "v2 immediate semantics" .v2
    #[.alu32Imm .mul 1 4, .alu32Imm .div 2 8, .alu32Imm .mod 3 (-2147483648),
      .alu64Imm .sub 4 0, .alu64Imm .mov 5 7, .alu64Reg .sub 6 5,
      .alu64Imm .sub 5 10, .alu32Imm .add 7 0, .alu64Imm .div 8 (-2147483648), .exit]
    [(0,.alu32Imm .lsh 1 2), (1,.alu32Imm .rsh 2 3), (2,.alu32Imm .and 3 2147483647),
     (3,.alu64Imm .sub 4 0), (5,.alu64Reg .sub 6 5), (6,.alu64Imm .mov 5 3),
     (7,.endian .le32 7), (8,.alu64Imm .rsh 8 31)]
  checkSlots "non-fitting signed immediate" .v3
    #[.alu64Imm .mov 1 1, .alu64Imm .lsh 1 31, .alu64Reg .add 2 1,
      .alu64Imm .mov 3 (-1), .alu64Reg .and 4 3, .alu64Reg .xor 4 4, .exit]
    [(2,.alu64Reg .add 2 1), (4,.alu64Reg .mov 4 4), (5,.alu64Imm .mov 4 0)]
  checkSlots "v2 PQR width" .v2
    #[.alu64Imm .mov 1 7, .alu64Reg .div 2 1, .alu64Imm .mov 1 (-1), .alu64Reg .div 3 1, .exit]
    [(1,.alu64Imm .div 2 7), (3,.alu64Reg .div 3 1)]
  checkSlots "last slot" .v0 #[.alu64Imm .mov 1 0, .jcc64Imm .ne 1 (-2) 0]
    [(1,.jcc64Imm .ne 1 (-2) 0)]
  IO.println "GVN regression checks passed"
