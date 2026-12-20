import Trjitt.Ir.PackedIr
import Trjitt.Ir.OpMeta

/-! Direct control flow for machine planning. See ReachProofs for semantic closure. -/

namespace Trjitt.Backend.Reach

open Trjitt.Sbpf Trjitt.Ir

/-- Overapproximate returns by taking both edges at each direct call. The
    continuation remains live even when the callee happens never to return. -/
def successors (pc : Nat) : IrOpView → List Nat
  | .empty | .exit | .callReg _ => []
  | .callImm tgt => [tgt.toNat, pc + 1]
  | .ja off => [jumpTargetPc pc off]
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    [jumpTargetPc pc off, pc + 1]
  | .fusedCmpBranch _ _ _ _ _ _ off _ _ => [jumpTargetPc (pc + 1) off, pc + 2]
  | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 =>
    let stride := if span == 0 then 1 else span.toNat
    let off := Int16.ofUInt16 arg1.toUInt16
    [((pc : Int) + (stride : Int) + off.toInt).toNat, pc + stride]
  | op => [pc + op.slotStride]

/-- Visit each in-range slot at most once. An unexpected indirect call or
    exhausted budget disables pruning. Out-of-range edges halt at the stubs. -/
def walk (p : PackedIrProg) : Nat → List Nat → BitSet → Option BitSet
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, pc :: todo, seen =>
    if pc < p.numSlots ∧ seen.test pc = false then
      let op := p.getSlot pc
      if op matches .callReg _ then none
      else walk p fuel (successors pc op ++ todo) (seen.set pc)
    else walk p fuel todo seen

def mask (p : PackedIrProg) (cfg : CfgSummary) : Option BitSet :=
  if cfg.hasCallReg then none
  else walk p (2 * p.numSlots + 1) [p.entryPc] (BitSet.empty p.numSlots)

@[inline] def keep (mask : Option BitSet) (pc : Nat) : Bool :=
  match mask with
  | none => true
  | some seen => seen.test pc

end Trjitt.Backend.Reach
