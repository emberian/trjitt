import Trjitt.Ir.Lower
import Trjitt.Ir.OpClass

/-!
# Writing memory operations out

`lowerIr`: a program with the memory operations, windows and frame accesses of the picked slots written as plain accesses. That this keeps what the program
does is `lowerIr_lowered` (`Trjitt/Ir/LowerIr.lean`).
-/

set_option autoImplicit false

open Trjitt.Sbpf

namespace Trjitt.Ir

/-- The slots operations start at, from `pc` on. -/
def headsFrom (p : PackedIrProg) : Nat → Nat → BitSet → BitSet
  | 0, _, bs => bs
  | n + 1, pc, bs => if p.numSlots ≤ pc then bs else headsFrom p n (pc + (p.getSlot pc).slotStride) (bs.set pc)

/-- The slots operations start at. -/
def headSet (p : PackedIrProg) : BitSet := headsFrom p p.numSlots 0 (BitSet.empty p.numSlots)


variable (p : PackedIrProg) (hd : BitSet) (deep : Bool) (pick : Nat → Bool)

/-- Slot `pc` is read by a macro in front of it that stays. -/
def heldBack (pc : Nat) : Bool :=
  (decide (1 ≤ pc) && ((hd.test (pc - 1) && (p.getSlot (pc - 1)).isKey) || ((p.getSlot (pc - 1)).isPair && !(pick (pc - 1) && pick pc)))) ||
    (decide (3 ≤ pc) && (hd.test (pc - 3) && (p.getSlot (pc - 3)).isKey))

/-- The new operation in slot `pc`. -/
def lowerAt (pc : Nat) : IrOpView :=
  if (p.getSlot pc).isKey && !hd.test pc then .nop 1
  else if (p.getSlot pc).isPair then
    if pick pc && pick (pc + 1) then
      match p.getSlot pc, p.getSlot (pc + 1) with
      | .macroOp .winLoadPair64 _ _ _ _ d1 _ _ _ _, .fastWinLoad _ .b8 _ b off _ => .ldx .b8 d1 b (Int16.ofInt (off.toInt - 8))
      | .macroOp .winStorePair64 _ _ _ _ s1 _ _ _ _, .fastWinStoreReg _ .b8 b _ off _ => .stx .b8 b s1 (Int16.ofInt (off.toInt - 8))
      | op, _ => op
    else p.getSlot pc
  else if !pick pc || (heldBack p hd pick pc || (!deep && (p.getSlot pc).isFrame)) then p.getSlot pc
  else lowerOp (p.getSlot pc)

/-- **`p` with the picked memory operations written out.** -/
def lowerIr : PackedIrProg :=
  let hd := headSet p
  (List.range p.numSlots).foldl (fun q pc => if lowerAt p hd deep pick pc = p.getSlot pc then q else q.setSlot pc (lowerAt p hd deep pick pc)) p

end Trjitt.Ir
