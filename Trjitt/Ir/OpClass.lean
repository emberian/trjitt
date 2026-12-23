import Trjitt.Ir.PackedIr

/-!
# Classes of operations (`Trjitt.Ir.OpClass`)

The memory operations the lowering and the emitters' simulations tell apart.
-/

namespace Trjitt.Ir

/-- A paired window access. -/
def IrOpView.isPair : IrOpView → Bool
  | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. => true
  | _ => false

/-- A comparison of two keys. -/
def IrOpView.isKey : IrOpView → Bool
  | .macroOp .pubkeyEqBranch .. => true
  | _ => false

/-- An access through the frame pointer that is not checked. -/
def IrOpView.isFrame : IrOpView → Bool
  | .fastFrameLoad .. | .fastFrameStoreReg .. | .fastFrameStoreImm .. => true
  | _ => false

end Trjitt.Ir
