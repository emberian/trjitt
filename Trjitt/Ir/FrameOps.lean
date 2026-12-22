import Trjitt.Ir.PackedSem

/-!
# Unchecked frame operations (`Trjitt.Ir.FrameOps`)

Native code executes `.fastFrameLoad`, `.fastFrameStoreReg` and `.fastFrameStoreImm` against the
pinned host frame pointer with no bounds check. `FrameOpOk` is the condition under which that is
sound: a fixed-frame version (v0 or v3) and an access inside `[r10 - stackFrameSize, r10)`.
`Trjitt.Ir.FrameBounds` proves that such accesses stay inside the guest stack.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-- The ops native code runs against the frame pointer without a bounds check, and `.frameBump`,
    which moves it. -/
def IrOpView.isFrameOp : IrOpView → Bool
  | .frameBump _ | .fastFrameLoad _ _ _ | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _ => true
  | _ => false

/-- What unchecked frame code needs of its operands. In a fixed-frame version `r10` is the top of
    the current frame and no instruction writes it, so an access in `[r10 - stackFrameSize, r10)`
    stays inside the frame. In v1 and v2 a program moves `r10` itself, by any amount and in a
    loop, so no displacement bounds the address: those versions keep the checked
    `ldx`/`stx`/`stImm`. -/
def FrameOpOk (ver : Version) (cfg : AgaveConfig) : IrOpView → Prop
  | .fastFrameLoad w _ off | .fastFrameStoreReg w _ off | .fastFrameStoreImm w off _ =>
    ver.manualStackFrameBump = false ∧
    -(cfg.stackFrameSize : Int) ≤ off.toInt ∧ off.toInt + (w.bytes.toNat : Int) ≤ 0
  | .frameBump _ => ver.manualStackFrameBump = true
  | _ => True

theorem FrameOpOk.of_not_frameOp {ver : Version} {cfg : AgaveConfig} {op : IrOpView}
    (h : op.isFrameOp = false) : FrameOpOk ver cfg op := by
  cases op <;> first | trivial | cases h

theorem ofInsn_isFrameOp (insn : Insn) : (IrOpView.ofInsn insn).isFrameOp = false := by
  cases insn <;> rfl

end Trjitt.Ir
