import Trjitt.Backend.X64CoverCheck

/-!
# The check accepts every register macro

`slotB_macro_total`: a macro that computes in registers passes the check of a funded slot whenever its operands are admissible, with any
register, `r10` included, as a source. `nativeB_macro_total` is the same for the copy an underfunded guest runs. `coldOk_total` puts the
slots of a block together. The window pairs and the comparison of two keys are the three macros left out.
-/

namespace Trjitt.Backend.X64MacroTotal

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64CoverCheck
open Trjitt.Backend.X64ColdMacro (ColdSlot PairAt)

/-- The macros that compute in registers. -/
def inRegs : MacroKind → Bool
  | .winLoadPair64 | .winStorePair64 | .pubkeyEqBranch => false
  | _ => true

/-- The constants of a macro: shift amounts and field positions the guest instructions can encode, a divisor other than zero, and prices of
    selecting macros below 16, which is encoded as 0. -/
def constsOk (kind : MacroKind) (cuTaken cuAlt r2 : UInt8) (arg0 arg1 : UInt32) : Bool :=
  match kind with
  | .rot64Imm => decide (1 ≤ arg0.toNat) && decide (arg0.toNat < 64)
  | .rot32Imm => decide (1 ≤ arg0.toNat) && decide (arg0.toNat < 32)
  | .sextShift64 => arg0 == 8 || arg0 == 16 || arg0 == 32
  | .ubfx64 => decide (1 ≤ arg1.toNat) && decide (arg1.toNat < 64) && decide (arg0.toNat + arg1.toNat ≤ 64)
  | .shiftAdd64 => decide (arg0.toNat < 64)
  | .csel64 => cuTaken != 0 && cuAlt != 0 && rregOk ((arg0 >>> 16) &&& 0xFF).toUInt8
  | .boolCset64 => cuTaken != 0 && cuAlt != 0 && rregOk r2
  | .satSub64 | .uMin64 | .uMax64 | .u128Add | .u128Sub => cuTaken != 0 && cuAlt != 0
  | .constUdiv64 | .constUdiv32 => arg1 != 0
  | _ => true

section
variable {ver : Version} {n pc : Nat} {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}

theorem constOk_of (hk : inRegs k = true) (hc : constsOk k ct ca r2 a0 a1 = true) : RegMacro.constOk k a0 a1 = true := by
  cases k <;> first
    | rfl
    | exact absurd hk Bool.false_ne_true
    | exact hc
    | (simp only [constsOk, RegMacro.constOk, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢; omega)

/-- `macroB` holds of an admissible one. -/
theorem macroB_total (hk : inRegs k = true) (hw : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).operandOk ver n pc = true)
    (hc : constsOk k ct ca r2 a0 a1 = true) : macroB (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = true := by
  have h1 : macroOperandOk k ct ca r0 r1 r2 r3 a0 = true := by
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact hw.1.1
  unfold macroB
  rw [h1, constOk_of hk hc]; rfl

/-- **Every register macro with admissible operands is a slot the simulation covers.** -/
theorem slotB_macro_total {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} (hk : inRegs k = true)
    (hw : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).operandOk ver n pc = true) (hc : constsOk k ct ca r2 a0 a1 = true) :
    slotB fast F xmm pc (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = true := macroB_total hk hw hc

theorem slotOk_macro_total {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} (hk : inRegs k = true)
    (hw : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).operandOk ver n pc = true) (hc : constsOk k ct ca r2 a0 a1 = true) :
    SlotOk fast F xmm pc (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) := slotB_sound hw (slotB_macro_total hk hw hc)

/-- **Every register macro with admissible operands is a slot of the copy**, if it does not cost more than it spans. -/
theorem nativeB_macro_total (hk : inRegs k = true) (hw : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).operandOk ver n pc = true)
    (hc : constsOk k ct ca r2 a0 a1 = true) (hs : max (decodeMacroCu ct) (decodeMacroCu ca) ≤ macroSpan sp) :
    nativeB (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = true := by
  show (macroB _ && decide (_ ≤ _)) = true
  rw [macroB_total hk hw hc, Bool.true_and, decide_eq_true_eq]; exact hs

theorem nativeSlot_macro_total (hk : inRegs k = true) (hw : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).operandOk ver n pc = true)
    (hc : constsOk k ct ca r2 a0 a1 = true) (hs : max (decodeMacroCu ct) (decodeMacroCu ca) ≤ macroSpan sp) :
    X64Native.NativeSlot (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) := nativeB_sound hw (nativeB_macro_total hk hw hc hs)

end

/-! ## Blocks -/

/-- The operations of a block without calls that the copy covers: instructions that go on to the next slot or branch, `nop`s of price one,
    moves of the frame pointer, fused comparisons and register macros, all with admissible constants. -/
def copyable : IrOpView → Bool
  | .empty | .callImm _ | .callSyscall _ | .callReg _ => false
  | .nop c => decide (c.toNat ≤ 1)
  | .macroOp k sp ct ca _ _ r2 _ a0 a1 => inRegs k && (constsOk k ct ca r2 a0 a1 && decide (max (decodeMacroCu ct) (decodeMacroCu ca) ≤ macroSpan sp))
  | _ => true

theorem nativeB_total {ver : Version} {n pc : Nat} {op : IrOpView} (hw : op.operandOk ver n pc = true) (h : copyable op = true) : nativeB op = true := by
  cases op with
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
    simp only [copyable, Bool.and_eq_true, decide_eq_true_eq] at h
    exact nativeB_macro_total h.1 hw h.2.1 h.2.2
  | alu64Imm op d imm =>
    simp only [IrOpView.operandOk, Bool.or_eq_true, Bool.and_eq_true] at hw
    show (_ || _) = true
    rw [Bool.or_eq_true, Bool.and_eq_true]
    exact hw.imp id fun h => ⟨h.1.2, h.1.1⟩
  | _ => first | exact h | rfl | cases h

/-- **An underfunded entry into a block of such operations is covered**, paired window accesses with their tails (`PairAt`) included. `pool` asks the slots behind a macro to be the ones it was fused from,
    and only where the emitter has the shared stepper run them (`coldTakes`). -/
theorem coldOk_total {ir : PackedIrProg} {plan : MachPlan} {i : Nat} (wf : OperandWf ir) (hn : plan.blocks[i]!.endPc.toNat ≤ ir.numSlots)
    (lands : Strides ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat)
    (ops : ∀ q, Strides ir plan.blocks[i]!.startPc.toNat q → q < plan.blocks[i]!.endPc.toNat →
      copyable (ir.getSlot q) = true ∨ ∃ i t, PairAt ir q i t)
    (pool : coldTakes ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat = true →
      ∀ q, plan.blocks[i]!.startPc.toNat ≤ q → q < plan.blocks[i]!.endPc.toNat → ColdSlot ir q) : ColdOk ir plan i := by
  cases h : coldTakes ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat with
  | true => exact .inr (.inl ⟨pool h, h⟩)
  | false => exact .inr (.inr ⟨h, lands, fun q hq hlt => (ops q hq hlt).imp (fun h => nativeB_sound (wf q (by omega)) (nativeB_total (wf q (by omega)) h)) id⟩)

#trjitt_verify_axioms slotB_macro_total
#trjitt_verify_axioms slotOk_macro_total
#trjitt_verify_axioms nativeB_macro_total
#trjitt_verify_axioms nativeSlot_macro_total
#trjitt_verify_axioms coldOk_total

end Trjitt.Backend.X64MacroTotal
