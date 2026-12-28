import Trjitt.Backend.Arm64CoverCheck
import Trjitt.Backend.X64MacroTotal
import Trjitt.Emit.ConstDivTotal

/-!
# Every register macro is a slot of the ARM64 simulation

`macroSlot` asks that a constant division has a multiplier. Every divisor other than zero has one (`chooseUdiv64Magic_isSome`), so
`slotB_macro_total` leaves no condition but admissible operands, which `TargetIrWf` gives.
-/

namespace Trjitt.Backend.Arm64CoverCheck
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Emit.ConstDiv (chooseUdiv64Magic_isSome chooseUdiv32Magic_isSome)
open Trjitt.Backend.X64MacroTotal (inRegs)
open Trjitt.Backend.Arm64OpSimMacro (macroSlot condSlot wideSlot)

set_option autoImplicit false

/-- **Every register macro with admissible operands is a slot the simulation covers.** -/
theorem slotB_macro_total {ver : Version} {n pc F : Nat} {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32} (hk : inRegs k = true)
    (hw : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).operandOk ver n pc = true) : slotB F (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = true := by
  have key : (macroSlot (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) || condSlot (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) ||
      wideSlot (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1)) = true := by
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw
    obtain ⟨⟨h1, -⟩, h2⟩ := hw
    cases k <;> first
      | exact absurd hk Bool.false_ne_true
      | rfl
      | skip
    all_goals simp only [macroSlot, condSlot, wideSlot, macroArgsOk, macroOperandOk, rregOk, Bool.or_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    case constUdiv64 => exact chooseUdiv64Magic_isSome (Trjitt.Backend.X64SymRun.divisor64_ne (bne_iff_ne.mp h2))
    case constUdiv32 => exact chooseUdiv32Magic_isSome (bne_iff_ne.mp h2)
    all_goals first
      | exact h2
      | exact h1.2
  simp only [Bool.or_eq_true] at key
  unfold slotB
  rcases key with (h | h) | h <;> simp [h]

#trjitt_verify_axioms slotB_macro_total

end Trjitt.Backend.Arm64CoverCheck
