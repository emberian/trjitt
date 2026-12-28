import Trjitt.Backend.X64CoverCheck
import Trjitt.Backend.X64ReplaySound

/-!
# The check accepts every register macro

`slotB_macro_total`: a macro that computes in registers passes the check of a funded slot whenever its operands are admissible, with any
register, `r10` included, as a source.
-/

namespace Trjitt.Backend.X64MacroTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64CoverCheck
open Trjitt.Backend.X64ColdMacro (ColdSlot PairAt inTurn replays_sound)

/-- The macros that compute in registers. -/
def inRegs : MacroKind → Bool
  | .winLoadPair64 | .winStorePair64 | .pubkeyEqBranch => false
  | _ => true

section
variable {ver : Version} {n pc : Nat} {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}

theorem constOk_of (hk : inRegs k = true) (hw : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).operandOk ver n pc = true) :
    RegMacro.constOk k a0 a1 = true := by
  have hc := (Bool.and_eq_true_iff.mp hw).2
  cases k <;> first
    | rfl
    | exact absurd hk Bool.false_ne_true
    | exact hc
    | (simp only [macroArgsOk, RegMacro.constOk, Bool.and_eq_true, decide_eq_true_eq] at hc ⊢; omega)

/-- `macroB` holds of an admissible one. -/
theorem macroB_total (hk : inRegs k = true) (hw : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).operandOk ver n pc = true)
    : macroB (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = true := by
  have h1 : macroOperandOk k ct ca r0 r1 r2 r3 a0 = true := by
    simp only [IrOpView.operandOk, Bool.and_eq_true] at hw; exact hw.1.1
  unfold macroB
  rw [h1, constOk_of hk hw]; rfl

/-- **Every register macro with admissible operands is a slot the simulation covers.** -/
theorem slotB_macro_total {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} (hk : inRegs k = true)
    (hw : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).operandOk ver n pc = true) :
    slotB fast F xmm pc (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = true := macroB_total hk hw

theorem slotOk_macro_total {fast : Bool} {F : Nat} {xmm : X64Xmm.Plan} (hk : inRegs k = true)
    (hw : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).operandOk ver n pc = true) :
    SlotOk fast F xmm pc (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) := slotB_sound hw (slotB_macro_total hk hw)

end

/-! ## Blocks -/

/-- The stepper goes over every slot of a comparison of two keys. -/
theorem key_seen {ir : PackedIrProg} (wf : TargetIrWf ir) {pc : Nat} (hpc : pc < ir.numSlots) (hk : (ir.getSlot pc).isKey = true) :
    ∀ q, pc ≤ q → q < pc + (ir.getSlot pc).slotStride → ColdSlot ir q := by
  have T := wf.tails _ hpc
  generalize hop : ir.getSlot pc = op at T hk ⊢
  cases op with
  | macroOp k sp ct ca ws ws' r2 r3 a0 a1 =>
    cases k <;> first | (cases hk; done) | skip
    obtain ⟨rfl, rfl, rfl, -⟩ := T.1
    obtain ⟨h1, h2⟩ := X64ColdMacro.pubkey_words wf.toPackedIrWf (X64ColdMacro.windowlessB_of_fits wf) hop T
    intro q hq hlt
    have hlt : q < pc + 16 := hlt
    by_cases e : q = pc
    · obtain ⟨toks, ht⟩ := Option.isSome_iff_exists.mp h1
      rw [e]; exact .inr (.inr ⟨toks, X64ColdMacro.pubkey_sound wf.toPackedIrWf wf.operands wf.noGaps hpc ht⟩)
    · exact .inl (h2 q (by omega) hlt)
  | _ => cases hk

/-- A paired access in front of the accesses it was fused from is those two. -/
theorem pairAt_of_tails {ir : PackedIrProg} (wf : TargetIrWf ir) {q : Nat} (hq : q < ir.numSlots) {k : MacroKind} {sp ct ca r0 r1 r2 r3 : UInt8} {a0 a1 : UInt32}
    (hs : ir.getSlot q = .macroOp k sp ct ca r0 r1 r2 r3 a0 a1) (hk : k = .winLoadPair64 ∨ k = .winStorePair64) : ∃ i t, PairAt ir q i t := by
  have hn := X64ColdMacro.windowlessB_of_fits wf
  have small : ∀ {off : Int16}, -32760 ≤ off.toInt → (Int16.ofInt (off.toInt - 8)).toInt = off.toInt - 8 := fun {off} h => by
    have h1 : off.toInt < 2 ^ 15 := Int16.toInt_lt off
    exact Int16.toInt_ofInt_of_le (by omega) (by omega)
  have ht := wf.tails q hq
  rw [hs] at ht
  refine X64ColdMacro.pairAtB_sound ?_
  unfold X64ColdMacro.pairAtB
  rcases hk with rfl | rfl
  · obtain ⟨⟨rfl, rfl, rfl⟩, base, off, d, h1, ⟨h2, -⟩, h3, -⟩ := ht
    have h : (X64ColdMacro.pairInsns ir q).isSome = true := by
      unfold X64ColdMacro.pairInsns
      rw [hs, h1]
      show Option.isSome (if (r2 == r2 && (r1 != base && (decide _ && _))) = true then _ else none) = true
      rw [ite_eq_left (by rw [hn, decide_eq_true (small h3)]; simp [h2])]; rfl
    rw [h]; rfl
  · obtain ⟨⟨rfl, rfl, rfl⟩, base, off, d, h1, h3, -⟩ := ht
    have h : (X64ColdMacro.storePairInsns ir q).isSome = true := by
      unfold X64ColdMacro.storePairInsns
      rw [hs, h1]
      show Option.isSome (if (r2 == r2 && (decide _ && _)) = true then _ else none) = true
      rw [ite_eq_left (by rw [hn, decide_eq_true (small h3)]; simp)]; rfl
    rw [h, Bool.or_true]

#trjitt_verify_axioms slotB_macro_total
#trjitt_verify_axioms slotOk_macro_total

end Trjitt.Backend.X64MacroTotal
