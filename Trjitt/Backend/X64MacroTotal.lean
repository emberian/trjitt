import Trjitt.Backend.X64CoverCheck
import Trjitt.Backend.X64ReplaySound

/-!
# The check accepts every register macro

`slotB_macro_total`: a macro that computes in registers passes the check of a funded slot whenever its operands are admissible, with any
register, `r10` included, as a source. `nativeB_macro_total` is the same for the copy an underfunded guest runs. `coldOk_total` puts the
slots of a block together, and `coldOk_of_targetIrWf` asks nothing of them.
-/

namespace Trjitt.Backend.X64MacroTotal

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Backend Trjitt.Backend.TargetCfgSim Trjitt.Backend.MachPlanSliceProofs
open Trjitt.Backend.X64ProgramSim Trjitt.Backend.X64ColdBroke Trjitt.Backend.X64CoverCheck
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

/-- **Every register macro with admissible operands is a slot of the copy**, if it does not cost more than it spans. -/
theorem nativeB_macro_total (hk : inRegs k = true) (hw : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).operandOk ver n pc = true)
    (hs : max (decodeMacroCu ct) (decodeMacroCu ca) ≤ macroSpan sp) :
    nativeB (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) = true := by
  show (macroB _ && decide (_ ≤ _)) = true
  rw [macroB_total hk hw, Bool.true_and, decide_eq_true_eq]; exact hs

theorem nativeSlot_macro_total (hk : inRegs k = true) (hw : (IrOpView.macroOp k sp ct ca r0 r1 r2 r3 a0 a1).operandOk ver n pc = true)
    (hs : max (decodeMacroCu ct) (decodeMacroCu ca) ≤ macroSpan sp) :
    X64Native.NativeSlot (.macroOp k sp ct ca r0 r1 r2 r3 a0 a1) := nativeB_sound hw (nativeB_macro_total hk hw hs)

end

/-! ## Blocks -/

/-- The operations the copy covers: every instruction, `nop`s of price one, moves of the frame pointer, fused comparisons, register macros
    that cost no more than they span, calls, syscalls, `exit` and the empty slot. -/
def copyable : IrOpView → Bool
  | .nop c => decide (c.toNat ≤ 1)
  | .macroOp k sp ct ca .. => inRegs k && decide (max (decodeMacroCu ct) (decodeMacroCu ca) ≤ macroSpan sp)
  | _ => true

theorem nativeB_total {ver : Version} {n pc : Nat} {op : IrOpView} (hw : op.operandOk ver n pc = true) (h : copyable op = true) : nativeB op = true ∨ closesB op = true := by
  cases op with
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
    simp only [copyable, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .inl (nativeB_macro_total h.1 hw h.2)
  | alu64Imm op d imm =>
    simp only [IrOpView.operandOk, Bool.or_eq_true, Bool.and_eq_true] at hw
    refine .inl ?_
    show (_ || _) = true
    rw [Bool.or_eq_true, Bool.and_eq_true]
    exact hw.imp id fun h => ⟨h.1.2, h.1.1⟩
  | _ => first | exact .inl h | exact .inl rfl | exact .inr rfl

theorem copyable_inTurn {op : IrOpView} (h : copyable op = true) : inTurn op = true := by
  cases op with
  | macroOp k => simp only [copyable, Bool.and_eq_true] at h; cases k <;> first | rfl | exact absurd h.1 Bool.false_ne_true
  | _ => rfl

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

/-- **An underfunded entry into a block of such operations is covered**, paired window accesses with their tails (`PairAt`) and comparisons of two
    keys included. -/
theorem coldOk_total {ir : PackedIrProg} {plan : MachPlan} {i : Nat} (hw : TargetIrWf ir) (hn : plan.blocks[i]!.endPc.toNat ≤ ir.numSlots)
    (lands : Strides ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat)
    (ops : ∀ q, Strides ir plan.blocks[i]!.startPc.toNat q → q < plan.blocks[i]!.endPc.toNat →
      copyable (ir.getSlot q) = true ∨ (∃ i t, PairAt ir q i t) ∨ (ir.getSlot q).isKey = true) : ColdOk ir plan i := by
  have wf := hw.operands
  cases h : runTakes ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat plan.blocks[i]!.blockMaxCu.toNat with
  | true =>
    refine .inr (.inl ⟨replays_sound hw.toPackedIrWf wf hn lands (fun q h1 h2 => (ops q h1 h2).imp copyable_inTurn (.imp_right fun hk => ?_)) (runTakes_yes h).1, h⟩)
    exact key_seen hw (by omega) hk
  | false => exact .inr (.inr ⟨h, lands, fun q hq hlt => by
    rcases ops q hq hlt with h | h
    · exact (nativeB_total (wf q (by omega)) h).imp (nativeB_sound (wf q (by omega))) fun h => .inl (closesB_sound h)
    · exact .inr (.inr h)⟩)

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

/-- **Every block has its underfunded entry covered**, in a well-formed program whose block bounds are operations. -/
theorem coldOk_of_targetIrWf {ir : PackedIrProg} {plan : MachPlan} {i : Nat} (wf : TargetIrWf ir) (hn : plan.blocks[i]!.endPc.toNat ≤ ir.numSlots)
    (lands : Strides ir plan.blocks[i]!.startPc.toNat plan.blocks[i]!.endPc.toNat) : ColdOk ir plan i := by
  refine coldOk_total wf hn lands fun q hq hlt => ?_
  have hqn : q < ir.numSlots := by omega
  have hw := wf.operands q hqn
  have hf := wf.fits q hqn
  generalize hs : ir.getSlot q = op at hw hf
  cases op with
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 =>
    have price : max (decodeMacroCu ct) (decodeMacroCu ca) ≤ macroSpan sp := of_decide_eq_true hf
    by_cases hp : k = .winLoadPair64 ∨ k = .winStorePair64
    · exact .inr (.inl (pairAt_of_tails wf hqn hs hp))
    by_cases hk : k = .pubkeyEqBranch
    · subst hk; exact .inr (.inr rfl)
    · refine .inl (Bool.and_eq_true_iff.mpr ⟨?_, decide_eq_true price⟩)
      cases k <;> first | rfl | exact absurd (.inl rfl) hp | exact absurd (.inr rfl) hp | exact absurd rfl hk
  | nop c => exact .inl hw
  | _ => exact .inl rfl

#trjitt_verify_axioms slotB_macro_total
#trjitt_verify_axioms slotOk_macro_total
#trjitt_verify_axioms nativeB_macro_total
#trjitt_verify_axioms nativeSlot_macro_total
#trjitt_verify_axioms coldOk_total
#trjitt_verify_axioms coldOk_of_targetIrWf

end Trjitt.Backend.X64MacroTotal
