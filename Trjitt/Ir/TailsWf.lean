import Trjitt.Ir.OpMeta
import Trjitt.Ir.PackedIr

/-!
# The slots behind a paired access or a pubkey comparison (`Trjitt.Ir.TailsWf`)

`winLoadPair64`, `winStorePair64` and `pubkeyEqBranch` take the base register and the offset of their accesses from the slots behind
them, which still hold the operations they were fused from. `IrOpView.operandOk` looks at one slot and cannot say that those slots
fit. `TailsWf` says it. Without it a native backend is wrong: it finds no window check to emit in front of the accesses.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf

/-! ## 1. The predicate -/

/-- Macros that read the slots behind them. -/
def IrOpView.readsTail : IrOpView → Bool
  | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. | .macroOp .pubkeyEqBranch .. => true
  | _ => false

/-- The word a slot of a pubkey comparison loads: of the second key or not, and which of the four. -/
def pkWord : Nat → Option (Bool × Nat)
  | 0 => some (false, 0) | 1 => some (true, 0) | 3 => some (false, 1) | 4 => some (true, 1)
  | 7 => some (false, 2) | 8 => some (true, 2) | 11 => some (false, 3) | 12 => some (true, 3)
  | _ => none

/-- Slot `k` of a pubkey comparison of the keys at `a + oa` and `b + ob`: a load of its word, or arithmetic. It leaves both pointers alone. -/
def pkSlotOk (a b : Reg) (oa ob : Int) (k : Nat) (op : IrOpView) : Bool :=
  let load (t base : Reg) (off : Int16) : Bool := match pkWord k with
    | some (r, i) => t != a && t != b && base == (if r then b else a) && off.toInt == (if r then ob else oa) + (8 * i : Nat)
    | none => false
  match op with
  | .fastWinLoad _ .b8 t base off _ | .ldx .b8 t base off => load t base off
  | .alu64Reg .xor x _ | .alu64Reg .or x _ => (pkWord k).isNone && decide (k < 15) && x != a && x != b
  | .jcc64Imm .. => k == 15
  | _ => false

/-- The slots behind the operation `op` at `pc` are the ones it was fused from. -/
def TailOk (ir : PackedIrProg) (pc : Nat) : IrOpView → Prop
  | .macroOp .winLoadPair64 sp ct ca ws d1 d2 _ a0 _ => (sp = 2 ∧ ct = 2 ∧ ca = 2) ∧
      ∃ (base : Reg) (off : Int16) (d : UInt16), ir.getSlot (pc + 1) = .fastWinLoad ws .b8 d2 base off d ∧ (d1 ≠ base ∧ d1 ≠ d2) ∧
        -32760 ≤ off.toInt ∧ d.toNat = a0.toNat + 8
  | .macroOp .winStorePair64 sp ct ca ws _ s2 _ a0 _ => (sp = 2 ∧ ct = 2 ∧ ca = 2) ∧
      ∃ (base : Reg) (off : Int16) (d : UInt16), ir.getSlot (pc + 1) = .fastWinStoreReg ws .b8 base s2 off d ∧
        -32760 ≤ off.toInt ∧ d.toNat = a0.toNat + 8
  | .macroOp .pubkeyEqBranch sp ct ca wa wb _ _ _ _ => (sp = 16 ∧ ct = 0 ∧ ca = 0 ∧ wa ≠ wb) ∧
      ∃ (a b tA tB x y tA' : Reg) (oa ob : Int16) (da db : UInt16),
        ir.getSlot (pc + 1) = .fastWinLoad wb .b8 tB b ob db ∧ ir.getSlot (pc + 2) = .alu64Reg .xor x y ∧
        ir.getSlot (pc + 3) = .fastWinLoad wa .b8 tA' a oa da ∧ ((x = tA ∧ y = tB) ∨ (x = tB ∧ y = tA)) ∧ tB ≠ tA ∧
        (tA ≠ a ∧ tA ≠ b ∧ tB ≠ a ∧ tB ≠ b) ∧ -32760 ≤ oa.toInt ∧
        ∀ k, 1 ≤ k → k < 16 → pkSlotOk a b (oa.toInt - 8) ob.toInt k (ir.getSlot (pc + k)) = true
  | _ => True

/-- **Every macro that reads the slots behind it finds the accesses it was fused from.** -/
def TailsWf (ir : PackedIrProg) : Prop := ∀ pc, pc < ir.numSlots → TailOk ir pc (ir.getSlot pc)

/-- The operation caches no window and costs at most one unit a slot. -/
def IrOpView.fits : IrOpView → Bool
  | .checkedWindow .. => false
  | op => decide (op.maxCu ≤ op.slotStride)

/-- **Nothing is fused yet**: no macro reads the slots behind it, and every operation fits its slots. -/
def Fresh (ir : PackedIrProg) : Prop := ∀ pc, pc < ir.numSlots → (ir.getSlot pc).readsTail = false ∧ (ir.getSlot pc).fits = true

theorem TailOk.of_not {ir : PackedIrProg} {pc : Nat} {op : IrOpView} (h : op.readsTail = false) : TailOk ir pc op := by
  cases op with
  | macroOp k => cases k <;> first | trivial | cases h
  | _ => trivial

theorem Fresh.tails {ir : PackedIrProg} (h : Fresh ir) : TailsWf ir := fun pc hpc => .of_not (h pc hpc).1

/-- How far a macro reads. -/
def IrOpView.tailLen : IrOpView → Nat
  | .macroOp .winLoadPair64 .. | .macroOp .winStorePair64 .. => 2
  | .macroOp .pubkeyEqBranch .. => 16
  | _ => 1

/-- It depends on nothing but the slots it reads. -/
theorem TailOk.congr {p q : PackedIrProg} {pc : Nat} {op : IrOpView} (h : TailOk p pc op)
    (e : ∀ k, 1 ≤ k → k < op.tailLen → q.getSlot (pc + k) = p.getSlot (pc + k)) : TailOk q pc op := by
  cases op with
  | macroOp k _ _ _ _ _ _ _ _ _ =>
    cases k with
    | winLoadPair64 | winStorePair64 =>
      unfold TailOk at h ⊢
      rw [e 1 (by decide) (by simp [IrOpView.tailLen])]; exact h
    | pubkeyEqBranch =>
      unfold TailOk at h ⊢
      rw [e 1 (by decide) (by simp [IrOpView.tailLen]), e 2 (by decide) (by simp [IrOpView.tailLen]), e 3 (by decide) (by simp [IrOpView.tailLen])]
      obtain ⟨h0, a, b, tA, tB, x, y, tA', oa, ob, da, db, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      exact ⟨h0, a, b, tA, tB, x, y, tA', oa, ob, da, db, h1, h2, h3, h4, h5, h6, h7, fun k k1 k2 => by rw [e k k1 k2]; exact h8 k k1 k2⟩
    | _ => trivial
  | _ => trivial

end Trjitt.Ir
