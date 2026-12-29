-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroFire

/-! # Pairs of window accesses, a comparison of 32 bytes, and flags with their branch -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.Ir.IrOpView
variable {p : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {pc : Nat}

/-- No operation sets a window up. -/
def NoWindow (p : PackedIrProg) : Prop := ∀ q < p.numSlots, ∀ ws wr b o n, p.getSlot q ≠ .checkedWindow ws wr b o n

theorem no_facts (h : NoWindow p) : ∀ q, q ≤ p.numSlots → winScanState p q = ((.empty, .empty), (.empty, .empty))
  | 0, _ => rfl
  | q + 1, hq => by
    show winScanStep p q (winScanState p q) = _
    rw [no_facts h q (by omega)]
    have := h q (by omega)
    unfold winScanStep
    generalize p.getSlot q = op at this
    cases op <;> first | rfl | exact absurd rfl (this _ _ _ _ _)

theorem spec_empty (h : NoWindow p) (hq : pc ≤ p.numSlots) (ws : UInt8) : winPairGet (winSpecAt p pc) ws = .empty := by
  unfold winSpecAt; rw [no_facts h pc hq]; unfold winPairGet; split <;> rfl

theorem fact_off (off : Int16) (d : UInt16) : (Int32.ofInt (off.toInt - d.toNat)).toInt + (d.toNat : Int) = off.toInt := by
  have h1 := off.toInt_lt; have h2 := off.le_toInt; have h3 := d.toNat_lt
  rw [Int32.toInt_ofInt_of_le (by omega) (by omega)]; omega

theorem view_span {e : WinExpect} {base : Reg} {off : Int16} {d : UInt16} {n : Nat} {wr : Bool} (h : e = .empty) :
    ∃ x, spanFact e base off d n wr = some ⟨⟨base, Int32.ofInt (off.toInt - d.toNat), (d.toNat + n).toUInt32, wr⟩, x⟩ := by subst h; exact ⟨_, rfl⟩

theorem hit_loads {ws : UInt8} {a b base : Reg} {o1 o2 : Int16} {d1 d2 : UInt16} (hn : pc + 2 ≤ p.numSlots) (hi : noInteriorLeaders p pc 1 = true) (hw : NoWindow p)
    (h0 : p.getSlot pc = .fastWinLoad ws .b8 a base o1 d1) (h1 : p.getSlot (pc + 1) = .fastWinLoad ws .b8 b base o2 d2) (r : ws.toNat < 2) (r0 : a.toNat < 10) (r1 : b.toNat < 10)
    (r2 : base.toNat < 11) (n1 : a ≠ base) (n2 : a ≠ b) (e1 : o2.toInt = o1.toInt + 8) (e2 : d2.toNat = d1.toNat + 8) :
    Hit (matchWinLoadPair64 p fl m live pc (winSpecAt p pc) rfl) (.macroOp .winLoadPair64 2 2 2 ws a b 0 d1.toUInt32 0) 2 false := by
  obtain ⟨x, hx⟩ := view_span (base := base) (off := o1) (d := d1) (n := 16) (wr := false) (spec_empty (pc := pc) hw (by omega) ws)
  unfold matchWinLoadPair64
  hits
  refine Hit.view hx ?_
  refine Hit.guard ⟨rfl, fact_off _ _⟩ ?_
  hits

theorem hit_stores {ws : UInt8} {a b base : Reg} {o1 o2 : Int16} {d1 d2 : UInt16} (hn : pc + 2 ≤ p.numSlots) (hi : noInteriorLeaders p pc 1 = true) (hw : NoWindow p)
    (h0 : p.getSlot pc = .fastWinStoreReg ws .b8 base a o1 d1) (h1 : p.getSlot (pc + 1) = .fastWinStoreReg ws .b8 base b o2 d2) (r : ws.toNat < 2) (r0 : a.toNat < 11) (r1 : b.toNat < 11)
    (r2 : base.toNat < 11) (e1 : o2.toInt = o1.toInt + 8) (e2 : d2.toNat = d1.toNat + 8) :
    Hit (matchWinStorePair64 p fl m live pc (winSpecAt p pc) rfl) (.macroOp .winStorePair64 2 2 2 ws a b 0 d1.toUInt32 0) 2 false := by
  obtain ⟨x, hx⟩ := view_span (base := base) (off := o1) (d := d1) (n := 16) (wr := true) (spec_empty (pc := pc) hw (by omega) ws)
  unfold matchWinStorePair64
  hits
  refine Hit.view hx ?_
  refine Hit.guard ⟨rfl, fact_off _ _⟩ ?_
  hits

/-- The same tests for the 64-bit and the 32-bit forms. -/
def flagSrc (w32 isImm : Bool) (a : AluOp) (d s : Reg) (i : Int32) : IrOpView :=
  if w32 then (if isImm then .alu32Imm a d i else .alu32Reg a d s) else (if isImm then .alu64Imm a d i else .alu64Reg a d s)

theorem hit_flags {w32 isImm : Bool} {a : AluOp} {c : JmpCond} {d s : Reg} {o : Int16} {i : Int32} (hn : pc + 2 ≤ p.numSlots) (hi : noInteriorLeaders p pc 1 = true)
    (h0 : p.getSlot pc = flagSrc w32 isImm a d s i) (h1 : p.getSlot (pc + 1) = if w32 then .jcc32Imm c d o 0 else .jcc64Imm c d o 0) (hs : if isImm then s = 0 else i = 0)
    (r : isFlagAluOp a = true) (r0 : d.toNat < 10) (r1 : s.toNat < 11) (nc : c ≠ .set) (k1 : isRegDeadAt live p.numSlots (jumpTargetPc (pc + 1) o) d = true)
    (k2 : isRegDeadAt live p.numSlots (pc + 2) d = true) :
    Hit (matchFusedCmpBranch p fl m live pc) (.fusedCmpBranch w32 isImm a c d s o i 0) 2 false := by
  cases w32 <;> cases isImm <;> simp only [flagSrc, ↓reduceIte, Bool.false_eq_true] at h0 h1 hs <;> subst hs <;> unfold matchFusedCmpBranch <;> hits

end Trjitt.Ir.FlatOptimizer
