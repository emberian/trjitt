-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatMacroRules5

/-! # The comparison of 32 bytes -/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.Ir.IrOpView
variable {p : PackedIrProg} {fl : ProgFlags} {m : UInt16} {live : ByteArray} {pc : Nat}

theorem fact_span {d : UInt16} : d.toNat + 32 ≤ (d.toNat + 32).toUInt32.toNat := by
  have := d.toNat_lt
  rw [show (d.toNat + 32).toUInt32.toNat = (d.toNat + 32) % 2 ^ 32 from rfl, Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _

theorem hit_key {wA wB : UInt8} {bA bB tA0 tB0 tA1 tB1 tA2 tB2 tA3 tB3 xA0 xB0 xA1 xB1 xA2 xB2 xA3 xB3 a1 c1 a2 c2 a3 c3 : Reg} {oA0 oB0 oA1 oB1 oA2 oB2 oA3 oB3 o : Int16}
    {dA0 dB0 dA1 dB1 dA2 dB2 dA3 dB3 : UInt16} {c : JmpCond} (hn : pc + 16 ≤ p.numSlots) (hi : noInteriorLeaders p pc 15 = true) (hw : NoWindow p)
    (s0 : p.getSlot pc = .fastWinLoad wA .b8 tA0 bA oA0 dA0)
    (s1 : p.getSlot (pc + 1) = .fastWinLoad wB .b8 tB0 bB oB0 dB0)
    (s2 : p.getSlot (pc + 2) = .alu64Reg .xor xA0 xB0)
    (s3 : p.getSlot (pc + 3) = .fastWinLoad wA .b8 tA1 bA oA1 dA1)
    (s4 : p.getSlot (pc + 4) = .fastWinLoad wB .b8 tB1 bB oB1 dB1)
    (s5 : p.getSlot (pc + 5) = .alu64Reg .xor xA1 xB1)
    (s6 : p.getSlot (pc + 6) = .alu64Reg .or a1 c1)
    (s7 : p.getSlot (pc + 7) = .fastWinLoad wA .b8 tA2 bA oA2 dA2)
    (s8 : p.getSlot (pc + 8) = .fastWinLoad wB .b8 tB2 bB oB2 dB2)
    (s9 : p.getSlot (pc + 9) = .alu64Reg .xor xA2 xB2)
    (s10 : p.getSlot (pc + 10) = .alu64Reg .or a2 c2)
    (s11 : p.getSlot (pc + 11) = .fastWinLoad wA .b8 tA3 bA oA3 dA3)
    (s12 : p.getSlot (pc + 12) = .fastWinLoad wB .b8 tB3 bB oB3 dB3)
    (s13 : p.getSlot (pc + 13) = .alu64Reg .xor xA3 xB3)
    (s14 : p.getSlot (pc + 14) = .alu64Reg .or a3 c3)
    (s15 : p.getSlot (pc + 15) = .jcc64Imm c a3 o 0)
    (w1 : wA.toNat < 2) (w2 : wB.toNat < 2) (w3 : wA ≠ wB) (hc : c = .eq ∨ c = .ne)
    (or : BothOrders tA0 tB0 xA0 xB0 ∧ BothOrders tA1 tB1 xA1 xB1 ∧ BothOrders xA0 xA1 a1 c1 ∧ BothOrders tA2 tB2 xA2 xB2 ∧ BothOrders a1 xA2 a2 c2 ∧
      BothOrders tA3 tB3 xA3 xB3 ∧ BothOrders a2 xA3 a3 c3)
    (ofA : oA1.toInt = oA0.toInt + 8 ∧ oA2.toInt = oA0.toInt + 16 ∧ oA3.toInt = oA0.toInt + 24)
    (ofB : oB1.toInt = oB0.toInt + 8 ∧ oB2.toInt = oB0.toInt + 16 ∧ oB3.toInt = oB0.toInt + 24)
    (ds : dA1.toNat = dA0.toNat + 8 ∧ dA2.toNat = dA0.toNat + 16 ∧ dA3.toNat = dA0.toNat + 24 ∧ dB1.toNat = dB0.toNat + 8 ∧ dB2.toNat = dB0.toNat + 16 ∧ dB3.toNat = dB0.toNat + 24)
    (bs : bA.toNat < 11 ∧ bB.toNat < 11) (ts : tA0.toNat < 10 ∧ tB0.toNat < 10 ∧ tA1.toNat < 10 ∧ tB1.toNat < 10 ∧ tA2.toNat < 10 ∧ tB2.toNat < 10 ∧ tA3.toNat < 10 ∧ tB3.toNat < 10)
    (ne : (tA0 ≠ bA ∧ tA0 ≠ bB) ∧ (tB0 ≠ bA ∧ tB0 ≠ bB ∧ tB0 ≠ tA0) ∧ (tA1 ≠ bA ∧ tA1 ≠ bB ∧ tA1 ≠ xA0) ∧ (tB1 ≠ bA ∧ tB1 ≠ bB ∧ tB1 ≠ xA0 ∧ tB1 ≠ tA1) ∧ (tA2 ≠ bA ∧ tA2 ≠ bB ∧ tA2 ≠ a1) ∧ (tB2 ≠ bA ∧ tB2 ≠ bB ∧ tB2 ≠ a1 ∧ tB2 ≠ tA2) ∧ (tA3 ≠ bA ∧ tA3 ≠ bB ∧ tA3 ≠ a2) ∧ (tB3 ≠ bA ∧ tB3 ≠ bB ∧ tB3 ≠ a2 ∧ tB3 ≠ tA3))
    (k1 : isRegDeadAt live p.numSlots ((pc : Int) + 16 + o.toInt).toNat tA0 = true ∧ isRegDeadAt live p.numSlots ((pc : Int) + 16 + o.toInt).toNat tB0 = true ∧ isRegDeadAt live p.numSlots ((pc : Int) + 16 + o.toInt).toNat tA1 = true ∧ isRegDeadAt live p.numSlots ((pc : Int) + 16 + o.toInt).toNat tB1 = true ∧ isRegDeadAt live p.numSlots ((pc : Int) + 16 + o.toInt).toNat tA2 = true ∧ isRegDeadAt live p.numSlots ((pc : Int) + 16 + o.toInt).toNat tB2 = true ∧ isRegDeadAt live p.numSlots ((pc : Int) + 16 + o.toInt).toNat tA3 = true ∧ isRegDeadAt live p.numSlots ((pc : Int) + 16 + o.toInt).toNat tB3 = true)
    (k2 : isRegDeadAt live p.numSlots (pc + 16) tA0 = true ∧ isRegDeadAt live p.numSlots (pc + 16) tB0 = true ∧ isRegDeadAt live p.numSlots (pc + 16) tA1 = true ∧ isRegDeadAt live p.numSlots (pc + 16) tB1 = true ∧ isRegDeadAt live p.numSlots (pc + 16) tA2 = true ∧ isRegDeadAt live p.numSlots (pc + 16) tB2 = true ∧ isRegDeadAt live p.numSlots (pc + 16) tA3 = true ∧ isRegDeadAt live p.numSlots (pc + 16) tB3 = true) :
    Hit (matchPubkeyEqBranch p fl m live pc (winSpecAt p pc) rfl) (.macroOp .pubkeyEqBranch 16 0 0 wA wB (if c == .ne then 1 else 0) 0
      (dA0.toUInt32 ||| (dB0.toUInt32 <<< 16)) o.toUInt16.toUInt32) 16 false := by
  obtain ⟨x, hx⟩ := view_span (base := bA) (off := oA0) (d := dA0) (n := 32) (wr := false) (spec_empty (pc := pc) hw (by omega) wA)
  obtain ⟨y, hy⟩ := view_span (base := bB) (off := oB0) (d := dB0) (n := 32) (wr := false) (spec_empty (pc := pc) hw (by omega) wB)
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := ne
  unfold matchPubkeyEqBranch
  repeat (first | (refine Hit.view (view_load (by assumption)) ?_) | (refine Hit.view (view_reg (by assumption)) ?_) | (refine Hit.view (view_zero (by assumption)) ?_) |
    (refine Hit.guard hn ?_) | (refine Hit.guard hi ?_) | whnf_hit)
  refine Hit.guard ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
  refine Hit.guard ⟨w1, w2, hc⟩ ?_
  refine Hit.guard ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_
  refine Hit.guard or ?_
  refine Hit.guard rfl ?_
  refine Hit.guard ofA ?_
  refine Hit.guard ofB ?_
  refine Hit.guard ds ?_
  refine Hit.guard bs ?_
  refine Hit.guard ts ?_
  refine Hit.guard ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ ?_
  refine Hit.guard w3 ?_
  refine Hit.view hx ?_
  refine Hit.view hy ?_
  refine Hit.guard ⟨rfl, fact_off _ _, fact_span⟩ ?_
  refine Hit.guard ⟨rfl, fact_off _ _, fact_span⟩ ?_
  refine Hit.guard ⟨k1, k2⟩ ?_
  exact ⟨_, rfl, rfl, rfl, rfl⟩

end Trjitt.Ir.FlatOptimizer
