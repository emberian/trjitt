-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatWords
import Trjitt.Ir.FlatFlow

/-!
# What the first walks read in a slot

`Shape p q tag`: the tag of slot `q` with where control goes from it, in the words that the walks compute.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

inductive Shape (p : PackedIrProg) (q : Nat) (tag : UInt32) : Prop
  | cond (h : tag = 11 ∨ tag = 12 ∨ tag = 13 ∨ tag = 14) (b : (p.getSlot q).isBlockTerminator = true) (c : (p.getSlot q).isCall = false) (n : p.getSlot q ≠ .empty)
      (f : ∀ t, HasFlowEdge p q t ↔ t = (target q.toUInt32 (p.getSlotRaw q).1).toNat ∨ t = q + 1)
  | jump (h : tag = 10) (b : (p.getSlot q).isBlockTerminator = true) (c : (p.getSlot q).isCall = false) (n : p.getSlot q ≠ .empty)
      (f : ∀ t, HasFlowEdge p q t ↔ t = (target q.toUInt32 (p.getSlotRaw q).1).toNat)
  | call (h : tag = 15) (c : UInt32) (o : p.getSlot q = .callImm c) (e : (p.getSlotRaw q).2.toUInt32 = c)
  | sys (h : tag = 16) (c : UInt32) (o : p.getSlot q = .callSyscall c)
  | reg (h : tag = 17) (r : Reg) (o : p.getSlot q = .callReg r)
  | exit (h : tag = 18) (o : p.getSlot q = .exit)
  | wide (h : tag = 6) (d : Reg) (v : UInt64) (o : p.getSlot q = .lddw d v)
  | step (h : tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 ∨ tag = 7 ∨ tag = 8 ∨ tag = 9 ∨ tag = 19) (b : (p.getSlot q).isBlockTerminator = false) (c : (p.getSlot q).isCall = false)
      (n : p.getSlot q ≠ .empty) (w : ∀ d v, p.getSlot q ≠ .lddw d v) (f : ∀ t, HasFlowEdge p q t ↔ t = q + 1)
  | empty (h : tag = 0) (o : p.getSlot q = .empty)
  | other (h : 19 < tag.toNat)

theorem target_nat {q : Nat} (hq : q < 2 ^ 27) (lo : UInt64) : (target q.toUInt32 lo).toNat = jumpTargetPc q (Int16.ofUInt16 (IrOpView.half2 lo)) := by
  have h := SlabCursor.jumpU32_eq (pc := q.toUInt32) (by rw [nat_u32 (by omega)]; exact hq) (Int16.ofUInt16 (IrOpView.half2 lo))
  rw [nat_u32 (by omega)] at h; exact h

theorem shape {p : PackedIrProg} {q : Nat} (hq : q < 2 ^ 27) (h : PlainAt p q) : Shape p q (tagOf (p.getSlotRaw q).1) := by
  have ht := h.tag; have hc := h.code
  have tg : ∀ off : Int16, IrOpView.half2 (p.getSlotRaw q).1 = off.toUInt16 → jumpTargetPc q off = (target q.toUInt32 (p.getSlotRaw q).1).toNat := fun off e => by
    rw [target_nat hq, e]
  rw [ht]
  have hop : ∃ op, p.getSlot q = op := ⟨_, rfl⟩
  obtain ⟨op, hop⟩ := hop
  rw [hop] at hc ⊢
  cases op with
  | empty => exact .empty rfl hop
  | lddw d v => exact .wide rfl d v hop
  | ja off =>
    have e := tg off (by rw [← hc]; exact IrOpView.half2_packLo ..)
    exact .jump rfl (by rw [hop]; rfl) (by rw [hop]; rfl) (by rw [hop]; exact nofun) fun t => by unfold HasFlowEdge; rw [hop, ← e]
  | jcc64Imm c d off i =>
    have e := tg off (by rw [← hc]; exact IrOpView.half2_packLo ..)
    exact .cond (by simp only [tagNo]; decide) (by rw [hop]; rfl) (by rw [hop]; rfl) (by rw [hop]; exact nofun) fun t => by unfold HasFlowEdge; rw [hop, ← e]
  | jcc64Reg c d s off =>
    have e := tg off (by rw [← hc]; exact IrOpView.half2_packLo ..)
    exact .cond (by simp only [tagNo]; decide) (by rw [hop]; rfl) (by rw [hop]; rfl) (by rw [hop]; exact nofun) fun t => by unfold HasFlowEdge; rw [hop, ← e]
  | jcc32Imm c d off i =>
    have e := tg off (by rw [← hc]; exact IrOpView.half2_packLo ..)
    exact .cond (by simp only [tagNo]; decide) (by rw [hop]; rfl) (by rw [hop]; rfl) (by rw [hop]; exact nofun) fun t => by unfold HasFlowEdge; rw [hop, ← e]
  | jcc32Reg c d s off =>
    have e := tg off (by rw [← hc]; exact IrOpView.half2_packLo ..)
    exact .cond (by simp only [tagNo]; decide) (by rw [hop]; rfl) (by rw [hop]; rfl) (by rw [hop]; exact nofun) fun t => by unfold HasFlowEdge; rw [hop, ← e]
  | callImm c => exact .call rfl c hop (by rw [← hc]; exact IrOpView.word0_packHi ..)
  | callSyscall c => exact .sys rfl c hop
  | callReg r => exact .reg rfl r hop
  | exit => exact .exit rfl hop
  | alu64Imm | alu64Reg | alu32Imm | alu32Reg | endian | ldx | stx | stImm | nop =>
    exact .step (by simp only [tagNo]; decide) (by rw [hop]; rfl) (by rw [hop]; rfl) (by rw [hop]; exact nofun) (fun d v => by rw [hop]; exact nofun) fun t => by unfold HasFlowEdge; rw [hop]; rfl
  | _ => exact .other (by simp only [tagNo]; decide)

/-- The text's call at slot `q`. -/
theorem textCall_eq (p : PackedIrProg) {q : UInt32} (hq : q.toNat < 2 ^ 27) : textCall p.rawText q = rawTextIsCallOpcode p q.toNat := by
  unfold textCall rawTextIsCallOpcode
  have e : (ShiftLeft.shiftLeft q (3 : UInt32)).toNat = 8 * q.toNat := shl3 (by omega)
  rw [r8_eq, e]; dsimp only; split
  · rfl
  · rfl

theorem tag_zero {p : PackedIrProg} {q : Nat} (h : PlainAt p q) : tagOf (p.getSlotRaw q).1 = 0 ↔ p.getSlot q = .empty := by
  rw [h.tag]; generalize p.getSlot q = op
  cases op <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨fun k => absurd k (by simp only [tagNo]; decide), nofun⟩

end Trjitt.Ir.FlatOptimizer
