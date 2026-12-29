import Trjitt.Ir.QuickFrontMacro
import Trjitt.Ir.QuickFrontStep3

/-! # Where a macro begins -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

/-- An operation that has no part in a macro behind its first slot. -/
def Dull (op : IrOpView) : Prop := ∀ o x i, op = .alu64Imm o x i → o ≠ .add ∧ o ≠ .lsh ∧ o ≠ .rsh ∧ o ≠ .arsh ∧ o ≠ .and

theorem tail_ops (ver : Version) (opc : UInt8) : (kindE ver opc = 4 → tagE ver opc = 1 → (aluOpOfU8 (subE ver opc) = .arsh → opc = 0xc7) ∧ (aluOpOfU8 (subE ver opc) = .and → opc = 0x57)) ∧
    (opc = 0xc7 → kindE ver opc = 4 ∧ tagE ver opc = 1 ∧ subE ver opc = 12) ∧ (opc = 0x57 → kindE ver opc = 4 ∧ tagE ver opc = 1 ∧ subE ver opc = 5) := by
  have h : ∀ ver : Version, ((List.finRange 256).all fun k => let opc := k.val.toUInt8
      decide (kindE ver opc = 4 → tagE ver opc = 1 → (aluOpOfU8 (subE ver opc) = .arsh → opc = 0xc7) ∧ (aluOpOfU8 (subE ver opc) = .and → opc = 0x57)) &&
      decide (opc = 0xc7 → kindE ver opc = 4 ∧ tagE ver opc = 1 ∧ subE ver opc = 12) && decide (opc = 0x57 → kindE ver opc = 4 ∧ tagE ver opc = 1 ∧ subE ver opc = 5)) = true := by
    intro ver; cases ver <;> decide +kernel
  have h := List.all_eq_true.mp (h ver) ⟨opc.toNat, opc.toNat_lt⟩ (List.mem_finRange _)
  have ht : opc.toNat.toUInt8 = opc := UInt8.toNat_inj.mp (Nat.mod_eq_of_lt opc.toNat_lt)
  simp only [ht, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

section
variable {ver : Version} {T : ByteArray} {n q : Nat}

local notation "opc" => opcT T q
local notation "dst" => (regsT T q &&& 15)
local notation "src" => (regsT T q ▷ 4)

theorem op_kind4' (h0 : opc ≠ 0) (h : kindE ver opc = 4) :
    (tagE ver opc = 1 ∧ op0 ver T n q = .alu64Imm (aluOpOfU8 (subE ver opc)) dst (Int32.ofUInt32 (immT T q))) ∨ (∃ o i, op0 ver T n q = .alu32Imm o dst i) := by
  unfold op0 slot0
  simp only [h, h0, ↓reduceIte, show ¬ (4 : UInt8) < 2 by decide, show ¬ (4 : UInt8) = 2 by decide, show ¬ (4 : UInt8) = 3 by decide, head_d]
  unfold IrOpView.decodeSlot
  rcases (kindOk ver opc).k4 h with ⟨ht, _⟩ | ht
  · simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, ht, word0_u32]; exact .inl ⟨by trivial, by trivial⟩
  · simp only [IrOpView.byte0_packLo, IrOpView.byte1_packLo, IrOpView.byte2_packLo, ht]; exact .inr ⟨_, _, rfl⟩

/-- A slot as the matcher sees it. -/
theorem view (he : opc ≠ 0 → entryOf ver opc ≠ 0) :
    (opc = 0x07 ∧ op0 ver T n q = .alu64Imm .add dst (Int32.ofUInt32 (immT T q))) ∨ (opc = 0x67 ∧ op0 ver T n q = .alu64Imm .lsh dst (Int32.ofUInt32 (immT T q))) ∨
    (opc = 0x77 ∧ op0 ver T n q = .alu64Imm .rsh dst (Int32.ofUInt32 (immT T q))) ∨ (opc = 0xc7 ∧ op0 ver T n q = .alu64Imm .arsh dst (Int32.ofUInt32 (immT T q))) ∨
    (opc = 0x57 ∧ op0 ver T n q = .alu64Imm .and dst (Int32.ofUInt32 (immT T q))) ∨
    ((opc ≠ 0x07 ∧ opc ≠ 0x67 ∧ opc ≠ 0x77 ∧ opc ≠ 0xc7 ∧ opc ≠ 0x57) ∧ Dull (op0 ver T n q)) := by
  have K := kindOk ver opc
  by_cases h7 : opc = 0x07
  · exact .inl ⟨h7, op_imm .add (.inl ⟨h7, rfl⟩)⟩
  by_cases h67 : opc = 0x67
  · exact .inr (.inl ⟨h67, op_imm .lsh (.inr (.inr (.inl ⟨h67, rfl⟩)))⟩)
  by_cases h77 : opc = 0x77
  · exact .inr (.inr (.inl ⟨h77, op_imm .rsh (.inr (.inr (.inr ⟨h77, rfl⟩)))⟩))
  have four : ∀ {o : UInt8} {s : UInt8} (a : AluOp), opc = o → kindE ver opc = 4 ∧ tagE ver opc = 1 ∧ subE ver opc = s → aluOpOfU8 s = a → opc ≠ 0 →
      op0 ver T n q = .alu64Imm a dst (Int32.ofUInt32 (immT T q)) := by
    intro o s a _ hk ha h0
    rcases op_kind4' (n := n) h0 hk.1 with ⟨_, h⟩ | ⟨_, _, h⟩
    · rw [h, hk.2.2, ha]
    · exfalso
      unfold op0 slot0 at h
      simp only [hk.1, h0, ↓reduceIte, show ¬ (4 : UInt8) < 2 by decide, show ¬ (4 : UInt8) = 2 by decide, show ¬ (4 : UInt8) = 3 by decide, head_d] at h
      unfold IrOpView.decodeSlot at h
      simp only [IrOpView.byte0_packLo, hk.2.1] at h
      cases h
  by_cases hc7 : opc = 0xc7
  · exact .inr (.inr (.inr (.inl ⟨hc7, four .arsh hc7 ((tail_ops ver opc).2.1 hc7) rfl (by rw [hc7]; decide)⟩)))
  by_cases h57 : opc = 0x57
  · exact .inr (.inr (.inr (.inr (.inl ⟨h57, four .and h57 ((tail_ops ver opc).2.2 h57) rfl (by rw [h57]; decide)⟩))))
  refine .inr (.inr (.inr (.inr (.inr ⟨⟨h7, h67, h77, hc7, h57⟩, ?_⟩))))
  by_cases h0 : opc = 0
  · have : op0 ver T n q = .empty := by unfold op0 slot0; simp only [h0, ↓reduceIte]; rfl
    rw [this]; intro o x i h; cases h
  have he := he h0
  have hk := UInt8.le_iff_toNat_le.mp K.le16
  have cases17 : ∀ k : UInt8, k ≤ 16 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 :=
    u8_all (by decide +kernel)
  intro o x i h
  rcases cases17 _ K.le16 with k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k
  · unfold op0 at h; rw [slot_load h0 he k] at h; unfold IrOpView.decodeSlot at h; simp only [IrOpView.byte0_packLo] at h; cases h
  · unfold op0 at h; rw [slot_store h0 he k] at h; unfold IrOpView.decodeSlot at h; simp only [IrOpView.byte0_packLo] at h; cases h
  · unfold op0 at h; rw [slot_storeImm h0 he k] at h; unfold IrOpView.decodeSlot at h; simp only [IrOpView.byte0_packLo] at h; cases h
  · rcases op_kind3 (n := n) h0 k with ⟨_, _, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at h <;> cases h
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · rcases op_kind4' (n := n) h0 k with ⟨ht, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h
    rcases K.k4 k with ⟨_, a1, _, a3, a4⟩ | hb
    · exact ⟨a1, a3, a4, fun e => hc7 (((tail_ops ver opc).1 k ht).1 e), fun e => h57 (((tail_ops ver opc).1 k ht).2 e)⟩
    · rw [ht] at hb; exact absurd hb (by decide)
  · rcases op_kind5 (n := n) h0 k with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h <;> cases h
  · rcases op_kind6 (n := n) h0 k with ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ <;> rw [e] at h <;> cases h
  · rcases op_kind7 (n := n) h0 k with ⟨_, e⟩ | e <;> rw [e] at h <;> cases h
  · rw [op_kind8 (K.k8.mp k)] at h; cases h
  · exact absurd (K.k9.mp k) h7
  · obtain ⟨h1, _⟩ := K.k10 k
    rw [op_imm .sub (.inr (.inl ⟨h1, k, rfl⟩))] at h; cases h; exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd (K.k11.mp k) h67
  · exact absurd (K.k12.mp k) h77
  · rw [op_call (K.k13.mp k)] at h; split at h <;> cases h
  · obtain ⟨_, e⟩ := op_wide (ver := ver) (n := n) (K.k14.mp k); rw [e] at h; cases h
  · obtain ⟨_, e⟩ := op_callx (ver := ver) (n := n) (K.k15.mp k); rw [e] at h; cases h
  · obtain ⟨_, e⟩ := op_endian (n := n) h0 k; rw [e] at h; cases h

end
end Trjitt.Ir.QuickFront.Fuse
