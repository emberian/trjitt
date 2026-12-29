-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatFwdArms2

/-!
# One slot of `forward`, whatever stands there
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Fwd

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.IrOpView (packLo packHi)
open Trjitt.Ir.FusedPipeline (CopySlotRel ForwardSlotRel)

section
variable {p : PackedIrProg} {nb : Nat} {C : Ctx} {op : IrOpView} {pc e : UInt32} {c o l k : UInt64} {s F : ByteArray}

theorem _root_.Trjitt.Ir.FlatOptimizer.PlainAt.small {q : Nat} (h : PlainAt p q) : Small (p.getSlot q) := by unfold Small; rw [h.code]; exact h.regs
theorem early_of (h : tagOf op.encodeSlot.1 ≤ 19) : Early op := by
  cases op <;> first | trivial | (exfalso; revert h; simp only [IrOpView.encodeSlot, tag_pack]; decide)

/-- How many slots an operation takes. -/
def span : IrOpView → Nat
  | .lddw .. => 2
  | _ => 1

/-- `Goes`, and behind the second half of an `lddw` nothing is known. -/
def Steps (p : PackedIrProg) (op : IrOpView) (C : Ctx) (i b pc pc' e : UInt32) (c o l k : UInt64) (live : UInt32) (s F X T B : ByteArray) : Prop :=
  ∃ c' o' l' k' live' s' F' T', forward C i b pc e c o l k live s F X T B = forward C i b pc' e c' o' l' k' live' s' F' X T' B ∧ Adv p op pc c o l k live s F T c' o' l' k' live' s' F' T' ∧
    (op = .empty → ∀ vm, Holds p c' o' l' k' F' vm)

theorem Goes.steps {i b pc' live : UInt32} {X T B : ByteArray} (h : Goes p op C i b pc pc' e c o l k live s F X T B) (h0 : op ≠ .empty) : Steps p op C i b pc pc' e c o l k live s F X T B := by
  obtain ⟨_, _, _, _, _, _, _, _, e, a⟩ := h
  exact ⟨_, _, _, _, _, _, _, _, e, a, fun h => absurd h h0⟩

theorem small11 {b0 b1 b2 b3 : UInt8} {a b : UInt16} (hs : Small op) (e : op.encodeSlot.1 = packLo b0 b1 b2 b3 a b) (h0 : b0 ≠ 17) : b2.toUInt32 < 16 ∧ b3.toUInt32 < 16 := hs.regs e h0

theorem step_ok (h : Here p nb C op pc e c o l k s F) (h0 : Early op) (hs : Small op) (hw : ∀ d v, op = .lddw d v → pc + 1 < e) (i b live : UInt32) (X T B : ByteArray) :
    ∃ pc', pc'.toNat = pc.toNat + span op ∧ pc'.toNat ≤ e.toNat ∧ Steps p op C i b pc pc' e c o l k live s F X T B := by
  have hlt := UInt32.lt_iff_toNat_lt.mp h.lt
  have hlow := h.low
  have e1 : (pc + 1).toNat = pc.toNat + 1 := at_add (by show _ + 1 < _; omega)
  have one : span op = 1 → Steps p op C i b pc (pc + 1) e c o l k live s F X T B → ∃ pc', pc'.toNat = pc.toNat + span op ∧ pc'.toNat ≤ e.toNat ∧ Steps p op C i b pc pc' e c o l k live s F X T B :=
    fun hsp g => ⟨pc + 1, by rw [e1, hsp], by rw [e1]; omega, g⟩
  have call : ∀ t : UInt8, tagOf op.encodeSlot.1 = t.toUInt32 → (t = 0 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18) → Steps p op C i b pc (pc + 1) e c o l k live s F X T B := fun t et ht => by
    obtain ⟨_, _, e, a⟩ := arm_call h et ht h0 hs i b live X T B
    exact ⟨_, _, _, _, _, _, _, _, e, a, fun _ => Holds.none⟩
  cases op with
  | empty => exact one rfl (call 0 rfl (.inl rfl))
  | callImm _ => exact one rfl (call 15 (tag_pack _ _ _ _ _ _) (.inr (.inl rfl)))
  | callSyscall _ => exact one rfl (call 16 (tag_pack _ _ _ _ _ _) (.inr (.inr (.inl rfl))))
  | callReg _ => exact one rfl (call 17 (tag_pack _ _ _ _ _ _) (.inr (.inr (.inr (.inl rfl)))))
  | exit => exact one rfl (call 18 (tag_pack _ _ _ _ _ _) (.inr (.inr (.inr (.inr rfl)))))
  | alu64Imm a d imm =>
    obtain ⟨r1, _⟩ := small11 hs rfl (by decide)
    have q : IrOpView.alu64Imm a d imm = .alu64Imm a d.toUInt32.toUInt8 imm.toUInt32.toInt32 := by rw [UInt8.toUInt8_toUInt32]; rfl
    rw [q] at h ⊢
    exact ⟨pc + 1, e1, by rw [e1]; omega, (arm_imm64 r1 h i b live X T B).steps (fun h => by cases h)⟩
  | alu64Reg a d r =>
    obtain ⟨r1, r2⟩ := small11 hs rfl (by decide)
    have q : IrOpView.alu64Reg a d r = .alu64Reg a d.toUInt32.toUInt8 r.toUInt32.toUInt8 := by rw [UInt8.toUInt8_toUInt32, UInt8.toUInt8_toUInt32]
    rw [q] at h ⊢
    exact ⟨pc + 1, e1, by rw [e1]; omega, (arm_reg64 r1 r2 h i b live X T B).steps (fun h => by cases h)⟩
  | alu32Reg a d r =>
    obtain ⟨r1, r2⟩ := small11 hs rfl (by decide)
    have q : IrOpView.alu32Reg a d r = .alu32Reg a d.toUInt32.toUInt8 r.toUInt32.toUInt8 := by rw [UInt8.toUInt8_toUInt32, UInt8.toUInt8_toUInt32]
    rw [q] at h ⊢
    exact ⟨pc + 1, e1, by rw [e1]; omega, (arm_reg32 r1 r2 h i b live X T B).steps (fun h => by cases h)⟩
  | alu32Imm a d imm =>
    obtain ⟨r1, _⟩ := small11 hs rfl (by decide)
    have g := arm_set (t := 3) (b1 := aluOpToU8 a) (D := d.toUInt32) r1 h (by rw [UInt8.toUInt8_toUInt32]; rfl) (.inl rfl) (by rw [UInt8.toUInt8_toUInt32]; rfl) h0 i b live X T B
    exact one rfl (g.steps (fun h => by cases h))
  | endian a d =>
    obtain ⟨r1, _⟩ := small11 hs rfl (by decide)
    have g := arm_set (t := 5) (b1 := endianToU8 a) (D := d.toUInt32) r1 h (by rw [UInt8.toUInt8_toUInt32]; rfl) (.inr (.inl rfl)) (by rw [UInt8.toUInt8_toUInt32]; rfl) h0 i b live X T B
    exact one rfl (g.steps (fun h => by cases h))
  | lddw d v =>
    obtain ⟨r1, _⟩ := small11 hs rfl (by decide)
    have g := arm_set (t := 6) (b1 := 0) (D := d.toUInt32) r1 h (by rw [UInt8.toUInt8_toUInt32]; rfl) (.inr (.inr rfl)) (by rw [UInt8.toUInt8_toUInt32]; rfl) h0 i b live X T B
    have hlt2 := hw d v rfl
    rw [ite_eq_left (by simp [hlt2])] at g
    have e2 : (pc + 2).toNat = pc.toNat + 2 := at_add (by show _ + 2 < _; omega)
    have := UInt32.lt_iff_toNat_lt.mp hlt2
    exact ⟨pc + 2, e2, by omega, g.steps (fun h => by cases h)⟩
  | ldx w d r off =>
    obtain ⟨r1, r2⟩ := small11 hs rfl (by decide)
    have q : IrOpView.ldx w d r off = .ldx w d.toUInt32.toUInt8 r.toUInt32.toUInt8 off.toUInt16.toInt16 := by rw [UInt8.toUInt8_toUInt32, UInt8.toUInt8_toUInt32]; rfl
    rw [q] at h ⊢
    obtain ⟨_, _, _, _, _, _, _, _, e, a⟩ := arm_load r1 r2 h i b live X T B
    exact ⟨pc + 1, e1, by rw [e1]; omega, _, _, _, _, _, _, _, _, e, a, fun h => by cases h⟩
  | stx w d r off =>
    obtain ⟨r1, r2⟩ := small11 hs rfl (by decide)
    have q : IrOpView.stx w d r off = .stx w d.toUInt32.toUInt8 r.toUInt32.toUInt8 off.toUInt16.toInt16 := by rw [UInt8.toUInt8_toUInt32, UInt8.toUInt8_toUInt32]; rfl
    rw [q] at h ⊢
    obtain ⟨_, _, _, _, _, _, _, _, e, a⟩ := arm_stx r1 r2 h i b live X T B
    exact ⟨pc + 1, e1, by rw [e1]; omega, _, _, _, _, _, _, _, _, e, a, fun h => by cases h⟩
  | stImm w d off imm =>
    obtain ⟨r1, _⟩ := small11 hs rfl (by decide)
    have q : IrOpView.stImm w d off imm = .stImm w d.toUInt32.toUInt8 off.toUInt16.toInt16 imm := by rw [UInt8.toUInt8_toUInt32]; rfl
    rw [q] at h ⊢
    obtain ⟨_, _, _, _, _, _, _, _, e, a⟩ := arm_stImm r1 h i b live X T B
    exact ⟨pc + 1, e1, by rw [e1]; omega, _, _, _, _, _, _, _, _, e, a, fun h => by cases h⟩
  | ja off => exact one rfl ((arm_plain (t := 10) h (tag_pack _ _ _ _ _ _) (.inl rfl) trivial h0 hs i b live X T B).steps (fun h => by cases h))
  | nop cu => exact one rfl ((arm_plain (t := 19) h (tag_pack _ _ _ _ _ _) (.inr rfl) trivial h0 hs i b live X T B).steps (fun h => by cases h))
  | jcc64Imm q d off imm =>
    obtain ⟨r1, _⟩ := small11 hs rfl (by decide)
    refine one rfl ((arm_jcc (t := 11) (b1 := jmpCondToU8 q) (D := d.toUInt32) (S := 0) (A := off.toUInt16) r1 (by decide) h (by rw [UInt8.toUInt8_toUInt32]; rfl) (.inl ⟨.inl rfl, rfl⟩) trivial h0 (fun D' S' g1 g2 g3 g4 ev => ?_) i b live X T B).steps (fun h => by cases h))
    rw [ite_eq_left (.inl rfl)] at g3; subst g3
    have hsub := regSub g1
    have := (same_jcc (p := p) (q := q) (off := off) (i := imm) ev).1
    rw [UInt8.toUInt8_toUInt32] at hsub this
    exact ⟨.jcc64Imm q D'.toUInt8 off imm, rfl, .of trivial (small_of rfl (early_small g2) (by decide)) ⟨_, _, _, .jcc64Imm _ _ _ _ _ hsub, .refl _, .refl _, .refl _⟩ this⟩
  | jcc32Imm q d off imm =>
    obtain ⟨r1, _⟩ := small11 hs rfl (by decide)
    refine one rfl ((arm_jcc (t := 13) (b1 := jmpCondToU8 q) (D := d.toUInt32) (S := 0) (A := off.toUInt16) r1 (by decide) h (by rw [UInt8.toUInt8_toUInt32]; rfl) (.inl ⟨.inr rfl, rfl⟩) trivial h0 (fun D' S' g1 g2 g3 g4 ev => ?_) i b live X T B).steps (fun h => by cases h))
    rw [ite_eq_left (.inr rfl)] at g3; subst g3
    have hsub := regSub g1
    have := (same_jcc (p := p) (q := q) (off := off) (i := imm) ev).2.1
    rw [UInt8.toUInt8_toUInt32] at hsub this
    exact ⟨.jcc32Imm q D'.toUInt8 off imm, rfl, .of trivial (small_of rfl (early_small g2) (by decide)) ⟨_, _, _, .jcc32Imm _ _ _ _ _ hsub, .refl _, .refl _, .refl _⟩ this⟩
  | jcc64Reg q d r off =>
    obtain ⟨r1, r2⟩ := small11 hs rfl (by decide)
    refine one rfl ((arm_jcc (t := 12) (b1 := jmpCondToU8 q) (D := d.toUInt32) (S := r.toUInt32) (A := off.toUInt16) r1 r2 h (by rw [UInt8.toUInt8_toUInt32, UInt8.toUInt8_toUInt32]; rfl) (.inr (.inl rfl)) trivial h0 (fun D' S' g1 g2 g3 g4 ev => ?_) i b live X T B).steps (fun h => by cases h))
    rw [ite_eq_right (by decide)] at g3
    have hsub := regSub g1
    have hsub2 := regSub g3
    have := (same_jcc (p := p) (q := q) (off := off) (i := 0) ev).2.2.1
    rw [UInt8.toUInt8_toUInt32] at hsub hsub2
    rw [UInt8.toUInt8_toUInt32, UInt8.toUInt8_toUInt32] at this
    exact ⟨.jcc64Reg q D'.toUInt8 S'.toUInt8 off, rfl, .of trivial (small_of rfl (early_small g2) (early_small g4)) ⟨_, _, _, .jcc64Reg _ _ _ _ _ _ hsub hsub2, .refl _, .refl _, .refl _⟩ this⟩
  | jcc32Reg q d r off =>
    obtain ⟨r1, r2⟩ := small11 hs rfl (by decide)
    refine one rfl ((arm_jcc (t := 14) (b1 := jmpCondToU8 q) (D := d.toUInt32) (S := r.toUInt32) (A := off.toUInt16) r1 r2 h (by rw [UInt8.toUInt8_toUInt32, UInt8.toUInt8_toUInt32]; rfl) (.inr (.inr rfl)) trivial h0 (fun D' S' g1 g2 g3 g4 ev => ?_) i b live X T B).steps (fun h => by cases h))
    rw [ite_eq_right (by decide)] at g3
    have hsub := regSub g1
    have hsub2 := regSub g3
    have := (same_jcc (p := p) (q := q) (off := off) (i := 0) ev).2.2.2
    rw [UInt8.toUInt8_toUInt32] at hsub hsub2
    rw [UInt8.toUInt8_toUInt32, UInt8.toUInt8_toUInt32] at this
    exact ⟨.jcc32Reg q D'.toUInt8 S'.toUInt8 off, rfl, .of trivial (small_of rfl (early_small g2) (early_small g4)) ⟨_, _, _, .jcc32Reg _ _ _ _ _ _ hsub hsub2, .refl _, .refl _, .refl _⟩ this⟩
  | _ => exact h0.elim

end

end Trjitt.Ir.FlatOptimizer.Fwd
