import Trjitt.Ir.QuickFrontTextOdd

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Trjitt.Ir.QuickFront.Text
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor FastFrontend
open Trjitt.Backend.X64Lazy (nibble_ge nibble_lt)

open_private Trjitt.Ir.FastFrontend.branchTo_lt from Trjitt.Ir.FrontWalk

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

/-! ## What the first walk reads -/

section
variable {T : ByteArray} {n pc : UInt32} (h : In T n pc)
include h

theorem _root_.Trjitt.Ir.QuickFront.In.pos : (pc ◁ 3).toNat = 8 * pc.toNat ∧ 8 * pc.toNat + 8 ≤ T.size ∧ pc.toNat < n.toNat := by
  have h1 := UInt32.lt_iff_toNat_lt.mp h.lt
  have h2 := h.small
  have h3 := h.size
  exact ⟨shl3 (by omega), by omega, h1⟩

theorem opcAt_eq : QuickFront.opcAt T pc h = opcT T pc.toNat := by
  have e := (text_at (k := 0) h.lt h.small h.size (by decide)).1
  unfold QuickFront.opcAt opcT
  rw [uget_eq_get!, e]; rfl

theorem regsAt_eq : regsAt T pc h = regsT T pc.toNat := by
  have e := (text_at (k := 1) h.lt h.small h.size (by decide)).1
  unfold regsAt regsT
  rw [uget_eq_get!, e]; rfl

theorem wordAt_eq : QuickFront.wordAt T pc = baReadU64LE T (8 * pc.toNat) := by
  unfold QuickFront.wordAt; rw [h.pos.1]

theorem opc_get (ver : Version) (hg : (Trjitt.Backend.X64Lazy.classes ver).size = 256) (o : UInt8) (p) :
    (Trjitt.Backend.X64Lazy.classes ver).uget o.toUInt32.toUSize p = cls ver o := by
  rw [uget_eq_get!, u32_toUSize_toNat, UInt8.toNat_toUInt32, cls_eq]
end

theorem byteAt_text {T : ByteArray} {n q : UInt32} (hq : q < n) (hn : n.toNat < 2 ^ 27) (ht : T.size = 8 * n.toNat) : byteAt T (q ◁ 3) = opcT T q.toNat := by
  have hq := UInt32.lt_iff_toNat_lt.mp hq
  have e := shl3 (pc := q) (by omega)
  unfold byteAt opcT
  rw [dite_eq_left (by rw [e]; omega), uget_eq_get!, u32_toUSize_toNat, e]

theorem word_parts {T : ByteArray} {q : Nat} (h : 8 * q + 8 ≤ T.size) :
    (baReadU64LE T (8 * q)).toUInt8 = opcT T q ∧ (baReadU64LE T (8 * q) ▷ 8).toUInt8 = regsT T q ∧
    (baReadU64LE T (8 * q) ▷ 16).toUInt16 = offT T q ∧ (baReadU64LE T (8 * q) ▷ 32).toUInt32 = immT T q := word_fields h

/-! ## The tag of a slot -/

theorem slot_tag {ver : Version} {o d s : UInt8} {off : UInt16} {imm imm' n dest : UInt32}
    (hi : cls ver o = 4 → imm = 16 ∨ imm = 32 ∨ imm = 64) :
    let k := cls ver o
    let x := slotW ver o d s off imm imm' n dest
    (k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 9 ∨ k = 10 → IrOpView.byte0 x.1 ≤ 9 ∧ IrOpView.byte0 x.1 ≠ 6) ∧
    (k = 7 → 10 ≤ IrOpView.byte0 x.1 ∧ IrOpView.byte0 x.1 ≤ 14 ∧ IrOpView.half2 x.1 = off) ∧
    (k = 11 → IrOpView.byte0 x.1 = 18) ∧ (k = 8 → IrOpView.byte0 x.1 = 6) ∧ (k = 2 → IrOpView.byte0 x.1 = 17) ∧
    (k = 1 → if (s == 1 || (s != 0 && ver == .v3)) = true then IrOpView.byte0 x.1 = 15 ∧ IrOpView.word0 x.2 = (if s == 1 && dest < n then dest else n)
      else IrOpView.byte0 x.1 = 16) := by
  dsimp only
  obtain ⟨-, k0, kp, -, k7, k11, k8, k2, k1, k4⟩ := cls_ok ver o
  have kind16 : ∀ ver : Version, ∀ o : UInt8, kindE ver o = 16 → cls ver o ≠ 0 → cls ver o = 4 :=
    ver_all (P := fun ver o => kindE ver o = 16 → cls ver o ≠ 0 → cls ver o = 4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hk : cls ver o ≠ 0 := by rintro e; rw [e] at h; revert h; decide
    obtain ⟨-, h16, h0⟩ := k0 hk
    obtain ⟨t1, t2, n13, n14, n15, n7⟩ := kp h
    by_cases e16 : kindE ver o = 16
    · have h4 := kind16 ver o e16 hk
      have tag5 : ∀ ver : Version, ∀ o : UInt8, cls ver o = 4 → tagE ver o = 5 ∧ (subE ver o = 0 ∨ subE ver o = 3) :=
        ver_all (P := fun ver o => cls ver o = 4 → tagE ver o = 5 ∧ (subE ver o = 0 ∨ subE ver o = 3)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      obtain ⟨g1, g2⟩ := tag5 ver o h4
      rw [slotW16 h0 e16 g1 rfl, swap_words _ g2 _ (hi h4)]
      simp only [IrOpView.byte0_packLo]; decide
    · have hlt : kindE ver o < 13 := by
        revert h16 n13 n14 n15 e16
        exact u8_all (P := fun k => k ≤ 16 → k ≠ 13 → k ≠ 14 → k ≠ 15 → ¬ k = 16 → k < 13) (by decide +kernel) _
      have : ∀ x : UInt8, IrOpView.byte0 (slotW ver o d s off imm imm' n dest).1 = tagE ver o := fun _ => by
        unfold slotW
        dsimp only
        rw [ite_eq_right h0]
        generalize kindE ver o = kind at hlt n7
        repeat' split
        all_goals first
          | (dsimp only; exact IrOpView.byte0_packLo _ _ _ _ _ _)
          | (exfalso; contradiction)
      rw [this 0]; exact ⟨t1, t2⟩
  · obtain ⟨t1, t2, kk⟩ := k7 h
    have h0 : o ≠ 0 := (k0 (by rw [h]; decide)).2.2
    unfold slotW
    dsimp only
    rw [ite_eq_right h0]
    rcases kk with e | e | ⟨e, rfl⟩ <;> rw [e]
    · exact ⟨by rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, IrOpView.byte0_packLo]; exact t1,
        by rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, IrOpView.byte0_packLo]; exact t2,
        by rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, IrOpView.half2_packLo]⟩
    · refine ⟨?_, ?_, ?_⟩ <;> rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      · rw [IrOpView.byte0_packLo]; exact t1
      · rw [IrOpView.byte0_packLo]; exact t2
      · rw [IrOpView.half2_packLo]
    · refine ⟨?_, ?_, ?_⟩ <;> rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      · rw [IrOpView.byte0_packLo]; exact t1
      · rw [IrOpView.byte0_packLo]; exact t2
      · rw [IrOpView.half2_packLo]; rfl
  · obtain rfl := k11 h; cases ver <;> exact IrOpView.byte0_packLo _ _ _ _ _ _
  · obtain ⟨rfl, hv⟩ := k8.mp h; cases ver <;> first | exact absurd hv (by decide) | exact IrOpView.byte0_packLo _ _ _ _ _ _
  · obtain rfl := k2 h; cases ver <;> exact IrOpView.byte0_packLo _ _ _ _ _ _
  · obtain rfl := k1 h
    have words : slotW ver 0x85 d s off imm imm' n dest =
      if s == 1 || (s != 0 && ver == .v3) then (IrOpView.packLo 15 0 0 0 0 0, IrOpView.packHi (if s == 1 && dest < n then dest else n) 0)
      else (IrOpView.packLo 16 0 0 0 0 0, IrOpView.packHi imm 0) := by cases ver <;> rfl
    rw [words]
    split
    · exact ⟨IrOpView.byte0_packLo _ _ _ _ _ _, IrOpView.word0_packHi _ _⟩
    · exact IrOpView.byte0_packLo _ _ _ _ _ _

#trjitt_verify_axioms slot_tag
#trjitt_verify_axioms word_parts
end Trjitt.Ir.QuickFront.Text
