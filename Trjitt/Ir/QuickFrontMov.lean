import Trjitt.Ir.QuickFrontHead

/-! # The macros that begin with a copy -/
namespace Trjitt.Ir.QuickFront.Fuse
open Trjitt.Sbpf Trjitt.FastByteSlab SlabCursor QuickMacroFusion

local infixl:75 " ◁ " => ShiftLeft.shiftLeft
local infixl:75 " ▷ " => ShiftRight.shiftRight

section
variable {ver : Version} {T lead : ByteArray} {n q : Nat} {p : PackedIrProg} {barr : BitSet}

local notation "opc" => opcT T q
local notation "dst" => (regsT T q &&& 15)
local notation "src" => (regsT T q ▷ 4)

theorem match_mov (N : Near ver T lead n q p barr) (hq : q < n) (hd : dst < 10) (hs : src ≤ 10) (hA : opc = 0xbf) :
    Agree T lead n q (matchQuickMacro p barr q) (macAt T lead n q) := by
  have hop : p.getSlot q = .alu64Reg .mov dst src := by rw [N.slot q (Nat.le_refl _) hq]; exact op_kind8 hA
  have hdn : decide ((dst).toNat < 10) = true := decide_eq_true (UInt8.lt_iff_toNat_lt.mp hd)
  have hsn : decide ((src).toNat < 11) = true := decide_eq_true (Nat.lt_succ_of_le (UInt8.le_iff_toNat_le.mp hs))
  have hsl : decide ((src).toNat < 10) = decide (src < 10) := decide_eq_decide.mpr ⟨fun h => UInt8.lt_iff_toNat_lt.mpr h, fun h => UInt8.lt_iff_toNat_lt.mp h⟩
  obtain ⟨w11, w7, w8, w9, _, _, _⟩ := mac_words (le10 hd) hs
  unfold matchQuickMacro macAt
  rw [hop]
  dsimp only
  rw [N.num, hdn, hsn, hsl, Bool.true_and]
  by_cases h1 : q + 1 < n
  · rw [N.free (q + 1) (by omega) h1, decide_eq_true h1, decide_eq_true (by omega : q + 2 ≤ n), macroLo_eq N.size N.small h1, hA]
    cases hf : (⟨n, lead⟩ : BitSet).test (q + 1)
    · by_cases hdd : regsT T (q + 1) &&& 15 = dst
      · rcases second N (Nat.le_refl _) h1 with ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨⟨hB1, hB2, hB3, _, _⟩, hv⟩
        · -- a sum
          rw [hv, hB]
          simp only [hdd, beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.and_true, ↓reduceIte, w11, show ((0xbf : UInt8) != 0xbf) = false by decide, Bool.false_or,
            show ((0x07 : UInt8) &&& 0x8F == 7) = true by decide]
          refine agree_if fun _ => ⟨?_, ⟨11, 2, src, .inr (.inr (.inr rfl)), .inl rfl, rfl, hs, rfl⟩, fun r h2 h3 => ?_⟩
          · rw [(mac_encode _ _ _ _).1, macroHi_eq N.size N.small (.inr (.inr (.inr rfl))) (.inl rfl) (le10 hd) hs (by show q + 2 ≤ n; omega)]
            show _ = (_, (immT T (q + 1)).toUInt64)
            rw [hi_word]
          · have : r = q + 1 := by omega
            subst this; exact ⟨h1, hf, hdd, .inl hB⟩
        · -- a shift to the left first
          rw [hv, hB]
          simp only [hdd, beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.and_true, ↓reduceIte, show ((0xbf : UInt8) != 0xbf) = false by decide, Bool.false_or,
            show ((0x67 : UInt8) &&& 0x8F == 7) = true by decide, show ((0x67 : UInt8) == 0x07) = false by decide, Bool.false_eq_true, Bool.true_or, ofu]
          by_cases h2 : q + 3 ≤ n
          · rw [N.free (q + 2) (by omega) (by omega), decide_eq_true h2]
            by_cases hs10 : src < 10
            · rw [decide_eq_true hs10]
              cases hf2 : (⟨n, lead⟩ : BitSet).test (q + 2)
              · by_cases hdd2 : regsT T (q + 1 + 1) &&& 15 = dst
                · have P := pair_ok N (.inr rfl) hd hs (by omega) hdd hdd2 (.inr hf) hf2 (.inl hB) (sp := 3) (by show 3 = _; omega) (.inr rfl)
                  rcases second N (a := q + 1) (by omega) (by omega) with ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨⟨_, _, hC, hC', _⟩, hu⟩
                  · rw [show q + 2 = q + 1 + 1 from rfl, hu, hC]; simp [shW]
                  · rw [show q + 2 = q + 1 + 1 from rfl, hu, hC]; simp [shW]
                  · rw [show q + 2 = q + 1 + 1 from rfl, hu, hC]
                    simp only [shW, zext_iff, ofu, hdd2, beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.and_true, ↓reduceIte, w7]
                    exact agree_if (P.1 hB hC)
                  · rw [show q + 2 = q + 1 + 1 from rfl, hu, hC]
                    simp only [shW, zext_iff, ofu, hdd2, beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.and_true, ↓reduceIte, w8]
                    exact agree_if (P.2.1 hB hC)
                  · rw [show q + 2 = q + 1 + 1 from rfl, hu, hC]; simp [shW]
                  · rw [show q + 2 = q + 1 + 1 from rfl]
                    generalize p.getSlot (q + 1 + 1) = o1 at hu
                    simp only [shW, beq_eq_false_iff_ne.mpr hC, beq_eq_false_iff_ne.mpr hC']
                    cases o1 with
                    | alu64Imm o x i => obtain ⟨_, _, h3, h4, _⟩ := hu _ _ _ rfl; cases o <;> first | exact absurd rfl h3 | exact absurd rfl h4 | simp
                    | _ => simp
                · rw [show q + 2 = q + 1 + 1 from rfl]
                  rcases second N (a := q + 1) (by omega) (by omega) with ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨⟨_, _, hC, hC', _⟩, hu⟩
                  iterate 5 (rw [hu]; simp [hdd2])
                  generalize p.getSlot (q + 1 + 1) = o1 at hu
                  cases o1 with
                  | alu64Imm o x i => obtain ⟨_, _, h3, h4, _⟩ := hu _ _ _ rfl; cases o <;> first | exact absurd rfl h3 | exact absurd rfl h4 | simp [hdd2]
                  | _ => simp [hdd2]
              · simp
            · rw [decide_eq_false hs10]; simp
          · rw [decide_eq_false h2]; simp
        · -- a shift to the right first
          rw [hv, hB]
          simp only [hdd, beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.and_true, ↓reduceIte, show ((0xbf : UInt8) != 0xbf) = false by decide, Bool.false_or,
            show ((0x77 : UInt8) &&& 0x8F == 7) = true by decide, show ((0x77 : UInt8) == 0x07) = false by decide, show ((0x77 : UInt8) == 0x67) = false by decide,
            Bool.false_eq_true, Bool.or_true, ofu, ← lsb_iff]
          by_cases h2 : q + 3 ≤ n
          · rw [N.free (q + 2) (by omega) (by omega), decide_eq_true h2]
            by_cases hs10 : src < 10
            · rw [decide_eq_true hs10]
              cases hf2 : (⟨n, lead⟩ : BitSet).test (q + 2)
              · by_cases hl : decide (immT T (q + 1) - 1 < 63) = true
                · by_cases hdd2 : regsT T (q + 1 + 1) &&& 15 = dst
                  · have P := pair_ok N (.inr rfl) hd hs (by omega) hdd hdd2 (.inr hf) hf2 (.inr hB) (sp := 3) (by show 3 = _; omega) (.inr rfl)
                    rw [show q + 2 = q + 1 + 1 from rfl]
                    rcases second N (a := q + 1) (by omega) (by omega) with ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨⟨_, _, _, _, hC⟩, hu⟩
                    iterate 4 (rw [hu, hC]; simp [fdW])
                    · rw [hu, hC]
                      simp only [fdW, maskWidth_eq, ofu, hdd2, hl, beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.and_true, ↓reduceIte, w9]
                      exact agree_if fun _ => P.2.2 hB hC
                    · generalize p.getSlot (q + 1 + 1) = o1 at hu
                      simp only [fdW, beq_eq_false_iff_ne.mpr hC]
                      cases o1 with
                      | alu64Imm o x i => obtain ⟨_, _, _, _, h5⟩ := hu _ _ _ rfl; cases o <;> first | exact absurd rfl h5 | simp
                      | _ => simp
                  · rw [show q + 2 = q + 1 + 1 from rfl]
                    rcases second N (a := q + 1) (by omega) (by omega) with ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨hC, hu⟩ | ⟨⟨_, _, _, _, hC⟩, hu⟩
                    iterate 5 (rw [hu]; simp [hdd2])
                    generalize p.getSlot (q + 1 + 1) = o1 at hu
                    cases o1 with
                    | alu64Imm o x i => obtain ⟨_, _, _, _, h5⟩ := hu _ _ _ rfl; cases o <;> first | exact absurd rfl h5 | simp [hdd2]
                    | _ => simp [hdd2]
                · simp only [fdW, Bool.eq_false_iff.mpr hl]; simp
              · simp
            · rw [decide_eq_false hs10]; simp
          · rw [decide_eq_false h2]; simp
        · rw [hv, hB]; simp
        · rw [hv, hB]; simp
        · generalize p.getSlot (q + 1) = o1 at hv
          have e1 := beq_eq_false_iff_ne.mpr hB1; have e2 := beq_eq_false_iff_ne.mpr hB2; have e3 := beq_eq_false_iff_ne.mpr hB3
          simp only [e1, e2, e3]
          cases o1 with
          | alu64Imm o x i => obtain ⟨h1, h2, h3, _, _⟩ := hv _ _ _ rfl; cases o <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | simp
          | _ => simp
      · rcases second N (Nat.le_refl _) h1 with ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨hB, hv⟩ | ⟨⟨hB1, hB2, hB3, _, _⟩, hv⟩
        iterate 5 (rw [hv]; simp [hdd])
        generalize p.getSlot (q + 1) = o1 at hv
        cases o1 with
        | alu64Imm o x i => obtain ⟨h1, h2, h3, _, _⟩ := hv _ _ _ rfl; cases o <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | simp [hdd]
        | _ => simp [hdd]
    · simp
  · rw [decide_eq_false h1, decide_eq_false (by omega)]; simp

/-- Only `mov` moves. -/
theorem not_mov (he : opc ≠ 0 → entryOf ver opc ≠ 0) (h : opc ≠ 0xbf) : ∀ d s, op0 ver T n q ≠ .alu64Reg .mov d s := by
  have K := kindOk ver opc
  have cases17 : ∀ k : UInt8, k ≤ 16 → k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 :=
    u8_all (by decide +kernel)
  by_cases h0 : opc = 0
  · have : op0 ver T n q = .empty := by unfold op0 slot0; simp only [h0, ↓reduceIte]; rfl
    rw [this]; intro d s h; cases h
  have he := he h0
  intro d s e'
  rcases cases17 _ K.le16 with k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k | k
  · unfold op0 at e'; rw [slot_load h0 he k] at e'; unfold IrOpView.decodeSlot at e'; simp only [IrOpView.byte0_packLo] at e'; cases e'
  · unfold op0 at e'; rw [slot_store h0 he k] at e'; unfold IrOpView.decodeSlot at e'; simp only [IrOpView.byte0_packLo] at e'; cases e'
  · unfold op0 at e'; rw [slot_storeImm h0 he k] at e'; unfold IrOpView.decodeSlot at e'; simp only [IrOpView.byte0_packLo] at e'; cases e'
  · rcases op_kind3 (n := n) h0 k with ⟨_, _, ho, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at e' <;> cases e'
    exact ho rfl
  · rcases op_kind4 (n := n) h0 k with ⟨_, _, _, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at e' <;> cases e'
  · rcases op_kind5 (n := n) h0 k with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at e' <;> cases e'
  · rcases op_kind6 (n := n) h0 k with ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩ <;> rw [e] at e' <;> cases e'
  · rcases op_kind7 (n := n) h0 k with ⟨_, e⟩ | e <;> rw [e] at e' <;> cases e'
  · exact h (K.k8.mp k)
  · rw [op_imm .add (.inl ⟨K.k9.mp k, rfl⟩)] at e'; cases e'
  · rw [op_imm .sub (.inr (.inl ⟨(K.k10 k).1, k, rfl⟩))] at e'; cases e'
  · rw [op_imm .lsh (.inr (.inr (.inl ⟨K.k11.mp k, rfl⟩)))] at e'; cases e'
  · rw [op_imm .rsh (.inr (.inr (.inr ⟨K.k12.mp k, rfl⟩)))] at e'; cases e'
  · rw [op_call (K.k13.mp k)] at e'; split at e' <;> cases e'
  · obtain ⟨_, e⟩ := op_wide (ver := ver) (n := n) (K.k14.mp k); rw [e] at e'; cases e'
  · obtain ⟨_, e⟩ := op_callx (ver := ver) (n := n) (K.k15.mp k); rw [e] at e'; cases e'
  · obtain ⟨_, e⟩ := op_endian (n := n) h0 k; rw [e] at e'; cases e'

/-- No other operation begins a macro. -/
theorem match_dull {p : PackedIrProg} {barr : BitSet} {q : Nat} (h1 : ∀ d s, p.getSlot q ≠ .alu64Reg .mov d s) (h2 : ∀ d i, p.getSlot q ≠ .alu64Imm .lsh d i)
    (h3 : ∀ d i, p.getSlot q ≠ .alu64Imm .rsh d i) : matchQuickMacro p barr q = none := by
  unfold matchQuickMacro
  generalize p.getSlot q = o at h1 h2 h3
  cases o with
  | alu64Imm o d i => cases o <;> first | exact absurd rfl (h2 _ _) | exact absurd rfl (h3 _ _) | rfl
  | alu64Reg o d s => cases o <;> first | exact absurd rfl (h1 _ _) | rfl
  | _ => rfl

theorem match_rest (he : opc ≠ 0 → entryOf ver opc ≠ 0) (hop : p.getSlot q = op0 ver T n q) (h1 : opc ≠ 0xbf) (h2 : opc ≠ 0x67) (h3 : opc ≠ 0x77) :
    matchQuickMacro p barr q = none := by
  apply match_dull
  · rw [hop]; exact not_mov he h1
  all_goals
    intro d i h
    rw [hop] at h
    rcases view (n := n) he with ⟨_, e⟩ | ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, hv⟩
    · rw [e] at h; cases h
    · exact h2 hB
    · exact h3 hB
    · rw [e] at h; cases h
    · rw [e] at h; cases h
    · obtain ⟨_, a, b, _, _⟩ := hv _ _ _ h
      first | exact a rfl | exact b rfl

end
end Trjitt.Ir.QuickFront.Fuse
