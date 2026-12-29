-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatWords

/-!
# Who goes where

`far` puts block `b` at the head of the list of the block it goes to. A list holds earlier blocks only, and none of their words is written again.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

/-- The lists after the blocks below `b`; `Far c a`: block `c` goes to block `a`. -/
structure Lists (nb : Nat) (Far : Nat → Nat → Prop) (b : Nat) (H : ByteArray) : Prop where
  size : 8 * nb ≤ H.size
  le   : ∀ o, (baReadU32LE H o).toNat ≤ b ∨ o % 4 ≠ 0
  mem  : ∀ c < b, ∀ a < nb, Far c a → InList H (r32 H (ShiftLeft.shiftLeft a.toUInt32 (3 : UInt32))) c

theorem link_nat {h : UInt32} (h0 : h ≠ 0) (hb : h.toNat < 2 ^ 27) : (ShiftLeft.shiftLeft (h - 1) (3 : UInt32) + 4).toNat = 8 * (h.toNat - 1) + 4 := by
  have : h.toNat ≠ 0 := fun e => h0 (UInt32.toNat_inj.mp e)
  have e := pred_nat (x := h) (by omega)
  rw [SlabCursor.u32_add_toNat (k := 4) (by rw [shl3 (by omega)]; show _ + 4 < _; omega), shl3 (by omega), e]; rfl

/-- A list of earlier blocks outlives a write to a later block's link, and to any head. -/
theorem InList.keep {H H' : ByteArray} {b : Nat} (hb : b < 2 ^ 27) (hl : ∀ o, (baReadU32LE H o).toNat ≤ b ∨ o % 4 ≠ 0) (hw : ∀ c < b, baReadU32LE H' (8 * c + 4) = baReadU32LE H (8 * c + 4))
    {h : UInt32} {c : Nat} (l : InList H h c) (hh : h.toNat ≤ b) : InList H' h c := by
  induction l with
  | here e => exact .here e
  | @next h c e t ih =>
    have : h.toNat ≠ 0 := fun k => e (UInt32.toNat_inj.mp k)
    have en := link_nat e (by omega)
    have er : r32 H' (ShiftLeft.shiftLeft (h - 1) (3 : UInt32) + 4) = r32 H (ShiftLeft.shiftLeft (h - 1) (3 : UInt32) + 4) := by
      unfold r32; rw [en]; exact hw _ (by omega)
    refine .next e (er ▸ ih ?_)
    show (baReadU32LE H (ShiftLeft.shiftLeft (h - 1) (3 : UInt32) + 4).toNat).toNat ≤ b
    rw [en]; exact (hl _).resolve_right (by omega)

theorem Lists.far {nb : Nat} {Far : Nat → Nat → Prop} {b t : UInt32} {H : ByteArray} (hn : nb < 2 ^ 27) (hb : b.toNat < nb) (h : Lists nb Far b.toNat H) (ht : t = none32 ∨ t.toNat < nb)
    (hf : ∀ a < nb, Far b.toNat a → a = t.toNat) : Lists nb Far (b.toNat + 1) (far H b t) := by
  unfold FlatOptimizer.far; split
  · rename_i e; rw [eq_of_beq e] at hf
    exact ⟨h.size, fun o => (h.le o).imp_left fun k => by omega, fun c hc a ha k => by
      by_cases e : c = b.toNat
      · have := hf a ha (e ▸ k); have : none32.toNat = 2 ^ 32 - 1 := rfl; omega
      · exact h.mem c (by omega) a ha k⟩
  · rename_i e
    have ht : t.toNat < nb := ht.resolve_left fun k => e (by rw [k]; rfl)
    have hsz := h.size
    have en : (ShiftLeft.shiftLeft b (3 : UInt32) + 4).toNat = 8 * b.toNat + 4 := by rw [SlabCursor.u32_add_toNat (k := 4) (by rw [shl3 (by omega)]; show _ + 4 < _; omega), shl3 (by omega)]; rfl
    have et : (ShiftLeft.shiftLeft t (3 : UInt32)).toNat = 8 * t.toNat := shl3 (by omega)
    have e1 := succ_nat (x := b) (by omega)
    dsimp only
    have hhead := (h.le (8 * t.toNat)).resolve_right (by omega)
    have w : ∀ o, o % 4 = 0 → baReadU32LE (w32 (w32 H (ShiftLeft.shiftLeft b (3 : UInt32) + 4) (r32 H (ShiftLeft.shiftLeft t (3 : UInt32)))) (ShiftLeft.shiftLeft t (3 : UInt32)) (b + 1)) o =
        if o = 8 * t.toNat then b + 1 else if o = 8 * b.toNat + 4 then baReadU32LE H (8 * t.toNat) else baReadU32LE H o := fun o ho => by
      unfold w32 r32; rw [en, et]
      split
      · rename_i k; rw [k]; exact baReadU32LE_write_self _ _ _ (by rw [baWriteU32LE_size]; omega)
      · rw [baReadU32LE_write_disjoint _ _ _ _ (by omega)]; split
        · rename_i k; rw [k]; exact baReadU32LE_write_self _ _ _ (by omega)
        · exact baReadU32LE_write_disjoint _ _ _ _ (by omega)
    have hz : (w32 (w32 H (ShiftLeft.shiftLeft b (3 : UInt32) + 4) (r32 H (ShiftLeft.shiftLeft t (3 : UInt32)))) (ShiftLeft.shiftLeft t (3 : UInt32)) (b + 1)).size = H.size := by rw [size_w32, size_w32]
    generalize w32 (w32 H (ShiftLeft.shiftLeft b (3 : UInt32) + 4) (r32 H (ShiftLeft.shiftLeft t (3 : UInt32)))) (ShiftLeft.shiftLeft t (3 : UInt32)) (b + 1) = H' at w hz
    have keep : ∀ {x : UInt32} {c : Nat}, InList H x c → x.toNat ≤ b.toNat → InList H' x c := fun l hx =>
      l.keep (by omega) h.le (fun c hc => by rw [w _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]) hx
    refine ⟨by rw [hz]; exact hsz, fun o => ?_, fun c hc a ha k => ?_⟩
    · by_cases ho : o % 4 = 0
      · left; rw [w o ho]; split
        · omega
        · split
          · omega
          · have := (h.le o).resolve_right (by omega); omega
      · exact .inr ho
    · have ea : (ShiftLeft.shiftLeft a.toUInt32 (3 : UInt32)).toNat = 8 * a := by have := nat_u32 (n := a) (by omega); rw [shl3 (by omega), this]
      have hr : r32 H' (ShiftLeft.shiftLeft a.toUInt32 (3 : UInt32)) = if a = t.toNat then b + 1 else baReadU32LE H (8 * a) := by
        unfold r32; rw [ea, w _ (by omega)]
        by_cases e : a = t.toNat
        · rw [ite_eq_left e, ite_eq_left (by omega)]
        · rw [ite_eq_right e, ite_eq_right (by omega), ite_eq_right (by omega)]
      have old : c < b.toNat → InList H (baReadU32LE H (8 * a)) c := fun hc => by have := h.mem c hc a ha k; unfold r32 at this; rwa [ea] at this
      rw [hr]
      by_cases e : c = b.toNat
      · rw [ite_eq_left (hf a ha (e ▸ k)), e]; exact .here e1
      · split
        · rename_i ea'
          have b0 : b + 1 ≠ 0 := fun k => by rw [k] at e1; exact absurd e1.symm (Nat.succ_ne_zero _)
          refine .next b0 ?_
          have : r32 H' (ShiftLeft.shiftLeft (b + 1 - 1) (3 : UInt32) + 4) = baReadU32LE H (8 * t.toNat) := by
            unfold r32; rw [link_nat b0 (by omega), e1, Nat.add_sub_cancel, w _ (by omega), ite_eq_right (by omega), ite_eq_left rfl]
          show InList H' (r32 H' (ShiftLeft.shiftLeft (b + 1 - 1) (3 : UInt32) + 4)) c
          rw [this, ← ea']; exact keep (old (by omega)) (by rw [ea']; exact hhead)
        · exact keep (old (by omega)) ((h.le _).resolve_right (by omega))

theorem Lists.none {nb : Nat} {Far : Nat → Nat → Prop} {b : Nat} {H : ByteArray} (h : Lists nb Far b H) (hf : ∀ a < nb, ¬ Far b a) : Lists nb Far (b + 1) H :=
  ⟨h.size, fun o => (h.le o).imp_left fun k => by omega, fun c hc a ha k => by
    by_cases e : c = b
    · exact absurd (e ▸ k) (hf a ha)
    · exact h.mem c (by omega) a ha k⟩

end Trjitt.Ir.FlatOptimizer
