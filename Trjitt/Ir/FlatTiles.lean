-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatCut

/-!
# Blocks as intervals

`Tiles n B nb`: the `nb` blocks of `B` lie side by side over the first `n` slots.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

structure Tiles (n : Nat) (B : ByteArray) (nb : Nat) : Prop where
  pos  : 0 < nb
  zero : first B 0 = 0
  lt   : ∀ b < nb, first B b < stop B b
  next : ∀ b, b + 1 < nb → stop B b = first B (b + 1)
  last : stop B (nb - 1) = n

theorem Blocks.tiles {p : PackedIrProg} {B : ByteArray} {nb : Nat} (h : Blocks p B nb) : Tiles p.numSlots B nb := ⟨h.pos, h.zero, h.lt, h.next, h.last⟩

section
variable {n nb : Nat} {B : ByteArray} (h : Tiles n B nb)
include h

theorem Tiles.stop_le (b : Nat) (hb : b < nb) (d : Nat) (hd : b + d < nb) : stop B b ≤ stop B (b + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have h1 := ih (by omega); have h2 := h.next (b + d) hd; have h3 := h.lt (b + d + 1) hd
    rw [show b + (d + 1) = b + d + 1 from rfl]; omega
theorem Tiles.stop_num {b : Nat} (hb : b < nb) : stop B b ≤ n := by
  have h1 := h.stop_le b hb (nb - 1 - b) (by omega)
  rw [show b + (nb - 1 - b) = nb - 1 by omega, h.last] at h1; exact h1
theorem Tiles.first_num {b : Nat} (hb : b < nb) : first B b < n := Nat.lt_of_lt_of_le (h.lt b hb) (h.stop_num hb)
theorem Tiles.apart {a b : Nat} (hab : a < b) (hb : b < nb) : stop B a ≤ first B b := by
  have h1 := h.stop_le a (by omega) (b - 1 - a) (by omega)
  have h2 := h.next (b - 1) (by omega)
  rw [show a + (b - 1 - a) = b - 1 by omega] at h1; rw [show b - 1 + 1 = b by omega] at h2; omega
theorem Tiles.inj {a b : Nat} (ha : a < nb) (hb : b < nb) (e : first B a = first B b) : a = b := by
  have h1 := h.lt a ha; have h2 := h.lt b hb
  rcases Nat.lt_trichotomy a b with c | c | c
  · have := h.apart c hb; omega
  · exact c
  · have := h.apart c ha; omega
/-- No block starts inside another. -/
theorem Tiles.inside {a b : Nat} (ha : a < nb) (hb : b < nb) (h1 : first B b < first B a) : stop B b ≤ first B a := by
  rcases Nat.lt_trichotomy a b with c | c | c
  · have := h.apart c hb; have := h.lt a ha; omega
  · rw [c] at h1; omega
  · exact h.apart c ha
/-- Every slot lies in a block. -/
theorem Tiles.find {q : Nat} (hq : q < n) : ∃ c < nb, first B c ≤ q ∧ q < stop B c := by
  have key : ∀ k, k < nb → q < stop B k → ∃ c < nb, first B c ≤ q ∧ q < stop B c := fun k => by
    induction k with
    | zero => exact fun h1 h2 => ⟨0, h1, by rw [h.zero]; exact Nat.zero_le _, h2⟩
    | succ k ih =>
      intro h1 h2
      by_cases e : q < stop B k
      · exact ih (by omega) e
      · exact ⟨k + 1, h1, by rw [← h.next k h1]; omega, h2⟩
  have := h.pos
  exact key (nb - 1) (by omega) (by rw [h.last]; exact hq)
/-- A slot in front of a start ends its block. -/
theorem Tiles.ends_at {c q : Nat} (hc : c < nb) (h1 : first B c ≤ q) (h2 : q < stop B c) (hs : IsStart B nb (q + 1) ∨ q + 1 = n) : stop B c = q + 1 := by
  rcases hs with ⟨a, ha, e⟩ | e
  · have := h.inside ha hc (by omega); omega
  · have := h.stop_num hc; omega
theorem Tiles.behind {a b : Nat} (ha : a < nb) (hb : b < nb) (e : first B a = stop B b) : a = b + 1 := by
  by_cases c : b + 1 < nb
  · exact h.inj ha c (e.trans (h.next b c))
  · have := h.last; rw [show nb - 1 = b by omega] at this; have := h.first_num ha; omega
theorem Tiles.nb_le : nb ≤ n := by
  have key : ∀ b < nb, b ≤ first B b := fun b => by
    induction b with
    | zero => intro _; exact Nat.zero_le _
    | succ b ih => intro hb1; have := ih (by omega); have := h.lt b (by omega); have := h.next b hb1; omega
  have hp := h.pos; have := key (nb - 1) (by omega); have := h.first_num (b := nb - 1) (by omega); omega
end

/-- The table that `cut` makes of the starts `v`, if it was large enough. -/
structure Tiled (v : ByteArray) (n : UInt32) (num B : ByteArray) (nb : Nat) : Prop extends Tiles n.toNat B nb where
  size : 32 * nb ≤ B.size
  only : ∀ b < nb, tst v (first B b) = true
  mark : ∀ q < n.toNat, tst v q = true → IsStart B nb q
  name : ∀ (t : UInt32), ∀ a < nb, first B a = t.toNat → (blockAt num n t).toNat = a
  none : ∀ t : UInt32, blockAt num n t = none32 ∨ (blockAt num n t).toNat < nb
  rest : ∀ b k, 8 ≤ k → k < 32 → k % 4 = 0 → wordOf B b k = 0

theorem Cuts.tiled {v num B : ByteArray} {n : UInt32} {S pc nb : Nat} (hn : n.toNat < 2 ^ 27) (h0 : 0 < n.toNat) (hv : tst v 0 = true) (hp : n.toNat ≤ pc) (c : Cuts v n.toNat S pc nb num B)
    (hs : 32 * nb ≤ B.size) : Tiled v n num B nb := by
  have hS := c.sizeB
  have start := fun b hb => c.start b hb (by omega)
  have mark : ∀ q < n.toNat, tst v q = true → ∃ b < nb, (numAt num q).toNat = b + 1 ∧ first B b = q := fun q hq ht => by
    obtain ⟨b, hb, h1, h2⟩ := c.name q (by omega) hq ht; exact ⟨b, hb, h1, h2 (by omega)⟩
  obtain ⟨b0, hb0, _, e0⟩ := mark 0 h0 hv
  have next := fun b hb => c.next b hb (by omega)
  have mono : ∀ b < nb, first B 0 ≤ first B b ∧ (0 < b → first B 0 < first B b) := fun b => by
    induction b with
    | zero => exact fun _ => ⟨Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
    | succ b ih => intro hb; have := (ih (by omega)).1; have := (next b hb).2; omega
  have at_ : ∀ t : UInt32, t.toNat < n.toNat → blockAt num n t = numAt num t.toNat - 1 := fun t ht => by
    unfold blockAt r32 numAt; rw [ite_eq_left (UInt32.lt_iff_toNat_lt.mpr ht), shl2 (by omega)]
  have le := c.le
  have ti : Tiles n.toNat B nb := {
    pos := by omega
    zero := by have := (mono b0 hb0).1; omega
    lt := fun b hb => by
      by_cases e : b + 1 < nb
      · rw [(next b e).1]; exact (next b e).2
      · have := c.last (by omega) (by omega); rw [show nb - 1 = b by omega] at this; rw [this]; exact (start b hb).2.1
    next := fun b hb => (next b hb).1
    last := c.last (by omega) (by omega) }
  exact { ti with
    size := hs
    only := fun b hb => (start b hb).2.2
    mark := fun q hq ht => let ⟨b, hb, _, e⟩ := mark q hq ht; ⟨b, hb, e⟩
    name := fun t a ha e => by
      have hs := (start a ha).2
      rw [at_ t (by omega)]
      obtain ⟨b, hb, h1, h2⟩ := mark _ hs.1 hs.2
      rw [← e, pred_nat (by omega), h1, ti.inj hb ha h2, Nat.add_sub_cancel]
    none := fun t => by
      by_cases ht : t.toNat < n.toNat
      · rw [at_ t ht]
        cases hv : tst v t.toNat with
        | true => obtain ⟨b, hb, h1, _⟩ := mark _ ht hv; right; rw [pred_nat (by omega)]; omega
        | false => left; rw [c.none _ ht (.inr hv)]; rfl
      · left; unfold blockAt; rw [ite_eq_right (by rw [UInt32.lt_iff_toNat_lt]; exact ht)]
    rest := c.rest }

end Trjitt.Ir.FlatOptimizer
