-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatOrder

/-!
# Degrees and predecessors in the table

`Preds`: of a block whose degree is below 3, every edge of `E` is listed and no barrier of `Q` stands in front. `barrier` and `edge` add one each.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

/-! ## Two low bits and the rest -/

abbrev UP : UInt32 := 0xFFFFFFFC

theorem low_nat (w : UInt32) : (w &&& 3).toNat = w.toNat % 4 := by rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 2
theorem up_nat (w : UInt32) : (w &&& UP).toNat = 4 * (w.toNat / 4) := by
  have hw := w.toNat_lt
  have h : w &&& UP = (w >>> (2 : UInt32)) <<< (2 : UInt32) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, show (2 : UInt32).toNat % 32 = 2 from rfl, Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega)]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    have all : ∀ i : Fin 32, UP.toNat.testBit i.val = decide (i.val ≥ 2) := by decide
    by_cases hi : i < 32
    · rw [all ⟨i, hi⟩]
      by_cases h2 : i ≥ 2
      · simp only [h2, decide_true, Bool.and_true, Bool.true_and]; rw [show 2 + (i - 2) = i by omega]
      · simp only [h2, decide_false, Bool.and_false, Bool.false_and]
    · have big : ∀ x : Nat, x < 2 ^ 32 → x.testBit i = false := fun x hx => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [big _ hw, show 2 + (i - 2) = i by omega, big _ hw, Bool.and_false, Bool.false_and]
  rw [h, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, show (2 : UInt32).toNat % 32 = 2 from rfl, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega

/-- One more, below 3. -/
theorem low_succ {w : UInt32} (h : (w &&& 3).toNat < 3) : ((w + 1) &&& 3).toNat = (w &&& 3).toNat + 1 ∧ (w + 1) &&& UP = w &&& UP := by
  have hw := w.toNat_lt; rw [low_nat] at h
  have e := succ_nat (x := w) (by omega)
  refine ⟨by rw [low_nat, low_nat, e]; omega, ?_⟩
  apply UInt32.toNat_inj.mp; rw [up_nat, up_nat, e]; omega
theorem low_or3 (w : UInt32) : (w ||| 3) &&& 3 = 3 := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  generalize w.toBitVec.getLsbD i = a; generalize (3 : UInt32).toBitVec.getLsbD i = b; revert a b; decide

/-! ## The table -/

structure Preds (B0 : ByteArray) (nb : Nat) (hd : Nat → UInt32) (E : Nat → Nat → Prop) (Q : Nat → Prop) (B : ByteArray) : Prop where
  size : B.size = B0.size
  ends : ∀ b < nb, wordOf B b 0 = wordOf B0 b 0 ∧ wordOf B b 4 = wordOf B0 b 4
  high : ∀ a < nb, wordOf B a 28 &&& UP = hd a
  into : ∀ a < nb, degree B a ≠ 3 → ¬ Q a ∧ ∀ c, E c a → ∃ x : UInt32, x.toNat = c ∧ ((x = wordOf B a 20 ∧ degree B a ≠ 0) ∨ (x = wordOf B a 24 ∧ degree B a = 2))
  from_ : ∀ a < nb, degree B a ≠ 3 → (degree B a ≠ 0 → (wordOf B a 20).toNat < nb) ∧ (degree B a = 2 → (wordOf B a 24).toNat < nb)

variable {B0 B : ByteArray} {nb : Nat} {hd : Nat → UInt32} {E : Nat → Nat → Prop} {Q : Nat → Prop}

theorem Preds.mono (h : Preds B0 nb hd E Q B) {hd' : Nat → UInt32} {E' : Nat → Nat → Prop} {Q' : Nat → Prop} (hh : ∀ a < nb, hd a = hd' a) (he : ∀ c, ∀ a < nb, E' c a → E c a)
    (hq : ∀ a < nb, Q' a → Q a) : Preds B0 nb hd' E' Q' B :=
  { h with
    high := fun a ha => (h.high a ha).trans (hh a ha)
    into := fun a ha hd => ⟨fun q => (h.into a ha hd).1 (hq a ha q), fun c e => (h.into a ha hd).2 c (he c a ha e)⟩ }

/-- The words in between are nobody's here. -/
theorem Preds.side (h : Preds B0 nb hd E Q B) {B' : ByteArray} (hs : B'.size = B.size)
    (hw : ∀ a < nb, ∀ k, k = 0 ∨ k = 4 ∨ k = 20 ∨ k = 24 ∨ k = 28 → wordOf B' a k = wordOf B a k) : Preds B0 nb hd E Q B' where
  size := hs.trans h.size
  ends := fun a ha => by rw [hw a ha 0 (by omega), hw a ha 4 (by omega)]; exact h.ends a ha
  high := fun a ha => by rw [hw a ha 28 (by omega)]; exact h.high a ha
  into := fun a ha hd => by
    unfold degree at hd ⊢; rw [hw a ha 28 (by omega)] at hd ⊢; rw [hw a ha 20 (by omega), hw a ha 24 (by omega)]; exact h.into a ha hd
  from_ := fun a ha hd => by
    unfold degree at hd ⊢; rw [hw a ha 28 (by omega)] at hd ⊢; rw [hw a ha 20 (by omega), hw a ha 24 (by omega)]; exact h.from_ a ha hd

section
variable (hn : nb < 2 ^ 27) (hs : 32 * nb ≤ B0.size)
include hn hs

theorem Preds.put (h : Preds B0 nb hd E Q B) {b k : UInt32} (v : UInt32) (hb : b.toNat < nb) (hk : k = 8 ∨ k = 12 ∨ k = 16) : Preds B0 nb hd E Q (put B b k v) :=
  h.side (size_put ..) fun a ha j hj => by
    have hk : k.toNat = 8 ∨ k.toNat = 12 ∨ k.toNat = 16 := by rcases hk with rfl | rfl | rfl <;> decide
    exact wordOf_put_ne B v (by omega) (by omega) (by omega) a j (by omega) (by omega) (by omega)

/-- Another last word with the same degree. -/
theorem Preds.head (h : Preds B0 nb hd E Q B) {b : UInt32} (hb : b.toNat < nb) (x T : UInt32) (h1 : x &&& UP = T) (h2 : x &&& 3 = wordOf B b.toNat 28 &&& 3) :
    Preds B0 nb (fun a => if a = b.toNat then T else hd a) E Q (FlatOptimizer.put B b 28 x) := by
  have hsz := h.size
  have w : ∀ a k, k < 32 → k % 4 = 0 → wordOf (FlatOptimizer.put B b 28 x) a k = if a = b.toNat ∧ k = 28 then x else wordOf B a k := fun a k h1 h2 =>
    wordOf_put (b := b) (k := 28) B x (by omega) (by decide) rfl (by omega) a k h1 h2
  have low : ∀ a k, k < 28 → k % 4 = 0 → wordOf (FlatOptimizer.put B b 28 x) a k = wordOf B a k := fun a k h1 h2 => by rw [w a k (by omega) h2, ite_eq_right (by omega)]
  have deg : ∀ a, degree (FlatOptimizer.put B b 28 x) a = degree B a := fun a => by
    unfold degree; rw [w a 28 (by omega) rfl]; split
    · rename_i e; rw [e.1]; exact h2
    · rfl
  exact {
    size := by rw [size_put]; exact h.size
    ends := fun a ha => by rw [low a 0 (by omega) rfl, low a 4 (by omega) rfl]; exact h.ends a ha
    high := fun a ha => by
      rw [w a 28 (by omega) rfl]; split
      · rename_i e; rw [ite_eq_left e.1]; exact h1
      · rename_i e; rw [ite_eq_right (fun k => e ⟨k, rfl⟩)]; exact h.high a ha
    into := fun a ha hd => by rw [deg] at hd ⊢; rw [low a 20 (by omega) rfl, low a 24 (by omega) rfl]; exact h.into a ha hd
    from_ := fun a ha hd => by rw [deg] at hd ⊢; rw [low a 20 (by omega) rfl, low a 24 (by omega) rfl]; exact h.from_ a ha hd }

theorem Preds.barrier (h : Preds B0 nb hd E Q B) {t : UInt32} (ht : t = none32 ∨ t.toNat < nb) : Preds B0 nb hd E (fun a => Q a ∨ a = t.toNat) (barrier B t) := by
  unfold FlatOptimizer.barrier; split
  · rename_i e; rw [eq_of_beq e]
    exact h.mono (fun _ _ => rfl) (fun _ _ _ e => e) fun a ha q => q.resolve_right fun e => by have : none32.toNat = 2 ^ 32 - 1 := rfl; omega
  · rename_i e
    have ht : t.toNat < nb := ht.resolve_left fun k => e (by rw [k]; rfl)
    have hsz := h.size
    rw [fld_eq B (by omega) (show (28 : UInt32).toNat < 32 by decide)]
    have w : ∀ a k, k < 32 → k % 4 = 0 → wordOf (FlatOptimizer.put B t 28 (wordOf B t.toNat 28 ||| 3)) a k = if a = t.toNat ∧ k = 28 then wordOf B t.toNat 28 ||| 3 else wordOf B a k :=
      fun a k h1 h2 => wordOf_put (b := t) (k := 28) B _ (by omega) (by decide) rfl (by omega) a k h1 h2
    show Preds B0 nb hd E _ (FlatOptimizer.put B t 28 (wordOf B t.toNat 28 ||| 3))
    have hz := size_put B t 28 (wordOf B t.toNat 28 ||| 3)
    generalize FlatOptimizer.put B t 28 (wordOf B t.toNat 28 ||| 3) = B' at w hz
    have low : ∀ a k, k < 28 → k % 4 = 0 → wordOf B' a k = wordOf B a k := fun a k h1 h2 => by rw [w a k (by omega) h2, ite_eq_right (by omega)]
    refine ⟨?_, fun a ha => by rw [low a 0 (by omega) rfl, low a 4 (by omega) rfl]; exact h.ends a ha, fun a ha => ?_, fun a ha hd => ?_, fun a ha hd => ?_⟩
    · exact hz.trans hsz
    · rw [w a 28 (by omega) rfl]; split
      · rename_i e; rw [e.1, or_mask (by decide)]; exact h.high _ ht
      · exact h.high a ha
    · unfold degree at hd ⊢; rw [w a 28 (by omega) rfl] at hd ⊢
      by_cases e : a = t.toNat
      · rw [ite_eq_left ⟨e, rfl⟩, low_or3] at hd; exact absurd rfl hd
      · rw [ite_eq_right (fun k => e k.1)] at hd ⊢
        rw [low a 20 (by omega) rfl, low a 24 (by omega) rfl]
        have := h.into a ha hd; exact ⟨fun q => q.elim this.1 e, this.2⟩
    · unfold degree at hd ⊢; rw [w a 28 (by omega) rfl] at hd ⊢
      by_cases e : a = t.toNat
      · rw [ite_eq_left ⟨e, rfl⟩, low_or3] at hd; exact absurd rfl hd
      · rw [ite_eq_right (fun k => e k.1)] at hd ⊢
        rw [low a 20 (by omega) rfl, low a 24 (by omega) rfl]; exact h.from_ a ha hd

theorem Preds.edge (h : Preds B0 nb hd E Q B) {c t : UInt32} (hc : c.toNat < nb) (ht : t = none32 ∨ t.toNat < nb) :
    Preds B0 nb hd (fun x a => E x a ∨ (x = c.toNat ∧ a = t.toNat)) Q (edge B c t) := by
  unfold FlatOptimizer.edge; split
  · rename_i e; rw [eq_of_beq e]
    exact h.mono (fun _ _ => rfl) (fun _ a ha q => q.resolve_right fun e => by have : none32.toNat = 2 ^ 32 - 1 := rfl; omega) fun _ _ q => q
  · rename_i e
    have ht : t.toNat < nb := ht.resolve_left fun k => e (by rw [k]; rfl)
    have hsz := h.size
    dsimp only
    rw [fld_eq B (by omega) (show (28 : UInt32).toNat < 32 by decide)]
    -- the two writes of an edge: `k` is the word of the predecessor
    have two : ∀ (k : UInt32), k = 20 ∨ k = 24 → (degree B t.toNat).toNat < 3 → ∀ a j, j < 32 → j % 4 = 0 →
        wordOf (FlatOptimizer.put (FlatOptimizer.put B t k c) t 28 (wordOf B t.toNat 28 + 1)) a j =
          if a = t.toNat ∧ j = 28 then wordOf B t.toNat 28 + 1 else if a = t.toNat ∧ j = k.toNat then c else wordOf B a j := fun k hk _ a j h1 h2 => by
      have hk : k.toNat = 20 ∨ k.toNat = 24 := by rcases hk with rfl | rfl <;> decide
      rw [wordOf_put _ _ (by omega) (by decide) rfl (by rw [size_put]; omega) a j h1 h2, wordOf_put B c (by omega) (by omega) (by omega) (by omega) a j h1 h2]; rfl
    -- what follows from the words
    have fin : ∀ (B' : ByteArray) (k : Nat), B'.size = B.size → k = 20 ∨ k = 24 ∨ k = 28 → (degree B t.toNat).toNat < 3 →
        (∀ a j, j < 32 → j % 4 = 0 → wordOf B' a j = if a = t.toNat ∧ j = 28 then wordOf B t.toNat 28 + 1 else if a = t.toNat ∧ j = k then c else wordOf B a j) →
        (degree B t.toNat = 0 ∧ k = 20 ∨ degree B t.toNat = 1 ∧ k = 24 ∨ degree B t.toNat = 2) →
        Preds B0 nb hd (fun x a => E x a ∨ (x = c.toNat ∧ a = t.toNat)) Q B' := fun B' k hz hk h3 w hd' => by
      have lw := low_succ (w := wordOf B t.toNat 28) h3
      refine ⟨hz.trans hsz, fun a ha => by rw [w a 0 (by omega) rfl, w a 4 (by omega) rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.ends a ha,
        fun a ha => ?_, fun a ha hd => ?_, fun a ha hd => ?_⟩
      · rw [w a 28 (by omega) rfl]; split
        · rename_i e; rw [e.1, lw.2]; exact h.high _ ht
        · rw [ite_eq_right (by omega)]; exact h.high a ha
      · by_cases e : a = t.toNat
        · subst e
          have dg : (degree B' t.toNat).toNat = (degree B t.toNat).toNat + 1 := by unfold degree; rw [w _ 28 (by omega) rfl, ite_eq_left ⟨rfl, rfl⟩]; exact lw.1
          have n3 : (degree B' t.toNat).toNat ≠ 3 := fun k => hd (UInt32.toNat_inj.mp k)
          have w20 := w t.toNat 20 (by omega) rfl; have w24 := w t.toNat 24 (by omega) rfl
          rcases hd' with ⟨d, rfl⟩ | ⟨d, rfl⟩ | d
          · rw [d] at dg
            have d1 : degree B' t.toNat = 1 := UInt32.toNat_inj.mp dg
            rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩] at w20
            have old := h.into _ ha (by rw [d]; decide)
            refine ⟨old.1, fun x hx => ?_⟩
            rcases hx with hx | ⟨hx, _⟩
            · obtain ⟨y, _, y2⟩ := old.2 x hx
              rcases y2 with y2 | y2
              · exact absurd d y2.2
              · rw [d] at y2; exact absurd y2.2 (by decide)
            · exact ⟨c, hx.symm, .inl ⟨w20.symm, by rw [d1]; decide⟩⟩
          · rw [d] at dg
            have d1 : degree B' t.toNat = 2 := UInt32.toNat_inj.mp dg
            rw [ite_eq_right (by omega), ite_eq_right (by omega)] at w20
            rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩] at w24
            have old := h.into _ ha (by rw [d]; decide)
            refine ⟨old.1, fun x hx => ?_⟩
            rcases hx with hx | ⟨hx, _⟩
            · obtain ⟨y, y1, y2⟩ := old.2 x hx
              rcases y2 with y2 | y2
              · exact ⟨y, y1, .inl ⟨y2.1.trans w20.symm, by rw [d1]; decide⟩⟩
              · rw [d] at y2; exact absurd y2.2 (by decide)
            · exact ⟨c, hx.symm, .inr ⟨w24.symm, d1⟩⟩
          · rw [d] at dg; exact absurd dg n3
        · have same : ∀ j, j < 32 → j % 4 = 0 → wordOf B' a j = wordOf B a j := fun j h1 h2 => by rw [w a j h1 h2, ite_eq_right (fun k => e k.1), ite_eq_right (fun k => e k.1)]
          unfold degree at hd ⊢; rw [same 28 (by omega) rfl] at hd ⊢; rw [same 20 (by omega) rfl, same 24 (by omega) rfl]
          have old := h.into a ha hd
          exact ⟨old.1, fun x hx => old.2 x (hx.resolve_right fun k => e k.2)⟩
      · by_cases e : a = t.toNat
        · subst e
          have dg : (degree B' t.toNat).toNat = (degree B t.toNat).toNat + 1 := by unfold degree; rw [w _ 28 (by omega) rfl, ite_eq_left ⟨rfl, rfl⟩]; exact lw.1
          have w20 := w t.toNat 20 (by omega) rfl; have w24 := w t.toNat 24 (by omega) rfl
          rcases hd' with ⟨d, rfl⟩ | ⟨d, rfl⟩ | d
          · rw [d] at dg
            have d1 : degree B' t.toNat = 1 := UInt32.toNat_inj.mp dg
            rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩] at w20
            exact ⟨fun _ => by rw [w20]; exact hc, fun k => absurd (d1.symm.trans k) (by decide)⟩
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at w20
            rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩] at w24
            exact ⟨fun _ => by rw [w20]; exact (h.from_ _ ha (by rw [d]; decide)).1 (by rw [d]; decide), fun _ => by rw [w24]; exact hc⟩
          · rw [d] at dg; exact absurd (UInt32.toNat_inj.mp dg) hd
        · have same : ∀ j, j < 32 → j % 4 = 0 → wordOf B' a j = wordOf B a j := fun j h1 h2 => by rw [w a j h1 h2, ite_eq_right (fun k => e k.1), ite_eq_right (fun k => e k.1)]
          unfold degree at hd ⊢; rw [same 28 (by omega) rfl] at hd ⊢; rw [same 20 (by omega) rfl, same 24 (by omega) rfl]
          exact h.from_ a ha hd
    have hd3 : (degree B t.toNat).toNat < 4 := by unfold degree; rw [low_nat]; omega
    change Preds B0 nb hd _ Q (if degree B t.toNat == 0 then _ else if degree B t.toNat == 1 then _ else if degree B t.toNat == 2 then _ else B)
    split
    · rename_i d; have d := eq_of_beq d
      exact fin _ 20 (by rw [size_put, size_put]) (by omega) (by rw [d]; decide) (two 20 (.inl rfl) (by rw [d]; decide)) (.inl ⟨d, rfl⟩)
    · split
      · rename_i d; have d := eq_of_beq d
        exact fin _ 24 (by rw [size_put, size_put]) (by omega) (by rw [d]; decide) (two 24 (.inr rfl) (by rw [d]; decide)) (.inr (.inl ⟨d, rfl⟩))
      · split
        · rename_i d; have d := eq_of_beq d
          refine fin _ 28 (by rw [size_put]) (by omega) (by rw [d]; decide) (fun a j h1 h2 => ?_) (.inr (.inr d))
          rw [wordOf_put B _ (by omega) (by decide) rfl (by omega) a j h1 h2]
          show (if a = t.toNat ∧ j = 28 then _ else _) = _
          split
          · rfl
          · rfl
        · rename_i d0 d1 d2
          have d3 : degree B t.toNat = 3 := by
            apply UInt32.toNat_inj.mp; show _ = 3
            have n : ∀ k : UInt32, (degree B t.toNat == k) ≠ true → (degree B t.toNat).toNat ≠ k.toNat := fun k h e => h (by rw [UInt32.toNat_inj.mp e]; exact beq_self_eq_true k)
            have := n 0 d0; have := n 1 d1; have := n 2 d2
            have : (0 : UInt32).toNat = 0 := rfl; have : (1 : UInt32).toNat = 1 := rfl; have : (2 : UInt32).toNat = 2 := rfl
            omega
          exact { h with into := fun a ha hd => ⟨(h.into a ha hd).1, fun x hx => (h.into a ha hd).2 x (hx.resolve_right fun k => hd (k.2 ▸ d3))⟩ }
end

end Trjitt.Ir.FlatOptimizer
