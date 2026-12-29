-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatWords

/-!
# The order of the blocks

`dfs` sets bit 8 of the last word of blocks and nothing else in the table. Where it goes, and that it goes everywhere, matters to no proof.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

/-- Two tables that differ in bit 8 of the last words at most. -/
structure Ordered (nb : Nat) (B' B : ByteArray) : Prop where
  size  : B'.size = B.size
  words : ∀ b < nb, ∀ k, k % 4 = 0 → k ≤ 24 → wordOf B' b k = wordOf B b k
  flags : ∀ b < nb, wordOf B' b 28 &&& 0xFFFFFFF7 = wordOf B b 28 &&& 0xFFFFFFF7

theorem Ordered.refl (nb : Nat) (B : ByteArray) : Ordered nb B B := ⟨rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem Ordered.trans {nb : Nat} {A B C : ByteArray} (h : Ordered nb A B) (k : Ordered nb B C) : Ordered nb A C :=
  ⟨h.size.trans k.size, fun b hb j h1 h2 => (h.words b hb j h1 h2).trans (k.words b hb j h1 h2), fun b hb => (h.flags b hb).trans (k.flags b hb)⟩

/-- Bits outside of a mask do not show under it. -/
theorem or_mask {w c m : UInt32} (h : c &&& m = 0) : (w ||| c) &&& m = w &&& m := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  have h := congrArg (fun x : UInt32 => x.toBitVec.getLsbD i) h
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at h ⊢
  have z : (0 : UInt32).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
  rw [z] at h
  revert h; generalize w.toBitVec.getLsbD i = a; generalize c.toBitVec.getLsbD i = b; generalize m.toBitVec.getLsbD i = d
  revert a b d; decide

/-- Any number names a block of the table or a place behind it. -/
theorem Ordered.mark (nb : Nat) (B : ByteArray) (b : UInt32) (hs : 32 * nb ≤ B.size) : Ordered nb (put B b 28 (fld B b 28 ||| 8)) B := by
  have e : (ShiftLeft.shiftLeft b (5 : UInt32) + 28).toNat = 32 * (b.toNat % 2 ^ 27) + 28 := by
    rw [SlabCursor.u32_add_toNat (k := 28) (by rw [shl5_mod]; show _ + 28 < _; omega), shl5_mod]; rfl
  have ep : put B b 28 (fld B b 28 ||| 8) = baWriteU32LE B (32 * (b.toNat % 2 ^ 27) + 28) (wordOf B (b.toNat % 2 ^ 27) 28 ||| 8) := by
    show baWriteU32LE B (ShiftLeft.shiftLeft b (5 : UInt32) + 28).toNat (baReadU32LE B (ShiftLeft.shiftLeft b (5 : UInt32) + 28).toNat ||| 8) = _
    rw [e]; rfl
  rw [ep]; generalize b.toNat % 2 ^ 27 = a
  refine ⟨baWriteU32LE_size .., fun c _ k h4 hk => baReadU32LE_write_disjoint _ _ _ _ (by omega), fun c hc => ?_⟩
  by_cases h : c = a
  · subst h; unfold wordOf; rw [baReadU32LE_write_self _ _ _ (by omega), or_mask (c := 8) (by decide)]
  · unfold wordOf; rw [baReadU32LE_write_disjoint _ _ _ _ (by omega)]

theorem visit_ordered {nb : Nat} {B0 B st : ByteArray} {sp b : UInt32} {k : ByteArray → ByteArray → UInt32 → Order} (hs : 32 * nb ≤ B0.size) (h : Ordered nb B B0)
    (hk : ∀ B' st sp, Ordered nb B' B0 → Ordered nb (k B' st sp).B B0) : Ordered nb (visit B st sp b k).B B0 := by
  unfold visit; dsimp only
  split
  · exact hk _ _ _ h
  · split
    · exact hk _ _ _ ((Ordered.mark nb B b (h.size ▸ hs)).trans h)
    · exact hk _ _ _ h

theorem dfs_ordered (nb : UInt32) (B0 : ByteArray) (hs : 32 * nb.toNat ≤ B0.size) (f : Nat) :
    ∀ (fuel : UInt32), fuel.toNat = f → ∀ (root : UInt32) (B st order : ByteArray) (sp left : UInt32), Ordered nb.toNat B B0 → Ordered nb.toNat (dfs nb fuel root B st order sp left).B B0 := by
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro fuel hf root B st order sp left h
    rw [dfs]; dsimp only
    split
    · exact h
    · rename_i hz
      have ih := ih (fuel - 1).toNat (hf ▸ down_one hz) (fuel - 1) rfl
      split
      · split
        · exact ih _ _ _ _ _ _ h
        · exact visit_ordered hs h fun _ _ _ h => visit_ordered hs h fun _ _ _ h => visit_ordered hs h fun _ _ _ h => ih _ _ _ _ _ _ h
      · split
        · split
          · exact ih _ _ _ _ _ _ ((Ordered.mark nb.toNat B root (h.size ▸ hs)).trans h)
          · exact ih _ _ _ _ _ _ h
        · exact h

theorem dfs_ok (nb fuel root : UInt32) (B st order : ByteArray) (sp left : UInt32) (h : 32 * nb.toNat ≤ B.size) (hn : nb.toNat < 2 ^ 27) :
    let r := dfs nb fuel root B st order sp left
    r.B.size = B.size ∧ (∀ b < nb.toNat, ∀ k, k % 4 = 0 → k ≤ 24 → wordOf r.B b k = wordOf B b k) ∧
    ∀ b < nb.toNat, wordOf r.B b 28 &&& 0xFFFFFFF7 = wordOf B b 28 &&& 0xFFFFFFF7 :=
  let o := dfs_ordered nb B h _ fuel rfl root B st order sp left (.refl _ B)
  ⟨o.size, o.words, o.flags⟩

/-! ## A table with the same blocks, edges, degrees and tags -/

theorem and_sub {a b m k : UInt32} (h : a &&& m = b &&& m) (hk : m &&& k = k) : a &&& k = b &&& k := by
  rw [← hk, ← UInt32.and_assoc, ← UInt32.and_assoc, h]
theorem high_sub {a b : UInt32} (h : a &&& 0xFFFF0007 = b &&& 0xFFFF0007) : a >>> 16 = b >>> 16 := by
  have h := and_sub (k := 0xFFFF0000) h (by decide)
  have e (x : UInt32) : (x &&& 0xFFFF0000) >>> 16 = x >>> 16 := by
    apply UInt32.toNat_inj.mp
    have hx : (x >>> (16 : UInt32)).toNat < 2 ^ 16 := by
      rw [UInt32.toNat_shiftRight, show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftRight_eq_div_pow]; have := x.toNat_lt; omega
    rw [UInt32.toNat_shiftRight, UInt32.toNat_and, Nat.shiftRight_and_distrib, ← UInt32.toNat_shiftRight,
      show (0xFFFF0000 : UInt32).toNat >>> ((16 : UInt32).toNat % 32) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  rw [← e a, ← e b, h]

theorem Blocks.same {p : PackedIrProg} {B' B : ByteArray} {nb : Nat} (h : Blocks p B nb) (hs : ∀ b < nb, wordOf B' b 20 = wordOf B b 20 ∧ wordOf B' b 24 = wordOf B b 24)
    (ht : SameTable B' B nb) : Blocks p B' nb := by
  have ef : ∀ b < nb, first B' b = first B b := fun b hb => by unfold first; rw [(ht.ends b hb).1]
  have es : ∀ b < nb, stop B' b = stop B b := fun b hb => by unfold stop; rw [(ht.ends b hb).2]
  have ed : ∀ b < nb, degree B' b = degree B b := fun b hb => and_sub (ht.flags b hb) (by decide)
  have st : ∀ {t}, IsStart B nb t → IsStart B' nb t := fun ⟨b, hb, e⟩ => ⟨b, hb, (ef b hb).trans e⟩
  have := h.pos
  exact {
    pos := h.pos
    size := by rw [ht.size]; exact h.size
    zero := by rw [ef 0 h.pos]; exact h.zero
    lt := fun b hb => by rw [ef b hb, es b hb]; exact h.lt b hb
    next := fun b hb => by rw [es b (by omega), ef (b + 1) hb]; exact h.next b hb
    last := by rw [es _ (by omega)]; exact h.last
    whole := fun b hb => by rw [es b hb]; exact h.whole b hb
    leaves := fun q hq hc => st (h.leaves q hq hc)
    jumps := fun q hq t ht hb he => st (h.jumps q hq t ht hb he)
    callee := fun q hq c hc hn he => st (h.callee q hq c hc hn he)
    entry := st h.entry
    lead := fun t ht hl => st (h.lead t ht hl)
    tag := fun b hb k h1 h2 => by rw [es b hb, high_sub (ht.flags b hb)]; exact h.tag b hb k h1 h2
    pub := fun b hb hl => by rw [and_sub (ht.flags b hb) (k := 4) (by decide)]; exact h.pub b hb (ef b hb ▸ hl)
    into := fun b hb hd => by
      rw [ed b hb] at hd ⊢; rw [ef b hb, (hs b hb).1, (hs b hb).2]
      obtain ⟨h1, h2⟩ := h.into b hb hd
      refine ⟨h1, fun q hq he => ?_⟩
      obtain ⟨a, ha, h3, h4⟩ := h2 q hq he
      exact ⟨a, ha, by unfold EndsAt; rw [es _ ha]; exact h3, h4⟩
    from_ := fun b hb hd => by rw [ed b hb] at hd ⊢; rw [(hs b hb).1, (hs b hb).2]; exact h.from_ b hb hd }

#trjitt_verify_axioms dfs_ok
#trjitt_verify_axioms Blocks.same

end Trjitt.Ir.FlatOptimizer
