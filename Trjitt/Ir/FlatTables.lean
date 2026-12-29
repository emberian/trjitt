-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatPop
import Trjitt.Ir.FlatMade
import Trjitt.Ir.FlatSays
import Trjitt.Tactics.OpenPrivate

/-!
# The table of blocks as a whole
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

open_private Trjitt.Ir.smr_baReadU64LE_getLsbD from Trjitt.Ir.SymbolicMacroRule

/-! ## Two sets in one -/

/-- A bit of a set is a bit of its word. -/
theorem tst_word (t : ByteArray) (q : Nat) (h : 8 * (q / 64) + 8 ≤ t.size) : tst t q = (baReadU64LE t (8 * (q / 64))).toBitVec.getLsbD (q % 64) := by
  rw [smr_baReadU64LE_getLsbD t _ h _ (Nat.mod_lt _ (by decide)), show 8 * (q / 64) + q % 64 / 8 = q / 8 by omega, show q % 64 % 8 = q % 8 by omega]
  unfold tst BitSet.test; dsimp only; rw [ite_eq_left (by omega)]
  generalize t.get! (q / 8) = x
  have all : ∀ r : Fin 8, ∀ x : Fin 256, ((x.val.toUInt8 >>> r.val.toUInt8) &&& 1 == 1) = x.val.toUInt8.toBitVec.getLsbD r.val := by decide +kernel
  have := all ⟨q % 8, by omega⟩ ⟨x.toNat, x.toNat_lt⟩
  dsimp only at this; rwa [show x.toNat.toUInt8 = x from UInt8.toNat_inj.mp (UInt8.toNat_ofNat_of_lt x.toNat_lt)] at this

theorem merge_spec (u : ByteArray) (f : Nat) : ∀ (k : UInt32) (v : ByteArray), k.toNat = f → 8 * k.toNat ≤ v.size → 8 * k.toNat ≤ u.size → k.toNat < 2 ^ 26 →
    (merge u k v).size = v.size ∧ ∀ q, q / 64 < v.size / 8 → tst (merge u k v) q = (tst v q || (decide (q < 64 * k.toNat) && tst u q)) := by
  induction f with
  | zero =>
    intro k v hk _ _ _
    rw [merge, dite_eq_left (UInt32.toNat_inj.mp hk), hk]
    exact ⟨rfl, fun q _ => by simp⟩
  | succ f ih =>
    intro k v hk hs hu hl
    have e1 := pred_nat (x := k) (by omega)
    have h0 : ¬ k = 0 := fun e => by rw [e] at hk; exact absurd hk.symm (Nat.succ_ne_zero f)
    have ea : (ShiftLeft.shiftLeft (k - 1) (3 : UInt32)).toNat = 8 * f := by rw [shl3 (by omega), e1, hk]; rfl
    rw [merge, dite_eq_right h0]
    show (merge u (k - 1) (baWriteU64LE v (ShiftLeft.shiftLeft (k - 1) (3 : UInt32)).toNat (baReadU64LE v (ShiftLeft.shiftLeft (k - 1) (3 : UInt32)).toNat ||| baReadU64LE u (ShiftLeft.shiftLeft (k - 1) (3 : UInt32)).toNat))).size = _ ∧
      ∀ q, _ → tst (merge u (k - 1) (baWriteU64LE v (ShiftLeft.shiftLeft (k - 1) (3 : UInt32)).toNat (baReadU64LE v (ShiftLeft.shiftLeft (k - 1) (3 : UInt32)).toNat ||| baReadU64LE u (ShiftLeft.shiftLeft (k - 1) (3 : UInt32)).toNat))) q = _
    rw [ea]
    obtain ⟨i1, i2⟩ := ih (k - 1) (baWriteU64LE v (8 * f) (baReadU64LE v (8 * f) ||| baReadU64LE u (8 * f))) (by omega) (by rw [baWriteU64LE_size]; omega) (by omega) (by omega)
    rw [baWriteU64LE_size] at i1 i2
    refine ⟨i1, fun q hq => ?_⟩
    rw [i2 q hq, show (k - 1).toNat = f by omega, hk]
    rw [tst_word _ q (by rw [baWriteU64LE_size]; omega), tst_word v q (by omega)]
    by_cases e : q / 64 = f
    · rw [e, baReadU64LE_write_self _ _ _ (by omega), tst_word u q (by omega), e, UInt64.toBitVec_or, BitVec.getLsbD_or, decide_eq_false (by omega), decide_eq_true (by omega)]; simp
    · rw [baReadU64LE_write_disjoint _ _ _ _ (by omega)]
      by_cases e2 : q < 64 * f
      · rw [decide_eq_true e2, decide_eq_true (by omega)]
      · rw [decide_eq_false e2, decide_eq_false (by omega)]

/-! ## Long blocks cut -/

/-- `split` marks slots that hold an operation, in both sets. -/
theorem split_spec {p : PackedIrProg} (h : Sized p) (hp : ∀ q < p.numSlots, PlainAt p q) (f : Nat) : ∀ (pc len : UInt32) (v u : ByteArray), p.numSlots - pc.toNat = f →
    p.numSlots ≤ 8 * v.size → p.numSlots ≤ 8 * u.size → (∀ q < p.numSlots, tst u q = true → tst v q = true) →
    let r := split p.slots p.numSlots.toUInt32 pc len v u
    r.1.size = v.size ∧ r.2.size = u.size ∧ (∀ q, tst v q = true → tst r.1 q = true) ∧ (∀ q, tst u q = true → tst r.2 q = true) ∧ (∀ q < p.numSlots, tst r.2 q = true → tst r.1 q = true) ∧
    (∀ q, tst r.1 q = true → tst v q = true ∨ (q < p.numSlots ∧ p.getSlot q ≠ .empty)) ∧ (∀ q, tst r.2 q = true → tst u q = true ∨ (q < p.numSlots ∧ p.getSlot q ≠ .empty)) := by
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro pc len v u hf hv hu sub
    have hl := h.lt
    rw [split]
    by_cases hk : pc.toNat < p.numSlots
    · rw [ite_eq_left ((num_lt h).mpr hk)]
      have e1 := succ_nat (x := pc) (by omega)
      split
      · exact ih _ (by omega) (pc + 1) 1 v u rfl hv hu sub
      · split
        · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at c
          have ho : p.getSlot pc.toNat ≠ .empty := fun z => c.2 (by rw [lo_eq h hk]; exact (tag_zero (hp _ hk)).mpr z)
          have r1 : pc.toNat / 8 < v.size := by omega
          have r2 : pc.toNat / 8 < u.size := by omega
          obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := ih _ (by omega) (pc + 1) 1 (setBit v pc) (setBit u pc) rfl (by rw [size_setBit]; exact hv) (by rw [size_setBit]; exact hu) (fun q hq k => by
            rw [tst_setBit _ _ _ r2] at k; rw [tst_setBit _ _ _ r1]
            simp only [Bool.or_eq_true] at k ⊢; exact k.imp_left (sub q hq))
          refine ⟨a1.trans (size_setBit _ _), a2.trans (size_setBit _ _), fun q k => a3 q (tst_setBit_mono _ _ _ k), fun q k => a4 q (tst_setBit_mono _ _ _ k), a5, fun q k => ?_, fun q k => ?_⟩
          · rcases a6 q k with k | k
            · exact (tst_setBit_or _ _ _ k).imp_right fun (e : q = pc.toNat) => e ▸ ⟨hk, ho⟩
            · exact .inr k
          · rcases a7 q k with k | k
            · exact (tst_setBit_or _ _ _ k).imp_right fun (e : q = pc.toNat) => e ▸ ⟨hk, ho⟩
            · exact .inr k
        · exact ih _ (by omega) (pc + 1) (len + 1) v u rfl hv hu sub
    · rw [ite_eq_right (by rw [num_lt h]; exact hk)]
      exact ⟨rfl, rfl, fun _ k => k, fun _ k => k, sub, fun _ k => .inl k, fun _ k => .inl k⟩

/-- `split` clears nothing, whatever the sizes. -/
theorem split_mono (s : ByteArray) (n : UInt32) (f : Nat) : ∀ (pc len : UInt32) (v u : ByteArray), n.toNat - pc.toNat = f → ∀ q, tst u q = true → tst (split s n pc len v u).2 q = true := by
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro pc len v u hf q k
    rw [split]
    split
    · rename_i hk
      have d := up_one hk
      split
      · exact ih _ (hf ▸ d) _ _ _ _ rfl q k
      · split
        · exact ih _ (hf ▸ d) _ _ _ _ rfl q (tst_setBit_mono _ _ _ k)
        · exact ih _ (hf ▸ d) _ _ _ _ rfl q k
    · exact k

/-! ## The table that `edges` starts from -/

/-- The starts `v` and the table that `cut` made of them. -/
structure Made (p : PackedIrProg) (v : ByteArray) (c : Cut) : Prop where
  cuts : ∃ pc, p.numSlots.toUInt32.toNat ≤ pc ∧ Cuts v p.numSlots.toUInt32.toNat c.B.size pc c.nb.toNat c.num c.B
  room : c.B.size < 2 ^ 32
  fits : p.numSlots < 2 ^ 26 → 32 * c.nb.toNat ≤ c.B.size

theorem words_nat {p : PackedIrProg} (h : Sized p) : (ShiftRight.shiftRight (setSize p.numSlots.toUInt32) (3 : UInt32)).toNat = (p.numSlots + 63) / 64 := by
  rw [shr3_nat, setSize_nat (by rw [num_nat h]; exact h.lt), num_nat h]; omega

theorem cut_made {p : PackedIrProg} (h : Sized p) (hn : p.numSlots.toUInt32.toNat < 2 ^ 27) (v : ByteArray) (hv : 8 * ((p.numSlots + 63) / 64) ≤ v.size) (k k' : UInt32) (h1 : 1 ≤ k.toNat ∧ k.toNat ≤ 12)
    (h2 : k'.toNat ≤ 13) :
    Made p v (cut v p.numSlots.toUInt32 hn 0 0 0 false (fresh (ShiftLeft.shiftLeft p.numSlots.toUInt32 (2 : UInt32)) k)
      (fresh (ShiftLeft.shiftLeft (bits v (ShiftRight.shiftRight (setSize p.numSlots.toUInt32) (3 : UInt32)) 0 + 1) (5 : UInt32)) k')) := by
  have hN := num_nat h
  have hl := h.lt
  have hw := words_nat h
  generalize hr : ShiftLeft.shiftLeft (bits v (ShiftRight.shiftRight (setSize p.numSlots.toUInt32) (3 : UInt32)) 0 + 1) (5 : UInt32) = r
  obtain ⟨pc, p1, p2, c⟩ := cut_inv hn _ 0 0 0 false _ _ rfl (Nat.zero_le _) (Cuts.start0 (v := v) (r := r) (j := k') hn h1)
  have hB := c.sizeB
  have hsz : (fresh r k').size < 2 ^ 32 := by
    show (ElfReloc.zeroByteArray (r + ShiftLeft.shiftLeft k' (3 : UInt32)).toNat).size < _
    rw [ElfReloc.zeroByteArray_size]; exact UInt32.toNat_lt _
  refine ⟨⟨pc, p1, hB.symm ▸ c⟩, hB.symm ▸ hsz, fun hs => ?_⟩
  have hb := bits_eq v _ (ShiftRight.shiftRight (setSize p.numSlots.toUInt32) (3 : UInt32)) 0 rfl (by rw [hw]; exact hv) (by rw [hw]; show 0 + _ < _; omega)
  rw [hw, show (0 : UInt32).toNat = 0 from rfl, Nat.zero_add] at hb
  have hc := cnt_le v (64 * ((p.numSlots + 63) / 64))
  have e1 := succ_nat (x := bits v (ShiftRight.shiftRight (setSize p.numSlots.toUInt32) (3 : UInt32)) 0) (by omega)
  have er : r.toNat = 32 * (cnt v (64 * ((p.numSlots + 63) / 64)) + 1) := by rw [← hr, shl5 (by omega), e1, hb]
  have hm := cnt_mono v (a := pc) (b := 64 * ((p.numSlots + 63) / 64)) (by rw [hN] at p2; exact p2)
  have hcnt := c.count
  rw [hB, size_fresh _ _ (by omega), er]; omega

/-- The marks, the entries and the table, however often `cut` had to run. -/
structure Laid (p : PackedIrProg) (own : Bool) (v0 lead0 v lead : ByteArray) (c : Cut) : Prop where
  made : Made p v c
  size : lead.size = lead0.size
  up   : ∀ q < p.numSlots, q = 0 ∨ tst v0 q = true ∨ tst lead q = true → tst v q = true
  mono : ∀ q, tst lead0 q = true → tst lead q = true
  why  : ∀ q < p.numSlots, tst v q = true → q = 0 ∨ tst v0 q = true ∨ tst lead0 q = true ∨ p.getSlot q ≠ .empty
  only : ∀ q < p.numSlots, tst lead q = true → tst lead0 q = true ∨ (own = true ∧ p.getSlot q ≠ .empty)
  same : own = false → lead = lead0

theorem tables_laid {p : PackedIrProg} (h : Sized p) (hp : ∀ q < p.numSlots, PlainAt p q) (hn : p.numSlots.toUInt32.toNat < 2 ^ 27) (entry : UInt32) (v lead raw : ByteArray) (own : Bool)
    (hv : (setSize p.numSlots.toUInt32).toNat ≤ v.size) (hl : (setSize p.numSlots.toUInt32).toNat ≤ lead.size) :
    ∃ v' lead' c, Laid p own v lead v' lead' c ∧ tables p.numSlots.toUInt32 hn entry p.slots raw own v lead =
      if (ShiftLeft.shiftLeft c.nb (5 : UInt32)) ≤ c.B.size.toUInt32 then
        ⟨lead', (edges p.slots raw c.num lead' p.numSlots.toUInt32 c.nb 0 (barrier c.B (blockAt c.num p.numSlots.toUInt32 entry)) (fresh (ShiftLeft.shiftLeft c.nb (3 : UInt32)) 9)).B,
          (edges p.slots raw c.num lead' p.numSlots.toUInt32 c.nb 0 (barrier c.B (blockAt c.num p.numSlots.toUInt32 entry)) (fresh (ShiftLeft.shiftLeft c.nb (3 : UInt32)) 9)).H, c.nb, blockAt c.num p.numSlots.toUInt32 entry⟩
      else ⟨lead', c.B, .empty, c.nb, blockAt c.num p.numSlots.toUInt32 entry⟩ := by
  have hw := words_nat h
  have hlt := h.lt
  have hpos := h.pos
  have es : (setSize p.numSlots.toUInt32).toNat = 8 * ((p.numSlots + 63) / 64) := by rw [setSize_nat hn, num_nat h]
  rw [es] at hv hl
  obtain ⟨m1, m2⟩ := merge_spec lead _ (ShiftRight.shiftRight (setSize p.numSlots.toUInt32) (3 : UInt32)) (setBit v 0) rfl (by rw [hw, size_setBit]; exact hv) (by rw [hw]; exact hl) (by rw [hw]; omega)
  rw [size_setBit] at m1 m2; rw [hw] at m2
  have hm : ∀ q < p.numSlots, tst (merge lead (ShiftRight.shiftRight (setSize p.numSlots.toUInt32) (3 : UInt32)) (setBit v 0)) q = true ↔ q = 0 ∨ tst v q = true ∨ tst lead q = true := fun q hq => by
    rw [m2 q (by omega), tst_setBit v 0 q (by show 0 / 8 < _; omega), decide_eq_true (show q < 64 * ((p.numSlots + 63) / 64) by omega), Bool.true_and]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((a | a) | a)
      · exact .inr (.inl a)
      · exact .inl a
      · exact .inr (.inr a)
    · rintro (a | a | a)
      · exact .inl (.inr a)
      · exact .inl (.inl a)
      · exact .inr a
  unfold tables; dsimp only
  generalize merge lead (ShiftRight.shiftRight (setSize p.numSlots.toUInt32) (3 : UInt32)) (setBit v 0) = v1 at m1 hm ⊢
  have M := cut_made h hn v1 (by rw [m1]; exact hv) 1 2 (by decide) (by decide)
  split
  · rename_i c; simp only [Bool.and_eq_true] at c
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := split_spec h hp _ 0 0 v1 lead rfl (by omega) (by omega) (fun q hq k => (hm q hq).mpr (.inr (.inr k)))
    have M2 := cut_made h hn (split p.slots p.numSlots.toUInt32 0 0 v1 lead).1 (by rw [a1, m1]; exact hv) 12 13 (by decide) (by decide)
    refine ⟨_, _, _, ⟨M2, a2, fun q hq k => ?_, a4, fun q hq k => ?_, fun q hq k => (a7 q k).imp_right fun k => ⟨c.2, k.2⟩, fun k => by rw [k] at c; exact absurd c.2 (by decide)⟩, rfl⟩
    · rcases k with k | k | k
      · exact a3 q ((hm q hq).mpr (.inl k))
      · exact a3 q ((hm q hq).mpr (.inr (.inl k)))
      · exact a5 q hq k
    · rcases a6 q k with k | k
      · exact ((hm q hq).mp k).imp_right (Or.imp_right .inl)
      · exact .inr (.inr (.inr k.2))
  · exact ⟨_, _, _, ⟨M, rfl, fun q hq k => (hm q hq).mpr k, fun _ k => k, fun q hq k => ((hm q hq).mp k).imp_right (Or.imp_right .inl), fun _ _ k => .inl k, fun _ => rfl⟩, rfl⟩

end Trjitt.Ir.FlatOptimizer
