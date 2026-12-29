-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatEdged
import Trjitt.Ir.FlatDegrees

/-!
# The finished table

After the last round of `edges` the table says what `Blocks` and `Links` promise to the later walks.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

/-! ## The last word of a block -/

theorem shl16_mask (x m : UInt32) (h : 0xFFFF &&& m = m) : (ShiftLeft.shiftLeft x (16 : UInt32)) &&& m = 0 := by
  have e : (ShiftLeft.shiftLeft x (16 : UInt32)) &&& 0xFFFF = 0 := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, show (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    show (x <<< (16 : UInt32)).toNat % 2 ^ 16 = 0
    rw [UInt32.toNat_shiftLeft, show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftLeft_eq]; omega
  rw [← h, ← UInt32.and_assoc, e, UInt32.zero_and]
/-- Under a mask that leaves out the degree, only the public bit is left below the tag. -/
theorem cap_mask {p : PackedIrProg} {lead B0 : ByteArray} {c : Nat} {w : UInt32} (h : w &&& UP = capOf p lead B0 c) (m : UInt32) (h1 : UP &&& m = m) (h2 : 0xFFFF &&& m = m) :
    w &&& m = (if tst lead (first B0 c) then 4 else 0) &&& m := by
  have e : w &&& m = (w &&& UP) &&& m := by rw [UInt32.and_assoc, h1]
  rw [e, h]; unfold capOf; rw [UInt32.or_comm, or_mask (shl16_mask _ _ h2)]
theorem cap_tag {p : PackedIrProg} {lead B0 : ByteArray} {c : Nat} {w : UInt32} (h : w &&& UP = capOf p lead B0 c) : w >>> (16 : UInt32) = tagOf (p.getSlotRaw (stop B0 c - 1)).1 := by
  have ht : (tagOf (p.getSlotRaw (stop B0 c - 1)).1).toNat < 256 := by rw [tag_nat]; exact UInt8.toNat_lt _
  have h := congrArg UInt32.toNat h
  rw [up_nat] at h; unfold capOf at h
  generalize tagOf (p.getSlotRaw (stop B0 c - 1)).1 = T at ht h ⊢
  have hl : ∀ b : Bool, (if b then (4 : UInt32) else 0).toNat < 2 ^ 16 := by decide
  have hl := hl (tst lead (first B0 c))
  generalize (if tst lead (first B0 c) then (4 : UInt32) else 0) = L at hl h
  have es : (ShiftLeft.shiftLeft T (16 : UInt32)).toNat = T.toNat <<< 16 := by
    show (T <<< (16 : UInt32)).toNat = _
    rw [UInt32.toNat_shiftLeft, show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [UInt32.toNat_or, es, ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq] at h
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_shiftRight, show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftRight_eq_div_pow]; omega

theorem Plain.up {p : PackedIrProg} (h : Plain 19 p) : Plain 27 p := { h with tags := fun q hq => UInt32.le_iff_toNat_le.mpr (Nat.le_trans (UInt32.le_iff_toNat_le.mp (h.tags q hq)) (by decide)) }

section
variable {p : PackedIrProg} {v num raw lead B0 : ByteArray} {nb : UInt32} (G : Given p v num raw B0 nb)
include G

/-- An operation that leads to the start of a block is the last of its own. -/
theorem Given.from_end (hw : ∀ c < nb.toNat, ∀ d w, p.getSlot (stop B0 c - 1) ≠ .lddw d w) {b q : Nat} (hb : b < nb.toNat) (hq : q < p.numSlots) (e : HasFlowEdge p q (first B0 b)) :
    ∃ c < nb.toNat, first B0 c ≤ q ∧ EndsAt p B0 c q := by
  obtain ⟨c, hc, h1, h2⟩ := G.tiles.find hq
  refine ⟨c, hc, h1, ?_⟩
  cases ht : (p.getSlot q).isBlockTerminator with
  | true => exact .inl (G.ends hc h1 h2 (.inl ht)).symm
  | false =>
    rcases step_edge G.pl.up hq ht e with k | ⟨k, d, w, o⟩
    · exact .inl (G.tiles.ends_at hc h1 h2 (.inl ⟨b, hb, k⟩)).symm
    · have := G.tiles.inside hb hc (by omega)
      by_cases k2 : stop B0 c = q + 1
      · exact absurd o (by have := hw c hc d w; rwa [k2, Nat.add_sub_cancel] at this)
      · exact .inr ⟨by omega, (G.pl.wide q hq d w o).2⟩

theorem Edged.blocks {B H l : ByteArray} (st : Edged p lead B0 nb.toNat nb.toNat B H) (hl : ∀ t < p.numSlots, (withLead p l).isLeader t = tst lead t)
    (hv : ∀ t < p.numSlots, tst lead t = true → tst v t = true) (he : tst v p.entryPc = true) :
    Blocks (withLead p l) B nb.toNat ∧ Links (withLead p l) B H nb.toNat ∧ Clear B nb.toNat 0xF8 := by
  have P := st.preds
  have ef : ∀ b < nb.toNat, first B b = first B0 b := fun b hb => by unfold first; rw [(P.ends b hb).1]
  have es : ∀ b < nb.toNat, stop B b = stop B0 b := fun b hb => by unfold stop; rw [(P.ends b hb).2]
  have hg : ∀ b < nb.toNat, wordOf B b 28 &&& UP = capOf p lead B0 b := fun b hb => by rw [P.high b hb, ite_eq_left hb]
  have T := G.tiles
  have hp := T.pos
  have up : ∀ {t}, IsStart B0 nb.toNat t → IsStart B nb.toNat t := fun ⟨b, hb, e⟩ => ⟨b, hb, (ef b hb).trans e⟩
  refine ⟨{
    pos := hp
    size := by rw [P.size]; exact G.tiled.size
    zero := by rw [ef 0 hp]; exact T.zero
    lt := fun b hb => by rw [ef b hb, es b hb]; exact T.lt b hb
    next := fun b hb => by rw [es b (by omega), ef (b + 1) hb]; exact T.next b hb
    last := by rw [es _ (by omega)]; exact T.last
    whole := fun b hb => by rw [es b hb]; exact st.whole b hb
    leaves := fun q hq hc => up (G.start hq (G.leaves q hq hc))
    jumps := fun q hq t ht hb he => up (G.start ht (G.jumps q hq t ht hb he))
    callee := fun q hq c hc hn hx => up (G.start hn (G.callee q hq c hc hn hx))
    entry := up (G.start G.pl.entry he)
    lead := fun t ht k => up (G.start ht (hv t ht ((hl t ht).symm.trans k)))
    tag := fun b hb k _ _ => by
      rw [es b hb]
      have e := cap_tag (hg b hb)
      exact ⟨fun h => e.symm.trans h, fun h => e.trans h⟩
    pub := fun b hb k => by
      rw [ef b hb, hl _ (T.first_num hb)] at k
      rw [cap_mask (hg b hb) 4 (by decide) (by decide), k]; decide
    into := fun b hb hd => ?_
    from_ := P.from_ }, fun b hb t ht hc => ?_, fun b hb => ?_⟩
  · obtain ⟨h1, h2⟩ := P.into b hb hd
    rw [ef b hb]
    refine ⟨⟨fun e => h1 (.inl e), fun q e r => ?_, fun _ q hq c hc e => ?_⟩, fun q hq e => ?_⟩
    · have := T.first_num hb
      obtain ⟨c, hc, h3, h4⟩ := T.find (q := q) (by omega)
      have h5 := G.ends hc h3 h4 (.inr r)
      exact h1 (.inr ⟨c, hc, .inl ⟨by omega, by rw [h5, Nat.add_sub_cancel]; exact r⟩⟩)
    · have hc : p.getSlot q = .callImm c := hc
      obtain ⟨a, ha, h3, h4⟩ := T.find hq
      have h5 := G.ends ha h3 h4 (.inl (by rw [hc]; rfl))
      exact h1 (.inr ⟨a, ha, .inr ⟨c, by rw [h5, Nat.add_sub_cancel]; exact hc, e⟩⟩)
    · obtain ⟨c, hc, h3, h4⟩ := G.from_end st.whole hb hq e
      obtain ⟨x, hx, h5⟩ := h2 c ⟨hc, q, h3, h4, e⟩
      refine ⟨x, by omega, ?_, h5⟩
      unfold EndsAt; rw [hx, es c hc]; exact h4
  · rw [es b hb, ef t ht] at hc
    exact st.lists.mem b hb t ht hc
  · rw [cap_mask (hg b hb) 0xF8 (by decide) (by decide)]
    generalize tst lead (first B0 b) = c; revert c; decide
end

end Trjitt.Ir.FlatOptimizer
