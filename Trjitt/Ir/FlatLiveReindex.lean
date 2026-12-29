-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveSettle

/-!
# Chains do not change liveness

`settle` reads the slots after `chains`, `backward` those before. A window access asks and writes the same registers whatever its window; so a table fits one program as it fits the other.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.IrOpView (byte0 byte1 byte2 byte3)
open Trjitt.Ir.DeadStoreAndCopyDce (deadAt pureDefDst)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

theorem inside_congr {a b : UInt64} (e : UInt8) (h1 : dstOf a = dstOf b) (h2 : srcOf a = srcOf b) (y : UInt32) : inside e a y = inside e b y := by
  unfold inside skips through; rw [h1, h2]
theorem reindex_words {a b : IrOpView} (h : WinReindexSlotRel a b) : effOp a = effOp b ∧ dstOf a.encodeSlot.1 = dstOf b.encodeSlot.1 ∧ srcOf a.encodeSlot.1 = srcOf b.encodeSlot.1 ∧ tagNo a = tagNo b := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals exact ⟨rfl, by rw [dst_eq, dst_eq]; simp only [IrOpView.encodeSlot, IrOpView.byte2_packLo], by rw [src_eq, src_eq]; simp only [IrOpView.encodeSlot, IrOpView.byte3_packLo], rfl⟩
theorem reindex_end {a b : IrOpView} (h : WinReindexSlotRel a b) (hb : (tagNo b).toNat ≤ 18) : a = b := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩
  · rfl
  all_goals exact absurd hb (by simp only [tagNo]; decide)

section
variable {p : PackedIrProg} (h : Plain 27 p) {s : ByteArray} (hs : Chained p s)
include h hs

theorem chained_plain : Plain 27 (withSlots p s) := by
  have hz : s.size = p.slots.size := hs.rel.hdr.slotsSz_eq
  have tag : ∀ q < p.numSlots, tagOf ((withSlots p s).getSlotRaw q).1 = tagOf (p.getSlotRaw q).1 := fun q hq => by
    rw [(hs.plain q hq).tag, (h.at_ q hq).tag, (reindex_words (hs.rel.slotRel q)).2.2.2]
  refine ⟨⟨hz.trans h.slots, h.lt, h.pos, h.entry⟩, hs.plain, fun q hq => by rw [tag q hq]; exact h.tags q hq, fun q hq d v e => ?_⟩
  obtain ⟨a, b⟩ := h.wide q hq d v (((hs.flow.at_ q).wide d v).mp e)
  exact ⟨a, (hs.flow.at_ (q + 1)).empty.mpr b⟩

theorem noCallee_eq (c : UInt32) : noCallee s c = noCallee p.slots c := by
  have hz : s.size = p.slots.size := hs.rel.hdr.slotsSz_eq
  unfold noCallee; rw [hz]
  by_cases hc : (c <<< 4).toNat < p.slots.size
  · have e : (c <<< 4).toNat = 16 * (c.toNat % 2 ^ 28) := by
      show (HShiftLeft.hShiftLeft c (4 : UInt32)).toNat = _
      rw [UInt32.toNat_shiftLeft, show (4 : UInt32).toNat % 32 = 4 from rfl, Nat.shiftLeft_eq]; omega
    have hlt := h.lt; have hsz := h.slots
    obtain ⟨q, e'⟩ : ∃ q : UInt32, q.toNat = c.toNat % 2 ^ 28 := ⟨_, nat_u32 (n := c.toNat % 2 ^ 28) (by omega)⟩
    have ec : c <<< 4 = q <<< 4 := UInt32.toNat_inj.mp (by rw [e, shl4 (by omega), e'])
    have hq : q.toNat < p.numSlots := by omega
    have t1 : tagOf (r64 s (q <<< 4)) = (tagNo ((withSlots p s).getSlot q.toNat)).toUInt32 := tag_op (p := withSlots p s) (chained_plain h hs) (q := q) hq
    rw [ec, tag_op h hq, t1, (reindex_words (hs.rel.slotRel _)).2.2.2]
  · rw [decide_eq_false hc, Bool.false_and, Bool.false_and]

theorem step_eq (x : UInt8) (f : UInt32 → UInt32) {q : UInt32} (hq : q.toNat < p.numSlots) : stepF s (effects.push x) f q = stepF p.slots (effects.push x) f q := by
  have hP := chained_plain h hs
  have hr := hs.rel.slotRel q.toNat
  obtain ⟨w1, w2, w3, w4⟩ := reindex_words hr
  by_cases hi : 10 ≤ (tagNo (p.getSlot q.toNat)).toNat ∧ (tagNo (p.getSlot q.toNat)).toNat ≤ 18
  · have e1 := step_end hP (q := q) hq x f (by rw [w4]; exact hi)
    have e2 := step_end h hq x f hi
    refine e1.trans (.trans ?_ e2.symm)
    have eo := reindex_end hr hi.2
    have ec : calleeOf s q = calleeOf p.slots q := by
      unfold calleeOf
      rw [hi_code h hq, show r64 s ((q <<< 4) + 8) = _ from hi_code hP (q := q) hq, eo]
    show endF s _ f q _ ((withSlots p s).getSlot q.toNat).encodeSlot.1 = _
    rw [eo]; unfold endF; rw [ec, noCallee_eq h hs]
  · have e1 := step_inside hP (q := q) hq x f (by rw [w4]; exact hi)
    have e2 := step_inside h hq x f hi
    refine e1.trans (.trans ?_ e2.symm)
    rw [w1]; exact inside_congr _ w2 w3 _

theorem Fine.chained {x : UInt8} {L : ByteArray} (hf : Fine p.slots (effects.push x) p.numSlots L) : Fine s (effects.push x) p.numSlots L :=
  ⟨hf.toShape, fun q hq => by rw [step_eq h hs x _ hq]; exact hf.low q hq⟩
theorem Sat.chained {x : UInt8} {L : ByteArray} {q : UInt32} (hq : q.toNat < p.numSlots) (hf : Sat p.slots (effects.push x) p.numSlots L q) : Sat s (effects.push x) p.numSlots L q := by
  unfold Sat; rw [step_eq h hs x _ hq]; exact hf

theorem _root_.Trjitt.Ir.FlatOptimizer.Outline.chained {B : ByteArray} {nb : Nat} (o : Outline p B nb) : Outline (withSlots p s) B nb := by
  have f := hs.flow
  refine ⟨o.pos, o.size, o.zero, o.lt, o.next, o.last, fun b hb d v e => ?_, fun q hq e => ?_, fun q hq t ht e fl => ?_, fun q hq c e hc hne => ?_, fun b hb k h1 h2 => ?_⟩
  · exact o.whole b hb d v (((f.at_ _).wide d v).mp e)
  · exact o.leaves q hq ((f.at_ q).term ▸ e)
  · exact o.jumps q hq t ht ((f.at_ q).term ▸ e) ((f.edge q t).mp fl)
  · exact o.callee q hq c ((f.callee q c).mp e) hc fun e => hne ((f.at_ _).empty.mpr e)
  · have hq : stop B b - 1 < p.numSlots := by have := o.below hb; have := o.lt b hb; omega
    rw [o.tag b hb k h1 h2, (hs.plain _ hq).tag, (h.at_ _ hq).tag, (reindex_words (hs.rel.slotRel _)).2.2.2]

end

theorem reindex_pure {a b : IrOpView} (h : WinReindexSlotRel a b) : pureDefDst a = pureDefDst b := by
  rcases h with rfl | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ <;> rfl
theorem Dead.chained {p : PackedIrProg} {s : ByteArray} (hs : Chained p s) {L : ByteArray} {k : Nat} : Dead (withSlots p s) L k ↔ Dead p L k := by
  unfold Dead; rw [reindex_pure (hs.rel.slotRel k)]

end Trjitt.Ir.FlatOptimizer.Live
