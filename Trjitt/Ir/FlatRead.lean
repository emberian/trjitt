-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatSlots
import Trjitt.Ir.FlatOrder
import Trjitt.Backend.OpHeads

/-!
# What the walk over the slots has read

`Read p R k fl v`: after the slots below `k`, `v` marks where they end blocks and where they go, and `fl` says which calls there are. `R`: slots that the text returns to.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

/-! ## Words -/

/-- A range of tags, as the walks ask for it. -/
theorem rng {tag a w : UInt32} (ht : tag.toNat < 256) (ha : a.toNat < 256) (hw : w.toNat < 256) : tag - a < w ↔ a.toNat ≤ tag.toNat ∧ tag.toNat < a.toNat + w.toNat := by
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub]; omega
theorem or_self_mask (w c : UInt32) : (w ||| c) &&& c = c := by
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  generalize w.toBitVec.getLsbD i = a; generalize c.toBitVec.getLsbD i = b; revert a b; decide

/-- The flags after the slots below `k`. -/
structure Flags (p : PackedIrProg) (k : Nat) (fl : UInt32) : Prop where
  calls : fl &&& 3 ≠ 0 ↔ ∃ q < k, (∃ c, p.getSlot q = .callImm c) ∨ ∃ r, p.getSlot q = .callReg r
  callx : fl &&& 2 ≠ 0 ↔ ∃ q < k, ∃ r, p.getSlot q = .callReg r
  four  : fl &&& 4 = 0

theorem Flags.zero (p : PackedIrProg) : Flags p 0 0 := ⟨⟨fun h => absurd rfl h, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩, ⟨fun h => absurd rfl h, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩, rfl⟩
theorem below_succ {P : Nat → Prop} {k : Nat} : (∃ q < k + 1, P q) ↔ (∃ q < k, P q) ∨ P k :=
  ⟨fun ⟨q, h, e⟩ => by
    by_cases c : q = k
    · exact .inr (c ▸ e)
    · exact .inl ⟨q, by omega, e⟩, fun h => h.elim (fun ⟨q, h, e⟩ => ⟨q, by omega, e⟩) fun e => ⟨k, by omega, e⟩⟩
theorem Flags.same {p : PackedIrProg} {k : Nat} {fl : UInt32} (h : Flags p k fl) (h1 : ∀ c, p.getSlot k ≠ .callImm c) (h2 : ∀ r, p.getSlot k ≠ .callReg r) : Flags p (k + 1) fl where
  calls := h.calls.trans (Iff.trans ⟨Or.inl, fun e => e.resolve_right fun e => e.elim (fun ⟨c, e⟩ => h1 c e) (fun ⟨r, e⟩ => h2 r e)⟩ below_succ.symm)
  callx := h.callx.trans (Iff.trans ⟨Or.inl, fun e => e.resolve_right (fun ⟨r, e⟩ => h2 r e)⟩ below_succ.symm)
  four := h.four
theorem Flags.imm {p : PackedIrProg} {k : Nat} {fl : UInt32} (h : Flags p k fl) {c : UInt32} (o : p.getSlot k = .callImm c) : Flags p (k + 1) (fl ||| 1) := by
  refine ⟨⟨fun _ => ⟨k, by omega, .inl ⟨c, o⟩⟩, fun _ e => ?_⟩, ?_, by rw [or_mask (by decide)]; exact h.four⟩
  · have := (or_self_mask fl 1).symm.trans (and_sub (b := 0) (m := 3) (k := 1) (e.trans rfl) (by decide)); exact absurd this (by decide)
  · rw [or_mask (by decide)]
    exact h.callx.trans (Iff.trans ⟨Or.inl, fun e => e.resolve_right (fun ⟨r, e⟩ => by rw [o] at e; cases e)⟩ below_succ.symm)
theorem Flags.reg {p : PackedIrProg} {k : Nat} {fl : UInt32} (h : Flags p k fl) {r : Reg} (o : p.getSlot k = .callReg r) : Flags p (k + 1) (fl ||| 2) := by
  have e2 := or_self_mask fl 2
  refine ⟨⟨fun _ => ⟨k, by omega, .inr ⟨r, o⟩⟩, fun _ e => ?_⟩, ⟨fun _ => ⟨k, by omega, r, o⟩, fun _ e => ?_⟩, by rw [or_mask (by decide)]; exact h.four⟩
  · have := e2.symm.trans (and_sub (b := 0) (m := 3) (k := 2) (e.trans rfl) (by decide)); exact absurd this (by decide)
  · rw [e2] at e; exact absurd e (by decide)

/-! ## The marks -/

structure Read (p : PackedIrProg) (R : Nat → Prop) (k : Nat) (fl : UInt32) (v : ByteArray) : Prop where
  le     : k ≤ p.numSlots
  room   : ∀ t < p.numSlots, t / 8 < v.size
  flags  : Flags p k fl
  tags   : ∀ q < k, tagOf (p.getSlotRaw q).1 ≤ 19
  wide   : ∀ q < k, ∀ d w, p.getSlot q = .lddw d w → q + 1 < p.numSlots ∧ p.getSlot (q + 1) = .empty
  leaves : ∀ q < k, q + 1 < p.numSlots → (p.getSlot q).isBlockTerminator = true ∨ R q → tst v (q + 1) = true
  jumps  : ∀ q < k, ∀ t < p.numSlots, (p.getSlot q).isBlockTerminator = true → HasFlowEdge p q t → tst v t = true
  callee : ∀ q < k, ∀ c, p.getSlot q = .callImm c → c.toNat < p.numSlots → p.getSlot c.toNat ≠ .empty → tst v c.toNat = true

/-- One more slot. -/
theorem Read.next {p : PackedIrProg} {R : Nat → Prop} {k : Nat} {fl fl' : UInt32} {v v' : ByteArray} (h : Read p R k fl v) (hk : k < p.numSlots) (hs : v'.size = v.size)
    (up : ∀ q, tst v q = true → tst v' q = true) (hf : Flags p (k + 1) fl') (ht : tagOf (p.getSlotRaw k).1 ≤ 19)
    (hw : ∀ d w, p.getSlot k = .lddw d w → k + 1 < p.numSlots ∧ p.getSlot (k + 1) = .empty)
    (hl : k + 1 < p.numSlots → (p.getSlot k).isBlockTerminator = true ∨ R k → tst v' (k + 1) = true)
    (hj : ∀ t < p.numSlots, (p.getSlot k).isBlockTerminator = true → HasFlowEdge p k t → tst v' t = true)
    (hc : ∀ c, p.getSlot k = .callImm c → c.toNat < p.numSlots → p.getSlot c.toNat ≠ .empty → tst v' c.toNat = true) : Read p R (k + 1) fl' v' := by
  have split_ : ∀ q, q < k + 1 → q < k ∨ q = k := fun q h => by omega
  refine ⟨hk, fun t ht => by rw [hs]; exact h.room t ht, hf, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;> rcases split_ q hq with e | rfl
  · exact h.tags q e
  · exact ht
  · exact h.wide q e
  · exact hw
  · exact fun a b => up _ (h.leaves q e a b)
  · exact hl
  · exact fun t a b c => up _ (h.jumps q e t a b c)
  · exact hj
  · exact fun c a b d => up _ (h.callee q e c a b d)
  · exact hc

theorem Read.plain {p : PackedIrProg} {R : Nat → Prop} {fl : UInt32} {v : ByteArray} (h : Sized p) (hp : ∀ q < p.numSlots, PlainAt p q) (r : Read p R p.numSlots fl v) : Plain 19 p :=
  { h with at_ := hp, tags := r.tags, wide := r.wide }
theorem Read.marked {p : PackedIrProg} {R : Nat → Prop} {fl : UInt32} {v : ByteArray} (h : Sized p) (hs : v.size = (setSize p.numSlots.toUInt32).toNat) (r : Read p R p.numSlots fl v)
    (hr : ∀ q < p.numSlots, Returns p q → (p.getSlot q).isBlockTerminator = true ∨ R q) : Marked p v := by
  have hl := h.lt
  have n32 : ∀ q, q ≤ p.numSlots → q.toUInt32.toNat = q := fun q hq => nat_u32 (by omega)
  exact {
    size := by rw [hs]; omega
    leaves := fun q hq hc => by rw [bit_eq, n32 _ (by omega)]; exact r.leaves q (by omega) hq (hc.elim .inl (hr q (by omega)))
    jumps := fun q hq t ht a b => by rw [bit_eq, n32 _ (by omega)]; exact r.jumps q hq t ht a b
    callee := fun q hq c a b d => by rw [bit_eq]; exact r.callee q hq c a b d }
theorem Read.flagsOk {p : PackedIrProg} {R : Nat → Prop} {fl : UInt32} {v : ByteArray} (r : Read p R p.numSlots fl v) :
    (fl &&& 3 ≠ 0 ↔ (scanProgFlags p).hasIntCalls = true) ∧ (fl &&& 2 ≠ 0 ↔ HasCallx p) := by
  refine ⟨r.flags.calls.trans ⟨fun ⟨q, hq, h⟩ => ?_, fun h => ?_⟩, r.flags.callx.trans ⟨fun ⟨q, hq, r, o⟩ => ⟨q, r, hq, o⟩, fun ⟨q, r, hq, o⟩ => ⟨q, hq, r, o⟩⟩⟩
  · unfold ProgFlags.hasIntCalls
    rcases h with ⟨c, o⟩ | ⟨r, o⟩
    · cases hf : (scanProgFlags p).hasCallImm with
      | true => rfl
      | false => exact absurd o (scanProgFlags_noCallImm hf hq c)
    · rw [scanProgFlags_callx ⟨q, r, hq, o⟩, Bool.or_true]
  · -- the scanner sets a flag at a call only
    have key : ∀ rem i (f : ProgFlags), (scanProgFlagsLoop p rem i f).hasIntCalls = true → f.hasIntCalls = true ∨ ∃ q, i ≤ q ∧ q < i + rem ∧ ((∃ c, p.getSlot q = .callImm c) ∨ ∃ r, p.getSlot q = .callReg r) := fun rem => by
      induction rem with
      | zero => exact fun i f h => .inl h
      | succ rem ih =>
        intro i f h
        rcases ih _ _ h with h | ⟨q, a, b, c⟩
        · by_cases hc : (∃ c, p.getSlot i = .callImm c) ∨ ∃ r, p.getSlot i = .callReg r
          · exact .inr ⟨i, Nat.le_refl _, by omega, hc⟩
          · left; generalize p.getSlot i = op at h hc
            cases op <;> first | exact h | exact absurd (.inl ⟨_, rfl⟩) hc | exact absurd (.inr ⟨_, rfl⟩) hc
        · exact .inr ⟨q, by omega, by omega, c⟩
    rcases key p.numSlots 0 {} h with h | ⟨q, _, b, c⟩
    · cases h
    · exact ⟨q, by omega, c⟩

end Trjitt.Ir.FlatOptimizer
