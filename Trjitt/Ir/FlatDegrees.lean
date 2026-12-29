-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatTiles
import Trjitt.Ir.FlatFlow

/-!
# The number of ways into each slot

`degrees` writes a byte at the start of each block. A slot that starts no block has one way in, from the operation in front of it.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab

/-! ## Ways out of a slot that holds no macro -/

theorem Plain.noMacro {p : PackedIrProg} (h : Plain 27 p) {q : Nat} (hq : q < p.numSlots) : tagNo (p.getSlot q) ≤ 27 := by
  have h1 := h.tags q hq; rw [(h.at_ q hq).tag] at h1
  have h1 := UInt32.le_iff_toNat_le.mp h1; rw [UInt8.toNat_toUInt32] at h1
  exact UInt8.le_iff_toNat_le.mpr h1
theorem step_edge {p : PackedIrProg} (h : Plain 27 p) {q t : Nat} (hq : q < p.numSlots) (hb : (p.getSlot q).isBlockTerminator = false) (he : HasFlowEdge p q t) :
    t = q + 1 ∨ (t = q + 2 ∧ ∃ d v, p.getSlot q = .lddw d v) := by
  have hm := h.noMacro hq; unfold HasFlowEdge at he
  generalize p.getSlot q = op at hm hb he
  cases op with
  | lddw d v => exact .inr ⟨he, d, v, rfl⟩
  | macroOp => exact absurd hm (show ¬ (29 : UInt8) ≤ 27 by decide)
  | fusedCmpBranch => exact absurd hm (show ¬ (28 : UInt8) ≤ 27 by decide)
  | ja | jcc64Imm | jcc64Reg | jcc32Imm | jcc32Reg | callImm | callSyscall | callReg | exit => cases hb
  | empty => cases he
  | _ => exact .inl he
theorem no_edge {p : PackedIrProg} {q t : Nat} (h : p.getSlot q = .empty) : ¬ HasFlowEdge p q t := by unfold HasFlowEdge; rw [h]; exact id

/-- One operation at most leads to a slot that starts no block. -/
theorem Blocks.inner {p : PackedIrProg} {B : ByteArray} {nb : Nat} (h : Blocks p B nb) (pl : Plain 27 p) {q : Nat} (hq : q < p.numSlots) (hn : ¬ IsStart B nb q) :
    Free p q ∧ ∀ a < p.numSlots, ∀ b < p.numSlots, HasFlowEdge p a q → HasFlowEdge p b q → a = b := by
  refine ⟨⟨fun e => hn (e ▸ h.entry), fun a e r => hn (e ▸ h.leaves a (e ▸ hq) (.inr r)), fun he a ha c hc e => hn (e ▸ h.callee a ha c hc (e ▸ hq) (e ▸ he))⟩, ?_⟩
  have one : ∀ a < p.numSlots, HasFlowEdge p a q → q = a + 1 ∨ (q = a + 2 ∧ ∃ d v, p.getSlot a = .lddw d v) := fun a ha he =>
    step_edge pl ha (by cases hb : (p.getSlot a).isBlockTerminator with | false => rfl | true => exact absurd (h.jumps a ha q hq hb he) hn) he
  intro a ha b hb h1 h2
  rcases one a ha h1 with e1 | ⟨e1, d1, v1, l1⟩ <;> rcases one b hb h2 with e2 | ⟨e2, d2, v2, l2⟩
  · omega
  · have := (pl.wide b hb d2 v2 l2).2; rw [show b + 1 = a by omega] at this; exact absurd h1 (no_edge this)
  · have := (pl.wide a ha d1 v1 l1).2; rw [show a + 1 = b by omega] at this; exact absurd h2 (no_edge this)
  · omega
/-- One operation at most leads out of a block. -/
theorem EndsAt.inj {p : PackedIrProg} {B : ByteArray} {x a b t : Nat} (h1 : EndsAt p B x a) (h2 : EndsAt p B x b) (e1 : HasFlowEdge p a t) (e2 : HasFlowEdge p b t) : a = b := by
  rcases h1 with h1 | ⟨h1, k1⟩ <;> rcases h2 with h2 | ⟨h2, k2⟩
  · omega
  · rw [show b + 1 = a by omega] at k2; exact absurd e1 (no_edge k2)
  · rw [show a + 1 = b by omega] at k1; exact absurd e2 (no_edge k1)
  · omega

/-! ## The byte of a block -/

def way (w : UInt32) : UInt8 := (((w &&& 3) ^^^ 1) ||| (w &&& 4)).toUInt8
theorem way_low (w : UInt32) : (way w &&& 4 ≠ 0 ↔ w &&& 4 ≠ 0) ∧ (way w &&& 3 = 0 ↔ w &&& 3 = 1) ∧ (way w &&& 3 = 3 ↔ w &&& 3 = 2) := by
  have h3 : w &&& 3 = (w &&& 7) &&& 3 := by rw [UInt32.and_assoc]; rfl
  have h4 : w &&& 4 = (w &&& 7) &&& 4 := by rw [UInt32.and_assoc]; rfl
  have hw : way w = way (w &&& 7) := by unfold way; rw [h3, h4]
  have hk : (w &&& 7).toNat < 8 := by rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [hw, h3, h4, ← u32_ofNat (x := w &&& 7)]
  generalize (w &&& 7).toNat = k at hk
  have all : ∀ k : Fin 8, (way k.val.toUInt32 &&& 4 ≠ 0 ↔ k.val.toUInt32 &&& 4 ≠ 0) ∧ (way k.val.toUInt32 &&& 3 = 0 ↔ k.val.toUInt32 &&& 3 = 1) ∧
    (way k.val.toUInt32 &&& 3 = 3 ↔ k.val.toUInt32 &&& 3 = 2) := by decide
  exact all ⟨k, hk⟩

/-- `D` after the blocks below `b`. -/
structure Counted (B D : ByteArray) (size b : Nat) : Prop where
  size : D.size = size
  at_  : ∀ a < b, D.get! (first B a) = way (wordOf B a 28)
  rest : ∀ q, (∀ a < b, first B a ≠ q) → D.get! q = 0

theorem degrees_inv {p : PackedIrProg} {B : ByteArray} {nb : UInt32} (h : Blocks p B nb.toNat) (hn : nb.toNat < 2 ^ 27) (size : Nat) (hs : p.numSlots ≤ size) (f : Nat) :
    ∀ (b seen : UInt32) (D : ByteArray), nb.toNat - b.toNat = f → b.toNat ≤ nb.toNat → Counted B D size b.toNat →
      Counted B (degrees B nb b seen D).D size nb.toNat ∧ ((degrees B nb b seen D).seen &&& 128 ≠ 0 → seen &&& 128 ≠ 0 ∧ ∀ a, b.toNat ≤ a → a < nb.toNat → wordOf B a 28 &&& 128 ≠ 0) := by
  induction f with
  | zero =>
    intro b seen D hf hb c
    have e : b.toNat = nb.toNat := by omega
    rw [degrees, ite_eq_right (by rw [UInt32.lt_iff_toNat_lt]; omega)]
    exact ⟨e ▸ c, fun h => ⟨h, fun a h1 h2 => by omega⟩⟩
  | succ f ih =>
    intro b seen D hf hb c
    have hlt : b < nb := by rw [UInt32.lt_iff_toNat_lt]; omega
    have hbn : b.toNat < nb.toNat := by omega
    rw [degrees, ite_eq_left hlt]; dsimp only
    have e1 := succ_nat (x := b) (by omega)
    rw [fld_eq B (by omega) (show (28 : UInt32).toNat < 32 by decide), fld_eq B (by omega) (show (0 : UInt32).toNat < 32 by decide)]
    show Counted B (degrees B nb (b + 1) (seen &&& wordOf B b.toNat 28) (w8 D (wordOf B b.toNat 0) (way (wordOf B b.toNat 28)))).D size nb.toNat ∧ _
    have hf1 : first B b.toNat < D.size := by rw [c.size]; exact Nat.lt_of_lt_of_le (h.tiles.first_num hbn) hs
    have hg := fun j => get_w8 D (wordOf B b.toNat 0) (way (wordOf B b.toNat 28)) j hf1
    have r := ih (b + 1) (seen &&& wordOf B b.toNat 28) (w8 D (wordOf B b.toNat 0) (way (wordOf B b.toNat 28))) (by omega) (by omega) {
      size := by rw [size_w8, c.size]
      at_ := fun a ha => by
        rw [hg]; split
        · rename_i e; rw [h.tiles.inj (b := b.toNat) (by omega) hbn e]
        · rename_i e; exact c.at_ a (by
            have : a ≠ b.toNat := fun k => e (by rw [k]; rfl)
            omega)
      rest := fun q hq => by
        rw [hg, ite_eq_right (fun e => hq b.toNat (by omega) e.symm)]
        exact c.rest q fun a ha => hq a (by omega) }
    refine ⟨r.1, fun k => ?_⟩
    obtain ⟨k1, k2⟩ := r.2 k
    have split_ : ∀ x y : UInt32, (x &&& y) &&& 128 ≠ 0 → x &&& 128 ≠ 0 ∧ y &&& 128 ≠ 0 := fun x y hxy =>
      ⟨fun e => hxy (by rw [UInt32.and_assoc, UInt32.and_comm y, ← UInt32.and_assoc, e, UInt32.zero_and]), fun e => hxy (by rw [UInt32.and_assoc, e, UInt32.and_zero])⟩
    obtain ⟨k3, k4⟩ := split_ _ _ k1
    refine ⟨k3, fun a h1 h2 => ?_⟩
    by_cases e : a = b.toNat
    · rw [e]; exact k4
    · exact k2 a (by omega) h2

theorem degrees_ok (p : PackedIrProg) (h : Plain 27 p) (B : ByteArray) (nb : UInt32) (hb : Blocks p B nb.toNat) (seen : UInt32) :
    let r := degrees B nb 0 seen (fresh (p.numSlots.toUInt32 + 16) 7)
    WaysIn p r.D ∧ (r.seen &&& 128 ≠ 0 → ∀ b < nb.toNat, wordOf B b 28 &&& 128 ≠ 0) := by
  intro r
  have hl := h.lt
  have hnb : nb.toNat < 2 ^ 27 := Nat.lt_of_le_of_lt hb.tiles.nb_le hl
  have e16 : (p.numSlots.toUInt32 + 16).toNat = p.numSlots + 16 := by
    have := num_nat h.toSized; rw [SlabCursor.u32_add_toNat (k := 16) (by show _ + 16 < _; omega), this]; rfl
  have hsz : (fresh (p.numSlots.toUInt32 + 16) 7).size = p.numSlots + 72 := by
    rw [size_fresh _ _ (by rw [e16]; show _ + 8 * 7 < _; omega), e16]; rfl
  obtain ⟨c, k⟩ := degrees_inv hb hnb (p.numSlots + 72) (by omega) _ 0 seen (fresh (p.numSlots.toUInt32 + 16) 7) rfl (Nat.zero_le _)
    ⟨hsz, fun a ha => absurd ha (Nat.not_lt_zero _), fun q _ => get_fresh _ _ q⟩
  change Counted B r.D _ _ at c
  have at_ : ∀ {q}, IsStart B nb.toNat q → ∃ b < nb.toNat, first B b = q ∧ r.D.get! q = way (wordOf B b 28) := fun ⟨b, hb, e⟩ => ⟨b, hb, e, e ▸ c.at_ b hb⟩
  have no : ∀ {q}, ¬ IsStart B nb.toNat q → r.D.get! q = 0 := fun hn => c.rest _ fun a ha e => hn ⟨a, ha, e⟩
  refine ⟨{ size := by rw [c.size]; omega, over := fun q hq => no fun ⟨b, hb1, e⟩ => by have := hb.tiles.first_num hb1; omega, lead := ?_, one := ?_, two := ?_ }, fun hk b hb => (k hk).2 b (Nat.zero_le _) hb⟩
  · intro q hq _ hlq
    obtain ⟨b, hb1, e, w⟩ := at_ (hb.lead q hq hlq)
    rw [w]; exact (way_low _).1.mpr (hb.pub b hb1 (e ▸ hlq))
  · intro q hq _ hd
    by_cases hs : IsStart B nb.toNat q
    · obtain ⟨b, hb1, e, w⟩ := at_ hs
      rw [w] at hd; have hd : degree B b = 1 := (way_low _).2.1.mp hd
      obtain ⟨f1, f2⟩ := hb.into b hb1 (by rw [hd]; decide)
      rw [e] at f1 f2; refine ⟨f1, fun x hx y hy ex ey => ?_⟩
      obtain ⟨s, _, s1, s2⟩ := f2 x hx ex; obtain ⟨t, _, t1, t2⟩ := f2 y hy ey
      have two : degree B b ≠ 2 := by rw [hd]; decide
      have s2 := s2.resolve_right fun z => two z.2; have t2 := t2.resolve_right fun z => two z.2
      rw [s2.1] at s1; rw [t2.1] at t1; exact s1.inj t1 ex ey
    · exact hb.inner h hq hs
  · intro q hq _ hd
    by_cases hs : IsStart B nb.toNat q
    · obtain ⟨b, hb1, e, w⟩ := at_ hs
      rw [w] at hd; have hd : degree B b = 2 := (way_low _).2.2.mp hd
      obtain ⟨f1, f2⟩ := hb.into b hb1 (by rw [hd]; decide)
      rw [e] at f1 f2; refine ⟨f1, fun x hx y hy z hz ex ey ez => ?_⟩
      obtain ⟨s, _, s1, s2⟩ := f2 x hx ex; obtain ⟨t, _, t1, t2⟩ := f2 y hy ey; obtain ⟨u, _, u1, u2⟩ := f2 z hz ez
      have pick : s = t ∨ s = u ∨ t = u := by
        rcases s2 with s2 | s2 <;> rcases t2 with t2 | t2 <;> rcases u2 with u2 | u2 <;>
          first | exact .inl (s2.1.trans t2.1.symm) | exact .inr (.inl (s2.1.trans u2.1.symm)) | exact .inr (.inr (t2.1.trans u2.1.symm))
      rcases pick with rfl | rfl | rfl
      · exact .inl (s1.inj t1 ex ey)
      · exact .inr (.inl (s1.inj u1 ex ez))
      · exact .inr (.inr (t1.inj u1 ey ez))
    · rw [no hs] at hd; exact absurd hd (by decide)

#trjitt_verify_axioms degrees_ok

end Trjitt.Ir.FlatOptimizer
