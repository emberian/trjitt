-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatStarts
import Trjitt.Ir.FlatSays

/-!
# The first walk as a whole
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Backend.Reach (Strides)

/-! ## `starts` -/

theorem starts_all {p : PackedIrProg} (h : Sized p) (hp : ∀ q < p.numSlots, PlainAt p q) {S S' : Nat} (hS : p.numSlots ≤ 8 * S) (hS' : p.numSlots ≤ 8 * S') (tv : UInt64) (f : Nat) :
    ∀ (pc fl : UInt32) (v u : ByteArray), p.numSlots - pc.toNat = f → Begun p S S' pc.toNat fl v u →
      ((starts p.slots tv p.numSlots.toUInt32 pc fl v u).flags &&& 4 = 0 → Begun p S S' p.numSlots (starts p.slots tv p.numSlots.toUInt32 pc fl v u).flags
        (starts p.slots tv p.numSlots.toUInt32 pc fl v u).bits (starts p.slots tv p.numSlots.toUInt32 pc fl v u).pub) ∧
      (Plain 18 p → (∀ q < p.numSlots, Strides p 0 q → p.getSlot q ≠ .empty) → Strides p 0 pc.toNat → (starts p.slots tv p.numSlots.toUInt32 pc fl v u).flags &&& 4 = 0) := by
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro pc fl v u hf st
    by_cases hk : pc.toNat < p.numSlots
    · rcases starts_step h hp hS hS' tv hk st with ⟨v', u', e, why⟩ | ⟨pc', fl', v', u', e, e1, st'⟩
      · rw [e]
        refine ⟨fun k => absurd k (show ¬ (4 : UInt32) &&& 4 = 0 by decide), fun P hw s => ?_⟩
        rcases why with o | o | ⟨d, w, o, k⟩
        · exact absurd o (hw _ hk s)
        · have := UInt32.le_iff_toNat_le.mp (P.tags _ hk); have : (18 : UInt32).toNat = 18 := rfl; omega
        · exact absurd (P.wide _ hk d w o) k
      · have pos := IrOpView.slotStride_pos (p.getSlot pc.toNat)
        rw [e]
        obtain ⟨h1, h2⟩ := ih (p.numSlots - pc'.toNat) (by omega) pc' fl' v' u' rfl st'
        exact ⟨h1, fun P hw s => h2 P hw (e1 ▸ s.trans (.step (.refl _)))⟩
    · have en : pc.toNat = p.numSlots := by have := st.read.le; omega
      rw [starts, ite_eq_right (by rw [num_lt h]; exact hk)]
      exact ⟨fun _ => en ▸ st, fun _ _ _ => st.read.flags.four⟩

theorem size8 {p : PackedIrProg} (h : Sized p) : p.numSlots ≤ 8 * (setSize p.numSlots.toUInt32).toNat ∧ (setSize p.numSlots.toUInt32).toNat < 2 ^ 26 := by
  have hl := h.lt; rw [setSize_nat (by rw [num_nat h]; exact hl), num_nat h]; omega

theorem Read.begin {p : PackedIrProg} (h : Sized p) (R : Nat → Prop) (k : UInt32) (hk : k.toNat < 2 ^ 20) : Read p R 0 0 (fresh (setSize p.numSlots.toUInt32) k) := by
  have := size8 h
  exact { le := Nat.zero_le _, flags := .zero p, room := fun t ht => by rw [size_fresh _ _ (by omega)]; omega, tags := fun _ h => absurd h (Nat.not_lt_zero _), wide := fun _ h => absurd h (Nat.not_lt_zero _)
          leaves := fun _ h => absurd h (Nat.not_lt_zero _), jumps := fun _ h => absurd h (Nat.not_lt_zero _), callee := fun _ h => absurd h (Nat.not_lt_zero _) }

theorem starts_begin {p : PackedIrProg} (h : Sized p) : Begun p (setSize p.numSlots.toUInt32).toNat ((setSize p.numSlots.toUInt32).toNat + 64) (0 : UInt32).toNat 0
    (fresh (setSize p.numSlots.toUInt32) 0) (fresh (setSize p.numSlots.toUInt32) 8) := by
  have := size8 h
  exact { read := .begin h _ 0 (by decide), sizeV := size_fresh _ _ (by show _ + 8 * 0 < _; omega), sizeU := size_fresh _ _ (by show _ + 8 * 8 < _; omega)
          behind := fun _ h => absurd h (Nat.not_lt_zero _), headV := fun _ _ h => (by rw [tst_fresh] at h; cases h), headU := fun _ _ h => by rw [tst_fresh] at h; cases h }

theorem starts_ok (p : PackedIrProg) (h : Sized p) (hp : ∀ q < p.numSlots, PlainAt p q) (hc : CallsShown p) :
    let r := starts p.slots p.cfg.textVaddr p.numSlots.toUInt32 0 0 (fresh (setSize p.numSlots.toUInt32) 0) (fresh (setSize p.numSlots.toUInt32) 8)
    r.flags &&& 4 = 0 → Plain 19 p ∧ Marked p r.bits ∧ Entries p r.pub ∧ FlagsOk p r.flags := by
  intro r hr
  have hs := size8 h
  have st := (starts_all h hp hs.1 (by omega) p.cfg.textVaddr _ 0 0 _ _ rfl (starts_begin h)).1 hr
  have hl := h.lt
  have n32 : ∀ q, q ≤ p.numSlots → q.toUInt32.toNat = q := fun q hq => nat_u32 (by omega)
  have fo := st.read.flagsOk
  refine ⟨st.read.plain h hp, st.read.marked h st.sizeV fun q hq k => .inl ?_, ⟨st.sizeU, fun q hq k => ?_, fun q hq k => ?_⟩, ⟨fo.1, fo.2⟩⟩
  · have := hc q hq k; generalize p.getSlot q = op at this; cases op <;> first | rfl | cases this
  · rw [bit_eq, n32 _ (by omega)]; exact st.behind q (by omega) hq k
  · rw [bit_eq, n32 _ (by omega)] at k; exact st.headU q hq k

/-- `starts` takes every program of operations that a frontend writes, and marks no slot without a reason. -/
theorem starts_takes (p : PackedIrProg) (h : Plain 18 p) (hw : ∀ q < p.numSlots, Trjitt.Backend.Reach.Strides p 0 q → p.getSlot q ≠ .empty) :
    let r := starts p.slots p.cfg.textVaddr p.numSlots.toUInt32 0 0 (fresh (setSize p.numSlots.toUInt32) 0) (fresh (setSize p.numSlots.toUInt32) 8)
    r.flags &&& 4 = 0 ∧ ∀ q < p.numSlots, bit r.bits q.toUInt32 = true → p.getSlot q ≠ .empty ∨ (∃ a, a + 1 = q ∧ (p.getSlot a).isBlockTerminator = true) ∨
      ∃ a < p.numSlots, (p.getSlot a).isBlockTerminator = true ∧ HasFlowEdge p a q := by
  have hz := h.toSized
  have hs := size8 hz
  have A := starts_all hz h.at_ hs.1 (by omega) p.cfg.textVaddr _ 0 0 _ _ rfl (starts_begin hz)
  have h4 := A.2 h hw (.refl 0)
  have hl := h.lt
  exact ⟨h4, fun q hq k => (A.1 h4).headV q hq (by rwa [bit_eq, nat_u32 (by omega)] at k)⟩

/-! ## `startsAny` -/

/-- An operation whose text is a call. -/
def TextAt (p : PackedIrProg) (raw : ByteArray) (q : Nat) : Prop := p.getSlot q ≠ .empty ∧ textCall raw q.toUInt32 = true

theorem startsAny_step {p : PackedIrProg} (h : Sized p) (hp : ∀ q < p.numSlots, PlainAt p q) {S : Nat} (hS : p.numSlots ≤ 8 * S) (raw : ByteArray) {pc fl : UInt32} {v : ByteArray}
    (hk : pc.toNat < p.numSlots) (hv : v.size = S) (R0 : Read p (TextAt p raw) pc.toNat fl v) :
    (∃ v', startsAny p.slots raw p.numSlots.toUInt32 pc fl v = ⟨v', .empty, 4⟩) ∨
    ∃ pc' fl' v', startsAny p.slots raw p.numSlots.toUInt32 pc fl v = startsAny p.slots raw p.numSlots.toUInt32 pc' fl' v' ∧ pc.toNat < pc'.toNat ∧ v'.size = S ∧
      Read p (TextAt p raw) pc'.toNat fl' v' := by
  have hl := h.lt
  have e1 := succ_nat (x := pc) (by omega)
  have sh := shape (q := pc.toNat) (by omega) (hp _ hk)
  have eu : pc.toNat.toUInt32 = pc := u32_ofNat
  rw [startsAny, ite_eq_left ((num_lt h).mpr hk)]; dsimp only
  rw [lo_eq h hk, hi_eq h hk]
  have zero : ∀ a : UInt32, a.toNat < p.numSlots → (tagOf (r64 p.slots (ShiftLeft.shiftLeft a (4 : UInt32))) = 0 ↔ p.getSlot a.toNat = .empty) := fun a ha => by rw [lo_eq h ha]; exact tag_zero (hp _ ha)
  -- the text's call first
  have hw1 : (if textCall raw pc then setBit v (pc + 1) else v).size = S := by split <;> simp [hv]
  have up1 : ∀ q, tst v q = true → tst (if textCall raw pc then setBit v (pc + 1) else v) q = true := fun q a => by
    split
    · exact tst_setBit_mono _ _ _ a
    · exact a
  have tc1 : pc.toNat + 1 < p.numSlots → textCall raw pc.toNat.toUInt32 = true → tst (if textCall raw pc then setBit v (pc + 1) else v) (pc.toNat + 1) = true := fun a b => by
    rw [eu] at b; rw [ite_eq_left b]; exact e1 ▸ tst_setBit_self v (pc + 1) (by rw [hv]; omega)
  generalize (if textCall raw pc then setBit v (pc + 1) else v) = v1 at hw1 up1 tc1 ⊢
  have rn : ∀ fl' v', tagOf (p.getSlotRaw pc.toNat).1 ≤ 19 → v'.size = v1.size → (∀ q, tst v1 q = true → tst v' q = true) → Flags p (pc.toNat + 1) fl' →
      (∀ d w, p.getSlot pc.toNat = .lddw d w → pc.toNat + 1 < p.numSlots ∧ p.getSlot (pc.toNat + 1) = .empty) →
      (pc.toNat + 1 < p.numSlots → (p.getSlot pc.toNat).isBlockTerminator = true → tst v' (pc.toNat + 1) = true) →
      (∀ t < p.numSlots, (p.getSlot pc.toNat).isBlockTerminator = true → HasFlowEdge p pc.toNat t → tst v' t = true) →
      (∀ c, p.getSlot pc.toNat = .callImm c → c.toNat < p.numSlots → p.getSlot c.toNat ≠ .empty → tst v' c.toNat = true) →
      Read p (TextAt p raw) (pc.toNat + 1) fl' v' := fun fl' v' a b c d e f g i =>
    R0.next hk (by rw [b, hw1, hv]) (fun q k => c _ (up1 q k)) d a e (fun k o => o.elim (f k) fun o => c _ (tc1 k o.2)) g i
  have r1 : ∀ x : ByteArray, x.size = v1.size → ∀ a : UInt32, a.toNat < p.numSlots → a.toNat / 8 < x.size := fun x hx a ha => by rw [hx, hw1]; omega
  have beh : ∀ x, pc.toNat + 1 < p.numSlots → tst (setBit v1 (pc + 1)) x = true ∨ x ≠ pc.toNat + 1 := fun x a => by
    by_cases e : x = pc.toNat + 1
    · exact .inl (by rw [e, ← e1]; exact tst_setBit_self v1 (pc + 1) (r1 _ rfl _ (by omega)))
    · exact .inr e
  have beh := fun a => (beh _ a).resolve_right fun k => k rfl
  have fs : (∀ c, p.getSlot pc.toNat ≠ .callImm c) → (∀ r, p.getSlot pc.toNat ≠ .callReg r) → Flags p (pc.toNat + 1) fl := R0.flags.same
  have h256 : (tagOf (p.getSlotRaw pc.toNat).1).toNat < 256 := by rw [tag_nat]; exact UInt8.toNat_lt _
  generalize tagOf (p.getSlotRaw pc.toNat).1 = tag at sh rn h256 ⊢
  cases sh with
  | cond hh bt c n f =>
    right; rw [eu] at f
    have hc : ¬ (tag - 1 < 5 || tag - 7 < 3 || tag == 19) = true ∧ tag - 10 < 5 ∧ tag ≤ 19 := by rcases hh with rfl | rfl | rfl | rfl <;> decide
    rw [ite_eq_right hc.1, ite_eq_left hc.2.1]
    refine ⟨_, _, _, rfl, by omega, by rw [size_setBit, size_setBit]; exact hw1, ?_⟩
    rw [e1]
    refine rn _ _ hc.2.2 (by rw [size_setBit, size_setBit]) (fun q a => tst_setBit_mono _ _ _ (tst_setBit_mono _ _ _ a)) (fs (fun _ k => by rw [k] at c; cases c) fun _ k => by rw [k] at c; cases c)
      (fun d w k => by rw [k] at bt; cases bt) (fun a _ => tst_setBit_mono _ _ _ (beh a)) (fun t ht _ k => ?_) fun _ k => by rw [k] at c; cases c
    rcases (f t).mp k with k | k
    · rw [k]; exact tst_setBit_self _ _ (r1 _ (size_setBit _ _) _ (by omega))
    · rw [k]; exact tst_setBit_mono _ _ _ (beh (by omega))
  | jump hh bt c n f =>
    right; rw [eu] at f; subst hh
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    refine ⟨_, _, _, rfl, by omega, by rw [size_setBit, size_setBit]; exact hw1, ?_⟩
    rw [e1]
    refine rn _ _ (by decide) (by rw [size_setBit, size_setBit]) (fun q a => tst_setBit_mono _ _ _ (tst_setBit_mono _ _ _ a)) (fs (fun _ k => by rw [k] at c; cases c) fun _ k => by rw [k] at c; cases c)
      (fun d w k => by rw [k] at bt; cases bt) (fun a _ => tst_setBit_mono _ _ _ (beh a)) (fun t ht _ k => ?_) fun _ k => by rw [k] at c; cases c
    have k := (f t).mp k
    rw [k]; exact tst_setBit_self _ _ (r1 _ (size_setBit _ _) _ (by omega))
  | call hh c o e =>
    right; subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), e]
    have hz : (if c < p.numSlots.toUInt32 && tagOf (r64 p.slots (ShiftLeft.shiftLeft c (4 : UInt32))) != 0 then setBit (setBit v1 (pc + 1)) c else setBit v1 (pc + 1)).size = v1.size := by split <;> simp
    have hm : ∀ q, tst (setBit v1 (pc + 1)) q = true → tst (if c < p.numSlots.toUInt32 && tagOf (r64 p.slots (ShiftLeft.shiftLeft c (4 : UInt32))) != 0 then setBit (setBit v1 (pc + 1)) c else setBit v1 (pc + 1)) q = true :=
      fun q a => by
        split
        · exact tst_setBit_mono _ _ _ a
        · exact a
    refine ⟨_, _, _, rfl, by omega, hz.trans hw1, ?_⟩
    rw [e1]
    refine rn _ _ (by decide) hz (fun q a => hm q (tst_setBit_mono _ _ _ a)) (R0.flags.imm o) (fun d w k => by rw [k] at o; cases o) (fun a _ => hm _ (beh a))
      (fun t _ _ k => by unfold HasFlowEdge at k; rw [o] at k; exact k.elim) fun k g a b => ?_
    rw [o] at g; injection g with g; subst g
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]; exact ⟨(num_lt h).mpr a, fun k => b ((zero c a).mp k)⟩)]
    exact tst_setBit_self _ _ (r1 _ (size_setBit _ _) _ a)
  | sys hh c o =>
    right; subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
    refine ⟨_, _, _, rfl, by omega, (size_setBit _ _).trans hw1, ?_⟩
    rw [e1]
    exact rn _ _ (by decide) (size_setBit _ _) (fun q a => tst_setBit_mono _ _ _ a) (fs (fun _ k => by rw [k] at o; cases o) fun _ k => by rw [k] at o; cases o) (fun d w k => by rw [k] at o; cases o)
      (fun a _ => beh a) (fun t _ _ k => by unfold HasFlowEdge at k; rw [o] at k; exact k.elim) fun k g => by rw [o] at g; cases g
  | reg hh c o =>
    right; subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide)]
    refine ⟨_, _, _, rfl, by omega, (size_setBit _ _).trans hw1, ?_⟩
    rw [e1]
    exact rn _ _ (by decide) (size_setBit _ _) (fun q a => tst_setBit_mono _ _ _ a) (R0.flags.reg o) (fun d w k => by rw [k] at o; cases o)
      (fun a _ => beh a) (fun t _ _ k => by unfold HasFlowEdge at k; rw [o] at k; exact k.elim) fun k g => by rw [o] at g; cases g
  | exit hh o =>
    right; subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
    refine ⟨_, _, _, rfl, by omega, (size_setBit _ _).trans hw1, ?_⟩
    rw [e1]
    exact rn _ _ (by decide) (size_setBit _ _) (fun q a => tst_setBit_mono _ _ _ a) (fs (fun _ k => by rw [k] at o; cases o) fun _ k => by rw [k] at o; cases o) (fun d w k => by rw [k] at o; cases o)
      (fun a _ => beh a) (fun t _ _ k => by unfold HasFlowEdge at k; rw [o] at k; exact k.elim) fun k g => by rw [o] at g; cases g
  | wide hh d w o =>
    subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]
    split
    · rename_i hh; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
      have hk1 := (num_lt h).mp hh.1
      have hz := (zero _ hk1).mp hh.2
      rw [e1] at hk1 hz
      have e2 : (pc + 2).toNat = pc.toNat + 2 := SlabCursor.u32_add_toNat (k := 2) (by show _ + 2 < _; omega)
      have R1 := rn fl v1 (by decide) rfl (fun _ a => a) (fs (fun _ k => by rw [k] at o; cases o) fun _ k => by rw [k] at o; cases o) (fun _ _ _ => ⟨hk1, hz⟩) (fun _ k => by rw [o] at k; cases k)
        (fun _ _ k => by rw [o] at k; cases k) (fun _ k => by rw [o] at k; cases k)
      right
      refine ⟨_, _, _, rfl, by omega, hw1, ?_⟩
      rw [e2]
      exact R1.next hk1 rfl (fun _ a => a) (R1.flags.same (fun _ k => by rw [k] at hz; cases hz) fun _ k => by rw [k] at hz; cases hz)
        (by rw [(tag_zero (hp _ hk1)).mpr hz]; decide) (fun _ _ k => by rw [k] at hz; cases hz) (fun _ k => by
          rcases k with k | k
          · rw [hz] at k; cases k
          · exact absurd hz k.1) (fun _ _ k => by rw [hz] at k; cases k) (fun _ k => by rw [k] at hz; cases hz)
    · exact .inl ⟨_, rfl⟩
  | step hh bt c n w f =>
    right
    have hc : (tag - 1 < 5 || tag - 7 < 3 || tag == 19) = true ∧ tag ≤ 19 := by rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [ite_eq_left hc.1]
    refine ⟨_, _, _, rfl, by omega, hw1, ?_⟩
    rw [e1]
    exact rn _ _ hc.2 rfl (fun _ a => a) (fs (fun _ k => by rw [k] at c; cases c) fun _ k => by rw [k] at c; cases c) (fun d x k => absurd k (w d x)) (fun _ k => by rw [bt] at k; cases k)
      (fun _ _ k => by rw [bt] at k; cases k) (fun _ k => by rw [k] at c; cases c)
  | empty hh o =>
    left; subst hh
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    exact ⟨_, rfl⟩
  | other hh =>
    left
    have r : ∀ a w : UInt32, a.toNat < 256 → w.toNat < 256 → a.toNat + w.toNat ≤ 20 → ¬ tag - a < w := fun a w h1 h2 h3 k => by have := (rng h256 h1 h2).mp k; omega
    have b : ∀ a : UInt32, a.toNat ≤ 19 → ¬ (tag == a) = true := fun a h1 k => by have := congrArg UInt32.toNat (eq_of_beq k); omega
    rw [ite_eq_right (by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; intro k
        rcases k with (k | k) | k
        · exact r 1 5 (by decide) (by decide) (by decide) k
        · exact r 7 3 (by decide) (by decide) (by decide) k
        · exact b 19 (by decide) k), ite_eq_right (r 10 5 (by decide) (by decide) (by decide)),
      ite_eq_right (b 6 (by decide)), ite_eq_right (b 15 (by decide)), ite_eq_right (r 16 3 (by decide) (by decide) (by decide))]
    exact ⟨_, rfl⟩

theorem startsAny_all {p : PackedIrProg} (h : Sized p) (hp : ∀ q < p.numSlots, PlainAt p q) {S : Nat} (hS : p.numSlots ≤ 8 * S) (raw : ByteArray) (f : Nat) :
    ∀ (pc fl : UInt32) (v : ByteArray), p.numSlots - pc.toNat = f → v.size = S → Read p (TextAt p raw) pc.toNat fl v →
      (startsAny p.slots raw p.numSlots.toUInt32 pc fl v).flags &&& 4 = 0 → (startsAny p.slots raw p.numSlots.toUInt32 pc fl v).bits.size = S ∧
        Read p (TextAt p raw) p.numSlots (startsAny p.slots raw p.numSlots.toUInt32 pc fl v).flags (startsAny p.slots raw p.numSlots.toUInt32 pc fl v).bits := by
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro pc fl v hf hv st h4
    by_cases hk : pc.toNat < p.numSlots
    · rcases startsAny_step h hp hS raw hk hv st with ⟨v', e⟩ | ⟨pc', fl', v', e, e1, hv', st'⟩
      · rw [e] at h4; exact absurd h4 (show ¬ (4 : UInt32) &&& 4 = 0 by decide)
      · rw [e] at h4 ⊢; exact ih (p.numSlots - pc'.toNat) (by omega) pc' fl' v' rfl hv' st' h4
    · have en : pc.toNat = p.numSlots := by have := st.le; omega
      rw [startsAny, ite_eq_right (by rw [num_lt h]; exact hk)]
      exact ⟨hv, en ▸ st⟩

theorem startsAny_ok (p : PackedIrProg) (h : Sized p) (hp : ∀ q < p.numSlots, PlainAt p q) :
    let r := startsAny p.slots p.rawText p.numSlots.toUInt32 0 0 (fresh (setSize p.numSlots.toUInt32) 0)
    r.flags &&& 4 = 0 → Plain 19 p ∧ Marked p r.bits ∧ FlagsOk p r.flags := by
  intro r hr
  have hs := size8 h
  have hl := h.lt
  obtain ⟨sv, st⟩ := startsAny_all h hp hs.1 p.rawText _ 0 0 _ rfl (size_fresh _ _ (by show _ + 8 * 0 < _; omega)) (.begin h _ 0 (by decide)) hr
  have fo := st.flagsOk
  refine ⟨st.plain h hp, st.marked h sv fun q hq k => ?_, ⟨fo.1, fo.2⟩⟩
  rcases k with k | ⟨_, k1, k2⟩
  · left; generalize p.getSlot q = op at k; cases op <;> first | rfl | cases k
  · have e := nat_u32 (n := q) (by omega)
    exact .inr ⟨k1, by rw [textCall_eq p (by omega), e]; exact k2⟩

#trjitt_verify_axioms starts_ok
#trjitt_verify_axioms starts_takes
#trjitt_verify_axioms startsAny_ok

end Trjitt.Ir.FlatOptimizer
