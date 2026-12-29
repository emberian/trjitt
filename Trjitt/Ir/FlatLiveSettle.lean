-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveBack

/-!
# The rounds over blocks that wait

`settle` takes a block, walks it again from its end as far as something changes, and if its start changed, puts everybody who asks for that start on the list. When the list is empty, every
slot is satisfied; when the fuel ends, the table is `allLive`.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

/-! ## One round, as the code says it -/

theorem settle_val (s E L : ByteArray) (q out : UInt32) (hout : out = liveAt L (q + 1)) :
    (if r8 E (((r64 s (q <<< 4)).toUInt32 >>> 3 &&& 0x3E0) ||| ((r64 s (q <<< 4)).toUInt32 &&& 31)) ≥ 32 then atEnd s E L q out (r64 s (q <<< 4)) else
      if (r8 E (((r64 s (q <<< 4)).toUInt32 >>> 3 &&& 0x3E0) ||| ((r64 s (q <<< 4)).toUInt32 &&& 31)) &&& 8 != 0 && out &&& bitR (dstOf (r64 s (q <<< 4))) == 0 && dstOf (r64 s (q <<< 4)) < 10) = true
      then out else through (r8 E (((r64 s (q <<< 4)).toUInt32 >>> 3 &&& 0x3E0) ||| ((r64 s (q <<< 4)).toUInt32 &&& 31))) (r64 s (q <<< 4)) out) = stepF s E (liveAt L) q := by
  subst hout
  unfold stepF; dsimp only
  show (if eff E (r64 s (q <<< 4)) ≥ 32 then _ else _) = _
  by_cases h : eff E (r64 s (q <<< 4)) < 32
  · rw [ite_eq_left h, ite_eq_right (UInt8.not_le.mpr h)]; rfl
  · rw [ite_eq_right h, ite_eq_left (UInt8.not_lt.mp h)]; rfl

section
variable (s E H : ByteArray) (nb fuel h wait : UInt32) (B L : ByteArray)

theorem settle_look (hf : ¬ fuel = 0) (hh : h - 1 < nb) :
    settle s E H nb fuel h wait B L = look B wait (h - 1) fun B wait => settle s E H nb (fuel - 1) (r32 H (((h - 1) <<< 3) + 4)) wait B L := by
  conv => lhs; unfold settle
  rw [dite_eq_right hf, ite_eq_left hh]
theorem settle_lost (hf : ¬ fuel = 0) (hh : ¬ h - 1 < nb) (h0 : h ≠ 0) : settle s E H nb fuel h wait B L = allLive L := by
  unfold settle
  rw [dite_eq_right hf, ite_eq_right hh, ite_eq_left (by simpa using h0)]
theorem settle_done (hf : ¬ fuel = 0) (hh : ¬ (0 : UInt32) - 1 < nb) : settle s E H nb fuel 0 0 B L = L := by
  unfold settle
  rw [dite_eq_right hf, ite_eq_right hh, ite_eq_right (by decide), ite_eq_left (by decide)]
theorem settle_pop (hf : ¬ fuel = 0) (hh : ¬ (0 : UInt32) - 1 < nb) (hw : wait ≠ 0) (b start q v : UInt32) (B1 L2 : ByteArray) (hb : b = wait - 1) (hB : B1 = put B b 28 (fld B b 28 &&& 0xFFFFFFBF))
    (hs : start = fld B1 b 0) (hq : q = fld B1 b 4 - 1) (hv : v = stepF s E (liveAt L) q) (hL : L2 = again s E start q v (wr L q v)) :
    settle s E H nb fuel 0 wait B L =
      if (v == liveAt L q) = true then settle s E H nb (fuel - 1) 0 (fld B b 24) B1 L
      else if (r16 L2 (start <<< 1) == r16 L (start <<< 1)) = true then settle s E H nb (fuel - 1) 0 (fld B b 24) B1 L2
      else if (b == 0) = true then settle s E H nb (fuel - 1) (r32 H (b <<< 3)) (fld B b 24) B1 L2
      else if (decide (fld B1 (b - 1) 28 >>> 16 - 15 < 4) || (fld B1 (b - 1) 28 >>> 16 == 10 && off16 (r64 s ((start - 1) <<< 4)) != 0)) = true then
        settle s E H nb (fuel - 1) (r32 H (b <<< 3)) (fld B b 24) B1 L2
      else look B1 (fld B b 24) (b - 1) fun B wait => settle s E H nb (fuel - 1) (r32 H (b <<< 3)) wait B L2 := by
  have e : fld B1 b 4 = q + 1 := by rw [hq, UInt32.sub_add_cancel]
  have hval := settle_val s E L q (liveAt L (q + 1)) rfl
  rw [← hv] at hval
  subst hL hs hb
  conv => lhs; unfold settle
  rw [dite_eq_right hf, ite_eq_right hh, ite_eq_right (by decide), ite_eq_right (by simpa using hw)]
  dsimp only
  rw [← hB, ← hq, e, hval]
  rfl
end

/-! ## Who asks for the start of a block -/

section
variable {p : PackedIrProg} (h : Plain 27 p) {x : UInt8} {B0 H : ByteArray} {nb : UInt32} (o : Outline p B0 nb.toNat) (hl : Links p B0 H nb.toNat)
include h o

include hl in
/-- The last slot `q` of block `c` asks for the start of block `b`: `c` is in the list of `b`, or it stands in front of it and may go on to it. -/
theorem ask_start {b c : Nat} (hb : b < nb.toNat) (hc : c < nb.toNat) {q t : UInt32} (hq : q.toNat + 1 = stop B0 c) (ha : Asks p.slots q t) (ht : t.toNat = first B0 b) :
    InList H (r32 H (b.toUInt32 <<< 3)) c ∨ (b = c + 1 ∧ ¬ (15 ≤ (tagNo (p.getSlot q.toNat)).toNat ∧ (tagNo (p.getSlot q.toNat)).toNat ≤ 18) ∧
      ((tagNo (p.getSlot q.toNat)).toNat = 10 → off16 (r64 p.slots (q <<< 4)) = 0)) := by
  have hn := h.lt
  have hcl := o.below hc; have hbl := o.below hb; have hbt := o.lt b hb; have hct := o.lt c hc
  have hqn : q.toNat < p.numSlots := by omega
  have hq1 : q.toNat = stop B0 c - 1 := by omega
  have next : first B0 b = stop B0 c → b = c + 1 := fun e => by
    have hc1 : c + 1 < nb.toNat := Nat.lt_of_not_le fun hh => by
      have : c = nb.toNat - 1 := by omega
      rw [this, o.last] at e; omega
    have := o.next c hc1; have := o.lt (c + 1) hc1
    exact o.same hb hc1 (k := first B0 b) (by omega) (by omega)
  rcases asks_flow h hqn ha (by omega) with ⟨e, ht'⟩ | ⟨e, f⟩ | ⟨d, e, ed, hne⟩
  · refine .inr ⟨next (by omega), ?_, ?_⟩
    · revert ht'; generalize p.getSlot q.toNat = op; cases op <;> first | (intro ht'; cases ht'; done) | (intro _; simp only [tagNo]; decide)
    · revert ht'; generalize p.getSlot q.toNat = op; cases op <;> first | (intro ht'; cases ht'; done) | (intro _ hc; exact absurd hc (by simp only [tagNo]; decide))
  · by_cases hs : first B0 b = stop B0 c
    · refine .inr ⟨next hs, ?_, ?_⟩
      · unfold HasFlowEdge at f; revert e f; generalize p.getSlot q.toNat = op
        cases op <;> first | (intro _ f; exact absurd f id) | (intro e; cases e; done) | (intro _ _; simp only [tagNo]; decide)
      · intro h10
        rw [lo_code h hqn]
        unfold HasFlowEdge at f; revert h10 f; generalize p.getSlot q.toNat = op
        cases op with
        | ja off =>
          intro f _
          have f : t.toNat = jumpTargetPc q.toNat off := f
          have h0 : off.toInt = 0 := by unfold jumpTargetPc at f; omega
          have h0 : off = 0 := Int16.toInt_inj.mp h0
          rw [h0]; decide
        | _ => intro _ hc; exact absurd hc (by simp only [tagNo]; decide)
    · exact .inl (hl c hc b hb (.inl ⟨by rw [← hq1]; exact e, by rw [← hq1, ← ht]; exact f, hs⟩))
  · exact .inl (hl c hc b hb (.inr ⟨d, by rw [← hq1]; exact e, by omega⟩))

omit h o in
/-- What holds between two rounds. `h`: the rest of a list of blocks that have to look again. -/
structure Round (p : PackedIrProg) (x : UInt8) (B0 H : ByteArray) (nb : Nat) (L0 L B : ByteArray) (wait hd : UInt32) (ws : List Nat) : Prop where
  fine  : Fine p.slots (effects.push x) p.numSlots L
  le    : Le L0 L
  same  : SameTable B B0 nb
  waits : Waits B nb wait ws
  sat   : ∀ b < nb, ∀ k : UInt32, first B0 b ≤ k.toNat → k.toNat < stop B0 b → Sat p.slots (effects.push x) p.numSlots L k ∨ (k.toNat + 1 = stop B0 b ∧ (b ∈ ws ∨ InList H hd b))

omit h o in
theorem InList.zero {H : ByteArray} {b : Nat} (h : InList H 0 b) : False := by
  cases h with
  | here e => cases e
  | next e _ => exact e rfl

/-- One block walked again from its last slot `q`, whose value changed. -/
theorem rewalk {b : Nat} (hb : b < nb.toNat) {start q : UInt32} (h1 : start.toNat = first B0 b) (h2 : q.toNat + 1 = stop B0 b) {L : ByteArray} (hf : Fine p.slots (effects.push x) p.numSlots L)
    (hsat : ∀ k : UInt32, first B0 b ≤ k.toNat → k.toNat + 1 < stop B0 b → Sat p.slots (effects.push x) p.numSlots L k) :
    let v := stepF p.slots (effects.push x) (liveAt L) q
    let L' := again p.slots (effects.push x) start q v (wr L q v)
    Ran p x (first B0 b) (stop B0 b) L L' ∧ (∀ k : UInt32, first B0 b ≤ k.toNat → k.toNat + 1 < stop B0 b → Sat p.slots (effects.push x) p.numSlots L' k) ∧
      ((∀ t, Asks p.slots q t → t.toNat < p.numSlots → lv L' t.toNat = lv L t.toNat) → Sat p.slots (effects.push x) p.numSlots L' q) := by
  have hn := h.lt; have hbl := o.below hb; have hlt := o.lt b hb
  have hqn : q.toNat < p.numSlots := by omega
  dsimp only
  obtain ⟨hf1, hle1, hv1⟩ := hf.write hn (exit_small h x) hqn
  generalize wr L q (stepF p.slots (effects.push x) (liveAt L) q) = L1 at hf1 hle1 hv1
  have eout : stepF p.slots (effects.push x) (liveAt L) q = liveAt L1 q := by rw [liveAt_low _ _ (by omega), hv1, ite_eq_left rfl]
  rw [eout]
  have hin : ∀ k : UInt32, start.toNat ≤ k.toNat → k.toNat < q.toNat → Inner p k.toNat := fun k k1 k2 => o.inner h hb (by omega) (by omega)
  obtain ⟨r, s2⟩ := again_run h (x := x) q.toNat start q L1 rfl (by omega) hqn hf1 hin fun k k1 k2 => by
    refine (hsat k (by omega) (by omega)).congr hf hf1 (tag_le h (by omega)) (by rw [hv1, ite_eq_right (by omega)]) fun t ha _ => ?_
    rw [asks_inner h (by omega) (hin k k1 (by omega)) ha, next_nat h (by omega), hv1, ite_eq_right (by omega)]
  refine ⟨⟨r.fine, hle1.trans r.le, fun k hk => by rw [r.out k (by omega), hv1, ite_eq_right (by omega)]⟩, fun k k1 k2 => s2 k (by omega) (by omega), fun ha => ?_⟩
  exact .of_step hf r.fine hn (tag_le h hqn) (by rw [r.out _ (.inr (Nat.le_refl _)), hv1, ite_eq_left rfl]) ha

/-- The invariant after block `b` has been walked again. `ws'` and `hd'` hold everybody who asks for its start, if that changed. -/
theorem Round.after {L0 L L' B B' : ByteArray} {wait wait' hd' : UInt32} {ws ws' : List Nat} {b : Nat} (g : Round p x B0 H nb.toNat L0 L B wait 0 (b :: ws)) (hb : b < nb.toNat)
    {q : UInt32} (h2 : q.toNat + 1 = stop B0 b) (ran : Ran p x (first B0 b) (stop B0 b) L L')
    (s1 : ∀ k : UInt32, first B0 b ≤ k.toNat → k.toNat + 1 < stop B0 b → Sat p.slots (effects.push x) p.numSlots L' k)
    (s2 : (∀ t, Asks p.slots q t → t.toNat < p.numSlots → lv L' t.toNat = lv L t.toNat) → Sat p.slots (effects.push x) p.numSlots L' q)
    (hB : SameTable B' B0 nb.toNat) (hW : Waits B' nb.toNat wait' ws') (hsub : ∀ c ∈ ws, c ∈ ws')
    (hall : lv L' (first B0 b) = lv L (first B0 b) ∨ ∀ c < nb.toNat, ∀ q t : UInt32, q.toNat + 1 = stop B0 c → Asks p.slots q t → t.toNat = first B0 b → c ∈ ws' ∨ InList H hd' c) :
    Round p x B0 H nb.toNat L0 L' B' wait' hd' ws' := by
  refine ⟨ran.fine, g.le.trans ran.le, hB, hW, fun c hc k k1 k2 => ?_⟩
  have hcl := o.below hc
  by_cases hl : k.toNat + 1 = stop B0 c
  · by_cases hk : ∀ t, Asks p.slots k t → t.toNat < p.numSlots → lv L' t.toNat = lv L t.toNat
    · by_cases hcb : c = b
      · rw [show k = q from UInt32.toNat_inj.mp (by rw [hcb] at hl; omega)] at hk ⊢
        exact .inl (s2 hk)
      · rcases g.sat c hc k k1 k2 with hs | ⟨_, hw | hw⟩
        · refine .inl (hs.congr g.fine ran.fine (tag_le h (by omega)) (ran.out _ ?_) hk)
          by_cases hh : first B0 b ≤ k.toNat ∧ k.toNat < stop B0 b
          · exact absurd (o.same hc hb ⟨k1, k2⟩ hh) hcb
          · omega
        · exact .inr ⟨hl, .inl (hsub c ((List.mem_cons.mp hw).resolve_left hcb))⟩
        · exact absurd hw InList.zero
    · -- something it asks for changed: the start of `b`
      refine .inr ⟨hl, ?_⟩
      obtain ⟨t, hk⟩ := Classical.not_forall.mp hk
      obtain ⟨ha, hk⟩ := Classical.not_forall.mp hk
      obtain ⟨ht, hne⟩ := Classical.not_forall.mp hk
      have hin : first B0 b ≤ t.toNat ∧ t.toNat < stop B0 b := by
        by_cases hh : first B0 b ≤ t.toNat ∧ t.toNat < stop B0 b
        · exact hh
        · exact absurd (ran.out _ (by omega)) hne
      have hst : t.toNat = first B0 b := by
        rcases o.asks h hc k1 k2 ha ht with ⟨a1, _⟩ | ⟨_, a2⟩
        · omega
        · exact o.start_in hb a2 hin
      rcases hall with e | hall
      · rw [hst] at hne; exact absurd e hne
      · exact hall c hc k t hl ha hst
  · left
    by_cases hcb : c = b
    · rw [hcb] at k1 k2 hl; exact s1 k k1 (by omega)
    · rcases g.sat c hc k k1 k2 with hs | ⟨e, _⟩
      · have ap : ∀ j, first B0 c ≤ j → j < stop B0 c → lv L' j = lv L j := fun j j1 j2 => ran.out _ (by
          by_cases hh : first B0 b ≤ j ∧ j < stop B0 b
          · exact absurd (o.same hc hb ⟨j1, j2⟩ hh) hcb
          · omega)
        refine hs.congr g.fine ran.fine (tag_le h (by omega)) (ap _ k1 k2) fun t ha ht => ?_
        rcases o.asks h hc k1 k2 ha ht with ⟨a1, a2⟩ | ⟨a1, _⟩
        · rw [a2]; exact ap _ (by omega) a1
        · exact absurd a1 hl
      · exact absurd e hl

omit o in
theorem mono_r16 {L L' : ByteArray} {q : UInt32} (hq : q.toNat < p.numSlots) (e : r16 L' (q <<< 1) = r16 L (q <<< 1)) : lv L' q.toNat = lv L q.toNat := by
  have hn := h.lt
  rw [← liveAt_low _ _ (by omega), ← liveAt_low _ _ (by omega)]; exact congrArg UInt16.toUInt32 e

include hl in
/-- **The rounds.** -/
theorem settle_ok (L0 : ByteArray) : ∀ (m : Nat) (fuel hd wait : UInt32) (B L : ByteArray) (ws : List Nat), fuel.toNat = m → Round p x B0 H nb.toNat L0 L B wait hd ws →
    let R := settle p.slots (effects.push x) H nb fuel hd wait B L
    (∃ L', L'.size = 2 * p.numSlots + 48 ∧ R = allLive L') ∨ (Fine p.slots (effects.push x) p.numSlots R ∧ Le L0 R ∧ ∀ k : UInt32, k.toNat < p.numSlots → Sat p.slots (effects.push x) p.numSlots R k) := by
  intro m
  induction m with
  | zero =>
    intro fuel hd wait B L ws e g
    left; refine ⟨L, g.fine.size, ?_⟩
    unfold settle; rw [dite_eq_left (UInt32.toNat_inj.mp e)]
  | succ m ih =>
    intro fuel hd wait B L ws e g
    have hf : ¬ fuel = 0 := fun e0 => by rw [e0] at e; cases e
    have hj : (fuel - 1).toNat = m := by rw [pred_nat (by omega)]; omega
    have hN := o.count h.lt
    have hs : 32 * nb.toNat ≤ B.size := by rw [g.same.size]; exact o.size
    have hn := h.lt
    dsimp only
    by_cases hh : hd - 1 < nb
    · rw [settle_look _ _ _ _ _ _ _ _ _ hf hh]
      have hb : (hd - 1).toNat < nb.toNat := UInt32.lt_iff_toNat_lt.mp hh
      obtain ⟨B', w', ws', e1, hW, hB, hmem, hsub⟩ := look_ok hs hN hb g.waits fun B wait => settle p.slots (effects.push x) H nb (fuel - 1) (r32 H (((hd - 1) <<< 3) + 4)) wait B L
      rw [e1]
      refine ih _ _ _ _ _ ws' hj ⟨g.fine, g.le, same_trans hB g.same, hW, fun c hc k k1 k2 => (g.sat c hc k k1 k2).imp_right fun ⟨a, w⟩ => ⟨a, ?_⟩⟩
      rcases w with w | w
      · exact .inl (hsub c w)
      · cases w with
        | here e => left; rwa [show c = (hd - 1).toNat by rw [pred_nat (by omega)]; omega]
        | next _ t => exact .inr t
    by_cases h0 : hd = 0
    · subst h0
      by_cases hw : wait = 0
      · subst hw
        have hnil : ws = [] := by
          cases g.waits.chain with
          | nil => rfl
          | cons e _ => cases e
        rw [settle_done _ _ _ _ _ _ _ hf hh]
        refine .inr ⟨g.fine, g.le, fun k hk => ?_⟩
        obtain ⟨b, hb, k1, k2⟩ := o.cover hk
        rcases g.sat b hb k k1 k2 with hs | ⟨_, w | w⟩
        · exact hs
        · rw [hnil] at w; cases w
        · exact absurd w InList.zero
      · obtain ⟨b, ws1, hws, hb1⟩ : ∃ b : UInt32, ∃ ws1, ws = b.toNat :: ws1 ∧ b = wait - 1 := by
          cases g.waits.chain with
          | nil => exact absurd rfl hw
          | @cons _ c l e _ => exact ⟨wait - 1, l, by rw [pred_nat (by omega)]; congr 1; omega, rfl⟩
        subst hws
        have hb : b.toNat < nb.toNat := g.waits.lt _ (.head _)
        have hpop := g.waits.pop hs hN hb
        obtain ⟨t1, _, _, _⟩ := put_table hs hN hb (wordOf B b.toNat 28 &&& 0xFFFFFFBF) fun r hr => by
          rw [has_and, has_drop, decide_eq_false (p := r = 6) (by omega), Bool.not_false, Bool.and_true]
          by_cases hr : r < 32
          · rw [decide_eq_true hr, Bool.and_true]
          · rw [has_ge _ _ (by omega), Bool.false_and]
        have f28 : fld B b 28 = wordOf B b.toNat 28 := fld_eq B (by omega) (by decide)
        have f24 : fld B b 24 = wordOf B b.toNat 24 := fld_eq B (by omega) (by decide)
        rw [← f28] at hpop t1; rw [← f24] at hpop
        have hB1 := same_trans t1 g.same
        obtain ⟨B1, eB1⟩ : ∃ B1, B1 = put B b 28 (fld B b 28 &&& 0xFFFFFFBF) := ⟨_, rfl⟩
        rw [← eB1] at hpop hB1
        have hs1 : 32 * nb.toNat ≤ B1.size := by rw [hB1.size]; exact o.size
        have a1 : (fld B1 b 0).toNat = first B0 b.toNat := by rw [fld_eq B1 (by omega) (by decide)]; exact hB1.first hb
        have a2 : (fld B1 b 4).toNat = stop B0 b.toNat := by rw [fld_eq B1 (by omega) (by decide)]; exact hB1.stop hb
        have hlt := o.lt _ hb
        have hbl := o.below hb
        obtain ⟨start, es⟩ : ∃ start, start = fld B1 b 0 := ⟨_, rfl⟩
        obtain ⟨q, eq⟩ : ∃ q, q = fld B1 b 4 - 1 := ⟨_, rfl⟩
        rw [← es] at a1
        have h2 : q.toNat + 1 = stop B0 b.toNat := by rw [eq, pred_nat (by omega)]; omega
        have inn : ∀ k : UInt32, first B0 b.toNat ≤ k.toNat → k.toNat + 1 < stop B0 b.toNat → Sat p.slots (effects.push x) p.numSlots L k := fun k k1 k2 => by
          rcases g.sat _ hb k k1 (by omega) with hs | ⟨e, _⟩
          · exact hs
          · omega
        rw [settle_pop _ _ _ _ _ _ _ _ hf hh hw b start q _ B1 _ hb1 eB1 es eq rfl rfl]
        obtain ⟨ran, s1, s2⟩ := rewalk h o hb a1 h2 g.fine inn
        generalize again p.slots (effects.push x) start q (stepF p.slots (effects.push x) (liveAt L) q) (wr L q (stepF p.slots (effects.push x) (liveAt L) q)) = L2 at ran s1 s2 ⊢
        split
        · -- nothing changed
          rename_i hv
          have hv := eq_of_beq hv
          rw [liveAt_low _ _ (by omega)] at hv
          refine ih _ _ _ _ _ ws1 hj (g.after h o hb h2 ⟨g.fine, .refl _, fun _ _ => rfl⟩ inn (fun ha => .of_step g.fine g.fine hn (tag_le h (by omega)) hv.symm ha) hB1 hpop (fun _ h => h) (.inl rfl))
        split
        · rename_i hv
          have hv := mono_r16 h (by omega) (eq_of_beq hv)
          rw [a1] at hv
          exact ih _ _ _ _ _ ws1 hj (g.after h o hb h2 ran s1 s2 hB1 hpop (fun _ h => h) (.inl hv))
        have eb : b.toNat.toUInt32 = b := u32_ofNat
        have who := fun c (hc : c < nb.toNat) (q' t : UInt32) (e1 : q'.toNat + 1 = stop B0 c) (ha : Asks p.slots q' t) (ht : t.toNat = first B0 b.toNat) => ask_start h o hl hb hc e1 ha ht
        rw [eb] at who
        split
        · rename_i hz
          have hz : b = 0 := eq_of_beq hz
          refine ih _ _ _ _ _ ws1 hj (g.after h o hb h2 ran s1 s2 hB1 hpop (fun _ h => h) (.inr fun c hc q' t e1 ha ht => ?_))
          rcases who c hc q' t e1 ha ht with w | ⟨w, _⟩
          · exact .inr w
          · rw [hz] at w; cases w
        rename_i hz
        have hb0 : 0 < b.toNat := Nat.pos_of_ne_zero fun e0 => hz (by rw [show b = 0 from UInt32.toNat_inj.mp e0]; rfl)
        have hp1 : (b - 1).toNat = b.toNat - 1 := pred_nat hb0
        split
        · rename_i hsk
          refine ih _ _ _ _ _ ws1 hj (g.after h o hb h2 ran s1 s2 hB1 hpop (fun _ h => h) (.inr fun c hc q' t e1 ha ht => ?_))
          rcases who c hc q' t e1 ha ht with w | ⟨w, w1, w2⟩
          · exact .inr w
          · exfalso
            have ec : (b - 1).toNat = c := by omega
            have hcl := o.below hc; have hct := o.lt c hc
            have hqn : q'.toNat < p.numSlots := by omega
            have es1 : start - 1 = q' := by
              have hnx := o.next c (by omega); rw [← w] at hnx
              exact UInt32.toNat_inj.mp (by rw [pred_nat (by omega)]; omega)
            rw [fld_eq B1 (by omega) (by decide), ec, show (28 : UInt32).toNat = 28 from rfl, keep_shift (hB1.flags c hc), es1] at hsk
            have tagq := tag_op_nat h hqn
            rw [lo_eq h.toSized hqn, show q'.toNat = stop B0 c - 1 by omega] at tagq
            rw [show q'.toNat = stop B0 c - 1 by omega] at w1 w2
            have tg : ∀ k : UInt32, 10 ≤ k → k ≤ 18 → (wordOf B0 c 28 >>> 16 = k ↔ tagOf (p.getSlotRaw (stop B0 c - 1)).1 = k) := o.tag c hc
            rcases Bool.or_eq_true _ _ ▸ hsk with hsk | hsk
            · have hsk := of_decide_eq_true hsk
              generalize wordOf B0 c 28 >>> 16 = T at tg hsk
              have hT : 15 ≤ T.toNat ∧ T.toNat ≤ 18 := by
                have := UInt32.lt_iff_toNat_lt.mp hsk
                rw [UInt32.toNat_sub, show (15 : UInt32).toNat = 15 from rfl, show (4 : UInt32).toNat = 4 from rfl] at this
                have := T.toNat_lt; omega
              have := (tg T (UInt32.le_iff_toNat_le.mpr (by show 10 ≤ _; omega)) (UInt32.le_iff_toNat_le.mpr hT.2)).mp rfl
              rw [this] at tagq; exact w1 ⟨by omega, by omega⟩
            · rw [Bool.and_eq_true] at hsk
              have := (tg 10 (by decide) (by decide)).mp (eq_of_beq hsk.1)
              rw [this] at tagq
              rw [w2 tagq.symm] at hsk; exact absurd hsk.2 (by decide)
        · have hp : (b - 1).toNat < nb.toNat := by omega
          obtain ⟨B', w', ws', e1, hW, hB, hmem, hsub⟩ := look_ok hs1 hN hp hpop fun B wait => settle p.slots (effects.push x) H nb (fuel - 1) (r32 H (b <<< 3)) wait B L2
          rw [e1]
          refine ih _ _ _ _ _ ws' hj (g.after h o hb h2 ran s1 s2 (same_trans hB hB1) hW hsub (.inr fun c hc q' t e1 ha ht => ?_))
          rcases who c hc q' t e1 ha ht with w | ⟨w, _⟩
          · exact .inr w
          · left; rwa [show c = (b - 1).toNat by omega]
    · rw [settle_lost _ _ _ _ _ _ _ _ _ hf hh h0]
      exact .inl ⟨L, g.fine.size, rfl⟩

end

end Trjitt.Ir.FlatOptimizer.Live
