-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveBlocks

/-!
# The first walk

`backward` sees each block once. A block that asked for a place where nothing was live waits (`Back.seen`); so nothing that a block that does not wait has read changes any more.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Ir.DeadStoreAndCopyDce (deadAt pureDefDst)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

theorem ready_asks {s L : ByteArray} {q t : UInt32} (h : ready s L q (liveAt L (q + 1)) = true) (ha : Asks s q t) : liveAt L t ≠ 0 := by
  unfold ready at h; dsimp only at h
  unfold Asks Falls Jumps calleeOf at ha
  generalize r64 s (q <<< 4) = lo at h ha
  have e10 : (10 : UInt32).toNat = 10 := rfl
  have e15 : (15 : UInt32).toNat = 15 := rfl
  rw [tag_lit 10, tag_lit 15] at h
  simp only [tag_range 11 4 (by decide) (by decide), show (11 : UInt32).toNat = 11 from rfl, show (4 : UInt32).toNat = 4 from rfl, e10, e15, decide_eq_true_eq] at h
  split at h
  · rename_i h1
    rw [Bool.and_eq_true] at h
    rcases ha with ⟨_, e⟩ | ⟨_, e⟩ | ⟨e, _⟩
    · rw [e]; exact ne_of_beq_false (by simpa using h.1)
    · rw [e]; exact ne_of_beq_false (by simpa using h.2)
    · omega
  split at h
  · rename_i h1
    rcases ha with ⟨e, _⟩ | ⟨_, e⟩ | ⟨e, _⟩
    · omega
    · rw [e]; exact ne_of_beq_false (by simpa using h)
    · omega
  split at h
  · rename_i h1
    rcases ha with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, e⟩
    · omega
    · omega
    · rw [e]; exact ne_of_beq_false (by simpa using h)
  · rcases ha with ⟨f, e⟩ | ⟨f, _⟩ | ⟨f, _⟩
    · have no : ¬ (tagOf lo - 16 < 3) := by
        rw [tag_range 16 3 (by decide) (by decide), show (16 : UInt32).toNat = 16 from rfl, show (3 : UInt32).toNat = 3 from rfl]; omega
      rw [decide_eq_false no, Bool.false_or] at h
      rw [e]; exact ne_of_beq_false (by simpa using h)
    · omega
    · omega

section
variable {p : PackedIrProg} (h : Plain 27 p) {x : UInt8} {B0 : ByteArray} {nb : UInt32} (o : Outline p B0 nb.toNat)
include h o

/-- One block, from its last slot to its first. -/
theorem block_walk (order : ByteArray) (i : UInt32) (B : ByteArray) (wait : UInt32) {b : Nat} (hb : b < nb.toNat) {start stop' q : UInt32} (h1 : start.toNat = first B0 b)
    (h2 : stop'.toNat = stop B0 b) (hq : stop' - 1 = q) {L dead : ByteArray} {ds : List UInt32} (hf : Fine p.slots (effects.push x) p.numSlots L) (hl : Lists dead ds) (hd : ds.Nodup)
    (hz : ∀ k, first B0 b ≤ k → k < stop B0 b → lv L k = 0) (hnew : ∀ k ∈ ds, ¬ (first B0 b ≤ k.toNat ∧ k.toNat < stop B0 b)) :
    ∃ L' dead' ds', backward p.slots (effects.push x) order nb i start stop' (liveAt L stop') L dead B wait = backward p.slots (effects.push x) order nb i 0 0 0 L' dead' B wait ∧
      Lists dead' ds' ∧ Ran p x (first B0 b) (stop B0 b) L L' ∧ (∀ k ∈ ds, k ∈ ds') ∧
      (∀ k ∈ ds', k ∈ ds ∨ (first B0 b ≤ k.toNat ∧ k.toNat < stop B0 b ∧ (pureDefDst (p.getSlot k.toNat)).toNat < 10)) ∧ ds'.Nodup ∧
      (∀ k : UInt32, first B0 b ≤ k.toNat → k.toNat < stop B0 b → Dead p L' k.toNat → k ∈ ds') ∧
      ∀ k : UInt32, first B0 b ≤ k.toNat → k.toNat < stop B0 b → (k = q → ∀ t, Asks p.slots q t → t.toNat < p.numSlots → lv L t.toNat ≠ 0) → Sat p.slots (effects.push x) p.numSlots L' k := by
  have hn := h.lt
  have hbl := o.below hb
  have hlt := o.lt b hb
  have q1 : q.toNat + 1 = stop'.toNat := by rw [← hq, pred_nat (by omega)]; omega
  have q2 : q + 1 = stop' := by rw [← hq, UInt32.sub_add_cancel]
  have hqn : q.toNat < p.numSlots := by omega
  by_cases hin : Inner p q.toNat
  · obtain ⟨L', dead', ds', e, l, w⟩ := backward_run h (x := x) order nb i B wait stop'.toNat start stop' L dead ds rfl (by omega) (by omega) hf hl hd
      (fun k k1 k2 => by
        by_cases ek : k.toNat = q.toNat
        · rw [ek]; exact hin
        · exact o.inner h hb (by omega) (by omega))
      (fun k hk => by rw [h1, h2]; exact hnew k hk)
    rw [h1, h2] at w
    exact ⟨L', dead', ds', e, l, w.ran, w.sub, w.new, w.nodup, w.dead, fun k k1 k2 _ => w.sat k k1 k2⟩
  · have hen : ¬ eff (effects.push x) (r64 p.slots (q <<< 4)) < 32 := fun e => hin (by have := (eff_end x _ (tag_le h hqn)).mp e; rw [tag_op_nat h hqn] at this; exact this)
    have val : stepF p.slots (effects.push x) (liveAt L) q = endF p.slots (effects.push x) (liveAt L) q (liveAt L stop') (r64 p.slots (q <<< 4)) := by
      unfold stepF; dsimp only; rw [ite_eq_right hen, q2]
    rw [backward_last _ _ _ _ _ _ _ _ _ _ _ _ (by rw [UInt32.le_iff_toNat_le]; omega) q hq hen _ val]
    obtain ⟨hf1, hle1, hv1⟩ := hf.write hn (exit_small h x) hqn
    generalize wr L q (stepF p.slots (effects.push x) (liveAt L) q) = L1 at hf1 hle1 hv1
    have eout : stepF p.slots (effects.push x) (liveAt L) q = liveAt L1 q := by rw [liveAt_low _ _ (by omega), hv1, ite_eq_left rfl]
    rw [eout]
    obtain ⟨L', dead', ds', e, l, w⟩ := backward_run h (x := x) order nb i B wait q.toNat start q L1 dead ds rfl (by omega) (by omega) hf1 hl hd
      (fun k k1 k2 => o.inner h hb (by omega) (by omega)) (fun k hk hc => hnew k hk ⟨by omega, by omega⟩)
    have out : ∀ k, k < first B0 b ∨ stop B0 b ≤ k → lv L' k = lv L k := fun k hk => by rw [w.ran.out k (by omega), hv1, ite_eq_right (by omega)]
    refine ⟨L', dead', ds', e, l, ⟨w.ran.fine, hle1.trans w.ran.le, out⟩, w.sub, fun k hk => ?_, w.nodup, fun k k1 k2 hdd => ?_, fun k k1 k2 ha => ?_⟩
    · exact (w.new k hk).imp_right fun ⟨a, b, c⟩ => ⟨by omega, by omega, c⟩
    · by_cases ek : k.toNat = q.toNat
      · exfalso
        have hp := hdd.1
        rw [ek] at hp; unfold Inner at hin; revert hp hin; generalize p.getSlot q.toNat = op
        cases op <;> first | exact fun hin _ => hin (by simp only [tagNo]; decide) | exact fun _ hp => absurd hp (by simp only [pureDefDst]; decide)
      · exact w.dead k (by omega) (by omega) hdd
    · by_cases ek : k = q
      · rw [ek]
        refine .of_step hf w.ran.fine hn (tag_le h hqn) (by rw [w.ran.out _ (.inr (Nat.le_refl _)), hv1, ite_eq_left rfl]) fun t hat ht => ?_
        have hne := ha ek t hat ht
        exact out _ (by
          by_cases hc : first B0 b ≤ t.toNat ∧ t.toNat < stop B0 b
          · exact absurd (hz _ hc.1 hc.2) hne
          · omega)
      · have : k.toNat ≠ q.toNat := fun e => ek (UInt32.toNat_inj.mp e)
        exact w.sat k (by omega) (by omega)

omit h o in
/-- What holds between two blocks of the first walk. `ds`: the dead definitions found; `ws`: the blocks that wait; bit 128: the block has been walked. -/
structure Back (p : PackedIrProg) (x : UInt8) (B0 : ByteArray) (nb : Nat) (L dead B : ByteArray) (wait : UInt32) (ds : List UInt32) (ws : List Nat) : Prop where
  fine   : Fine p.slots (effects.push x) p.numSlots L
  same   : SameTable B B0 nb
  lists  : Lists dead ds
  nodup  : ds.Nodup
  waits  : Waits B nb wait ws
  walked : ∀ b ∈ ws, has (wordOf B b 28) 7 = true
  zero   : ∀ b < nb, has (wordOf B b 28) 7 = false → ∀ k, first B0 b ≤ k → k < stop B0 b → lv L k = 0
  seen   : ∀ b < nb, has (wordOf B b 28) 7 = true → b ∈ ws ∨ ∀ q t : UInt32, q.toNat + 1 = stop B0 b → Asks p.slots q t → t.toNat < p.numSlots → lv L t.toNat ≠ 0
  sat    : ∀ b < nb, has (wordOf B b 28) 7 = true → ∀ k : UInt32, first B0 b ≤ k.toNat → k.toNat < stop B0 b → Sat p.slots (effects.push x) p.numSlots L k ∨ (k.toNat + 1 = stop B0 b ∧ b ∈ ws)
  dead   : ∀ b < nb, has (wordOf B b 28) 7 = true → ∀ k : UInt32, first B0 b ≤ k.toNat → k.toNat < stop B0 b → Dead p L k.toNat → k ∈ ds
  mem    : ∀ q ∈ ds, (pureDefDst (p.getSlot q.toNat)).toNat < 10 ∧ ∃ b < nb, has (wordOf B b 28) 7 = true ∧ first B0 b ≤ q.toNat ∧ q.toNat < stop B0 b

/-- One more block. `B'` and `ws'`: the block is marked, and it waits or all it asks for is known. -/
theorem Back.walk {L dead B : ByteArray} {wait : UInt32} {ds : List UInt32} {ws : List Nat} (g : Back p x B0 nb.toNat L dead B wait ds ws) (order : ByteArray) (i : UInt32) {b : Nat}
    (hb : b < nb.toNat) (hun : has (wordOf B b 28) 7 = false) {start stop' q : UInt32} (h1 : start.toNat = first B0 b) (h2 : stop'.toNat = stop B0 b) (hq : stop' - 1 = q)
    {B' : ByteArray} {wait' : UInt32} {ws' : List Nat} (hB : SameTable B' B nb.toNat) (hbm : has (wordOf B' b 28) 7 = true) (hne : ∀ c, c ≠ b → wordOf B' c 28 = wordOf B c 28)
    (hW : Waits B' nb.toNat wait' ws') (hsub : ∀ c ∈ ws, c ∈ ws') (hin : ∀ c ∈ ws', c = b ∨ c ∈ ws)
    (hr : b ∈ ws' ∨ ∀ t, Asks p.slots q t → t.toNat < p.numSlots → lv L t.toNat ≠ 0) :
    ∃ L' dead' ds', backward p.slots (effects.push x) order nb i start stop' (liveAt L stop') L dead B' wait' = backward p.slots (effects.push x) order nb i 0 0 0 L' dead' B' wait' ∧
      Back p x B0 nb.toNat L' dead' B' wait' ds' ws' := by
  have hn := h.lt
  have hlt := o.lt b hb
  have hbl := o.below hb
  have hz := g.zero b hb hun
  have q1 : q.toNat + 1 = stop B0 b := by rw [← hq, pred_nat (by omega)]; omega
  obtain ⟨L', dead', ds', e, l, ran, sub, new, nd, hdead, hsat⟩ := block_walk h o (x := x) order i B' wait' hb h1 h2 hq g.fine g.lists g.nodup hz fun k hk hc => by
    obtain ⟨_, c, hc1, hc2, hc3⟩ := g.mem k hk
    rw [o.same hc1 hb hc3 hc, hun] at hc2; cases hc2
  -- a marked block other than `b` is as it was
  have old : ∀ c, c ≠ b → has (wordOf B' c 28) 7 = has (wordOf B c 28) 7 := fun c hc => by rw [hne c hc]
  have keep : ∀ t, lv L t ≠ 0 → lv L' t ≠ 0 := fun t ht e0 => ht (ext fun r => by
    cases hr : has (lv L t) r
    · exact (has_zero r).symm
    · have := ran.le t r hr; rw [e0, has_zero] at this; cases this)
  have apart : ∀ c < nb.toNat, c ≠ b → ∀ k, first B0 c ≤ k → k < stop B0 c → lv L' k = lv L k := fun c hc hcb k k1 k2 => ran.out k (by
    by_cases hk : first B0 b ≤ k ∧ k < stop B0 b
    · exact absurd (o.same hc hb ⟨k1, k2⟩ hk) hcb
    · omega)
  have known : ∀ t : Nat, lv L t ≠ 0 → lv L' t = lv L t := fun t ht => ran.out t (by
    by_cases hk : first B0 b ≤ t ∧ t < stop B0 b
    · exact absurd (hz t hk.1 hk.2) ht
    · omega)
  refine ⟨L', dead', ds', e, ran.fine, same_trans hB g.same, l, nd, hW, fun c hc => ?_, fun c hc hm k k1 k2 => ?_, fun c hc hm => ?_, fun c hc hm k k1 k2 => ?_, fun c hc hm k k1 k2 hdd => ?_, fun k hk => ?_⟩
  · by_cases hcb : c = b
    · rw [hcb]; exact hbm
    · rw [old c hcb]; exact g.walked c ((hin c hc).resolve_left hcb)
  · have hcb : c ≠ b := fun e => by rw [e, hbm] at hm; cases hm
    rw [old c hcb] at hm
    rw [apart c hc hcb k k1 k2]; exact g.zero c hc hm k k1 k2
  · by_cases hcb : c = b
    · rw [hcb]
      refine hr.imp_right fun ha q' t e1 hat ht => keep _ (ha t ?_ ht)
      rw [show q = q' from UInt32.toNat_inj.mp (by omega)]; exact hat
    · rw [old c hcb] at hm
      exact (g.seen c hc hm).imp (hsub c) fun ha q' t e1 hat ht => keep _ (ha q' t e1 hat ht)
  · by_cases hcb : c = b
    · rw [hcb] at k1 k2 ⊢
      by_cases hkq : k = q
      · rcases hr with hr | hr
        · exact .inr ⟨by rw [hkq]; exact q1, hr⟩
        · exact .inl (hsat k k1 k2 fun _ => hr)
      · exact .inl (hsat k k1 k2 fun e => absurd e hkq)
    · rw [old c hcb] at hm
      have hcl := o.below hc
      rcases g.sat c hc hm k k1 k2 with hs | ⟨e1, hw⟩
      · by_cases hl : k.toNat + 1 = stop B0 c
        · rcases g.seen c hc hm with hw | ha
          · exact .inr ⟨hl, hsub c hw⟩
          · exact .inl (hs.congr g.fine ran.fine (tag_le h (by omega)) (apart c hc hcb _ k1 k2) fun t hat ht => known _ (ha k t hl hat ht))
        · refine .inl (hs.congr g.fine ran.fine (tag_le h (by omega)) (apart c hc hcb _ k1 k2) fun t hat ht => ?_)
          rcases o.asks h hc k1 k2 hat ht with ⟨a1, a2⟩ | ⟨a1, _⟩
          · rw [a2]; exact apart c hc hcb _ (by omega) a1
          · exact absurd a1 hl
      · exact .inr ⟨e1, hsub c hw⟩
  · by_cases hcb : c = b
    · rw [hcb] at k1 k2; exact hdead k k1 k2 hdd
    · rw [old c hcb] at hm; exact sub k (g.dead c hc hm k k1 k2 (hdd.before ran.le))
  · rcases new k hk with hk | ⟨k1, k2, k3⟩
    · obtain ⟨a, c, hc, hm, k12⟩ := g.mem k hk
      refine ⟨a, c, hc, ?_, k12⟩
      by_cases hcb : c = b
      · rw [hcb]; exact hbm
      · rw [old c hcb]; exact hm
    · exact ⟨k3, b, hb, hbm, k1, k2⟩

omit h o in
theorem backward_pick (s E order : ByteArray) (nb i : UInt32) (L dead B : ByteArray) (wait : UInt32) (hi : ¬ i = 0) (b : UInt32) (hb : r32 order ((i - 1) <<< 2) = b) :
    backward s E order nb i 0 0 0 L dead B wait =
      if (decide (b ≥ nb) || fld B b 28 &&& 128 != 0) = true then backward s E order nb (i - 1) 0 0 0 L dead B wait
      else if ready s L (hi32 (ends B b) - 1) (liveAt L (hi32 (ends B b))) = true then
        backward s E order nb (i - 1) (ends B b).toUInt32 (hi32 (ends B b)) (liveAt L (hi32 (ends B b))) L dead (put B b 28 (fld B b 28 ||| 128)) wait
      else backward s E order nb (i - 1) (ends B b).toUInt32 (hi32 (ends B b)) (liveAt L (hi32 (ends B b))) L dead
        (w64 B ((b <<< 5) + 24) (wait.toUInt64 ||| ((fld B b 28 ||| 192).toUInt64 <<< 32))) (b + 1) := by
  subst hb
  conv => lhs; unfold backward
  rw [dite_eq_left (UInt32.le_refl 0), dite_eq_right hi]

/-- **The first walk.** -/
theorem backward_ok (order : ByteArray) : ∀ (m : Nat) (i : UInt32) (L dead B : ByteArray) (wait : UInt32) (ds : List UInt32) (ws : List Nat), i.toNat = m →
    Back p x B0 nb.toNat L dead B wait ds ws → ∃ ds' ws', let r := backward p.slots (effects.push x) order nb i 0 0 0 L dead B wait; Back p x B0 nb.toNat r.L r.dead r.B r.wait ds' ws' := by
  intro m
  induction m with
  | zero =>
    intro i L dead B wait ds ws e g
    refine ⟨ds, ws, ?_⟩
    unfold backward
    rw [dite_eq_left (UInt32.le_refl 0), dite_eq_left (UInt32.toNat_inj.mp e)]
    exact g
  | succ m ih =>
    intro i L dead B wait ds ws e g
    have hi : ¬ i = 0 := fun e0 => by rw [e0] at e; cases e
    have hj : (i - 1).toNat = m := by rw [pred_nat (by omega)]; omega
    have hN := o.count h.lt
    have hs : 32 * nb.toNat ≤ B.size := by rw [g.same.size]; exact o.size
    dsimp only
    rw [backward_pick _ _ _ _ _ _ _ _ _ hi _ rfl]
    generalize r32 order ((i - 1) <<< 2) = b
    split
    · exact ih _ _ _ _ _ _ _ hj g
    · rename_i hc
      rw [Bool.or_eq_true, not_or, decide_eq_true_eq] at hc
      have hb : b.toNat < nb.toNat := UInt32.lt_iff_toNat_lt.mp (UInt32.not_le.mp hc.1)
      have hw : fld B b 28 = wordOf B b.toNat 28 := fld_eq B (by omega) (by decide)
      have hun : has (wordOf B b.toNat 28) 7 = false := by
        have := hc.2; rw [test128, hw] at this; exact Bool.eq_false_iff.mpr this
      obtain ⟨e1, e2⟩ := ends_eq B (b := b) (by omega) (by omega)
      have s1 : (ends B b).toUInt32.toNat = first B0 b.toNat := by rw [e1]; exact g.same.first hb
      have s2 : (hi32 (ends B b)).toNat = stop B0 b.toNat := by rw [e2]; exact g.same.stop hb
      have hlt := o.lt _ hb
      have hout : (hi32 (ends B b) - 1) + 1 = hi32 (ends B b) := UInt32.sub_add_cancel ..
      have hbl := o.below hb
      have hn := h.lt
      rw [hw]
      have hnew : b.toNat ∉ ws := fun hm => by rw [g.walked _ hm] at hun; cases hun
      split
      · rename_i hr
        have hx : ∀ r, r ≠ 7 → has (wordOf B b.toNat 28 ||| 128) r = has (wordOf B b.toNat 28) r := fun r hr => by rw [has_or, has_128, decide_eq_false hr, Bool.or_false]
        obtain ⟨t1, t2, _, t4⟩ := put_table hs hN hb (wordOf B b.toNat 28 ||| 128) fun r hr => hx r (by omega)
        obtain ⟨L', dead', ds', e', g'⟩ := g.walk h o order (i - 1) hb hun s1 s2 rfl t1 (by rw [t2, has_or, has_128]; simp) t4 (g.waits.mark hs hN hb _ (fun r hr => hx r (by omega)) (hx 6 (by decide)))
          (fun _ h => h) (fun _ h => .inr h) (.inr fun t hat ht => by
            rw [← hout] at hr
            have := ready_asks (by rw [hout] at hr ⊢; exact hr) hat
            rwa [liveAt_low _ _ (by omega)] at this)
        rw [e']; exact ih _ _ _ _ _ _ _ hj g'
      · have hx : ∀ r, r ≠ 6 → r ≠ 7 → has (wordOf B b.toNat 28 ||| 192) r = has (wordOf B b.toNat 28) r := fun r h1 h2 => by
          rw [has_or, has_192, decide_eq_false h1, decide_eq_false h2, Bool.or_false, Bool.or_false]
        obtain ⟨t1, _, t3, t4⟩ := push_table hs hN hb (w := wait) (wordOf B b.toNat 28 ||| 192) fun r hr => hx r (by omega) (by omega)
        obtain ⟨L', dead', ds', e', g'⟩ := g.walk h o order (i - 1) hb hun s1 s2 rfl t1 (by rw [t3, has_or, has_192]; simp) (fun c hc => (t4 c hc).2)
          (g.waits.push hs hN hb hnew _ (fun r hr => hx r (by omega) (by omega)) (by rw [has_or, has_192]; simp))
          (fun _ h => .tail _ h) (fun _ h => List.mem_cons.mp h) (.inl (.head _))
        rw [e']; exact ih _ _ _ _ _ _ _ hj g'

end

end Trjitt.Ir.FlatOptimizer.Live
