-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveDead

/-!
# A walk through one block

`again_run`: a block whose end changed, back to its start. `backward_run`: the slots of a block in front of its last one, seen for the first time.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab
open Trjitt.Backend.X64CodeBuf (pushLe64Fast)
open Trjitt.Ir.DeadStoreAndCopyDce (deadAt pureDefDst)

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

theorem again_stop (s E : ByteArray) (start pc out : UInt32) (L : ByteArray) (h : pc ≤ start) : again s E start pc out L = L := by unfold again; exact dite_eq_left h
theorem again_step (s E : ByteArray) (start pc out : UInt32) (L : ByteArray) (h : ¬ pc ≤ start) (q : UInt32) (hq : pc - 1 = q) (v : UInt32)
    (hv : v = inside (eff E (r64 s (q <<< 4))) (r64 s (q <<< 4)) out) :
    again s E start pc out L = if (v == liveAt L q) = true then L else again s E start q v (wr L q v) := by
  subst hq hv
  conv => lhs; unfold again
  rw [dite_eq_right h]; rfl

/-- Slot `k` goes on to the next one and nowhere else. -/
def Inner (p : PackedIrProg) (k : Nat) : Prop := ¬ (10 ≤ (tagNo (p.getSlot k)).toNat ∧ (tagNo (p.getSlot k)).toNat ≤ 18)

section
variable {p : PackedIrProg} (h : Plain 27 p) {x : UInt8}
include h

theorem asks_inner {q t : UInt32} (hq : q.toNat < p.numSlots) (hi : Inner p q.toNat) (ha : Asks p.slots q t) : t = q + 1 := by
  unfold Asks Falls Jumps at ha; rw [tag_op_nat h hq] at ha
  unfold Inner at hi
  rcases ha with ⟨_, e⟩ | ⟨f, _⟩ | ⟨f, _⟩
  · exact e
  · omega
  · omega

/-- The step of an inner slot, as the walks compute it from what is live behind the slot. -/
theorem inner_val {q : UInt32} (hq : q.toNat < p.numSlots) (hi : Inner p q.toNat) (L : ByteArray) :
    stepF p.slots (effects.push x) (liveAt L) q = inside (eff (effects.push x) (r64 p.slots (q <<< 4))) (r64 p.slots (q <<< 4)) (liveAt L (q + 1)) :=
  stepF_inside _ _ _ _ (tag_le h hq) (by rw [tag_op_nat h hq]; exact hi)

theorem exit_small (x : UInt8) : (r8 (effects.push x) 1024).toNat < 2048 := by rw [exit_eq]; have := x.toNat_lt; omega

/-- `L'` comes from `L` by steps in front of `pc`, down to `start`. -/
structure Ran (p : PackedIrProg) (x : UInt8) (start pc : Nat) (L L' : ByteArray) : Prop where
  fine : Fine p.slots (effects.push x) p.numSlots L'
  le   : Le L L'
  out  : ∀ k, k < start ∨ pc ≤ k → lv L' k = lv L k

/-! ### Again -/

theorem again_run : ∀ (m : Nat) (start pc : UInt32) (L : ByteArray), pc.toNat = m → start.toNat ≤ pc.toNat → pc.toNat < p.numSlots → Fine p.slots (effects.push x) p.numSlots L →
    (∀ k : UInt32, start.toNat ≤ k.toNat → k.toNat < pc.toNat → Inner p k.toNat) →
    (∀ k : UInt32, start.toNat ≤ k.toNat → k.toNat + 1 < pc.toNat → Sat p.slots (effects.push x) p.numSlots L k) →
    let L' := again p.slots (effects.push x) start pc (liveAt L pc) L
    Ran p x start.toNat pc.toNat L L' ∧ ∀ k : UInt32, start.toNat ≤ k.toNat → k.toNat < pc.toNat → Sat p.slots (effects.push x) p.numSlots L' k := by
  intro m
  induction m with
  | zero =>
    intro start pc L e hs hpc hf hi hsat
    rw [again_stop _ _ _ _ _ _ (show pc ≤ start by rw [UInt32.le_iff_toNat_le]; omega)]
    exact ⟨⟨hf, .refl _, fun _ _ => rfl⟩, fun k _ hk => by omega⟩
  | succ m ih =>
    intro start pc L e hs hpc hf hi hsat
    have hn := h.lt
    by_cases hle : pc ≤ start
    · rw [again_stop _ _ _ _ _ _ hle]
      have := UInt32.le_iff_toNat_le.mp hle
      exact ⟨⟨hf, .refl _, fun _ _ => rfl⟩, fun k _ hk => by omega⟩
    · have hlt : start.toNat < pc.toNat := Nat.lt_of_not_le fun hc => hle (UInt32.le_iff_toNat_le.mpr hc)
      have hq : (pc - 1).toNat = m := by rw [pred_nat (by omega)]; omega
      have hq1 : (pc - 1) + 1 = pc := by rw [UInt32.sub_add_cancel]
      obtain ⟨q, hq0⟩ : ∃ q, pc - 1 = q := ⟨_, rfl⟩
      rw [hq0] at hq hq1
      have hqn : q.toNat < p.numSlots := by omega
      have hin := hi q (by omega) (by omega)
      have val := inner_val h (x := x) hqn hin L
      rw [hq1] at val
      rw [again_step _ _ _ _ _ _ hle q hq0 _ val]
      have ht := tag_le h hqn
      split
      · rename_i heq
        have heq := eq_of_beq heq
        rw [liveAt_low _ _ (by omega)] at heq
        refine ⟨⟨hf, .refl _, fun _ _ => rfl⟩, fun k h1 h2 => ?_⟩
        by_cases ek : k.toNat = q.toNat
        · rw [UInt32.toNat_inj.mp ek]
          exact .of_step hf hf hn ht heq.symm fun _ _ _ => rfl
        · exact hsat k h1 (by omega)
      · obtain ⟨hf1, hle1, hv1⟩ := hf.write hn (exit_small h x) hqn
        generalize hL1 : wr L q (stepF p.slots (effects.push x) (liveAt L) q) = L1 at hf1 hle1 hv1
        have eout : stepF p.slots (effects.push x) (liveAt L) q = liveAt L1 q := by rw [liveAt_low _ _ (by omega), hv1, ite_eq_left rfl]
        rw [eout]
        have sat1 : ∀ k : UInt32, start.toNat ≤ k.toNat → k.toNat + 1 < q.toNat → Sat p.slots (effects.push x) p.numSlots L1 k := fun k h1 h2 => by
          refine (hsat k h1 (by omega)).congr hf hf1 (tag_le h (by omega)) (by rw [hv1, ite_eq_right (by omega)]) fun t ha _ => ?_
          rw [asks_inner h (by omega) (hi k h1 (by omega)) ha, next_nat h (by omega), hv1, ite_eq_right (by omega)]
        obtain ⟨r, s2⟩ := ih start q L1 hq (by omega) (by omega) hf1 (fun k h1 h2 => hi k h1 (by omega)) sat1
        refine ⟨⟨r.fine, hle1.trans r.le, fun k hk => ?_⟩, fun k h1 h2 => ?_⟩
        · rw [r.out k (by omega), hv1, ite_eq_right (by omega)]
        · by_cases ek : k.toNat = q.toNat
          · rw [UInt32.toNat_inj.mp ek]
            refine .of_step hf r.fine hn ht (by rw [r.out _ (.inr (Nat.le_refl _)), hv1, ite_eq_left rfl]) fun t ha _ => ?_
            rw [asks_inner h hqn hin ha, next_nat h hqn, r.out _ (by omega), hv1, ite_eq_right (by omega)]
          · exact s2 k h1 (by omega)

/-! ### For the first time -/

omit h in
theorem backward_next (s E order : ByteArray) (nb i first pc out : UInt32) (L dead B : ByteArray) (wait : UInt32) (h : pc ≤ first) :
    backward s E order nb i first pc out L dead B wait = backward s E order nb i 0 0 0 L dead B wait := by
  conv => lhs; unfold backward
  conv => rhs; unfold backward
  rw [dite_eq_left h, dite_eq_left (UInt32.le_refl 0)]
omit h in
theorem backward_inner (s E order : ByteArray) (nb i first pc out : UInt32) (L dead B : ByteArray) (wait : UInt32) (h : ¬ pc ≤ first) (q : UInt32) (hq : pc - 1 = q)
    (he : eff E (r64 s (q <<< 4)) < 32) (v : UInt32) (hv : v = inside (eff E (r64 s (q <<< 4))) (r64 s (q <<< 4)) out) :
    backward s E order nb i first pc out L dead B wait = backward s E order nb i first q v (wr L q v)
      (if skips (eff E (r64 s (q <<< 4))) (r64 s (q <<< 4)) out = true then pushLe64Fast dead q.toUInt64 else dead) B wait := by
  subst hq hv
  conv => lhs; unfold backward
  rw [dite_eq_right h]; dsimp only
  rw [ite_eq_left (show r8 E _ < 32 from he)]
  unfold inside
  change (if skips (eff E (r64 s ((pc - 1) <<< 4))) (r64 s ((pc - 1) <<< 4)) out = true then _ else _) = _
  cases hs : skips (eff E (r64 s ((pc - 1) <<< 4))) (r64 s ((pc - 1) <<< 4)) out
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]; rfl
omit h in
theorem backward_last (s E order : ByteArray) (nb i first pc out : UInt32) (L dead B : ByteArray) (wait : UInt32) (h : ¬ pc ≤ first) (q : UInt32) (hq : pc - 1 = q)
    (he : ¬ eff E (r64 s (q <<< 4)) < 32) (v : UInt32) (hv : v = endF s E (liveAt L) q out (r64 s (q <<< 4))) :
    backward s E order nb i first pc out L dead B wait = backward s E order nb i first q v (wr L q v) dead B wait := by
  subst hq hv
  conv => lhs; unfold backward
  rw [dite_eq_right h]; dsimp only
  rw [ite_eq_right (show ¬ r8 E _ < 32 from he)]; rfl

/-- What a walk through the slots from `start` to `pc` leaves: `ds` were the dead definitions found before. -/
structure Walk (p : PackedIrProg) (x : UInt8) (start pc : Nat) (L L' : ByteArray) (ds ds' : List UInt32) : Prop where
  ran   : Ran p x start pc L L'
  sat   : ∀ k : UInt32, start ≤ k.toNat → k.toNat < pc → Sat p.slots (effects.push x) p.numSlots L' k
  sub   : ∀ q ∈ ds, q ∈ ds'
  new   : ∀ q ∈ ds', q ∈ ds ∨ (start ≤ q.toNat ∧ q.toNat < pc ∧ (pureDefDst (p.getSlot q.toNat)).toNat < 10)
  nodup : ds'.Nodup
  dead  : ∀ k : UInt32, start ≤ k.toNat → k.toNat < pc → Dead p L' k.toNat → k ∈ ds'

theorem skips_dead {q : UInt32} (hq : q.toNat < p.numSlots) {L : ByteArray} :
    skips (eff (effects.push x) (r64 p.slots (q <<< 4))) (r64 p.slots (q <<< 4)) (liveAt L (q + 1)) = true ↔ Dead p L q.toNat := by
  have := h.lt
  rw [lo_code h hq, eff_op _ _ (tagNo_le h hq), skips_eq _ (tagNo_le h hq), liveAt_low _ _ (by rw [next_nat h hq]; omega), next_nat h hq, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']
  exact .rfl

theorem backward_run (order : ByteArray) (nb i : UInt32) (B : ByteArray) (wait : UInt32) : ∀ (m : Nat) (start pc : UInt32) (L dead : ByteArray) (ds : List UInt32),
    pc.toNat = m → start.toNat ≤ pc.toNat → pc.toNat ≤ p.numSlots → Fine p.slots (effects.push x) p.numSlots L → Lists dead ds → ds.Nodup →
    (∀ k : UInt32, start.toNat ≤ k.toNat → k.toNat < pc.toNat → Inner p k.toNat) → (∀ k ∈ ds, ¬ (start.toNat ≤ k.toNat ∧ k.toNat < pc.toNat)) →
    ∃ L' dead' ds', backward p.slots (effects.push x) order nb i start pc (liveAt L pc) L dead B wait = backward p.slots (effects.push x) order nb i 0 0 0 L' dead' B wait ∧
      Lists dead' ds' ∧ Walk p x start.toNat pc.toNat L L' ds ds' := by
  intro m
  induction m with
  | zero =>
    intro start pc L dead ds e hs hpc hf hl hd hi hnew
    exact ⟨L, dead, ds, backward_next _ _ _ _ _ _ _ _ _ _ _ _ (by rw [UInt32.le_iff_toNat_le]; omega), hl,
      ⟨hf, .refl _, fun _ _ => rfl⟩, fun k _ hk => by omega, fun _ h => h, fun _ h => .inl h, hd, fun k _ hk => by omega⟩
  | succ m ih =>
    intro start pc L dead ds e hs hpc hf hl hd hi hnew
    have hn := h.lt
    by_cases hle : pc ≤ start
    · have := UInt32.le_iff_toNat_le.mp hle
      exact ⟨L, dead, ds, backward_next _ _ _ _ _ _ _ _ _ _ _ _ hle, hl,
        ⟨hf, .refl _, fun _ _ => rfl⟩, fun k _ hk => by omega, fun _ h => h, fun _ h => .inl h, hd, fun k _ hk => by omega⟩
    · have hlt : start.toNat < pc.toNat := Nat.lt_of_not_le fun hc => hle (UInt32.le_iff_toNat_le.mpr hc)
      have hq : (pc - 1).toNat = m := by rw [pred_nat (by omega)]; omega
      have hq1 : (pc - 1) + 1 = pc := by rw [UInt32.sub_add_cancel]
      obtain ⟨q, hq0⟩ : ∃ q, pc - 1 = q := ⟨_, rfl⟩
      rw [hq0] at hq hq1
      have hqn : q.toNat < p.numSlots := by omega
      have hin := hi q (by omega) (by omega)
      have val := inner_val h (x := x) hqn hin L
      have hsk := skips_dead h (x := x) hqn (L := L)
      rw [hq1] at val hsk
      have ht := tag_le h hqn
      rw [backward_inner _ _ _ _ _ _ _ _ _ _ _ _ hle q hq0 ((eff_end x _ ht).mpr (by rw [tag_op_nat h hqn]; exact hin)) _ val]
      obtain ⟨hf1, hle1, hv1⟩ := hf.write hn (exit_small h x) hqn
      generalize hL1 : wr L q (stepF p.slots (effects.push x) (liveAt L) q) = L1 at hf1 hle1 hv1
      have eout : stepF p.slots (effects.push x) (liveAt L) q = liveAt L1 q := by rw [liveAt_low _ _ (by omega), hv1, ite_eq_left rfl]
      rw [eout]
      generalize hD1 : (if skips _ _ (liveAt L pc) = true then pushLe64Fast dead q.toUInt64 else dead) = dead1
      obtain ⟨ds1, hl1, hd1, hs1, hn1, hin1⟩ : ∃ ds1, Lists dead1 ds1 ∧ ds1.Nodup ∧ (∀ k ∈ ds, k ∈ ds1) ∧
          (∀ k ∈ ds1, k ∈ ds ∨ (k = q ∧ (pureDefDst (p.getSlot q.toNat)).toNat < 10)) ∧ (Dead p L q.toNat → q ∈ ds1) := by
        rw [← hD1]; split
        · rename_i hc
          have hc := hsk.mp hc
          refine ⟨ds ++ [q], hl.push q, ?_, fun k hk => List.mem_append_left _ hk, fun k hk => ?_, fun _ => List.mem_append_right _ (.head _)⟩
          · refine List.nodup_append.mpr ⟨hd, by simp, fun a ha b hb e => ?_⟩
            rw [List.mem_singleton.mp hb] at e; exact hnew a ha (by rw [e]; omega)
          · rcases List.mem_append.mp hk with hk | hk
            · exact .inl hk
            · exact .inr ⟨List.mem_singleton.mp hk, hc.1⟩
        · rename_i hc
          exact ⟨ds, hl, hd, fun _ h => h, fun _ h => .inl h, fun hdd => absurd (hsk.mpr hdd) hc⟩
      obtain ⟨L', dead', ds', heq, hl', w⟩ := ih start q L1 dead1 ds1 hq (by omega) (by omega) hf1 hl1 hd1 (fun k h1 h2 => hi k h1 (by omega)) fun k hk => by
        rcases hn1 k hk with hk | ⟨hk, _⟩
        · exact fun hc => hnew k hk ⟨hc.1, by omega⟩
        · rw [hk]; omega
      refine ⟨L', dead', ds', heq, hl', ⟨w.ran.fine, hle1.trans w.ran.le, fun k hk => ?_⟩, fun k h1 h2 => ?_, fun k hk => w.sub k (hs1 k hk), fun k hk => ?_, w.nodup, fun k h1 h2 hdd => ?_⟩
      · rw [w.ran.out k (by omega), hv1, ite_eq_right (by omega)]
      · by_cases ek : k.toNat = q.toNat
        · rw [UInt32.toNat_inj.mp ek]
          refine .of_step hf w.ran.fine hn ht (by rw [w.ran.out _ (.inr (Nat.le_refl _)), hv1, ite_eq_left rfl]) fun t ha _ => ?_
          rw [asks_inner h hqn hin ha, next_nat h hqn, w.ran.out _ (by omega), hv1, ite_eq_right (by omega)]
        · exact w.sat k h1 (by omega)
      · rcases w.new k hk with hk | ⟨h1, h2, h3⟩
        · rcases hn1 k hk with hk | ⟨hk, hp⟩
          · exact .inl hk
          · exact .inr ⟨by rw [hk]; omega, by rw [hk]; omega, by rw [hk]; exact hp⟩
        · exact .inr ⟨h1, by omega, h3⟩
      · by_cases ek : k.toNat = q.toNat
        · rw [UInt32.toNat_inj.mp ek] at hdd ⊢
          exact w.sub q (hin1 (hdd.before (hle1.trans w.ran.le)))
        · exact w.dead k h1 (by omega) hdd

end

end Trjitt.Ir.FlatOptimizer.Live
