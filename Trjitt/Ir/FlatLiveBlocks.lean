-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Ir.FlatLiveRuns

/-!
# The blocks and the list of those that wait

`Tiles`: what `Outline` says of the slots of a block. `Waits`: the list through word 24 holds exactly the blocks with bit 64.
-/

set_option autoImplicit false

namespace Trjitt.Ir.FlatOptimizer.Live

open Trjitt.Sbpf Trjitt.FastByteSlab

local macro_rules | `($x <<< $y) => `(ShiftLeft.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(ShiftRight.shiftRight $x $y)

section
variable {p : PackedIrProg} {B : ByteArray} {nb : Nat} (o : Outline p B nb)
include o

theorem _root_.Trjitt.Ir.FlatOptimizer.Outline.order : ∀ (d a b : Nat), a + d = b → b < nb → first B a ≤ first B b ∧ (0 < d → stop B a ≤ first B b)
  | 0, a, b, e, _ => ⟨by rw [show a = b by omega]; exact Nat.le_refl _, fun h => absurd h (Nat.lt_irrefl _)⟩
  | d + 1, a, b, e, hb => by
    have h1 := o.next a (by omega)
    have h2 := o.lt a (by omega)
    have h3 := (Outline.order d (a + 1) b (by omega) hb).1
    omega
theorem _root_.Trjitt.Ir.FlatOptimizer.Outline.below {b : Nat} (hb : b < nb) : stop B b ≤ p.numSlots := by
  by_cases h : b = nb - 1
  · rw [h, o.last]; exact Nat.le_refl _
  · have h1 := (o.order (nb - 1 - b) b (nb - 1) (by omega) (by omega)).2 (by omega)
    have h2 := o.lt (nb - 1) (by omega)
    have h3 := o.last
    omega
/-- A slot lies in one block only. -/
theorem _root_.Trjitt.Ir.FlatOptimizer.Outline.same {a b k : Nat} (ha : a < nb) (hb : b < nb) (h1 : first B a ≤ k ∧ k < stop B a) (h2 : first B b ≤ k ∧ k < stop B b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · have := (o.order (b - a) a b (by omega) hb).2 (by omega); omega
  · exact h
  · have := (o.order (a - b) b a (by omega) ha).2 (by omega); omega
theorem _root_.Trjitt.Ir.FlatOptimizer.Outline.start_in {b t : Nat} (hb : b < nb) (ht : IsStart B nb t) (h : first B b ≤ t ∧ t < stop B b) : t = first B b := by
  obtain ⟨a, ha, e⟩ := ht
  have := o.lt a ha
  rw [← e, o.same ha hb (k := t) (by omega) h]
/-- Every slot lies in a block. -/
theorem _root_.Trjitt.Ir.FlatOptimizer.Outline.cover {k : Nat} (hk : k < p.numSlots) : ∃ b < nb, first B b ≤ k ∧ k < stop B b := by
  have key : ∀ d b, b + d + 1 = nb → first B b ≤ k → ∃ b < nb, first B b ≤ k ∧ k < stop B b := by
    intro d
    induction d with
    | zero =>
      intro b e hf
      refine ⟨b, by omega, hf, ?_⟩
      rw [show b = nb - 1 by omega, o.last]; exact hk
    | succ d ih =>
      intro b e hf
      by_cases hs : k < stop B b
      · exact ⟨b, by omega, hf, hs⟩
      · exact ih (b + 1) (by omega) (by rw [← o.next b (by omega)]; omega)
  have := o.pos
  exact key (nb - 1) 0 (by omega) (by rw [o.zero]; exact Nat.zero_le _)
theorem _root_.Trjitt.Ir.FlatOptimizer.Outline.count (hn : p.numSlots < 2 ^ 27) : nb < 2 ^ 27 := by
  have key : ∀ b < nb, b ≤ first B b := by
    intro b
    induction b with
    | zero => intro _; exact Nat.zero_le _
    | succ b ih =>
      intro hb
      have h1 := ih (by omega); have h2 := o.lt b (by omega); have h3 := o.next b hb; omega
  have h0 := o.pos
  have h1 := key (nb - 1) (by omega); have h2 := o.lt (nb - 1) (by omega); have h3 := o.last; omega

/-- A slot with another one behind it in its block goes on to that one. -/
theorem _root_.Trjitt.Ir.FlatOptimizer.Outline.inner (h : Plain 27 p) {b k : Nat} (hb : b < nb) (h1 : first B b ≤ k) (h2 : k + 1 < stop B b) : Inner p k := by
  intro ht
  have hbl := o.below hb
  have term : (p.getSlot k).isBlockTerminator = true := by
    revert ht; generalize p.getSlot k = op
    cases op <;> first | exact fun _ => rfl | exact fun ht => absurd ht (by simp only [tagNo]; decide)
  have := o.start_in hb (o.leaves k (by omega) term) (by omega)
  omega

/-- Whatever slot of a block asks for: the slot behind it, or, for the last one, starts of blocks. -/
theorem _root_.Trjitt.Ir.FlatOptimizer.Outline.asks (h : Plain 27 p) {b : Nat} (hb : b < nb) {q t : UInt32} (h1 : first B b ≤ q.toNat) (h2 : q.toNat < stop B b) (ha : Asks p.slots q t) (ht : t.toNat < p.numSlots) :
    (q.toNat + 1 < stop B b ∧ t.toNat = q.toNat + 1) ∨ (q.toNat + 1 = stop B b ∧ IsStart B nb t.toNat) := by
  have hbl := o.below hb
  by_cases hl : q.toNat + 1 < stop B b
  · left
    have hq : q.toNat < p.numSlots := by omega
    refine ⟨hl, ?_⟩
    rw [asks_inner h hq (o.inner h hb h1 hl) ha, next_nat h hq]
  · right
    refine ⟨by omega, ?_⟩
    rcases asks_flow h (by omega) ha ht with ⟨e, _⟩ | ⟨e, f⟩ | ⟨c, e, ec, hne⟩
    · have hb1 : b + 1 < nb := by
        refine Nat.lt_of_not_le fun hc => ?_
        have : b = nb - 1 := by omega
        rw [this, o.last] at hl h2; omega
      exact ⟨b + 1, hb1, by rw [← o.next b hb1]; omega⟩
    · exact o.jumps _ (by omega) _ ht e f
    · rw [← ec]; exact o.callee _ (by omega) c e (by omega) hne

end

/-! ## Bits of the last word -/

theorem test64 (x : UInt32) : (x &&& 64 != 0) = has x 6 := by
  have h := and_bit_zero x 6 (by decide)
  show (!(x &&& 64 == 0)) = _
  rw [show (64 : UInt32) = bitR 6 from rfl, h, Bool.not_not]; rfl
theorem test128 (x : UInt32) : (x &&& 128 != 0) = has x 7 := by
  have h := and_bit_zero x 7 (by decide)
  show (!(x &&& 128 == 0)) = _
  rw [show (128 : UInt32) = bitR 7 from rfl, h, Bool.not_not]; rfl

theorem lit (x : UInt32) (f : Nat → Bool) (h : ∀ k : Fin 32, has x k.val = f k.val) (h' : ∀ r, 32 ≤ r → f r = false) (r : Nat) : has x r = f r := by
  by_cases hr : r < 32
  · exact h ⟨r, hr⟩
  · rw [h' r (by omega)]; exact has_ge _ _ (by omega)
theorem has_64 (r : Nat) : has 64 r = decide (r = 6) := has_bitR 6 (by decide) r
theorem has_128 (r : Nat) : has 128 r = decide (r = 7) := has_bitR 7 (by decide) r
theorem has_192 (r : Nat) : has 192 r = (decide (r = 6) || decide (r = 7)) := by
  rw [show (192 : UInt32) = 64 ||| 128 from rfl, has_or, has_64, has_128]
theorem has_keep (r : Nat) : has 0xFFFF0007 r = (decide (r < 32) && (decide (r < 3) || decide (16 ≤ r))) :=
  lit _ (fun r => decide (r < 32) && (decide (r < 3) || decide (16 ≤ r))) (by decide) (fun r h => by simp only [decide_eq_false (p := r < 32) (by omega), Bool.false_and]) r
theorem has_drop (r : Nat) : has 0xFFFFFFBF r = (decide (r < 32) && !decide (r = 6)) :=
  lit _ (fun r => decide (r < 32) && !decide (r = 6)) (by decide) (fun r h => by simp only [decide_eq_false (p := r < 32) (by omega), Bool.false_and]) r

/-- Two words with the same bits but for 3 to 15. -/
theorem keep_of {x y : UInt32} (h : ∀ r, r < 3 ∨ 16 ≤ r → has x r = has y r) : x &&& 0xFFFF0007 = y &&& 0xFFFF0007 := by
  apply ext; intro r; rw [has_and, has_and, has_keep]
  by_cases h1 : r < 3 ∨ 16 ≤ r
  · rw [h r h1]
  · rw [decide_eq_false (p := r < 3) (by omega), decide_eq_false (p := 16 ≤ r) (by omega), Bool.or_false, Bool.and_false, Bool.and_false, Bool.and_false]
theorem keep_shift {x y : UInt32} (h : x &&& 0xFFFF0007 = y &&& 0xFFFF0007) : x >>> 16 = y >>> 16 := by
  apply ext; intro r
  have e : ∀ z : UInt32, has (z >>> 16) r = has z (16 + r) := fun z => by
    show Nat.testBit (HShiftRight.hShiftRight z (16 : UInt32)).toNat r = _
    rw [UInt32.toNat_shiftRight, show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.testBit_shiftRight]; rfl
  rw [e, e]
  by_cases hr : 16 + r < 32
  · have := congrArg (has · (16 + r)) h
    simp only [has_and, has_keep, decide_eq_true hr, decide_eq_true (show 16 ≤ 16 + r by omega), Bool.or_true, Bool.and_true] at this
    exact this
  · rw [has_ge _ _ (by omega), has_ge _ _ (by omega)]

theorem _root_.Trjitt.Ir.FlatOptimizer.SameTable.refl (B : ByteArray) (nb : Nat) : SameTable B B nb := ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
theorem same_trans {A B C : ByteArray} {nb : Nat} (h : SameTable A B nb) (k : SameTable B C nb) : SameTable A C nb :=
  ⟨h.size.trans k.size, fun b hb => ⟨(h.ends b hb).1.trans (k.ends b hb).1, (h.ends b hb).2.trans (k.ends b hb).2⟩, fun b hb => (h.flags b hb).trans (k.flags b hb)⟩
theorem _root_.Trjitt.Ir.FlatOptimizer.SameTable.first {A B : ByteArray} {nb : Nat} (h : SameTable A B nb) {b : Nat} (hb : b < nb) : first A b = first B b := congrArg UInt32.toNat (h.ends b hb).1
theorem _root_.Trjitt.Ir.FlatOptimizer.SameTable.stop {A B : ByteArray} {nb : Nat} (h : SameTable A B nb) {b : Nat} (hb : b < nb) : stop A b = stop B b := congrArg UInt32.toNat (h.ends b hb).2

/-! ## The list -/

inductive Chain (B : ByteArray) : UInt32 → List Nat → Prop
  | nil : Chain B 0 []
  | cons {w : UInt32} {b : Nat} {l : List Nat} (e : w.toNat = b + 1) (t : Chain B (wordOf B b 24) l) : Chain B w (b :: l)

/-- `ws`: the blocks that wait, from `w` on. -/
structure Waits (B : ByteArray) (nb : Nat) (w : UInt32) (ws : List Nat) : Prop where
  chain : Chain B w ws
  nodup : ws.Nodup
  lt    : ∀ b ∈ ws, b < nb
  bits  : ∀ b < nb, has (wordOf B b 28) 6 = true ↔ b ∈ ws

theorem Chain.congr {B B' : ByteArray} : ∀ {w : UInt32} {l : List Nat}, Chain B w l → (∀ b ∈ l, wordOf B' b 24 = wordOf B b 24) → Chain B' w l
  | _, _, .nil, _ => .nil
  | _, _, .cons e t, h => .cons e (by rw [h _ (.head _)]; exact t.congr fun b hb => h b (.tail _ hb))

section
variable {B : ByteArray} {nb : Nat} {b w : UInt32} (hs : 32 * nb ≤ B.size) (hn : nb < 2 ^ 27) (hb : b.toNat < nb)
include hs hn hb

/-- Block `b` goes to the front of the list, and `x` becomes its last word. -/
theorem push_table (x : UInt32) (hx : ∀ r, r < 3 ∨ 16 ≤ r → has x r = has (wordOf B b.toNat 28) r) :
    let B' := w64 B ((b <<< 5) + 24) (w.toUInt64 ||| (x.toUInt64 <<< 32))
    SameTable B' B nb ∧ wordOf B' b.toNat 24 = w ∧ wordOf B' b.toNat 28 = x ∧ ∀ c, c ≠ b.toNat → wordOf B' c 24 = wordOf B c 24 ∧ wordOf B' c 28 = wordOf B c 28 := by
  intro B'
  have e := fun c j hj hj4 => wordOf_w64 (b := b) (k := 24) B (w.toUInt64 ||| (x.toUInt64 <<< 32)) (by omega) (by decide) rfl (by omega) c j hj hj4
  have k24 : (24 : UInt32).toNat = 24 := rfl
  have plo : (w.toUInt64 ||| (x.toUInt64 <<< 32)).toUInt32 = w := pack_lo w x
  have phi : (HShiftRight.hShiftRight (w.toUInt64 ||| (x.toUInt64 <<< 32)) (32 : UInt64)).toUInt32 = x := pack_hi w x
  rw [k24, plo, phi] at e
  have e24 := fun c => e c 24 (by decide) rfl
  have e28 := fun c => e c 28 (by decide) rfl
  have w24 : wordOf B' b.toNat 24 = w := by show wordOf (w64 ..) _ _ = _; rw [e24, ite_eq_left ⟨rfl, rfl⟩]
  have w28 : wordOf B' b.toNat 28 = x := by show wordOf (w64 ..) _ _ = _; rw [e28, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]
  have ne : ∀ c, c ≠ b.toNat → wordOf B' c 24 = wordOf B c 24 ∧ wordOf B' c 28 = wordOf B c 28 := fun c hc =>
    ⟨by show wordOf (w64 ..) _ _ = _; rw [e24, ite_eq_right (by omega), ite_eq_right (by omega)], by show wordOf (w64 ..) _ _ = _; rw [e28, ite_eq_right (by omega), ite_eq_right (by omega)]⟩
  refine ⟨⟨size_w64 .., fun c _ => ⟨?_, ?_⟩, fun c _ => ?_⟩, w24, w28, ne⟩
  · show wordOf (w64 ..) _ _ = _; rw [e c 0 (by decide) rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
  · show wordOf (w64 ..) _ _ = _; rw [e c 4 (by decide) rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
  · by_cases hc : c = b.toNat
    · rw [hc, w28]; exact keep_of hx
    · rw [(ne c hc).2]
/-- `x` becomes the last word of block `b`. -/
theorem put_table (x : UInt32) (hx : ∀ r, r < 3 ∨ 16 ≤ r → has x r = has (wordOf B b.toNat 28) r) :
    let B' := put B b 28 x
    SameTable B' B nb ∧ wordOf B' b.toNat 28 = x ∧ (∀ c, wordOf B' c 24 = wordOf B c 24) ∧ ∀ c, c ≠ b.toNat → wordOf B' c 28 = wordOf B c 28 := by
  intro B'
  have e := fun c j hj hj4 => wordOf_put (b := b) (k := 28) B x (by omega) (by decide) rfl (by omega) c j hj hj4
  have k28 : (28 : UInt32).toNat = 28 := rfl
  rw [k28] at e
  have w28 : wordOf B' b.toNat 28 = x := by show wordOf (put ..) _ _ = _; rw [e _ 28 (by decide) rfl, ite_eq_left ⟨rfl, rfl⟩]
  have ne : ∀ c, c ≠ b.toNat → wordOf B' c 28 = wordOf B c 28 := fun c hc => by show wordOf (put ..) _ _ = _; rw [e _ 28 (by decide) rfl, ite_eq_right (by omega)]
  refine ⟨⟨size_put .., fun c _ => ⟨?_, ?_⟩, fun c _ => ?_⟩, w28, fun c => ?_, ne⟩
  · show wordOf (put ..) _ _ = _; rw [e c 0 (by decide) rfl, ite_eq_right (by omega)]
  · show wordOf (put ..) _ _ = _; rw [e c 4 (by decide) rfl, ite_eq_right (by omega)]
  · by_cases hc : c = b.toNat
    · rw [hc, w28]; exact keep_of hx
    · rw [ne c hc]
  · show wordOf (put ..) _ _ = _; rw [e c 24 (by decide) rfl, ite_eq_right (by omega)]

theorem Waits.push {ws : List Nat} (h : Waits B nb w ws) (hnew : b.toNat ∉ ws) (x : UInt32) (hx : ∀ r, r < 3 ∨ 16 ≤ r → has x r = has (wordOf B b.toNat 28) r) (h6 : has x 6 = true) :
    Waits (w64 B ((b <<< 5) + 24) (w.toUInt64 ||| (x.toUInt64 <<< 32))) nb (b + 1) (b.toNat :: ws) := by
  obtain ⟨_, h24, h28, ne⟩ := push_table hs hn hb (w := w) x hx
  refine ⟨.cons (succ_nat (by omega)) ?_, List.nodup_cons.mpr ⟨hnew, h.nodup⟩, fun c hc => ?_, fun c hc => ?_⟩
  · rw [h24]; exact h.chain.congr fun c hc => (ne c fun e => hnew (e ▸ hc)).1
  · rcases List.mem_cons.mp hc with e | hc
    · rw [e]; exact hb
    · exact h.lt c hc
  · by_cases e : c = b.toNat
    · rw [e, h28, h6]; exact ⟨fun _ => .head _, fun _ => rfl⟩
    · rw [(ne c e).2, h.bits c hc, List.mem_cons]; exact ⟨.inr, fun h => h.resolve_left e⟩
theorem Waits.mark {ws : List Nat} (h : Waits B nb w ws) (x : UInt32) (hx : ∀ r, r < 3 ∨ 16 ≤ r → has x r = has (wordOf B b.toNat 28) r) (h6 : has x 6 = has (wordOf B b.toNat 28) 6) :
    Waits (put B b 28 x) nb w ws := by
  obtain ⟨_, h28, h24, ne⟩ := put_table hs hn hb x hx
  refine ⟨h.chain.congr fun c _ => h24 c, h.nodup, h.lt, fun c hc => ?_⟩
  by_cases e : c = b.toNat
  · rw [e, h28, h6]; exact h.bits _ hb
  · rw [ne c e]; exact h.bits c hc
/-- The first block of the list leaves it. -/
theorem Waits.pop {ws : List Nat} (h : Waits B nb w (b.toNat :: ws)) : Waits (put B b 28 (wordOf B b.toNat 28 &&& 0xFFFFFFBF)) nb (wordOf B b.toNat 24) ws := by
  have bit : ∀ r, has (wordOf B b.toNat 28 &&& 0xFFFFFFBF) r = (has (wordOf B b.toNat 28) r && !decide (r = 6)) := fun r => by
    rw [has_and, has_drop]
    by_cases hr : r < 32
    · rw [decide_eq_true hr, Bool.true_and]
    · rw [has_ge _ _ (by omega), Bool.false_and, Bool.false_and]
  obtain ⟨_, h28, h24, ne⟩ := put_table hs hn hb (wordOf B b.toNat 28 &&& 0xFFFFFFBF) fun r hr => by rw [bit, decide_eq_false (by omega), Bool.not_false, Bool.and_true]
  obtain ⟨hnot, hd⟩ := List.nodup_cons.mp h.nodup
  refine ⟨?_, hd, fun c hc => h.lt c (.tail _ hc), fun c hc => ?_⟩
  · cases h.chain with
    | cons e t => exact t.congr fun c _ => h24 c
  · by_cases e : c = b.toNat
    · rw [e, h28, bit, decide_eq_true rfl, Bool.not_true, Bool.and_false]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h hnot⟩
    · rw [ne c e, h.bits c hc, List.mem_cons]; exact ⟨fun h => h.resolve_left e, .inr⟩

/-- `look`: afterwards the block waits. -/
theorem look_ok {ws : List Nat} (h : Waits B nb w ws) (k : ByteArray → UInt32 → ByteArray) :
    ∃ B' w' ws', look B w b k = k B' w' ∧ Waits B' nb w' ws' ∧ SameTable B' B nb ∧ b.toNat ∈ ws' ∧ ∀ c ∈ ws, c ∈ ws' := by
  unfold look; dsimp only
  rw [fld_eq B (by omega) (by decide), show (28 : UInt32).toNat = 28 from rfl, test64]
  split
  · rename_i h6
    exact ⟨B, w, ws, rfl, h, .refl _ _, (h.bits _ hb).mp h6, fun _ h => h⟩
  · rename_i h6
    have hnew : b.toNat ∉ ws := fun hc => h6 ((h.bits _ hb).mpr hc)
    have hx : ∀ r, r < 3 ∨ 16 ≤ r → has (wordOf B b.toNat 28 ||| 64) r = has (wordOf B b.toNat 28) r := fun r hr => by
      rw [has_or, has_64, decide_eq_false (by omega), Bool.or_false]
    exact ⟨_, _, _, rfl, h.push hs hn hb hnew _ hx (by rw [has_or, has_64]; simp), (push_table hs hn hb _ hx).1, .head _, fun _ h => .tail _ h⟩

end

end Trjitt.Ir.FlatOptimizer.Live
