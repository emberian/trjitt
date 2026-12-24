-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.ShiftTape
import Trjitt.Decompile.FissionTapeCert

/-!
# A balance that `shiftTape` accepts only moves

`shiftTape_sound`: let the tape run on `M` and leave `M'`. Put `d` more into the word at `c`. Then the tape runs as well, takes
the same compute units, and leaves `M'` with `d` more in the word; as long as neither balance wraps, and the first is at least `floorOf t c`.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf

/-- `d` more in the word at `c`. -/
def bump (M : Mem) (c : Nat) (d : UInt64) : Mem := writeM M c .b8 (readM M c .b8 + d)

/-! ## Memory -/

theorem writeM_out {M : Mem} {a j : Nat} {w : MemWidth} {v : UInt64} (h : j < a ∨ a + w.bytes.toNat ≤ j) : writeM M a w v j = M j := by
  unfold writeM; rw [if_neg (by omega)]

theorem readM_congr {A B : Mem} {a : Nat} {w : MemWidth} (h : ∀ i, i < w.bytes.toNat → A (a + i) = B (a + i)) : readM A a w = readM B a w := by
  refine word_ext fun i hi => ?_
  rw [readM_is A a w i hi, readM_is B a w i hi]
  split
  · rename_i hw; exact h i hw
  · rfl

theorem readM_put (M : Mem) (a : Nat) (v : UInt64) : readM (writeM M a .b8 v) a .b8 = v := by
  refine word_ext fun i hi => ?_
  rw [readM_is _ a .b8 i hi]
  show (if i < 8 then writeM M a .b8 v (a + i) else 0) = _
  rw [if_pos hi]
  unfold writeM
  rw [if_pos ⟨by omega, by show a + i < a + 8; omega⟩]
  congr 1; omega

/-- Two memories that differ in the word at `c` only, which is larger by `d` in the second. -/
structure Moved (c : Nat) (d : UInt64) (A B : Mem) : Prop where
  out : ∀ j, j < c ∨ c + 8 ≤ j → B j = A j
  word : readM B c .b8 = readM A c .b8 + d

theorem Moved.eq {c : Nat} {d : UInt64} {A B : Mem} (h : Moved c d A B) : B = bump A c d := by
  funext j
  by_cases hj : j < c ∨ c + 8 ≤ j
  · rw [h.out j hj]; exact (writeM_out hj).symm
  · have hb := readM_is B c .b8 (j - c) (by omega)
    have e : c + (j - c) = j := by omega
    rw [show (if j - c < MemWidth.b8.bytes.toNat then B (c + (j - c)) else 0) = B j by rw [if_pos (by show j - c < 8; omega), e], h.word] at hb
    unfold bump writeM
    rw [if_pos ⟨by omega, by show j < c + 8; omega⟩, hb]

theorem bump_moved (M : Mem) (c : Nat) (d : UInt64) : Moved c d M (bump M c d) :=
  ⟨fun _ h => writeM_out h, readM_put M c _⟩

theorem away_iff {c a w : Nat} (h : away c a w = true) : a + w ≤ c ∨ c + 8 ≤ a := by
  unfold away at h; simpa using h

theorem Moved.read {c a : Nat} {d : UInt64} {A B : Mem} {w : MemWidth} (h : Moved c d A B) (ha : a + w.bytes.toNat ≤ c ∨ c + 8 ≤ a) :
    readM B a w = readM A a w := readM_congr fun i hi => h.out _ (by omega)

theorem Moved.write {c a : Nat} {d v : UInt64} {A B : Mem} {w : MemWidth} (h : Moved c d A B) (ha : a + w.bytes.toNat ≤ c ∨ c + 8 ≤ a) :
    Moved c d (writeM A a w v) (writeM B a w v) := by
  constructor
  · intro j hj
    unfold writeM
    split
    · rfl
    · exact h.out j hj
  · rw [readM_congr (A := writeM B a w v) (B := B) fun i hi => writeM_out (by change i < 8 at hi; omega),
      readM_congr (A := writeM A a w v) (B := A) fun i hi => writeM_out (by change i < 8 at hi; omega)]
    exact h.word

theorem Moved.put {c : Nat} {d v : UInt64} {A B : Mem} (h : Moved c d A B) : Moved c d (writeM A c .b8 v) (writeM B c .b8 (v + d)) := by
  constructor
  · intro j hj; rw [writeM_out hj, writeM_out hj]; exact h.out j hj
  · rw [readM_put, readM_put]

theorem windowApart_atx {a b at' w : Nat} {lo span v : UInt64} (h : windowApart a b at' w (some (lo, span)) = true) (hv : v - lo ≤ span) :
    atx at' v + w ≤ a ∨ b ≤ atx at' v := by
  simp only [windowApart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have e : (at' % 2 ^ 24).toUInt64 + v = ((at' % 2 ^ 24).toUInt64 + lo) + (v - lo) := by
    generalize (at' % 2 ^ 24).toUInt64 = x
    rw [UInt64.sub_eq_add_neg, show x + lo + (v + -lo) = x + v + (lo + -lo) by ac_rfl, UInt64.add_right_neg, UInt64.add_zero]
  have hv := UInt64.le_iff_toNat_le.mp hv
  unfold atx
  rw [e, UInt64.toNat_add]
  generalize ((at' % 2 ^ 24).toUInt64 + lo).toNat = o at *
  generalize (v - lo).toNat = k at *
  generalize at' / 2 ^ 24 * 2 ^ 24 = q at *
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hv o) h1)]
  omega

/-! ## Values -/

/-- How a value of the second run relates to the one of the first. -/
def Dep.Rel (d : UInt64) : Dep → UInt64 → UInt64 → Prop
  | .same, x, y => y = x
  | .up, x, y => y = x + d
  | .mono b, x, y => (x != 0) = b → (y != 0) = b
  | .any, _, _ => True

theorem toNat_up {x d : UInt64} (h : x.toNat + d.toNat < 2 ^ 64) : (x + d).toNat = x.toNat + d.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem add_right_inj' {x y d : UInt64} : x + d = y + d ↔ x = y :=
  ⟨fun h => by have := congrArg (· - d) h; simpa using this, fun h => by rw [h]⟩

section
variable {Ps : Array Prog} {t : FissionTape} {c : Nat} {p : Option Nat} {f d : UInt64} {M : Mem}

/-- What is known of the values that are compared: they do not wrap, and the word as it was found reaches `f`. -/
structure Lim (t : FissionTape) (c : Nat) (p : Option Nat) (f d : UInt64) (T : Array UInt64) : Prop where
  fit : ∀ a, fits t c p a = true → (T.getD a 0).toNat + d.toNat < 2 ^ 64
  floor : ∀ a, found t c a = true → f ≤ T.getD a 0
  const : ∀ a, a < t.consts.size → T.getD a 0 = t.consts.getD a 0

theorem constAt_some {T : Array UInt64} (hL : Lim t c p f d T) {a : Nat} {k : UInt64} (h : constAt t a = some k) : T.getD a 0 = k := by
  unfold constAt at h
  by_cases ha : a < t.consts.size
  · rw [if_pos ha] at h; exact (hL.const a ha).trans (Option.some.inj h)
  · rw [if_neg ha] at h; cases h

/-- The two runs after some operations. -/
structure Two (t : FissionTape) (c : Nat) (d : UInt64) (M : Mem) (T : Array UInt64) (h : ShSt) (s s' : TSt) : Prop where
  size : h.deps.size = s.vals.size
  size' : s'.vals.size = s.vals.size
  rsize : h.rngs.size = s.vals.size
  final : ∀ a, a < s.vals.size → s.v a = T.getD a 0
  rel : ∀ a, (h.dep a).Rel d (s.v a) (s'.v a)
  rng : ∀ a lo n, h.rngs.getD a none = some (lo, n) → s.v a - lo ≤ n
  acca : s'.acca = (s.acca + h.na * d.toNat) % 2 ^ 128 ∧ s.acca < 2 ^ 128
  accb : s'.accb = (s.accb + h.nb * d.toNat) % 2 ^ 128 ∧ s.accb < 2 ^ 128
  outs : s'.outs = s.outs
  steps : s'.steps = s.steps
  units : s'.units = s.units
  mem : Moved c d (applyStores M s.stores) (applyStores (bump M c d) s'.stores)
  put : match h.put with
    | some a => a < s.vals.size ∧ readM (applyStores M s.stores) c .b8 = s.v a
    | none => True

theorem Two.lt {T : Array UInt64} {h : ShSt} {s s' : TSt} (H : Two t c d M T h s s') {a : Nat} (ha : h.dep a ≠ .same) : a < s.vals.size := by
  rcases Nat.lt_or_ge a s.vals.size with g | g
  · exact g
  · exact absurd (by unfold ShSt.dep; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [H.size]; exact g)]; rfl) ha

theorem Two.same {T : Array UInt64} {h : ShSt} {s s' : TSt} (H : Two t c d M T h s s') {a : Nat} (ha : h.dep a = .same) : s'.v a = s.v a := by
  have := H.rel a; rw [ha] at this; exact this

theorem Two.up {T : Array UInt64} {h : ShSt} {s s' : TSt} (H : Two t c d M T h s s') {a : Nat} (ha : h.dep a = .up) : s'.v a = s.v a + d := by
  have := H.rel a; rw [ha] at this; exact this

theorem Two.fit {T : Array UInt64} {h : ShSt} {s s' : TSt} (H : Two t c d M T h s s') (hL : Lim t c p f d T) {a : Nat} (ha : h.dep a = .up)
    (hf : fits t c p a = true) : (s.v a).toNat + d.toNat < 2 ^ 64 := by
  rw [H.final a (H.lt (by rw [ha]; decide))]; exact hL.fit a hf

/-- A constant has its value, whether it is there yet or not. -/
theorem Two.constAt {T : Array UInt64} {h : ShSt} {s s' : TSt} (H : Two t c d M T h s s') (hL : Lim t c p f d T) (hn : t.consts.size ≤ s.vals.size) {a : Nat} {k : UInt64}
    (hk : constAt t a = some k) : s.v a = k := by
  have ha : a < t.consts.size := by unfold FissionCert.constAt at hk; split at hk; · assumption
                                    · cases hk
  rw [H.final a (by omega)]; exact constAt_some hL hk

theorem getD_push {α : Type} (xs : Array α) (x y : α) (a : Nat) : (xs.push x).getD a y = if a = xs.size then x else xs.getD a y := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

/-- One more value in both runs. -/
theorem Two.push {T : Array UInt64} {h h' : ShSt} {s s' r r' : TSt} (H : Two t c d M T h s s') {e : Dep} {g : Option (UInt64 × UInt64)} {x y : UInt64}
    (hd : h'.deps = h.deps.push e) (hr : h'.rngs = h.rngs.push g) (hv : r.vals = s.vals.push x) (hv' : r'.vals = s'.vals.push y)
    (hx : T.getD s.vals.size 0 = x) (he : e.Rel d x y) (hg : ∀ lo n, g = some (lo, n) → x - lo ≤ n)
    (ha : r'.acca = (r.acca + h'.na * d.toNat) % 2 ^ 128 ∧ r.acca < 2 ^ 128) (hb : r'.accb = (r.accb + h'.nb * d.toNat) % 2 ^ 128 ∧ r.accb < 2 ^ 128)
    (ho : r'.outs = r.outs) (hs : r'.steps = r.steps) (hu : r'.units = r.units)
    (hm : Moved c d (applyStores M r.stores) (applyStores (bump M c d) r'.stores))
    (hp : match h'.put with
      | some a => a < s.vals.size ∧ readM (applyStores M r.stores) c .b8 = s.v a
      | none => True) : Two t c d M T h' r r' := by
  have old : ∀ a, a < s.vals.size → r.v a = s.v a := fun a ha => by
    unfold TSt.v; rw [hv, getD_push, if_neg (by omega)]
  refine ⟨by rw [hd, hv]; simp [H.size], by rw [hv, hv']; simp [H.size'], by rw [hr, hv]; simp [H.rsize], fun a ha => ?_, fun a => ?_, fun a lo n hn => ?_, ha, hb, ho, hs, hu, hm, ?_⟩
  · unfold TSt.v
    rw [hv] at ha ⊢
    rw [getD_push]
    split
    · rename_i e; rw [e, hx]
    · exact H.final a (by simp at ha; omega)
  · unfold ShSt.dep TSt.v
    rw [hd, hv, hv', getD_push, getD_push, getD_push, H.size, H.size']
    split
    · exact he
    · exact H.rel a
  · rw [hr, getD_push, H.rsize] at hn
    unfold TSt.v
    rw [hv, getD_push]
    split at hn
    · rename_i e; rw [if_pos e]; exact hg lo n hn
    · rename_i e; rw [if_neg e]; exact H.rng a lo n hn
  · revert hp
    cases h'.put with
    | none => exact fun _ => trivial
    | some a => rintro ⟨h1, h2⟩; exact ⟨by rw [hv]; simp; omega, by rw [h2, old a h1]⟩

theorem binDep_rel {T : Array UInt64} {h : ShSt} {s s' : TSt} (H : Two t c d M T h s s') (hL : Lim t c p f d T) (hn : t.consts.size ≤ s.vals.size) (op : BinOp) (a b : Nat) :
    (binDep t c p f h op a b).Rel d (op.eval (s.v a) (s.v b)) (op.eval (s'.v a) (s'.v b)) := by
  unfold binDep
  split
  · rename_i ha hb; rw [H.same ha, H.same hb]; rfl
  · rename_i ha hb; rw [H.up ha, H.same hb]; show s.v a + d + s.v b = s.v a + s.v b + d; ac_rfl
  · rename_i ha hb; rw [H.same ha, H.up hb]; show s.v a + (s.v b + d) = s.v a + s.v b + d; ac_rfl
  · rename_i ha hb; rw [H.up ha, H.same hb]
    show s.v a + d - s.v b = s.v a - s.v b + d
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg]; ac_rfl
  · rename_i ha hb; rw [H.up ha, H.up hb]
    show s.v a + d - (s.v b + d) = s.v a - s.v b
    rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.neg_add, UInt64.sub_eq_add_neg]
    rw [show s.v a + d + (-s.v b + -d) = s.v a + -s.v b + (d + -d) by ac_rfl, UInt64.add_right_neg, UInt64.add_zero]
  · rename_i ha hb; rw [H.up ha, H.up hb]
    show bit (s.v a + d == s.v b + d) = bit (s.v a == s.v b)
    congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact add_right_inj'
  · rename_i ha hb; rw [H.up ha, H.up hb]
    show bit (s.v a + d != s.v b + d) = bit (s.v a != s.v b)
    congr 1; rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; exact not_congr add_right_inj'
  · rename_i ha hb
    split
    · rename_i hf; rw [Bool.and_eq_true] at hf
      have f1 := H.fit hL ha hf.1; have f2 := H.fit hL hb hf.2
      rw [H.up ha, H.up hb]
      show bit (decide (s.v a + d < s.v b + d)) = bit (decide (s.v a < s.v b))
      congr 1; rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, toNat_up f1, toNat_up f2]; omega
    · trivial
  · rename_i ha hb
    split
    · rename_i hf; rw [Bool.and_eq_true] at hf
      have f1 := H.fit hL ha hf.1; have f2 := H.fit hL hb hf.2
      rw [H.up ha, H.up hb]
      show bit (decide (s.v a + d ≤ s.v b + d)) = bit (decide (s.v a ≤ s.v b))
      congr 1; rw [decide_eq_decide, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, toNat_up f1, toNat_up f2]; omega
    · trivial
  · rename_i ha hb
    split
    · rename_i hf
      have f1 := H.fit hL ha hf
      rw [H.up ha, H.same hb]
      show (bit (decide (s.v a < s.v b)) != 0) = false → (bit (decide (s.v a + d < s.v b)) != 0) = false
      rw [bit_ne, bit_ne, decide_eq_false_iff_not, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, toNat_up f1]; omega
    · trivial
  · rename_i ha hb
    split
    · rename_i hf
      have f1 := H.fit hL ha hf
      rw [H.up ha, H.same hb]
      show (bit (decide (s.v a ≤ s.v b)) != 0) = false → (bit (decide (s.v a + d ≤ s.v b)) != 0) = false
      rw [bit_ne, bit_ne, decide_eq_false_iff_not, decide_eq_false_iff_not, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, toNat_up f1]; omega
    · trivial
  · rename_i ha hb
    split
    · rename_i hf
      unfold reached at hf
      rw [Bool.and_eq_true] at hf
      obtain ⟨g1, g2⟩ := hf
      have ff : fits t c p b = true := by unfold fits; rw [g1, Bool.or_true]
      have f1 := H.fit hL hb ff
      have f2 := hL.floor b g1
      rw [← H.final b (H.lt (by rw [hb]; decide))] at f2
      split at g2
      · rename_i k hk
        have g2 := of_decide_eq_true g2
        have hk := H.constAt hL hn hk
        rw [H.same ha, H.up hb, hk]
        show bit (decide (k ≤ s.v b + d)) = bit (decide (k ≤ s.v b))
        rw [UInt64.le_iff_toNat_le] at f2 g2
        rw [decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [toNat_up f1]; omega)), decide_eq_true (UInt64.le_iff_toNat_le.mpr (by omega))]
      · cases g2
    · split
      · rename_i hf
        have f1 := H.fit hL hb hf
        rw [H.same ha, H.up hb]
        show (bit (decide (s.v a ≤ s.v b)) != 0) = true → (bit (decide (s.v a ≤ s.v b + d)) != 0) = true
        rw [bit_ne, bit_ne, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, toNat_up f1]; omega
      · trivial
  · rename_i ha hb
    split
    · rename_i hf
      have f1 := H.fit hL hb hf
      rw [H.same ha, H.up hb]
      show (bit (decide (s.v a < s.v b)) != 0) = true → (bit (decide (s.v a < s.v b + d)) != 0) = true
      rw [bit_ne, bit_ne, decide_eq_true_iff, decide_eq_true_iff, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, toNat_up f1]; omega
    · trivial
  · rename_i ha hb
    split
    · rename_i hf; rw [Bool.and_eq_true, beq_iff_eq] at hf
      have f1 := H.fit hL ha hf.1
      have hk := H.constAt hL hn hf.2
      rw [H.up ha, H.same hb, hk]
      show (bit (s.v a == 0) != 0) = false → (bit (s.v a + d == 0) != 0) = false
      rw [bit_ne, bit_ne, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
      intro h1 h2
      have h2 := congrArg UInt64.toNat h2
      rw [toNat_up f1] at h2
      exact h1 (UInt64.toNat.inj (by simp at h2 ⊢; omega))
    · trivial
  · rename_i ha hb
    split
    · rename_i hf; rw [Bool.and_eq_true, beq_iff_eq] at hf
      have f1 := H.fit hL ha hf.1
      have hk := H.constAt hL hn hf.2
      rw [H.up ha, H.same hb, hk]
      show (bit (s.v a != 0) != 0) = true → (bit (s.v a + d != 0) != 0) = true
      rw [bit_ne, bit_ne, bne_iff_ne, bne_iff_ne]
      intro h1 h2
      have h2 := congrArg UInt64.toNat h2
      rw [toNat_up f1] at h2
      exact h1 (UInt64.toNat.inj (by simp at h2 ⊢; omega))
    · trivial
  · trivial

theorem all_same {T : Array UInt64} {h : ShSt} {s s' : TSt} (H : Two t c d M T h s s') {α : Type} {xs : Array α} {g : α → Nat}
    (ha : (xs.all fun a => h.dep (g a) = .same) = true) : xs.map (fun a => s'.v (g a)) = xs.map fun a => s.v (g a) := by
  rw [Array.all_eq_true] at ha
  refine Array.ext (by simp) fun i h1 h2 => ?_
  simp only [Array.getElem_map]
  exact H.same (of_decide_eq_true (ha i (by simpa using h1)))

/-- **One operation.** -/
theorem shStep_two {T : Array UInt64} {h h' : ShSt} {s s' r : TSt} {o : FissionOp} (H : Two t c d M T h s s') (hL : Lim t c p f d T) (hn : t.consts.size ≤ s.vals.size)
    (hc : shStep t c p f h o = some h') (ht : tstep Ps t M s o = some r) (hT : T.getD s.vals.size 0 = r.vals.getD s.vals.size 0)
    (hpre : (readM M c .b8).toNat + d.toNat < 2 ^ 64) :
    ∃ r', tstep Ps t (bump M c d) s' o = some r' ∧ Two t c d M T h' r r' := by
  have B := bump_moved M c d
  have last : ∀ x : UInt64, r.vals = s.vals.push x → T.getD s.vals.size 0 = x := fun x hx => by
    rw [hT, hx, getD_push, if_pos rfl]
  have acc : ∀ (a n k : Nat) (x : UInt64), a < 2 ^ 128 → x.toNat + d.toNat < 2 ^ 64 →
      ((a + n * d.toNat) % 2 ^ 128 + (x + d).toNat) % 2 ^ 128 = ((a + x.toNat) % 2 ^ 128 + (n + 1) * d.toNat) % 2 ^ 128 := fun a n k x ha hx => by
    rw [toNat_up hx, Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_mul, Nat.one_mul]; congr 1; omega
  have acc0 : ∀ (a n : Nat) (x : UInt64), ((a + n * d.toNat) % 2 ^ 128 + x.toNat) % 2 ^ 128 = ((a + x.toNat) % 2 ^ 128 + n * d.toNat) % 2 ^ 128 := fun a n x => by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
  have lt128 : ∀ n, n % 2 ^ 128 < 2 ^ 128 := fun n => Nat.mod_lt _ (by decide)
  have plain : ∀ {e : Dep} {g : Option (UInt64 × UInt64)} {x y : UInt64}, h' = h.push e g → r = s.push x → e.Rel d x y → (∀ lo n, g = some (lo, n) → x - lo ≤ n) →
      Two t c d M T h' r (s'.push y) := fun {e g x y} e1 e2 he hg => by
    subst e1 e2
    exact H.push rfl rfl rfl rfl (last _ rfl) he hg H.acca H.accb H.outs H.steps H.units H.mem H.put
  cases o with
  | nop => cases hc; cases ht; exact ⟨_, rfl, plain rfl rfl rfl (by simp)⟩
  | load w a =>
    cases ht
    refine ⟨_, rfl, ?_⟩
    simp only [shStep] at hc
    split at hc
    · rename_i ha; cases hc; exact plain rfl rfl (B.read (away_iff ha)) (by simp)
    · split at hc
      · rename_i ha; cases hc; obtain ⟨rfl, rfl⟩ := ha; exact plain rfl rfl B.word (by simp)
      · cases hc; exact plain rfl rfl trivial (by simp)
  | bin op a b => cases hc; cases ht; exact ⟨_, rfl, plain rfl rfl (binDep_rel H hL hn op a b) (by simp)⟩
  | un op a =>
    cases hc; cases ht
    refine ⟨_, rfl, plain rfl rfl ?_ (by simp)⟩
    split
    · rename_i ha; rw [H.same ha]; rfl
    · trivial
  | call i =>
    simp only [shStep] at hc
    simp only [tstep] at ht ⊢
    split at hc
    · cases hc
    · rename_i k hk
      rw [hk] at ht ⊢
      simp only at ht ⊢
      split at hc
      · rename_i ha
        cases hc
        rw [Bool.and_eq_true] at ha
        rw [show k.regs.map s'.v = k.regs.map s.v from all_same H (g := id) ha.1, all_same H (g := fun q : UInt64 × MemWidth × Nat => q.2.2) ha.2]
        split at ht
        · cases ht
        · rename_i n r0 outs hv
          cases ht
          exact ⟨_, rfl, H.push rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca H.accb rfl rfl H.units H.mem H.put⟩
      · cases hc
  | callout k i => cases hc; cases ht; refine ⟨_, rfl, plain rfl rfl ?_ (by simp)⟩; rw [H.outs, H.steps]; rfl
  | accz =>
    cases hc; cases ht
    exact ⟨_, rfl, H.push rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) ⟨by simp, Nat.two_pow_pos 128⟩ ⟨by simp, Nat.two_pow_pos 128⟩ H.outs H.steps H.units H.mem H.put⟩
  | acca a =>
    cases ht
    simp only [shStep] at hc
    refine ⟨_, rfl, ?_⟩
    split at hc
    · rename_i ha; cases hc
      exact H.push rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) ⟨by show _ % _ = _; rw [H.same ha, H.acca.1]; exact acc0 _ _ _, lt128 _⟩ H.accb H.outs H.steps H.units H.mem H.put
    · rename_i ha; split at hc
      · rename_i hf; cases hc
        exact H.push rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) ⟨by show _ % _ = _; rw [H.up ha, H.acca.1]; exact acc _ _ 0 _ H.acca.2 (H.fit hL ha hf), lt128 _⟩ H.accb H.outs H.steps H.units H.mem H.put
      · cases hc
    · cases hc
  | accb a =>
    cases ht
    simp only [shStep] at hc
    refine ⟨_, rfl, ?_⟩
    split at hc
    · rename_i ha; cases hc
      exact H.push rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca ⟨by show _ % _ = _; rw [H.same ha, H.accb.1]; exact acc0 _ _ _, lt128 _⟩ H.outs H.steps H.units H.mem H.put
    · rename_i ha; split at hc
      · rename_i hf; cases hc
        exact H.push rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca ⟨by show _ % _ = _; rw [H.up ha, H.accb.1]; exact acc _ _ 0 _ H.accb.2 (H.fit hL ha hf), lt128 _⟩ H.outs H.steps H.units H.mem H.put
      · cases hc
    · cases hc
  | acceq =>
    cases ht
    simp only [shStep] at hc
    split at hc
    · rename_i hab; cases hc
      refine ⟨_, rfl, plain rfl rfl ?_ (by simp)⟩
      show bit _ = bit _
      congr 1
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, H.acca.1, H.accb.1, hab]
      have h1 := H.acca.2
      have h2 := H.accb.2
      constructor
      · intro e
        generalize h.nb * d.toNat = n at e
        omega
      · intro e; rw [e]
    · cases hc
  | guard a pol =>
    simp only [tstep] at ht ⊢
    simp only [shStep] at hc
    split at ht
    · rename_i hg
      cases ht
      split at hc
      · rename_i ha; cases hc
        have : (s'.v a != 0) = pol := by
          rcases ha with ha | ha | ⟨ha, rfl, hf⟩
          · rw [H.same ha]; exact hg
          · have := H.rel a; rw [ha] at this; exact this hg
          · have f1 := H.fit hL ha hf
            rw [H.up ha, bne_iff_ne]
            intro h2
            have h2 := congrArg UInt64.toNat h2
            rw [toNat_up f1] at h2
            rw [bne_iff_ne] at hg
            exact hg (UInt64.toNat.inj (by simp at h2 ⊢; omega))
        rw [if_pos this]
        exact ⟨_, rfl, plain rfl rfl rfl (by simp)⟩
      · cases hc
    · cases ht
  | store w a at' =>
    cases ht
    simp only [shStep] at hc
    refine ⟨_, rfl, ?_⟩
    split at hc
    · rename_i hw
      split at hc
      · rename_i ha; cases hc
        have hw := away_iff hw
        refine H.push rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca H.accb H.outs H.steps H.units ?_ ?_
        · show Moved c d (writeM _ at' w (s.v a)) (writeM _ at' w (s'.v a)); rw [H.same ha]; exact H.mem.write hw
        · have := H.put
          revert this
          show (match h.put with | some b => _ | none => _) → (match h.put with | some b => _ | none => _)
          cases h.put with
          | none => exact id
          | some b =>
            rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            rw [← h2]
            exact readM_congr fun i hi => writeM_out (by change i < 8 at hi; omega)
      · cases hc
    · split at hc
      · rename_i ha; cases hc
        obtain ⟨rfl, rfl, ha⟩ := ha
        refine H.push rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca H.accb H.outs H.steps H.units ?_ ?_
        · show Moved _ d (writeM _ _ .b8 (s.v a)) (writeM _ _ .b8 (s'.v a)); rw [H.up ha]; exact H.mem.put
        · exact ⟨H.lt (by rw [ha]; decide), readM_put _ _ _⟩
      · cases hc
  | out a slot =>
    cases ht
    simp only [shStep] at hc
    split at hc
    · rename_i ha; cases hc
      refine ⟨_, rfl, H.push rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca H.accb H.outs H.steps ?_ H.mem H.put⟩
      show (if slot = 0 then s'.v a else s'.units) = if slot = 0 then s.v a else s.units
      rw [H.same ha, H.units]
    · cases hc
  | roload w a q =>
    simp only [tstep] at ht ⊢
    simp only [shStep] at hc
    split at hc
    · rename_i ha; cases hc
      rw [H.same ha]
      split at ht
      · cases ht
      · rename_i P _
        generalize (if P.p.version = .v3 then (0 : UInt64) else P.roVaddr) = base at ht ⊢
        by_cases hb : base ≤ s.v a ∧ (s.v a - base).toNat + w.bytes.toNat ≤ P.ro.size
        · rw [if_pos hb] at ht ⊢; cases ht; exact ⟨_, rfl, plain rfl rfl rfl (by simp)⟩
        · rw [if_neg hb] at ht; cases ht
    · cases hc
  | range a b k =>
    simp only [tstep] at ht ⊢
    simp only [shStep] at hc
    split at hc
    · rename_i ha; cases hc
      obtain ⟨a1, a2, a3⟩ := ha
      rw [H.same a1, H.same a2, H.same a3]
      split at ht
      · rename_i hr; cases ht
        rw [if_pos hr]
        refine ⟨_, rfl, plain rfl rfl rfl fun lo n hg => ?_⟩
        split at hg
        · rename_i l m hl hm
          cases hg
          rw [← H.constAt hL hn hl, ← H.constAt hL hn hm]; exact hr
        · cases hg
      · cases ht
    · cases hc
  | loadx w at' b =>
    cases ht
    simp only [shStep] at hc
    split at hc
    · rename_i ha; cases hc
      rw [Bool.and_eq_true] at ha
      obtain ⟨a1, a2⟩ := ha
      have a1 := of_decide_eq_true a1
      refine ⟨_, rfl, plain rfl rfl ?_ (by simp)⟩
      rw [H.same a1]
      cases hg : h.rngs.getD b none with
      | none => rw [hg] at a2; cases a2
      | some g => rw [hg] at a2; exact B.read (windowApart_atx a2 (H.rng b _ _ hg))
    · cases hc
  | storex w a b at' =>
    cases ht
    simp only [shStep] at hc
    split at hc
    · rename_i ha; cases hc
      rw [Bool.and_eq_true, Bool.and_eq_true] at ha
      obtain ⟨⟨a1, a2⟩, a3⟩ := ha
      have a1 := of_decide_eq_true a1
      have a2 := of_decide_eq_true a2
      cases hg : h.rngs.getD b none with
      | none => rw [hg] at a3; cases a3
      | some g =>
        rw [hg] at a3
        have hw := windowApart_atx a3 (H.rng b _ _ hg)
        refine ⟨_, rfl, H.push rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca H.accb H.outs H.steps H.units ?_ ?_⟩
        · show Moved c d (writeM _ (atx at' (s.v b)) w (s.v a)) (writeM _ (atx at' (s'.v b)) w (s'.v a)); rw [H.same a1, H.same a2]; exact H.mem.write hw
        · have := H.put
          revert this
          show (match h.put with | some b => _ | none => _) → (match h.put with | some b => _ | none => _)
          cases h.put with
          | none => exact id
          | some b =>
            rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            rw [← h2]
            exact readM_congr fun i hi => writeM_out (by change i < 8 at hi; omega)
    · cases hc

theorem shRun_two {T : Array UInt64} (hL : Lim t c p f d T) (hpre : (readM M c .b8).toNat + d.toNat < 2 ^ 64) : ∀ (l : List FissionOp) (h h' : ShSt) (s s' r : TSt),
    Two t c d M T h s s' → t.consts.size ≤ s.vals.size → shRun t c p f l h = some h' → trun Ps t M l s = some r → (∀ k, k < r.vals.size → r.vals.getD k 0 = T.getD k 0) →
      ∃ r', trun Ps t (bump M c d) l s' = some r' ∧ Two t c d M T h' r r' := by
  intro l
  induction l with
  | nil => intro h h' s s' r H _ hc ht _; cases hc; cases ht; exact ⟨s', rfl, H⟩
  | cons o l ih =>
    intro h h' s s' r H hn hc ht hT
    simp only [shRun, Option.bind_eq_some_iff] at hc
    simp only [trun, Option.bind_eq_some_iff] at ht
    obtain ⟨h1, hc1, hc2⟩ := hc
    obtain ⟨s1, ht1, ht2⟩ := ht
    obtain ⟨x, hx⟩ := tstep_vals ht1
    obtain ⟨g1, g2⟩ := trun_vals _ _ _ ht2
    have hs1 : s1.vals.size = s.vals.size + 1 := by rw [hx]; simp
    obtain ⟨s1', e1, H1⟩ := shStep_two H hL hn hc1 ht1 (by rw [← hT _ (by omega), g2 _ (by omega)]) hpre
    obtain ⟨r', e2, H2⟩ := ih h1 h' s1 s1' r H1 (by omega) hc2 ht2 hT
    exact ⟨r', by simp only [trun, e1, Option.bind_some]; exact e2, H2⟩

end

/-- The values of a run are within the limits when the balances are. -/
theorem lim_of {Ps : Array Prog} {t : FissionTape} {c : Nat} {d : UInt64} {M : Mem} {fin : TSt} {p : Option Nat} {f : UInt64}
    (hrun : trun Ps t M t.ops.toList { vals := t.consts } = some fin) (hpre : (readM M c .b8).toNat + d.toNat < 2 ^ 64) (hf : f ≤ readM M c .b8)
    (hp : ∀ a, p = some a → (fin.v a).toNat + d.toNat < 2 ^ 64) : Lim t c p f d fin.vals := by
  have hfound : ∀ a, found t c a = true → fin.vals.getD a 0 = readM M c .b8 := fun a ha => by
    unfold found at ha
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
    obtain ⟨h1, h2⟩ := ha
    have hi : a - t.consts.size < t.ops.size := by
      rcases Nat.lt_or_ge (a - t.consts.size) t.ops.size with g | g
      · exact g
      · rw [getElem!_neg t.ops _ (by omega)] at h2; cases h2
    obtain ⟨s, s', b1, b2, b3⟩ := before hrun hi
    rw [h2] at b3
    cases b3
    have := defined b2 b1 rfl
    rwa [show t.consts.size + (a - t.consts.size) = a by omega] at this
  refine ⟨fun a ha => ?_, fun a ha => by rw [hfound a ha]; exact hf, fun a ha => (trun_vals _ _ _ hrun).2 a ha⟩
  unfold fits at ha
  rw [Bool.or_eq_true, beq_iff_eq] at ha
  rcases ha with ha | ha
  · exact hp a ha.symm
  · rw [hfound a ha]; exact hpre

theorem start_two {Ps : Array Prog} {t : FissionTape} {c : Nat} {d : UInt64} {M : Mem} {fin : TSt} (hrun : trun Ps t M t.ops.toList { vals := t.consts } = some fin) :
    Two t c d M fin.vals (.start t) { vals := t.consts } { vals := t.consts } := by
  have hd : ∀ a, (ShSt.start t).dep a = .same := fun a => by
    simp only [ShSt.dep, ShSt.start, Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases t.consts[a]? <;> rfl
  refine ⟨by simp [ShSt.start], rfl, by simp [ShSt.start], fun a ha => ((trun_vals _ _ _ hrun).2 a ha).symm, fun a => by rw [hd a]; rfl, fun a lo n h => ?_,
    ⟨by simp [ShSt.start], Nat.two_pow_pos 128⟩, ⟨by simp [ShSt.start], Nat.two_pow_pos 128⟩, rfl, rfl, rfl, bump_moved M c d, trivial⟩
  simp only [ShSt.start, Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
  cases hc : t.consts[a]? <;> rw [hc] at h <;> cases h

theorem evalTape_some {Ps : Array Prog} {t : FissionTape} {M M' : Mem} {u : UInt64} (h : evalTape Ps t M = some (M', u)) :
    ∃ fin, trun Ps t M t.ops.toList { vals := t.consts } = some fin ∧ M' = applyStores M fin.stores ∧ u = fin.units := by
  unfold evalTape at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨fin, h1, h2⟩ := h
  exact ⟨fin, h1, (Prod.mk.inj h2).1.symm, (Prod.mk.inj h2).2.symm⟩

/-- **A balance that decides nothing.** The tape runs on `M` and leaves `M'`. On `M` with `d` more in the word at `c` it runs as well, takes the same
compute units, and leaves `M'` with `d` more in that word. The balance is at least `floorOf t c` at first, and with `d` more it does not wrap, neither
at first nor in the end. -/
theorem shiftTape_sound {Ps : Array Prog} {t : FissionTape} {c : Nat} {d u : UInt64} {M M' : Mem} (h : shiftTape t c = true) (hrun : evalTape Ps t M = some (M', u))
    (hfloor : floorOf t c ≤ readM M c .b8) (hpre : (readM M c .b8).toNat + d.toNat < 2 ^ 64) (hpost : (readM M' c .b8).toNat + d.toNat < 2 ^ 64) :
    evalTape Ps t (bump M c d) = some (bump M' c d, u) := by
  obtain ⟨fin, h1, rfl, rfl⟩ := evalTape_some hrun
  unfold shiftTape at h
  split at h
  · rename_i e hc
    rw [beq_iff_eq] at h
    have hz : ∀ x : UInt64, x.toNat + (0 : UInt64).toNat < 2 ^ 64 := fun x => by simpa using x.toNat_lt
    -- With nothing more in the word: what is stored to it last is what it is in the end.
    have hput : ∀ a, lastPut t c = some a → (fin.v a).toNat + d.toNat < 2 ^ 64 := fun a ha => by
      obtain ⟨_, -, H⟩ := shRun_two (d := 0) (lim_of h1 (hz _) hfloor fun _ _ => hz _) (hz _) _ _ _ _ _ _ (start_two h1) (Nat.le_refl _) hc h1 fun _ _ => rfl
      have := H.put
      rw [h, ha] at this
      rw [← this.2]; exact hpost
    obtain ⟨r', e1, H⟩ := shRun_two (lim_of h1 hpre hfloor hput) hpre _ _ _ _ _ _ (start_two h1) (Nat.le_refl _) hc h1 fun _ _ => rfl
    unfold evalTape
    rw [e1, Option.map_some, H.units, ← H.mem.eq]
  · cases h

/-! ## Accounts -/

theorem applyStores_out {M : Mem} {j : Nat} : ∀ l : List (Nat × MemWidth × UInt64), (∀ q ∈ l, ¬(q.1 ≤ j ∧ j < q.1 + q.2.1.bytes.toNat)) → applyStores M l j = M j
  | [], _ => rfl
  | q :: l, h => by
    show writeM (applyStores M l) q.1 q.2.1 q.2.2 j = M j
    unfold writeM
    rw [if_neg (h q (by simp))]
    exact applyStores_out l fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- **Where a tape can write**: in `[lo, hi)`, to the words at `but` only. -/
theorem storesApart_sound {Ps : Array Prog} {t : FissionTape} {lo hi : Nat} {but : List Nat} {M M' : Mem} {u : UInt64} (h : storesApart t lo hi but = true)
    (hrun : evalTape Ps t M = some (M', u)) {j : Nat} (h1 : lo ≤ j) (h2 : j < hi) (hb : ∀ b ∈ but, ¬(b ≤ j ∧ j < b + 8)) : M' j = M j := by
  obtain ⟨fin, hr, rfl, -⟩ := evalTape_some hrun
  refine applyStores_out _ ?_
  have step : ∀ i, i ≤ t.ops.size → ∀ s, trun Ps t M (t.ops.toList.take i) { vals := t.consts } = some s →
      ∀ q ∈ s.stores, ¬(q.1 ≤ j ∧ j < q.1 + q.2.1.bytes.toNat) := by
    intro i
    induction i with
    | zero => intro _ s hs q hq; rw [List.take_zero] at hs; cases hs; cases hq
    | succ i ih =>
      intro hi' s hs q hq
      obtain ⟨s0, s1, b0, b1, b2⟩ := before hr (i := i) hi'
      have e : s1 = s := Option.some.inj (b1.run.symm.trans hs)
      subst e
      have old := ih (by omega) s0 b0.run
      have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi')
      generalize t.ops[i]! = o at b2 hc
      have same : s1.stores = s0.stores → ¬(q.1 ≤ j ∧ j < q.1 + q.2.1.bytes.toNat) := fun e => old q (e ▸ hq)
      cases o with
      | store w a at' =>
        cases b2
        rcases List.mem_cons.mp hq with rfl | hq
        · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_eq_mem] at hc
          rcases hc with (hc | hc) | ⟨hw, hc⟩
          · dsimp only; omega
          · dsimp only; omega
          · rw [hw]; exact hb _ hc
        · exact old q hq
      | storex w a b at' =>
        cases b2
        rcases List.mem_cons.mp hq with rfl | hq
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨⟨c1, c2⟩, c3⟩ := hc
          split at c3
          · rename_i x l n hop
            split at c3
            · rename_i lv nv hl hn
              obtain ⟨r0, r1, d0, d1, d2⟩ := before hr (i := b - t.consts.size) (by omega)
              rw [hop] at d2
              simp only [tstep] at d2
              split at d2
              · rename_i hg
                cases d2
                have hv := defined d1 d0 rfl
                have hL : Lim t 0 none 0 0 fin.vals := lim_of hr (by simpa using UInt64.toNat_lt _) (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)) fun _ h => by cases h
                have kl := constAt_some hL hl
                have kn := constAt_some hL hn
                have in0 : ∀ {a k}, constAt t a = some k → a < t.consts.size := fun {a k} h => by
                  unfold constAt at h; split at h
                  · assumption
                  · cases h
                rw [← hv, show t.consts.size + (b - t.consts.size) = b by omega, d0.v (a := l) (by have := in0 hl; omega), d0.v (a := n) (by have := in0 hn; omega), kl, kn] at hg
                have := windowApart_atx c3 hg
                rw [← b0.v (by omega)] at this
                dsimp only; omega
              · cases d2
            · cases c3
          · cases c3
        · exact old q hq
      | call k =>
        simp only [tstep] at b2
        split at b2
        · cases b2
        · split at b2
          · cases b2
          · cases b2; exact same rfl
      | guard a pol => simp only [tstep] at b2; split at b2 <;> cases b2; exact same rfl
      | roload w a k =>
        simp only [tstep] at b2
        split at b2
        · cases b2
        · rename_i P _
          generalize (if P.p.version = .v3 then (0 : UInt64) else P.roVaddr) = base at b2
          by_cases hx : base ≤ s0.v a ∧ (s0.v a - base).toNat + w.bytes.toNat ≤ P.ro.size
          · rw [if_pos hx] at b2; cases b2; exact same rfl
          · rw [if_neg hx] at b2; cases b2
      | range a b k => simp only [tstep] at b2; split at b2 <;> cases b2; exact same rfl
      | _ => cases b2; exact same rfl
  exact step t.ops.size (Nat.le_refl _) fin (by rw [List.take_of_length_le (by simp)]; exact hr)

/-- **What a role says.** Of an account that is not `exclusive` the tape leaves every byte as it was but the words that move, and each of these decides nothing. -/
theorem accountRole_sound {Ps : Array Prog} {t : FissionTape} {u : Nat} {M M' : Mem} {n : UInt64} (hr : accountRole t u ≠ .exclusive) (hrun : evalTape Ps t M = some (M', n)) :
    (∀ j, u * 2 ^ 24 ≤ j → j < u * 2 ^ 24 + 2 ^ 24 → (∀ b ∈ (accountRole t u).words u, ¬(b ≤ j ∧ j < b + 8)) → M' j = M j) ∧
      ∀ b ∈ (accountRole t u).words u, shiftTape t b = true := by
  unfold accountRole at hr ⊢
  dsimp only at hr ⊢
  repeat' split at hr
  · rename_i h; rw [if_pos h]; exact ⟨fun j h1 h2 hb => storesApart_sound h hrun h1 h2 hb, fun b hb => by cases hb⟩
  · rename_i h0 h; rw [if_neg h0, if_pos h]; rw [Bool.and_eq_true] at h
    exact ⟨fun j h1 h2 hb => storesApart_sound h.1 hrun h1 h2 hb, fun b hb => by rw [List.mem_singleton.mp hb]; exact h.2⟩
  · rename_i h0 h1 h; rw [if_neg h0, if_neg h1, if_pos h]; rw [Bool.and_eq_true] at h
    exact ⟨fun j h1 h2 hb => storesApart_sound h.1 hrun h1 h2 hb, fun b hb => by rw [List.mem_singleton.mp hb]; exact h.2⟩
  · rename_i h0 h1 h2 h; rw [if_neg h0, if_neg h1, if_neg h2, if_pos h]; rw [Bool.and_eq_true, Bool.and_eq_true] at h
    refine ⟨fun j h1 h2 hb => storesApart_sound h.1.1 hrun h1 h2 hb, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1.2
    · rw [List.mem_singleton.mp hb]; exact h.2
  · exact absurd rfl hr

end Trjitt.Decompile.FissionCert
