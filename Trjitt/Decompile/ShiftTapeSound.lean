-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.ShiftTape
import Trjitt.Decompile.FissionTapeCert
import Trjitt.AxiomGate

/-!
# A balance that `shiftTape` accepts only moves

`shiftTape_sound`: let the tape run on `M` and leave `M'`. Put `d` more into the word at `c`. Then the tape runs as well, takes
the same compute units, and leaves `M'` with `d` more in the word; as long as neither balance wraps, and the first is at least the `floor` of the pass.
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

/-- How a value of the second run relates to the one of the first, in which the word is found as `w`. -/
def Dep.Rel (w d : UInt64) : Dep → UInt64 → UInt64 → Prop
  | .same, x, y => y = x
  | .init, x, y => x = w ∧ y = x + d
  | .fit, x, y => y = x + d ∧ x.toNat + d.toNat < 2 ^ 64
  | .up, x, y => y = x + d
  | .mono b, x, y => (x != 0) = b → (y != 0) = b
  | .any, _, _ => True

theorem Dep.Rel.up {w d x y : UInt64} {e : Dep} (h : e.Rel w d x y) (he : e.moves = true) : y = x + d := by
  cases e <;> first | exact h | exact h.1 | exact h.2 | cases he

theorem Dep.Rel.fit {w d x y : UInt64} {e : Dep} (h : e.Rel w d x y) (hw : w.toNat + d.toNat < 2 ^ 64) (he : e.fits = true) : x.toNat + d.toNat < 2 ^ 64 := by
  cases e <;> first | exact h.1 ▸ hw | exact h.2 | cases he

theorem Dep.fits_moves {e : Dep} (h : e.fits = true) : e.moves = true := by cases e <;> first | rfl | cases h

theorem Dep.moves_ne {e : Dep} (h : e.moves = true) : e ≠ .same := by rintro rfl; cases h

theorem toNat_up {x d : UInt64} (h : x.toNat + d.toNat < 2 ^ 64) : (x + d).toNat = x.toNat + d.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem add_right_inj' {x y d : UInt64} : x + d = y + d ↔ x = y :=
  ⟨fun h => by have := congrArg (· - d) h; simpa using this, fun h => by rw [h]⟩

/-! ## Operations that give back an operand -/

theorem any_some {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) : ∃ k, o = some k ∧ f k = true := by
  cases o with
  | none => cases h
  | some k => exact ⟨k, rfl, h⟩

theorem BinOp.idRight_eval {op : BinOp} {k : UInt64} (h : op.idRight k = true) (x : UInt64) : op.eval x k = x := by
  cases op <;> simp only [BinOp.idRight, beq_iff_eq, Bool.false_eq_true] at h <;> subst h <;> simp only [BinOp.eval]
  all_goals first | exact UInt64.add_zero x | exact UInt64.sub_zero x | exact UInt64.mul_one x | exact UInt64.or_zero | exact UInt64.xor_zero | exact UInt64.and_neg_one | exact UInt64.shiftLeft_zero | exact UInt64.shiftRight_zero

theorem BinOp.idLeft_eval {op : BinOp} {k : UInt64} (h : op.idLeft k = true) (x : UInt64) : op.eval k x = x := by
  cases op <;> simp only [BinOp.idLeft, beq_iff_eq, Bool.false_eq_true] at h <;> subst h <;> simp only [BinOp.eval]
  all_goals first | exact UInt64.zero_add x | exact UInt64.one_mul x | exact UInt64.zero_or | exact UInt64.zero_xor | exact UInt64.neg_one_and

section
variable {Ps : Array Prog} {t : FissionTape} {c : Nat} {L : Array (List Nat)} {p : Option Nat} {d : UInt64} {M : Mem}

/-- What is known of the values of the whole run: the constants are what they are, the guards hold, and what is stored to the word last does not wrap. -/
structure Lim (t : FissionTape) (L : Array (List Nat)) (p : Option Nat) (d : UInt64) (T : Array UInt64) : Prop where
  le : ∀ a b, b ∈ L.getD a [] → T.getD b 0 ≤ T.getD a 0
  put : ∀ a, p = some a → (T.getD a 0).toNat + d.toNat < 2 ^ 64
  const : ∀ a, a < t.consts.size → T.getD a 0 = t.consts.getD a 0

theorem constAt_some {T : Array UInt64} (hL : ∀ a, a < t.consts.size → T.getD a 0 = t.consts.getD a 0) {a : Nat} {k : UInt64} (h : constAt t a = some k) : T.getD a 0 = k := by
  unfold constAt at h
  by_cases ha : a < t.consts.size
  · rw [if_pos ha] at h; exact (hL a ha).trans (Option.some.inj h)
  · rw [if_neg ha] at h; cases h

/-- The two runs after some operations. -/
structure Two (t : FissionTape) (c : Nat) (d : UInt64) (M : Mem) (T : Array UInt64) (h : ShSt) (s s' : TSt) : Prop where
  size : h.deps.size = s.vals.size
  size' : s'.vals.size = s.vals.size
  rsize : h.rngs.size = s.vals.size
  final : ∀ a, a < s.vals.size → s.v a = T.getD a 0
  rel : ∀ a, (h.dep a).Rel (readM M c .b8) d (s.v a) (s'.v a)
  const : ∀ a, a < t.consts.size → h.dep a = .same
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

theorem Two.up {T : Array UInt64} {h : ShSt} {s s' : TSt} (H : Two t c d M T h s s') {a : Nat} (ha : (h.dep a).moves = true) : s'.v a = s.v a + d :=
  (H.rel a).up ha

theorem Two.fit {T : Array UInt64} {h : ShSt} {s s' : TSt} (H : Two t c d M T h s s') (hpre : (readM M c .b8).toNat + d.toNat < 2 ^ 64) {a : Nat}
    (ha : (h.dep a).fits = true) : (s.v a).toNat + d.toNat < 2 ^ 64 := (H.rel a).fit hpre ha

/-- A constant has its value, whether it is there yet or not. -/
theorem Two.constAt {T : Array UInt64} {h : ShSt} {s s' : TSt} (H : Two t c d M T h s s') (hL : Lim t L p d T) (hn : t.consts.size ≤ s.vals.size) {a : Nat} {k : UInt64}
    (hk : constAt t a = some k) : s.v a = k := by
  have ha : a < t.consts.size := by unfold FissionCert.constAt at hk; split at hk; · assumption
                                    · cases hk
  rw [H.final a (by omega)]; exact constAt_some hL.const hk

theorem getD_push {α : Type} (xs : Array α) (x y : α) (a : Nat) : (xs.push x).getD a y = if a = xs.size then x else xs.getD a y := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

/-- One more value in both runs. -/
theorem Two.push {T : Array UInt64} {h h' : ShSt} {s s' r r' : TSt} (H : Two t c d M T h s s') {e : Dep} {g : Option (UInt64 × UInt64)} {x y : UInt64}
    (hcs : t.consts.size ≤ s.vals.size) (hd : h'.deps = h.deps.push e) (hr : h'.rngs = h.rngs.push g) (hv : r.vals = s.vals.push x) (hv' : r'.vals = s'.vals.push y)
    (hx : T.getD s.vals.size 0 = x) (he : e.Rel (readM M c .b8) d x y) (hg : ∀ lo n, g = some (lo, n) → x - lo ≤ n)
    (ha : r'.acca = (r.acca + h'.na * d.toNat) % 2 ^ 128 ∧ r.acca < 2 ^ 128) (hb : r'.accb = (r.accb + h'.nb * d.toNat) % 2 ^ 128 ∧ r.accb < 2 ^ 128)
    (ho : r'.outs = r.outs) (hs : r'.steps = r.steps) (hu : r'.units = r.units)
    (hm : Moved c d (applyStores M r.stores) (applyStores (bump M c d) r'.stores))
    (hp : match h'.put with
      | some a => a < s.vals.size ∧ readM (applyStores M r.stores) c .b8 = s.v a
      | none => True) : Two t c d M T h' r r' := by
  have old : ∀ a, a < s.vals.size → r.v a = s.v a := fun a ha => by
    unfold TSt.v; rw [hv, getD_push, if_neg (by omega)]
  refine ⟨by rw [hd, hv]; simp [H.size], by rw [hv, hv']; simp [H.size'], by rw [hr, hv]; simp [H.rsize], fun a ha => ?_, fun a => ?_, fun a ha => ?_, fun a lo n hn => ?_, ha, hb, ho, hs, hu, hm, ?_⟩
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
  · unfold ShSt.dep; rw [hd, getD_push, if_neg (by rw [H.size]; omega)]; exact H.const a ha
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

theorem binDep_rel {T : Array UInt64} {h : ShSt} {s s' : TSt} (H : Two t c d M T h s s') (hL : Lim t L p d T) (hn : t.consts.size ≤ s.vals.size)
    (hpre : (readM M c .b8).toNat + d.toNat < 2 ^ 64) (op : BinOp) (a b : Nat) (hf : ∀ k, reach t h op a b = some k → k ≤ readM M c .b8) :
    (binDep t L h op a b).Rel (readM M c .b8) d (op.eval (s.v a) (s.v b)) (op.eval (s'.v a) (s'.v b)) := by
  -- the operands in the second run
  have hk : ∀ {e k}, constAt t e = some k → s.v e = k ∧ s'.v e = k := fun {e k} he => by
    have h1 := H.constAt hL hn he
    refine ⟨h1, ?_⟩
    have ht : e < t.consts.size := by unfold constAt at he; split at he; · assumption
                                      · cases he
    exact (H.same (H.const e ht)).trans h1
  unfold binDep
  split
  · rename_i hi
    obtain ⟨k, h1, h2⟩ := any_some hi
    rw [(hk h1).1, (hk h1).2, BinOp.idRight_eval h2, BinOp.idRight_eval h2]; exact H.rel a
  split
  · rename_i hi
    obtain ⟨k, h1, h2⟩ := any_some hi
    rw [(hk h1).1, (hk h1).2, BinOp.idLeft_eval h2, BinOp.idLeft_eval h2]; exact H.rel b
  split
  · rename_i h1; rw [H.same h1.1, H.same h1.2]; rfl
  have eq0 : ∀ x : UInt64, x.toNat + d.toNat < 2 ^ 64 → x ≠ 0 → x + d ≠ 0 := fun x hx h1 h2 => by
    have h2 := congrArg UInt64.toNat h2
    rw [toNat_up hx] at h2
    exact h1 (UInt64.toNat.inj (by simp at h2 ⊢; omega))
  dsimp only
  split
  · -- add
    split
    · rename_i h1
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [H.up ha, H.same hb]; show s.v a + d + s.v b = s.v a + s.v b + d; ac_rfl
      · rw [H.same ha, H.up hb]; show s.v a + (s.v b + d) = s.v a + s.v b + d; ac_rfl
    · trivial
  · -- sub
    split
    · rename_i h1
      obtain ⟨h1, h2, h3⟩ := h1
      have f1 := H.fit hpre h1
      -- no more is taken away than there is
      have le : s.v b ≤ s.v a := by
        rcases h3 with h3 | h3
        · obtain ⟨k, hr⟩ := Option.isSome_iff_exists.mp h3
          have f2 := hf k hr
          unfold reach at hr
          rw [if_neg (by simp)] at hr
          split at hr
          · rename_i h4
            have R := H.rel a; rw [h4.2] at R
            rw [(hk hr).1, R.1]; exact f2
          · cases hr
        · have ha := H.lt (Dep.moves_ne (Dep.fits_moves h1))
          have h3 := hL.le a b (by simpa using h3)
          rcases Nat.lt_or_ge b s.vals.size with g | g
          · rw [H.final a ha, H.final b g]; exact h3
          · have : s.v b = 0 := by unfold TSt.v; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none g]; rfl
            rw [this]; exact UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)
      rw [H.up (Dep.fits_moves h1), H.same h2]
      refine ⟨?_, ?_⟩
      · show s.v a + d - s.v b = s.v a - s.v b + d
        rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg]; ac_rfl
      · show (s.v a - s.v b).toNat + d.toNat < 2 ^ 64
        rw [UInt64.toNat_sub_of_le _ _ le]; omega
    split
    · rename_i h1; rw [H.up h1.1, H.same h1.2]
      show s.v a + d - s.v b = s.v a - s.v b + d
      rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg]; ac_rfl
    · split
      · rename_i h1; rw [H.up h1.1, H.up h1.2]
        show s.v a + d - (s.v b + d) = s.v a - s.v b
        rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.neg_add, UInt64.sub_eq_add_neg]
        rw [show s.v a + d + (-s.v b + -d) = s.v a + -s.v b + (d + -d) by ac_rfl, UInt64.add_right_neg, UInt64.add_zero]
      · trivial
  · -- eq
    split
    · rename_i h1; rw [H.up h1.1, H.up h1.2]
      show bit (s.v a + d == s.v b + d) = bit (s.v a == s.v b)
      congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact add_right_inj'
    · split
      · rename_i hb
        rw [(hk hb).1, (hk hb).2]
        split
        · rename_i r hr
          have R := H.rel a; rw [hr] at R
          show (bit (s.v a == 0) != 0) = !r → (bit (s'.v a == 0) != 0) = !r
          rw [bit_ne, bit_ne]
          have R : (s.v a != 0) = r → (s'.v a != 0) = r := R
          simp only [bne] at R
          revert R; cases (s.v a == 0) <;> cases (s'.v a == 0) <;> cases r <;> simp
        · split
          · rename_i hf
            have f1 := H.fit hpre hf
            rw [H.up (Dep.fits_moves hf)]
            show (bit (s.v a == 0) != 0) = false → (bit (s.v a + d == 0) != 0) = false
            rw [bit_ne, bit_ne, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
            exact eq0 _ f1
          · trivial
      · trivial
  · -- ne
    split
    · rename_i h1; rw [H.up h1.1, H.up h1.2]
      show bit (s.v a + d != s.v b + d) = bit (s.v a != s.v b)
      congr 1; rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; exact not_congr add_right_inj'
    · split
      · rename_i hb
        rw [(hk hb).1, (hk hb).2]
        split
        · rename_i r hr
          have R := H.rel a; rw [hr] at R
          show (bit (s.v a != 0) != 0) = r → (bit (s'.v a != 0) != 0) = r
          rw [bit_ne, bit_ne]; exact R
        · split
          · rename_i hf
            have f1 := H.fit hpre hf
            rw [H.up (Dep.fits_moves hf)]
            show (bit (s.v a != 0) != 0) = true → (bit (s.v a + d != 0) != 0) = true
            rw [bit_ne, bit_ne, bne_iff_ne, bne_iff_ne]
            exact eq0 _ f1
          · trivial
      · trivial
  · -- ltu
    split
    · rename_i h1
      have f1 := H.fit hpre h1.1; have f2 := H.fit hpre h1.2
      rw [H.up (Dep.fits_moves h1.1), H.up (Dep.fits_moves h1.2)]
      show bit (decide (s.v a + d < s.v b + d)) = bit (decide (s.v a < s.v b))
      congr 1; rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, toNat_up f1, toNat_up f2]; omega
    split
    · rename_i h1
      have f1 := H.fit hpre h1.1
      rw [H.up (Dep.fits_moves h1.1), H.same h1.2]
      show (bit (decide (s.v a < s.v b)) != 0) = false → (bit (decide (s.v a + d < s.v b)) != 0) = false
      rw [bit_ne, bit_ne, decide_eq_false_iff_not, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, toNat_up f1]; omega
    split
    · rename_i h1
      have f1 := H.fit hpre h1.2
      rw [if_neg (by simp [reach]), H.same h1.1, H.up (Dep.fits_moves h1.2)]
      show (bit (decide (s.v a < s.v b)) != 0) = true → (bit (decide (s.v a < s.v b + d)) != 0) = true
      rw [bit_ne, bit_ne, decide_eq_true_iff, decide_eq_true_iff, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, toNat_up f1]; omega
    · trivial
  · -- leu
    split
    · rename_i h1
      have f1 := H.fit hpre h1.1; have f2 := H.fit hpre h1.2
      rw [H.up (Dep.fits_moves h1.1), H.up (Dep.fits_moves h1.2)]
      show bit (decide (s.v a + d ≤ s.v b + d)) = bit (decide (s.v a ≤ s.v b))
      congr 1; rw [decide_eq_decide, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, toNat_up f1, toNat_up f2]; omega
    split
    · rename_i h1
      have f1 := H.fit hpre h1.1
      rw [H.up (Dep.fits_moves h1.1), H.same h1.2]
      show (bit (decide (s.v a ≤ s.v b)) != 0) = false → (bit (decide (s.v a + d ≤ s.v b)) != 0) = false
      rw [bit_ne, bit_ne, decide_eq_false_iff_not, decide_eq_false_iff_not, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, toNat_up f1]; omega
    split
    · rename_i h1
      have f1 := H.fit hpre h1.2
      split
      · rename_i hr
        obtain ⟨k, hr⟩ := Option.isSome_iff_exists.mp hr
        have f2 := hf k hr
        unfold reach at hr
        split at hr
        rotate_left
        · rw [if_neg (by simp)] at hr; cases hr
        · rename_i h2
          have R := H.rel b; rw [h2.2] at R
          rw [H.same h1.1, H.up (Dep.fits_moves h1.2), (hk hr).1]
          show bit (decide (k ≤ s.v b + d)) = bit (decide (k ≤ s.v b))
          rw [← R.1, UInt64.le_iff_toNat_le] at f2
          rw [decide_eq_true (UInt64.le_iff_toNat_le.mpr (by rw [toNat_up f1]; omega)), decide_eq_true (UInt64.le_iff_toNat_le.mpr f2)]
      · rw [H.same h1.1, H.up (Dep.fits_moves h1.2)]
        show (bit (decide (s.v a ≤ s.v b)) != 0) = true → (bit (decide (s.v a ≤ s.v b + d)) != 0) = true
        rw [bit_ne, bit_ne, decide_eq_true_iff, decide_eq_true_iff, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, toNat_up f1]; omega
    · trivial
  · trivial

theorem all_same {T : Array UInt64} {h : ShSt} {s s' : TSt} (H : Two t c d M T h s s') {α : Type} {xs : Array α} {g : α → Nat}
    (ha : (xs.all fun a => h.dep (g a) = .same) = true) : xs.map (fun a => s'.v (g a)) = xs.map fun a => s.v (g a) := by
  rw [Array.all_eq_true] at ha
  refine Array.ext (by simp) fun i h1 h2 => ?_
  simp only [Array.getElem_map]
  exact H.same (of_decide_eq_true (ha i (by simpa using h1)))

/-- **One operation.** -/
theorem shStep_two {T : Array UInt64} {h h' : ShSt} {s s' r : TSt} {o : FissionOp} (H : Two t c d M T h s s') (hL : Lim t L p d T) (hn : t.consts.size ≤ s.vals.size)
    (hc : shStep t L c p h o = some h') (ht : tstep Ps t M s o = some r) (hT : T.getD s.vals.size 0 = r.vals.getD s.vals.size 0)
    (hpre : (readM M c .b8).toNat + d.toNat < 2 ^ 64) (hfl : h'.floor ≤ readM M c .b8) :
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
  have plain : ∀ {e : Dep} {g : Option (UInt64 × UInt64)} {x y : UInt64}, h' = h.push e g → r = s.push x → e.Rel (readM M c .b8) d x y → (∀ lo n, g = some (lo, n) → x - lo ≤ n) →
      Two t c d M T h' r (s'.push y) := fun {e g x y} e1 e2 he hg => by
    subst e1 e2
    exact H.push hn rfl rfl rfl rfl (last _ rfl) he hg H.acca H.accb H.outs H.steps H.units H.mem H.put
  cases o with
  | nop => cases hc; cases ht; exact ⟨_, rfl, plain rfl rfl rfl (by simp)⟩
  | load w a =>
    cases ht
    refine ⟨_, rfl, ?_⟩
    simp only [shStep] at hc
    split at hc
    · rename_i ha; cases hc; exact plain rfl rfl (B.read (away_iff ha)) (by simp)
    · split at hc
      · rename_i ha; cases hc; obtain ⟨rfl, rfl⟩ := ha; exact plain rfl rfl ⟨rfl, B.word⟩ (by simp)
      · cases hc; exact plain rfl rfl trivial (by simp)
  | bin op a b =>
    cases ht
    simp only [shStep, Option.some.injEq] at hc
    subst hc
    have hr : ∀ k, reach t h op a b = some k → k ≤ readM M c .b8 := fun k hk => by
      simp only [hk] at hfl
      split at hfl
      · exact hfl
      · rename_i g; exact UInt64.le_trans (UInt64.le_of_lt (UInt64.not_le.mp g)) hfl
    refine ⟨_, rfl, H.push hn rfl rfl rfl rfl (last _ rfl) ?_ (by simp) H.acca H.accb H.outs H.steps H.units H.mem H.put⟩
    have R := binDep_rel H hL hn hpre op a b hr
    unfold Dep.atPut
    split
    · rename_i g
      rw [g.1] at R
      refine ⟨R, ?_⟩
      rw [← last _ rfl, ← H.size]
      obtain ⟨q, hq, h2⟩ := any_some g.2
      have hq := hL.put q hq
      rw [Bool.or_eq_true, decide_eq_true_eq] at h2
      rcases h2 with h2 | h2
      · rw [h2]; exact hq
      · have := UInt64.le_iff_toNat_le.mp (hL.le q _ (by simpa using h2)); omega
    · exact R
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
          exact ⟨_, rfl, H.push hn rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca H.accb rfl rfl H.units H.mem H.put⟩
      · cases hc
  | callout k i => cases hc; cases ht; refine ⟨_, rfl, plain rfl rfl ?_ (by simp)⟩; rw [H.outs, H.steps]; rfl
  | accz =>
    cases hc; cases ht
    exact ⟨_, rfl, H.push hn rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) ⟨by simp [ShSt.push], Nat.two_pow_pos 128⟩ ⟨by simp [ShSt.push], Nat.two_pow_pos 128⟩ H.outs H.steps H.units H.mem H.put⟩
  | acca a =>
    cases ht
    simp only [shStep] at hc
    refine ⟨_, rfl, ?_⟩
    split at hc
    · rename_i ha; cases hc
      exact H.push hn rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) ⟨by show _ % _ = _; rw [H.same ha, H.acca.1]; exact acc0 _ _ _, lt128 _⟩ H.accb H.outs H.steps H.units H.mem H.put
    split at hc
    · rename_i hf; cases hc
      exact H.push hn rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) ⟨by show _ % _ = _; rw [H.up (Dep.fits_moves hf), H.acca.1]; exact acc _ _ 0 _ H.acca.2 (H.fit hpre hf), lt128 _⟩ H.accb H.outs H.steps H.units H.mem H.put
    · cases hc
  | accb a =>
    cases ht
    simp only [shStep] at hc
    refine ⟨_, rfl, ?_⟩
    split at hc
    · rename_i ha; cases hc
      exact H.push hn rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca ⟨by show _ % _ = _; rw [H.same ha, H.accb.1]; exact acc0 _ _ _, lt128 _⟩ H.outs H.steps H.units H.mem H.put
    split at hc
    · rename_i hf; cases hc
      exact H.push hn rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca ⟨by show _ % _ = _; rw [H.up (Dep.fits_moves hf), H.accb.1]; exact acc _ _ 0 _ H.accb.2 (H.fit hpre hf), lt128 _⟩ H.outs H.steps H.units H.mem H.put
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
          rcases ha with ha | ha | ⟨rfl, ha⟩
          · rw [H.same ha]; exact hg
          · have := H.rel a; rw [ha] at this; exact this hg
          · have f1 := H.fit hpre ha
            rw [H.up (Dep.fits_moves ha), bne_iff_ne]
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
        refine H.push hn rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca H.accb H.outs H.steps H.units ?_ ?_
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
        refine H.push hn rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca H.accb H.outs H.steps H.units ?_ ?_
        · show Moved _ d (writeM _ _ .b8 (s.v a)) (writeM _ _ .b8 (s'.v a)); rw [H.up ha]; exact H.mem.put
        · exact ⟨H.lt (Dep.moves_ne ha), readM_put _ _ _⟩
      · cases hc
  | out a slot =>
    cases ht
    simp only [shStep] at hc
    split at hc
    · rename_i ha; cases hc
      refine ⟨_, rfl, H.push hn rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca H.accb H.outs H.steps ?_ H.mem H.put⟩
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
        refine ⟨_, rfl, H.push hn rfl rfl rfl rfl (last _ rfl) (e := .same) rfl (by simp) H.acca H.accb H.outs H.steps H.units ?_ ?_⟩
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

theorem shStep_floor {h h' : ShSt} {o : FissionOp} (hc : shStep t L c p h o = some h') : h.floor ≤ h'.floor := by
  cases o <;> simp only [shStep] at hc
  case bin op a b =>
    cases hc
    split
    · split
      · assumption
      · exact UInt64.le_refl _
    · exact UInt64.le_refl _
  all_goals repeat' split at hc
  all_goals first | (cases hc; done) | (cases hc; exact UInt64.le_refl _)

theorem shRun_floor : ∀ (l : List FissionOp) (h h' : ShSt), l.foldlM (shStep t L c p) h = some h' → h.floor ≤ h'.floor
  | [], h, h', hc => by cases hc; exact UInt64.le_refl _
  | o :: l, h, h', hc => by
    rw [List.foldlM_cons] at hc
    obtain ⟨h1, hc1, hc2⟩ := Option.bind_eq_some_iff.mp hc
    exact UInt64.le_trans (shStep_floor hc1) (shRun_floor l h1 h' hc2)

theorem shRun_two {T : Array UInt64} (hL : Lim t L p d T) (hpre : (readM M c .b8).toNat + d.toNat < 2 ^ 64) : ∀ (l : List FissionOp) (h h' : ShSt) (s s' r : TSt),
    Two t c d M T h s s' → t.consts.size ≤ s.vals.size → l.foldlM (shStep t L c p) h = some h' → h'.floor ≤ readM M c .b8 → trun Ps t M l s = some r → (∀ k, k < r.vals.size → r.vals.getD k 0 = T.getD k 0) →
      ∃ r', trun Ps t (bump M c d) l s' = some r' ∧ Two t c d M T h' r r' := by
  intro l
  induction l with
  | nil => intro h h' s s' r H _ hc _ ht _; cases hc; cases ht; exact ⟨s', rfl, H⟩
  | cons o l ih =>
    intro h h' s s' r H hn hc hfl ht hT
    rw [List.foldlM_cons] at hc
    simp only [trun, Option.bind_eq_some_iff] at ht
    obtain ⟨h1, hc1, hc2⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨s1, ht1, ht2⟩ := ht
    obtain ⟨x, hx⟩ := tstep_vals ht1
    obtain ⟨g1, g2⟩ := trun_vals _ _ _ ht2
    have hs1 : s1.vals.size = s.vals.size + 1 := by rw [hx]; simp
    obtain ⟨s1', e1, H1⟩ := shStep_two H hL hn hc1 ht1 (by rw [← hT _ (by omega), g2 _ (by omega)]) hpre (UInt64.le_trans (shRun_floor _ _ _ hc2) hfl)
    obtain ⟨r', e2, H2⟩ := ih h1 h' s1 s1' r H1 (by omega) hc2 hfl ht2 hT
    exact ⟨r', by simp only [trun, e1, Option.bind_some]; exact e2, H2⟩

end

theorem start_two {Ps : Array Prog} {t : FissionTape} {c : Nat} {d : UInt64} {M : Mem} {fin : TSt} (hrun : trun Ps t M t.ops.toList { vals := t.consts } = some fin) :
    Two t c d M fin.vals (.start t) { vals := t.consts } { vals := t.consts } := by
  have hd : ∀ a, (ShSt.start t).dep a = .same := fun a => by
    simp only [ShSt.dep, ShSt.start, Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases t.consts[a]? <;> rfl
  refine ⟨by simp [ShSt.start], rfl, by simp [ShSt.start], fun a ha => ((trun_vals _ _ _ hrun).2 a ha).symm, fun a => by rw [hd a]; rfl, fun a _ => hd a, fun a lo n h => ?_,
    ⟨by simp [ShSt.start], Nat.two_pow_pos 128⟩, ⟨by simp [ShSt.start], Nat.two_pow_pos 128⟩, rfl, rfl, rfl, bump_moved M c d, trivial⟩
  simp only [ShSt.start, Array.getD_eq_getD_getElem?, Array.getElem?_map] at h
  cases hc : t.consts[a]? <;> rw [hc] at h <;> cases h

theorem evalTape_some {Ps : Array Prog} {t : FissionTape} {M M' : Mem} {u : UInt64} (h : evalTape Ps t M = some (M', u)) :
    ∃ fin, trun Ps t M t.ops.toList { vals := t.consts } = some fin ∧ M' = applyStores M fin.stores ∧ u = fin.units := by
  unfold evalTape at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨fin, h1, h2⟩ := h
  exact ⟨fin, h1, (Prod.mk.inj h2).1.symm, (Prod.mk.inj h2).2.symm⟩

/-- **What the guards say** is so in every run of the tape. -/
theorem leOf_sound {Ps : Array Prog} {t : FissionTape} {M : Mem} {fin : TSt} (hr : trun Ps t M t.ops.toList { vals := t.consts } = some fin) {i a b : Nat} (hi : i < t.ops.size)
    (h : leOf t i = some (a, b)) : fin.vals.getD a 0 ≤ fin.vals.getD b 0 := by
  unfold leOf at h
  split at h
  · rename_i g pol hop
    split at h
    · rename_i hg
      obtain ⟨s, s', b0, b1, b2⟩ := before hr hi
      rw [hop] at b2
      simp only [tstep] at b2
      split at b2
      · rename_i hv
        rw [b0.v (by omega)] at hv
        obtain ⟨r, r', d0, d1, d2⟩ := before hr (i := g - t.consts.size) (by omega)
        have eg : t.consts.size + (g - t.consts.size) = g := by omega
        dsimp only at h
        split at h
        · rename_i x y hx
          split at h
          · rename_i hxy
            cases h
            split at hx
            · rename_i u v hu
              rw [hu] at d2; cases d2
              have e := defined d1 d0 rfl
              rw [eg, BinOp.eval] at e
              have hu : u < g ∧ v < g := by cases pol <;> simp at hx <;> omega
              rw [d0.v (by omega), d0.v (by omega)] at e
              rw [e, bit_ne] at hv
              cases pol <;> simp at hx <;> obtain ⟨rfl, rfl⟩ := hx
              · exact UInt64.le_of_lt (UInt64.not_le.mp (of_decide_eq_false hv))
              · exact of_decide_eq_true hv
            · rename_i u v hu
              rw [hu] at d2; cases d2
              have e := defined d1 d0 rfl
              rw [eg, BinOp.eval] at e
              have hu : u < g ∧ v < g := by cases pol <;> simp at hx <;> omega
              rw [d0.v (by omega), d0.v (by omega)] at e
              rw [e, bit_ne] at hv
              cases pol <;> simp at hx <;> obtain ⟨rfl, rfl⟩ := hx
              · exact UInt64.not_lt.mp (of_decide_eq_false hv)
              · exact UInt64.le_of_lt (of_decide_eq_true hv)
            · cases hx
          · cases h
        · cases h
      · cases b2
    · cases h
  · cases h

theorem leqs_sound {Ps : Array Prog} {t : FissionTape} {M : Mem} {fin : TSt} (hr : trun Ps t M t.ops.toList { vals := t.consts } = some fin) (a b : Nat)
    (h : b ∈ (leqs t).getD a []) : fin.vals.getD b 0 ≤ fin.vals.getD a 0 := by
  unfold leqs at h
  have go : ∀ k, k ≤ t.ops.size → b ∈ (k.fold (fun i _ L => match leOf t i with | some (a, b) => L.modify b (a :: ·) | none => L) (Array.replicate (t.consts.size + t.ops.size) ([] : List Nat))).getD a [] →
      fin.vals.getD b 0 ≤ fin.vals.getD a 0 := by
    intro k
    induction k with
    | zero => intro _ h; simp only [Nat.fold_zero, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h; split at h <;> cases h
    | succ k ih =>
      intro hk h
      rw [Nat.fold_succ] at h
      split at h
      · rename_i x y hxy
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify] at h
        split at h
        · rename_i e; subst e
          revert h
          cases hg : (Nat.fold k _ _ : Array (List Nat))[y]? with
          | none => intro h; cases h
          | some l =>
            intro h
            rcases List.mem_cons.mp h with rfl | h
            · exact leOf_sound hr (by omega) hxy
            · exact ih (by omega) (by rw [Array.getD_eq_getD_getElem?, hg]; exact h)
        · exact ih (by omega) (by rw [Array.getD_eq_getD_getElem?]; exact h)
      · exact ih (by omega) h
  exact go _ (Nat.le_refl _) h

/-- The word at `c` only moves, for balances from `f` on. -/
def Moves (t : FissionTape) (c : Nat) (f : UInt64) : Prop := ∃ p s, shiftPass t (leqs t) c p = some s ∧ s.floor = f

/-- **A balance that decides nothing.** The tape runs on `M` and leaves `M'`. On `M` with `d` more in the word at `c` it runs as well, takes the same
compute units, and leaves `M'` with `d` more in that word. The balance is at least `f` at first, and with `d` more it does not wrap, neither
at first nor in the end. -/
theorem shiftTape_sound {Ps : Array Prog} {t : FissionTape} {c : Nat} {d u f : UInt64} {M M' : Mem} (h : Moves t c f) (hrun : evalTape Ps t M = some (M', u))
    (hfloor : f ≤ readM M c .b8) (hpre : (readM M c .b8).toNat + d.toNat < 2 ^ 64) (hpost : (readM M' c .b8).toNat + d.toNat < 2 ^ 64) :
    evalTape Ps t (bump M c d) = some (bump M' c d, u) := by
  obtain ⟨p, e, h, rfl⟩ := h
  obtain ⟨fin, h1, rfl, rfl⟩ := evalTape_some hrun
  unfold shiftPass at h
  obtain ⟨e', hc, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hp
    cases h
    rw [← Array.foldlM_toList] at hc
    have hz : ∀ x : UInt64, x.toNat + (0 : UInt64).toNat < 2 ^ 64 := fun x => by simpa using x.toNat_lt
    have hC := (trun_vals _ _ _ h1).2
    -- With nothing more in the word: what is stored to it last is what it is in the end.
    have hput : ∀ a, p = some a → (fin.v a).toNat + d.toNat < 2 ^ 64 := fun a ha => by
      obtain ⟨_, -, H⟩ := shRun_two (d := 0) ⟨leqs_sound h1, fun _ _ => hz _, hC⟩ (hz _) _ _ _ _ _ _ (start_two h1) (Nat.le_refl _) hc hfloor h1 fun _ _ => rfl
      have := H.put
      rw [hp, ha] at this
      rw [← this.2]; exact hpost
    obtain ⟨r', e1, H⟩ := shRun_two ⟨leqs_sound h1, hput, hC⟩ hpre _ _ _ _ _ _ (start_two h1) (Nat.le_refl _) hc hfloor h1 fun _ _ => rfl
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

/-- Operation `i` stores nothing to `[lo, hi)` but whole words at the addresses `but`. A window's bounds come from the RANGE it is entered through. -/
def opApart (t : FissionTape) (lo hi : Nat) (but : List Nat) (i : Nat) : Prop :=
  match t.ops[i]! with
  | .store w _ at' => at' + w.bytes.toNat ≤ lo ∨ hi ≤ at' ∨ (w = .b8 ∧ at' ∈ but)
  | .storex w _ b at' => ∃ r, rangeOf t i b = some r ∧ windowApart lo hi at' w.bytes.toNat (some r) = true
  | _ => True

theorem rangeOf_some {t : FissionTape} {i b : Nat} {l n : UInt64} (h : rangeOf t i b = some (l, n)) :
    t.consts.size ≤ b ∧ b < t.consts.size + i ∧ ∃ x l' n', t.ops[b - t.consts.size]! = .range x l' n' ∧ constAt t l' = some l ∧ constAt t n' = some n := by
  unfold rangeOf at h
  split at h
  · rename_i g
    split at h
    · rename_i x l' n' ho
      split at h
      · rename_i a b' h1 h2; cases h; exact ⟨g.1, g.2, x, l', n', ho, h1, h2⟩
      · cases h
    · cases h
  · cases h

/-- **Where a tape can write**: in `[lo, hi)`, to the words at `but` only. -/
theorem storesApart_sound {Ps : Array Prog} {t : FissionTape} {lo hi : Nat} {but : List Nat} {M M' : Mem} {u : UInt64} (h : ∀ i, i < t.ops.size → opApart t lo hi but i)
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
      have hc := h i hi'
      unfold opApart at hc
      generalize t.ops[i]! = o at b2 hc
      have same : s1.stores = s0.stores → ¬(q.1 ≤ j ∧ j < q.1 + q.2.1.bytes.toNat) := fun e => old q (e ▸ hq)
      cases o with
      | store w a at' =>
        cases b2
        rcases List.mem_cons.mp hq with rfl | hq
        · rcases hc with hc | hc | ⟨hw, hc⟩
          · dsimp only; omega
          · dsimp only; omega
          · rw [hw]; exact hb _ hc
        · exact old q hq
      | storex w a b at' =>
        cases b2
        rcases List.mem_cons.mp hq with rfl | hq
        · obtain ⟨⟨lv, nv⟩, hr', c3⟩ := hc
          obtain ⟨c1, c2, x, l, n, hop, hl, hn⟩ := rangeOf_some hr'
          obtain ⟨r0, r1, d0, d1, d2⟩ := before hr (i := b - t.consts.size) (by omega)
          rw [hop] at d2
          simp only [tstep] at d2
          split at d2
          · rename_i hg
            cases d2
            have hv := defined d1 d0 rfl
            have hC := (trun_vals _ _ _ hr).2
            have kl := constAt_some hC hl
            have kn := constAt_some hC hn
            have in0 : ∀ {a k}, constAt t a = some k → a < t.consts.size := fun {a k} h => by
              unfold constAt at h; split at h
              · assumption
              · cases h
            rw [← hv, show t.consts.size + (b - t.consts.size) = b by omega, d0.v (a := l) (by have := in0 hl; omega), d0.v (a := n) (by have := in0 hn; omega), kl, kn] at hg
            have := windowApart_atx c3 hg
            rw [← b0.v (by omega)] at this
            dsimp only; omega
          · cases d2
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

/-! ### One pass for all accounts -/

/-- The words of account `u` that the tape stores to. -/
def Touch.words (u : Nat) (x : Touch) : List Nat :=
  (match x.lam with | some _ => [lamAt u] | none => []) ++ (match x.amt with | some _ => [amtAt u] | none => [])

/-- After `k` operations the summary is right for account `u`. -/
def TouchOk (t : FissionTape) (k u : Nat) (x : Touch) : Prop :=
  x.other = false → ∀ i, i < k → opApart t (u * 2 ^ 24) (u * 2 ^ 24 + 2 ^ 24) (x.words u) i

theorem opApart_mono {t : FissionTape} {lo hi i : Nat} {b b' : List Nat} (hb : ∀ x ∈ b, x ∈ b') (h : opApart t lo hi b i) : opApart t lo hi b' i := by
  unfold opApart at h ⊢
  split at h
  · rcases h with h | h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h1, hb _ h2⟩)
  · exact h
  · trivial

theorem words_lam {u : Nat} {x : Touch} {a : Nat} : ∀ b ∈ x.words u, b ∈ ({ x with lam := some a } : Touch).words u := by
  intro b hb; unfold Touch.words at hb ⊢; cases h : x.lam <;> rw [h] at hb <;> simp_all

theorem words_amt {u : Nat} {x : Touch} {a : Nat} : ∀ b ∈ x.words u, b ∈ ({ x with amt := some a } : Touch).words u := by
  intro b hb; unfold Touch.words at hb ⊢; cases h : x.amt <;> rw [h] at hb <;> simp_all

theorem mem_lam {u b a : Nat} {x : Touch} (h : b = lamAt u) : b ∈ ({ x with lam := some a } : Touch).words u := by subst h; simp [Touch.words]

theorem mem_amt {u b a : Nat} {x : Touch} (h : b = amtAt u) : b ∈ ({ x with amt := some a } : Touch).words u := by subst h; simp [Touch.words]

theorem touch_size (t : FissionTape) (i : Nat) (T : Array Touch) (o : FissionOp) : (touch t i T o).size = T.size := by
  cases o <;> simp only [touch] <;> (repeat' split) <;> simp only [Array.size_modify, Array.size_map]

/-- One operation. -/
theorem touch_ok {t : FissionTape} {k u : Nat} {T : Array Touch} (hu : u < T.size) (h : TouchOk t k u (T[u]'hu)) {o : FissionOp} (hop : t.ops[k]! = o) :
    TouchOk t (k + 1) u ((touch t k T o)[u]'(by rw [touch_size]; exact hu)) := by
  -- it is enough to look at the new operation, if what was known before is kept
  have go : ∀ y : Touch, (y.other = false → (T[u]'hu).other = false) → (∀ b ∈ (T[u]'hu).words u, b ∈ y.words u) →
      (y.other = false → opApart t (u * 2 ^ 24) (u * 2 ^ 24 + 2 ^ 24) (y.words u) k) → TouchOk t (k + 1) u y := fun y h1 h2 h3 ho i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact opApart_mono h2 (h (h1 ho) i hi)
    · exact h3 ho
  have all : TouchOk t (k + 1) u { (T[u]'hu) with other := true } := fun ho => by cases ho
  have lt : ∀ x : Nat, x % 2 ^ 24 < 2 ^ 24 := fun x => Nat.mod_lt _ (by decide)
  cases o with
  | store w a at' =>
    simp only [touch]
    split
    · rename_i g
      rw [Array.getElem_modify]
      split
      · rename_i e; subst e
        exact go _ id words_lam fun _ => by unfold opApart; rw [hop]; exact .inr (.inr ⟨g.1, mem_lam g.2⟩)
      · refine go _ id (fun _ h => h) fun _ => ?_
        unfold opApart; rw [hop]; dsimp only
        have := g.2; unfold lamAt at this; have ew : w.bytes.toNat = 8 := g.1 ▸ rfl; omega
    split
    · rename_i g
      rw [Array.getElem_modify]
      split
      · rename_i e; subst e
        exact go _ id words_amt fun _ => by unfold opApart; rw [hop]; exact .inr (.inr ⟨g.1, mem_amt g.2⟩)
      · refine go _ id (fun _ h => h) fun _ => ?_
        unfold opApart; rw [hop]; dsimp only
        have := g.2; unfold amtAt at this; have ew : w.bytes.toNat = 8 := g.1 ▸ rfl; omega
    split
    · rename_i g
      rw [Array.getElem_modify]
      split
      · exact all
      · refine go _ id (fun _ h => h) fun _ => ?_
        unfold opApart; rw [hop]; dsimp only
        omega
    · rw [Array.getElem_map]; exact all
  | storex w a b at' =>
    simp only [touch]
    split
    · rename_i g
      rw [Array.getElem_modify]
      split
      · exact all
      · refine go _ id (fun _ h => h) fun _ => ?_
        unfold opApart; rw [hop]; dsimp only
        unfold windowIn at g
        split at g
        · rename_i lo span hr
          refine ⟨_, hr, ?_⟩
          have g := of_decide_eq_true g
          simp only [windowApart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          generalize ((at' % 2 ^ 24).toUInt64 + lo).toNat = o at g ⊢
          omega
        · cases g
    · rw [Array.getElem_map]; exact all
  | _ => exact go _ id (fun _ h => h) fun _ => by unfold opApart; rw [hop]; trivial

theorem touches_ok (t : FissionTape) (n : Nat) : ∃ hs : (touches t n).size = n, ∀ u (hu : u < n), TouchOk t t.ops.size u ((touches t n)[u]'(by rw [hs]; exact hu)) := by
  unfold touches
  have : ∀ k, ∃ hs : (k.fold (fun i _ T => touch t i T t.ops[i]!) (Array.replicate n ({} : Touch))).size = n,
      ∀ u (hu : u < n), TouchOk t k u ((k.fold (fun i _ T => touch t i T t.ops[i]!) (Array.replicate n ({} : Touch)))[u]'(by rw [hs]; exact hu)) := by
    intro k
    induction k with
    | zero => exact ⟨by simp, fun u hu _ i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨hs, ih⟩ := ih
      simp only [Nat.fold_succ]
      exact ⟨by rw [touch_size]; exact hs, fun u hu => touch_ok _ (ih u hu) rfl⟩
  exact this _

/-- **What a role says.** Of an account that is not `exclusive` the tape leaves every byte as it was but the words that move, and each of these decides nothing,
for balances from the one that comes with the role. -/
theorem accountRole_sound {Ps : Array Prog} {t : FissionTape} {m u : Nat} {r : RoleAt} (hu : (accountRoles t m)[u]? = some r) (hr : r.role ≠ .exclusive) :
    (∀ (M M' : Mem) (n : UInt64), evalTape Ps t M = some (M', n) → ∀ j, u * 2 ^ 24 ≤ j → j < u * 2 ^ 24 + 2 ^ 24 → (∀ b ∈ r.words u, ¬(b.1 ≤ j ∧ j < b.1 + 8)) → M' j = M j) ∧
      ∀ b ∈ r.words u, Moves t b.1 b.2 := by
  obtain ⟨hs, H⟩ := touches_ok t m
  unfold accountRoles at hu
  rw [Array.getElem?_mapIdx, Option.map_eq_some_iff] at hu
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hx
  have H := H u (by omega)
  generalize (touches t m)[u] = x at H hr ⊢
  unfold roleOf at hr ⊢
  split at hr
  · exact absurd rfl hr
  rename_i ho
  rw [if_neg ho]
  have H := H (by simpa using ho)
  have use : ∀ but : List Nat, x.words u = but → ∀ (M M' : Mem) (n : UInt64), evalTape Ps t M = some (M', n) → ∀ j, u * 2 ^ 24 ≤ j → j < u * 2 ^ 24 + 2 ^ 24 →
      (∀ b ∈ but, ¬(b ≤ j ∧ j < b + 8)) → M' j = M j := fun but e M M' n hrun j h1 h2 hb => storesApart_sound (e ▸ H) hrun h1 h2 hb
  cases hl : x.lam <;> cases ha : x.amt <;> simp only [hl, ha] at hr ⊢
  · exact ⟨fun M M' n hrun j h1 h2 _ => use [] (by simp [Touch.words, hl, ha]) M M' n hrun j h1 h2 (by simp), fun b hb => by cases hb⟩
  · split at hr
    · rename_i s hp
      exact ⟨fun M M' n hrun j h1 h2 hb => use [amtAt u] (by simp [Touch.words, hl, ha]) M M' n hrun j h1 h2 (by simpa [RoleAt.words] using hb),
        fun b hb => by simp only [RoleAt.words, List.mem_singleton] at hb; subst hb; exact ⟨_, _, hp, rfl⟩⟩
    · exact absurd rfl hr
  · split at hr
    · rename_i s hp
      exact ⟨fun M M' n hrun j h1 h2 hb => use [lamAt u] (by simp [Touch.words, hl, ha]) M M' n hrun j h1 h2 (by simpa [RoleAt.words] using hb),
        fun b hb => by simp only [RoleAt.words, List.mem_singleton] at hb; subst hb; exact ⟨_, _, hp, rfl⟩⟩
    · exact absurd rfl hr
  · split at hr
    · rename_i s r hp hq
      refine ⟨fun M M' n hrun j h1 h2 hb => use [lamAt u, amtAt u] (by simp [Touch.words, hl, ha]) M M' n hrun j h1 h2 (by simpa [RoleAt.words] using hb), fun b hb => ?_⟩
      simp only [RoleAt.words, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨_, _, hp, rfl⟩
      · exact ⟨_, _, hq, rfl⟩
    · exact absurd rfl hr

#trjitt_verify_axioms shiftTape_sound
#trjitt_verify_axioms accountRole_sound

end Trjitt.Decompile.FissionCert
