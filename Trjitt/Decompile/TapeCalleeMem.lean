-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeCallee
import Trjitt.Decompile.TapeStack

/-!
# The memory of a callee and of its copy

A re-run keeps what the callee stores in its own frames by bytes, and the caller's cells by number (`RSt`); the copy has a stack.
`Mems` relates the two. `aload_sound`, `astore_sound`: what `aload` and `astore` allow gives the same words and keeps the relation.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

theorem width_pos (w : MemWidth) : 0 < w.bytes.toNat := by cases w <;> decide
theorem width_le (w : MemWidth) : w.bytes.toNat ≤ 8 := by cases w <;> decide

theorem trunc_is (w : MemWidth) (v : UInt64) : WordIs (trunc w v) (byteOf v) w.bytes.toNat := by
  have := readM_is (fun j => byteOf v j) 0 w
  simpa [trunc] using this

theorem WordIs.trans_bytes {v : UInt64} {b c : Nat → UInt8} {n : Nat} (h : WordIs v b n) (e : ∀ i, i < n → b i = c i) : WordIs v c n := fun i hi => by
  rw [h i hi]; split
  · rename_i hn; exact e i hn
  · rfl

/-! ## Bytes kept in a table -/

theorem ownWrite_get (own : Std.HashMap Nat UInt8) (a : Nat) (v : UInt64) (x : Nat) : ∀ n, (ownWrite own a v n)[x]? = if a ≤ x ∧ x < a + n then some (byteOf v (x - a)) else own[x]? := by
  intro n
  induction n with
  | zero => rw [ownWrite, ite_eq_right (by omega)]
  | succ n ih =>
    rw [ownWrite, Std.HashMap.getElem?_insert, ih]
    by_cases e : a + n = x
    · subst e
      simp
    · rw [ite_eq_right (by simpa using e)]
      by_cases h : a ≤ x ∧ x < a + n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem ownRead_some {own : Std.HashMap Nat UInt8} {f : Nat → UInt8} : ∀ (n a : Nat), (∀ j, j < n → own[a + j]? = some (f (a + j))) →
    ∃ l, ownRead own a n = some l ∧ l.length = n ∧ ∀ j, j < n → l.getD j 0 = f (a + j)
  | 0, a, _ => ⟨[], rfl, rfl, fun j hj => absurd hj (by omega)⟩
  | n + 1, a, h => by
    obtain ⟨l, h1, h2, h3⟩ := ownRead_some n (a + 1) fun j hj => by have := h (j + 1) (by omega); rwa [show a + 1 + j = a + (j + 1) by omega]
    have h0 := h 0 (by omega)
    refine ⟨f a :: l, by rw [ownRead, show own[a]? = some (f a) from h0, h1], by simp [h2], fun j hj => ?_⟩
    cases j with
    | zero => rfl
    | succ j => rw [List.getD_cons_succ, h3 j (by omega)]; congr 1; omega

theorem leWord_word {l : List UInt8} {n : Nat} (hl : l.length = n) : WordIs (leWord l) (fun j => l.getD j 0) n := by
  intro i hi
  have := readM_is (fun j => l.getD j 0) 0 .b8 i hi
  have e : i < MemWidth.b8.bytes.toNat := hi
  rw [ite_eq_left e] at this
  unfold leWord
  rw [this]
  simp only [Nat.zero_add]
  split
  · rfl
  · exact by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show l.length ≤ i by omega)]

/-! ## The relation -/

def AV.Is : AV → UInt64 → UInt64 → Prop
  | .unset, _, _ => True
  | .any, x, y => x = y
  | .k c, x, y => x = c ∧ y = c

theorem AV.Is.le {a b : AV} {x y : UInt64} (h : a.Is x y) (hl : a.le b = true) : b.Is x y := by
  cases a <;> cases b <;> simp_all [AV.le, AV.Is]

/-- Where an address lies in the stack. -/
def rel (a : Nat) : Nat := a - stackAt

/-- The bytes of an entry are in both memories. -/
def OwnIs (own : Std.HashMap Nat UInt8) (S : Mem) (e : Nat × MemWidth × AV) : Prop :=
  (∀ j, j < e.2.1.bytes.toNat → own[e.1 + j]? = some (S (rel (e.1 + j)))) ∧ ∀ c, e.2.2 = .k c → WordIs c (fun j => S (rel (e.1 + j))) e.2.1.bytes.toNat

structure Mems (X : Site) (iv : Array UInt64) (S0 : Mem) (own : List (Nat × MemWidth × AV)) (outs : List Nat) (r : RSt) (S : Mem) : Prop where
  high  : ∀ e ∈ own, X.c.ownLo.toNat ≤ e.1
  apart : ∀ e ∈ own, X.scratchApart e.1 e.2.1.bytes.toNat = true
  own   : ∀ e ∈ own, OwnIs r.own S e
  size  : r.out.size = X.c.outs.size
  outv  : ∀ i v, i < X.c.outs.size → r.out.getD i none = some v → readM S (rel X.c.outs[i]!.1.toNat) X.c.outs[i]!.2 = v
  outs  : ∀ i ∈ outs, (r.out.getD i none).isSome = true
  ins   : ∀ i, i < X.c.ins.size → (∀ j, cellIdx X.c.outs (inCells X.c)[i]!.1 (inCells X.c)[i]!.2 = some j → r.out.getD j none = none) →
    readM S (rel (inCells X.c)[i]!.1.toNat) (inCells X.c)[i]!.2 = iv.getD i 0
  low   : ∀ j, j < rel X.low → ¬ (rel X.cnt ≤ j ∧ j < rel X.cnt + 8) → ¬ (rel X.tmp ≤ j ∧ j < rel X.tmp + 8) → S j = S0 j

section
variable {X : Site} {iv : Array UInt64} {S0 S : Mem} {own : List (Nat × MemWidth × AV)} {outs : List Nat} {r : RSt}

/-- Layout and version consequences of `Site.ok`. The additional
`X.c.derive = none` check belongs to `Site.ok` itself. -/
structure Placed (X : Site) : Prop where
  ver   : X.P.p.version ≠ .v2
  qver  : X.Q.version = .v0
  gap   : X.Q.cfg.enableStackFrameGaps = false
  fsz   : X.Q.cfg.stackFrameSize = 4096
  low   : stackAt + 4096 ≤ X.low ∧ X.low ≤ X.fp0 ∧ X.fp0 ≤ stackAt + 172032
  cnt   : X.low ≤ X.cnt ∧ X.cnt + 8 ≤ stackAt + stackLen ∧ X.low ≤ X.tmp ∧ X.tmp + 8 ≤ stackAt + stackLen ∧ (X.cnt + 8 ≤ X.tmp ∨ X.tmp + 8 ≤ X.cnt)
  own   : X.low ≤ X.c.ownLo.toNat ∧ X.c.ownLo.toNat + 65536 ≤ stackAt + stackLen
  cell  : ∀ p ∈ cellsOf X.c, X.low ≤ p.1.toNat ∧ p.1.toNat + p.2.bytes.toNat ≤ X.c.ownLo.toNat
  apart : ∀ p ∈ cellsOf X.c, X.scratchApart p.1.toNat p.2.bytes.toNat = true
  uniq  : ∀ i, i < X.c.outs.size → cellIdx X.c.outs X.c.outs[i]!.1 X.c.outs[i]!.2 = some i
  two   : ∀ p ∈ cellsOf X.c, ∀ q ∈ cellsOf X.c, p = q ∨ p.1.toNat + p.2.bytes.toNat ≤ q.1.toNat ∨ q.1.toNat + q.2.bytes.toNat ≤ p.1.toNat

theorem Site.ok_placed (h : X.ok = true) : Placed X := by
  have es : stackAt = 0x200000000 := by unfold stackAt; rfl
  unfold Site.ok Site.ok.stackAt' at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, by omega, by unfold stackLen; omega, by unfold stackLen; omega, fun p hp => (h8 p hp).1.1, fun p hp => (h8 p hp).1.2, fun i hi => h9 i (by simpa using hi), fun p hp q hq => (h8 p hp).2 q hq⟩

theorem mem_ins {i : Nat} (hi : i < X.c.ins.size) : (inCells X.c)[i]! ∈ cellsOf X.c := by
  have : i < (inCells X.c).size := by simpa [inCells] using hi
  rw [getElem!_pos (inCells X.c) i this]
  exact List.mem_append.mpr (.inl (by simp))

theorem mem_outs {i : Nat} (hi : i < X.c.outs.size) : X.c.outs[i]! ∈ cellsOf X.c := by
  rw [getElem!_pos X.c.outs i hi]
  exact List.mem_append.mpr (.inr (by simp))

theorem cellIdx_some {l : Array (UInt64 × MemWidth)} {va : UInt64} {w : MemWidth} {i : Nat} (h : cellIdx l va w = some i) : i < l.size ∧ l[i]! = (va, w) := by
  unfold cellIdx at h
  exact ⟨by simpa using List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The own frames: where they are. -/
theorem own_place {va : UInt64} {w : MemWidth} (h : ownPlace X.P X.c va w = some true) : X.c.ownLo.toNat ≤ va.toNat ∧ va.toNat + w.bytes.toNat ≤ X.c.ownLo.toNat + 65536 := by
  unfold ownPlace at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      have := UInt64.toNat_sub_of_le _ _ h1.1
      have := UInt64.le_iff_toNat_le.mp h1.1
      omega
    · cases h
  · cases h

theorem ownGet_sound (H : ∀ e ∈ own, OwnIs r.own S e) {a : Nat} {w : MemWidth} {v : AV} (h : ownGet own a w = some v) : OwnIs r.own S (a, w, v) := by
  unfold ownGet at h
  split at h
  · rename_i e he
    cases h
    have h1 := H e (List.mem_of_find?_eq_some he)
    have h2 := List.find?_some he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact h1
  · split at h
    · rename_i hc
      cases h
      refine ⟨fun j hj => ?_, fun c hc => by cases hc⟩
      rw [List.all_eq_true] at hc
      have := hc j (by simpa using hj)
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨e, h1, h2, h3⟩ := this
      have := (H e h1).1 (a + j - e.1) (by omega)
      rwa [show e.1 + (a + j - e.1) = a + j by omega] at this
    · cases h

theorem ownGet_high {own : List (Nat × MemWidth × AV)} {L : Nat} (H : ∀ e ∈ own, L ≤ e.1) {a : Nat} {w : MemWidth} {v : AV} (h : ownGet own a w = some v) : L ≤ a := by
  unfold ownGet at h
  split at h
  · rename_i e he
    have h2 := List.find?_some he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    rw [← h2.1]; exact H e (List.mem_of_find?_eq_some he)
  · split at h
    · rename_i hc
      rw [List.all_eq_true] at hc
      have := hc 0 (by simpa using width_pos w)
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨e, h1, h2, -⟩ := this
      have := H e h1
      omega
    · cases h

theorem ownGet_apart {own : List (Nat × MemWidth × AV)} (H : ∀ e ∈ own, X.scratchApart e.1 e.2.1.bytes.toNat = true) {a : Nat} {w : MemWidth} {v : AV}
    (h : ownGet own a w = some v) : X.scratchApart a w.bytes.toNat = true := by
  unfold ownGet at h
  split at h
  · rename_i e he
    have h2 := List.find?_some he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    rw [← h2.1, ← h2.2]; exact H e (List.mem_of_find?_eq_some he)
  · split at h
    · rename_i hc
      rw [List.all_eq_true] at hc
      have hp := width_pos w
      have hl := width_le w
      have byte_out : ∀ j, j < w.bytes.toNat → ¬ (X.cnt ≤ a + j ∧ a + j < X.cnt + 8) ∧ ¬ (X.tmp ≤ a + j ∧ a + j < X.tmp + 8) := fun j hj => by
        have hj' := hc j (List.mem_range.mpr hj)
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj'
        obtain ⟨e, h1, h2, h3⟩ := hj'
        have ha := H e h1
        unfold Site.scratchApart at ha
        rw [decide_eq_true_eq] at ha
        omega
      unfold Site.scratchApart
      rw [decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · by_cases h1 : a + w.bytes.toNat ≤ X.cnt; · exact .inl h1
        by_cases h2 : X.cnt + 8 ≤ a; · exact .inr h2
        by_cases h3 : X.cnt ≤ a
        · exact ((byte_out 0 hp).1 ⟨by omega, by omega⟩).elim
        · exact ((byte_out (X.cnt - a) (by omega)).1 ⟨by omega, by omega⟩).elim
      · by_cases h1 : a + w.bytes.toNat ≤ X.tmp; · exact .inl h1
        by_cases h2 : X.tmp + 8 ≤ a; · exact .inr h2
        by_cases h3 : X.tmp ≤ a
        · exact ((byte_out 0 hp).2 ⟨by omega, by omega⟩).elim
        · exact ((byte_out (X.tmp - a) (by omega)).2 ⟨by omega, by omega⟩).elim
    · cases h

theorem mem_ownIns {p q : Nat × MemWidth × AV} : ∀ {l : List (Nat × MemWidth × AV)}, q ∈ ownIns p l ↔ q = p ∨ q ∈ l
  | [] => by simp [ownIns]
  | e :: l => by
    unfold ownIns
    split
    · simp
    · simp only [List.mem_cons, mem_ownIns]
      exact ⟨fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h),
             fun | .inl h => .inr (.inl h) | .inr (.inl h) => .inl h | .inr (.inr h) => .inr (.inr h)⟩

theorem ownGet_skip {e : Nat × MemWidth × AV} {as : List (Nat × MemWidth × AV)} {a : Nat} {w : MemWidth}
    (he : e.1 + e.2.1.bytes.toNat ≤ a) : ownGet (e :: as) a w = ownGet as a w := by
  have hw := width_pos e.2.1
  have hne : (decide (e.1 = a) && decide (e.2.1 = w)) = false := by
    rw [Bool.and_eq_false_iff]; left; exact decide_eq_false (by omega)
  have hany : ∀ j : Nat, (decide (e.1 ≤ a + j) && decide (a + j < e.1 + e.2.1.bytes.toNat)) = false := fun j => by
    rw [Bool.and_eq_false_iff]; right; exact decide_eq_false (by omega)
  simp only [ownGet, List.find?_cons, hne, List.any_cons, hany, Bool.false_or]

theorem ownGet_head {e : Nat × MemWidth × AV} {as : List (Nat × MemWidth × AV)} {a : Nat} {w : MemWidth}
    (h1 : e.1 = a) (h2 : e.2.1 = w) : ownGet (e :: as) a w = some e.2.2 := by
  have heq : (decide (e.1 = a) && decide (e.2.1 = w)) = true := by simp [h1, h2]
  simp only [ownGet, List.find?_cons, heq]

theorem ownSorted_cons {g : Nat × MemWidth × AV} {bs : List (Nat × MemWidth × AV)} (h : ownSorted (g :: bs) = true) :
    ownSorted bs = true ∧ ∀ q ∈ bs, g.1 ≤ q.1 := by
  induction bs generalizing g with
  | nil => exact ⟨rfl, fun _ hq => absurd hq List.not_mem_nil⟩
  | cons g2 bs ih =>
    simp only [ownSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨_, le2⟩ := ih h2
    refine ⟨h2, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h1
    · exact Nat.le_trans h1 (le2 q hq)

theorem ownLeGo_sound : ∀ (a b : List (Nat × MemWidth × AV)), ownSorted b = true → ownLeGo a b = true →
    ∀ q ∈ b, ownCellLe a q = true
  | _, [], _, _, _, hq => absurd hq List.not_mem_nil
  | [], _ :: _, _, h, _, _ => by simp [ownLeGo] at h
  | e :: as, g :: bs, hs, h, q, hq => by
    obtain ⟨hs', hle⟩ := ownSorted_cons hs
    unfold ownLeGo at h
    split at h
    · rename_i hskip
      have hrec := ownLeGo_sound as (g :: bs) hs h q hq
      have hqle : g.1 ≤ q.1 := by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Nat.le_refl _
        · exact hle q hq'
      unfold ownCellLe at hrec ⊢
      rwa [ownGet_skip (Nat.le_trans hskip hqle)]
    · rw [Bool.and_eq_true] at h
      rcases List.mem_cons.mp hq with rfl | hq'
      · have h1 := h.1
        split at h1
        · rename_i hm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          unfold ownCellLe
          rw [ownGet_head hm.1 hm.2]
          exact h1
        · exact h1
      · exact ownLeGo_sound (e :: as) bs hs' h.2 q hq'

theorem ownLe_sound {a b : List (Nat × MemWidth × AV)} (h : ownLe a b = true) :
    ∀ q ∈ b, ∃ v, ownGet a q.1 q.2.1 = some v ∧ v.le q.2.2 = true := by
  intro q hq
  have hc : ownCellLe a q = true := by
    unfold ownLe at h
    split at h
    · rename_i hs; exact ownLeGo_sound a b hs h q hq
    · rw [List.all_eq_true] at h; exact h q hq
  unfold ownCellLe at hc
  split at hc
  · rename_i v hv; exact ⟨v, hv, hc⟩
  · cases hc

/-- **Loads agree.** -/
theorem aload_sound (hX : Placed X) (H : Mems X iv S0 own outs r S) {va : UInt64} {w : MemWidth} {v : AV} {a : ASt} (ha : a.own = own) (ho : a.outs = outs)
    (h : aload X a va w = some v) :
    ∃ o, va.toNat = stackAt + o ∧ o + w.bytes.toNat ≤ stackLen ∧ ∃ x, rload X.P X.c iv r va w = some x ∧ v.Is x (readM S o w) := by
  subst ha ho
  unfold aload at h
  have p1 := hX.own; have p2 := hX.low
  split at h
  · cases h
  · rename_i hp
    obtain ⟨b1, b2⟩ := own_place hp
    refine ⟨va.toNat - stackAt, by omega, by omega, ?_⟩
    obtain ⟨g1, g2⟩ := ownGet_sound H.own h
    obtain ⟨l, e1, e2, e3⟩ := ownRead_some (f := fun j => S (rel j)) _ _ g1
    refine ⟨leWord l, by simp only [rload, hp, e1, Option.map_some], ?_⟩
    have hw : WordIs (leWord l) (fun j => S (rel (va.toNat + j))) w.bytes.toNat := fun i hi => by
      rw [leWord_word e2 i hi]
      split
      · rename_i hlt; exact e3 i hlt
      · rfl
    have hr : WordIs (readM S (va.toNat - stackAt) w) (fun j => S (rel (va.toNat + j))) w.bytes.toNat := fun i hi => by
      rw [readM_is _ _ _ i hi]
      have : va.toNat - stackAt + i = rel (va.toNat + i) := by unfold rel; omega
      show (if _ then S (va.toNat - stackAt + i) else 0) = _
      rw [this]
    cases v with
    | unset => trivial
    | any => exact hw.eq hr
    | k c => exact ⟨hw.eq (g2 c rfl), hr.eq (g2 c rfl)⟩
  · rename_i hp
    split at h
    · rename_i hc
      cases h
      obtain ⟨hlo, hc⟩ := hc
      unfold cellKnown at hc
      rw [Bool.or_eq_true] at hc
      have key : ∃ p ∈ cellsOf X.c, p = (va, w) := by
        rcases hc with hc | hc
        · obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hc
          obtain ⟨g1, g2⟩ := cellIdx_some hi
          exact ⟨_, mem_ins (by simpa [inCells] using g1), g2⟩
        · cases hi : cellIdx X.c.outs va w with
          | some i => obtain ⟨g1, g2⟩ := cellIdx_some hi; exact ⟨_, mem_outs g1, g2⟩
          | none => rw [hi] at hc; cases hc
      obtain ⟨p, hp1, rfl⟩ := key
      have b := hX.cell _ hp1
      dsimp only at b
      refine ⟨va.toNat - stackAt, by omega, by omega, ?_⟩
      simp only [rload, hp, ite_eq_left hlo]
      have din : (∀ j, cellIdx X.c.outs va w = some j → r.out.getD j none = none) → (cellIdx (inCells X.c) va w).isSome = true →
          ∃ x, (cellIdx (X.c.ins.map fun q => (q.1, q.2.1)) va w).map (fun i => iv.getD i 0) = some x ∧ AV.any.Is x (readM S (va.toNat - stackAt) w) := fun hn hs => by
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hs
        obtain ⟨g1, g2⟩ := cellIdx_some hi
        have := H.ins i (by simpa [inCells] using g1) (by rw [g2]; exact hn)
        rw [g2] at this
        exact ⟨iv.getD i 0, by rw [show (cellIdx (X.c.ins.map fun q => (q.1, q.2.1)) va w) = some i from hi]; rfl, this.symm⟩
      cases ho : cellIdx X.c.outs va w with
      | some i =>
        obtain ⟨g1, g2⟩ := cellIdx_some ho
        rw [ho] at hc
        dsimp only at hc ⊢
        cases hv : r.out.getD i none with
        | some x =>
          refine ⟨x, rfl, ?_⟩
          have := H.outv i x g1 hv
          rw [g2] at this
          exact this.symm
        | none =>
          dsimp only
          rcases hc with hc | hc
          · exact din (fun j hj => by rw [ho] at hj; cases hj; exact hv) hc
          · have := H.outs i (by simpa using hc)
            rw [hv] at this; cases this
      | none =>
        rw [ho] at hc
        dsimp only at hc ⊢
        rcases hc with hc | hc
        · exact din (fun j hj => by rw [ho] at hj; cases hj) hc
        · cases hc
    · cases h

/-! ## Stores -/

theorem readM_off {S : Mem} {o p : Nat} {w u : MemWidth} {v : UInt64} (h : p + u.bytes.toNat ≤ o ∨ o + w.bytes.toNat ≤ p) : readM (writeM S o w v) p u = readM S p u :=
  (WordIs.trans_bytes (readM_is _ p u) fun i hi => by unfold writeM; rw [ite_eq_right (by omega)]).eq (readM_is S p u)

theorem readM_self {S : Mem} {o : Nat} {w : MemWidth} {v : UInt64} : readM (writeM S o w v) o w = trunc w v :=
  (WordIs.trans_bytes (readM_is _ o w) (c := byteOf v) fun i hi => by unfold writeM; rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]).eq (trunc_is w v)

theorem AV.Is.trunc {w : MemWidth} {v : AV} {x y : UInt64} (h : v.Is x y) : ∀ c, v.trunc w = .k c → c = TapeCode.trunc w y := by
  intro c hc
  cases v with
  | k d => simp only [AV.trunc, AV.k.injEq] at hc; rw [← hc, h.2]
  | _ => cases hc

theorem write_in {S : Mem} {a j : Nat} {w : MemWidth} {x : UInt64} (ha : stackAt ≤ a) (hj : j < w.bytes.toNat) : writeM S (rel a) w x (rel (a + j)) = byteOf x j := by
  unfold writeM rel
  rw [ite_eq_left (by omega)]
  congr 1; omega

theorem write_out {S : Mem} {a b : Nat} {w : MemWidth} {x : UInt64} (ha : stackAt ≤ a) (hb : stackAt ≤ b) (h : ¬ (a ≤ b ∧ b < a + w.bytes.toNat)) :
    writeM S (rel a) w x (rel b) = S (rel b) := by
  unfold writeM rel
  rw [ite_eq_right (by omega)]

/-- A store to the callee's own frames. -/
theorem Mems.store_own (hX : Placed X) (H : Mems X iv S0 own outs r S) {va : UInt64} {w : MemWidth} {v : AV} {x : UInt64} (hv : v.Is x x)
    (hp : ownPlace X.P X.c va w = some true) (hscr : X.scratchApart va.toNat w.bytes.toNat = true) :
    Mems X iv S0 (ownSet own va.toNat w v) outs { r with own := ownWrite r.own va.toNat x w.bytes.toNat } (writeM S (rel va.toNat) w x) := by
  obtain ⟨b1, b2⟩ := own_place hp
  have p1 := hX.own; have p2 := hX.low; have p3 := hX.cnt
  have far : ∀ p ∈ cellsOf X.c, readM (writeM S (rel va.toNat) w x) (rel p.1.toNat) p.2 = readM S (rel p.1.toNat) p.2 := fun p hp => by
    have := hX.cell p hp
    exact readM_off (.inl (by unfold rel; omega))
  -- bytes that the store does not touch are as they were in both
  have keep : ∀ a, stackAt ≤ a → ¬ (va.toNat ≤ a ∧ a < va.toNat + w.bytes.toNat) → r.own[a]? = some (S (rel a)) →
      (ownWrite r.own va.toNat x w.bytes.toNat)[a]? = some (writeM S (rel va.toNat) w x (rel a)) := fun a ha hn h => by
    rw [ownWrite_get, ite_eq_right hn, h]
    rw [write_out (by omega) ha hn]
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, H.size, fun i u hi hu => by rw [far _ (mem_outs hi)]; exact H.outv i u hi hu, H.outs,
    fun i hi hn => by rw [far _ (mem_ins hi)]; exact H.ins i hi hn, fun j h1 h2 h3 => ?_⟩
  · unfold ownSet at he
    rcases mem_ownIns.mp he with rfl | he
    · dsimp only; omega
    · unfold ownCut at he
      rw [List.mem_flatMap] at he
      obtain ⟨e', he', hm⟩ := he
      have := H.high e' he'
      split at hm
      · rw [List.mem_singleton] at hm; subst hm; exact this
      · rw [List.mem_map] at hm
        obtain ⟨j, -, rfl⟩ := hm
        dsimp only; omega
  · unfold ownSet at he
    rcases mem_ownIns.mp he with rfl | he
    · exact hscr
    · unfold ownCut at he
      rw [List.mem_flatMap] at he
      obtain ⟨e', he', hm⟩ := he
      have ha := H.apart e' he'
      split at hm
      · rw [List.mem_singleton] at hm; subst hm; exact ha
      · rw [List.mem_map] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        simp only [List.mem_filter, List.mem_range] at hj
        unfold Site.scratchApart at ha ⊢
        rw [decide_eq_true_eq] at ha ⊢
        have : MemWidth.b1.bytes.toNat = 1 := by decide
        dsimp only; rw [this]; omega
  · unfold ownSet at he
    rcases mem_ownIns.mp he with rfl | he
    · refine ⟨fun j hj => ?_, fun c hc => ?_⟩
      · replace hj : j < w.bytes.toNat := hj
        show (ownWrite r.own va.toNat x w.bytes.toNat)[va.toNat + j]? = some (writeM S (rel va.toNat) w x (rel (va.toNat + j)))
        rw [ownWrite_get, ite_eq_left (by omega), write_in (by omega) hj, Nat.add_sub_cancel_left]
      · dsimp only at hc ⊢
        rw [hv.trunc c hc]
        intro i hi
        rw [trunc_is w x i hi]
        split
        · rename_i hj; exact (write_in (by omega) hj).symm
        · rfl
    · unfold ownCut at he
      rw [List.mem_flatMap] at he
      obtain ⟨e', he', hm⟩ := he
      obtain ⟨g1, g2⟩ := H.own e' he'
      split at hm
      · rename_i hap
        rw [List.mem_singleton] at hm
        subst hm
        have hz := H.high e he'
        · refine ⟨fun j hj => keep _ ((by omega)) (by omega) (g1 j hj), fun c hc i hi => ?_⟩
          rw [g2 c hc i hi]
          split
          · rename_i hj; exact (write_out (by omega) (by omega) (by omega)).symm
          · rfl
      · rw [List.mem_map] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hj
        refine ⟨fun q hq => ?_, fun c hc => by cases hc⟩
        have : q = 0 := by have : MemWidth.b1.bytes.toNat = 1 := by decide
                           dsimp only at hq; omega
        subst this
        exact keep _ ((by have := H.high e' he'; dsimp only; omega)) (by dsimp only; omega) (by simpa using g1 j hj.1)
  · rw [← H.low j h1 h2 h3]
    unfold writeM
    rw [ite_eq_right (by unfold rel at h1 ⊢; omega)]

/-- A store to a cell of the caller's. -/
theorem Mems.store_cell (hX : Placed X) (H : Mems X iv S0 own outs r S) {va : UInt64} {w : MemWidth} {i : Nat} (x : UInt64) (hi : cellIdx X.c.outs va w = some i) :
    Mems X iv S0 own (i :: outs) { r with out := r.out.set! i (some (trunc w x)) } (writeM S (rel va.toNat) w x) := by
  obtain ⟨g1, g2⟩ := cellIdx_some hi
  have p1 := hX.own; have p2 := hX.low; have p3 := hX.cnt
  have hm : (va, w) ∈ cellsOf X.c := by rw [← g2]; exact mem_outs g1
  have hc := hX.cell _ hm
  dsimp only at hc
  have far : ∀ p ∈ cellsOf X.c, p ≠ (va, w) → readM (writeM S (rel va.toNat) w x) (rel p.1.toNat) p.2 = readM S (rel p.1.toNat) p.2 := fun p hp hn => by
    have := hX.cell p hp
    have := (hX.two p hp _ hm).resolve_left hn
    exact readM_off (by unfold rel; dsimp only at this; omega)
  have hs : ∀ j, (r.out.set! i (some (trunc w x))).getD j none = if j = i then some (trunc w x) else r.out.getD j none := fun j => by
    simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
    by_cases e : i = j
    · subst e; simp [H.size, g1]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]
  refine ⟨H.high, H.apart, fun e he => ?_, by simpa using H.size, fun j v hj hv => ?_, fun j hj => ?_, fun j hj hn => ?_, fun j h1 h2 h3 => ?_⟩
  · have hz := H.high e he
    obtain ⟨q1, q2⟩ := H.own e he
    have out : ∀ j, writeM S (rel va.toNat) w x (rel (e.1 + j)) = S (rel (e.1 + j)) := fun j => write_out (by omega) (by omega) (by omega)
    refine ⟨fun j hj => by rw [out]; exact q1 j hj, fun c hc => ?_⟩
    simp only [out]
    exact q2 c hc
  · dsimp only at hv
    rw [hs] at hv
    split at hv
    · rename_i e; subst e
      cases hv
      rw [g2]
      exact readM_self
    · rename_i e
      rw [far _ (mem_outs hj) fun h => e (by have := hX.uniq j hj; rw [h, hi] at this; cases this; rfl)]
      exact H.outv j v hj hv
  · dsimp only
    rw [hs]
    split
    · rfl
    · rename_i e
      exact H.outs j ((List.mem_cons.mp hj).resolve_left e)
  · dsimp only at hn
    have hne : (inCells X.c)[j]! ≠ (va, w) := fun e => by
      have := hn i (by rw [e]; exact hi)
      rw [hs, ite_eq_left rfl] at this
      cases this
    rw [far _ (mem_ins hj) hne]
    refine H.ins j hj fun q hq => ?_
    have := hn q hq
    rw [hs] at this
    split at this
    · cases this
    · exact this
  · rw [← H.low j h1 h2 h3]
    unfold writeM
    rw [ite_eq_right (by unfold rel at h1 ⊢; omega)]

/-- **Stores agree.** -/
theorem astore_sound (hX : Placed X) {a b : ASt} (H : Mems X iv S0 a.own a.outs r S) {va : UInt64} {w : MemWidth} {v : AV} {x y : UInt64} (hv : v.Is x y)
    (h : astore X a va w v = some b) :
    ∃ o r', va.toNat = stackAt + o ∧ o + w.bytes.toNat ≤ stackLen ∧ rstore X.P X.c r va w x = some r' ∧ Mems X iv S0 b.own b.outs r' (writeM S o w y) ∧
      b = { a with own := b.own, outs := b.outs } ∧ r' = { r with own := r'.own, out := r'.out } := by
  unfold astore at h
  have p1 := hX.own; have p2 := hX.low
  split at h
  · cases h
  rename_i hu
  have hxy : x = y ∧ v.Is x x := by
    cases v with
    | unset => exact absurd rfl hu
    | any => exact ⟨hv, rfl⟩
    | k c => exact ⟨hv.1.trans hv.2.symm, hv.1, hv.1⟩
  obtain ⟨rfl, hv⟩ := hxy
  split at h
  · cases h
  · rename_i hp
    split at h
    · rename_i hscr
      cases h
      obtain ⟨b1, b2⟩ := own_place hp
      exact ⟨rel va.toNat, _, by unfold rel; omega, by unfold rel; omega, by simp only [rstore, hp], H.store_own hX hv hp hscr, rfl, rfl⟩
    · cases h
  · rename_i hp
    rw [Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨g1, g2⟩ := cellIdx_some hi
    have hc := hX.cell _ (mem_outs g1)
    rw [g2] at hc
    dsimp only at hc
    exact ⟨rel va.toNat, _, by unfold rel; omega, by unfold rel; omega, by simp only [rstore, hp, hi]; rfl, H.store_cell hX x hi, rfl, rfl⟩
end
end Trjitt.Decompile.TapeCode
