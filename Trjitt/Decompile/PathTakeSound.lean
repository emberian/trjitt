-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.PathTake
import Trjitt.Decompile.ShiftTapeSound
import Trjitt.Decompile.FissionTapeSound

/-!
# When a result still stands

A kept path ran on the accounts as they were (`M`), and its result waits. By the time it is to be used the accounts may have changed (`N`).

* `Agrees`: what a host compares, by the path's `footprint` and the values of its run.
* `take_sound`: then the tape holds on `N`, takes the same compute units, and stores to the same places the same values, but where a value moves with a word, as much more or less as
  there is in the word.
* `certified_take`: and that is what the programs do on `N`.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls

/-! ## How much more there is -/

/-- How much more the word at `b` has in `N`: as a word, and as a number. -/
def more (M N : Mem) (b : Nat) : UInt64 := readM N b .b8 - readM M b .b8
def moreInt (M N : Mem) (b : Nat) : Int := (readM N b .b8).toNat - (readM M b .b8).toNat

/-- There is no more and no less in its word than the need leaves room for. -/
def Need.Holds (T : Array UInt64) (M N : Mem) (n : Need) : Prop := (n.room T).1 ≤ moreInt M N n.word ∧ moreInt M N n.word ≤ (n.room T).2

theorem toNat_more {M N : Mem} {b : Nat} (y : UInt64) (h1 : -(y.toNat : Int) ≤ moreInt M N b) (h2 : moreInt M N b ≤ 2 ^ 64 - 1 - y.toNat) :
    ((y + more M N b).toNat : Int) = y.toNat + moreInt M N b := by
  unfold more moreInt at *
  have := (readM N b .b8).toNat_lt
  have := (readM M b .b8).toNat_lt
  have := y.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_sub]
  omega

theorem Need.range_holds {T : Array UInt64} {M N : Mem} {y b : Nat} (h : (Need.range y b).Holds T M N) :
    ((T.getD y 0 + more M N b).toNat : Int) = (T.getD y 0).toNat + moreInt M N b := toNat_more _ h.1 h.2

/-- On the same side: every comparison comes out the same. -/
theorem Need.side_holds {T : Array UInt64} {M N : Mem} {y b : Nat} {x : Option Nat} (h : (Need.side y x b).Holds T M N) {v w : UInt64} (hv : T.getD y 0 = v)
    (hw : sideAt T x = (w.toNat : Int)) :
    (v + more M N b < w ↔ v < w) ∧ (w < v + more M N b ↔ w < v) ∧ (v + more M N b = w ↔ v = w) := by
  obtain ⟨h1, h2⟩ := h
  unfold Need.room Need.word at h1 h2
  dsimp only at h1 h2
  rw [hw, show natAt T y = (v.toNat : Int) by unfold natAt; rw [hv]] at h1 h2
  have := v.toNat_lt
  have := w.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj, ← UInt64.toNat_inj]
  by_cases g : (w.toNat : Int) < v.toNat
  · rw [ite_eq_left g] at h1 h2; dsimp only at h1 h2
    have e := toNat_more (M := M) (N := N) (b := b) v (by omega) (by omega)
    omega
  rw [ite_eq_right g] at h1 h2
  by_cases g' : (v.toNat : Int) < w.toNat
  · rw [ite_eq_left g'] at h1 h2; dsimp only at h1 h2
    have e := toNat_more (M := M) (N := N) (b := b) v (by omega) (by omega)
    omega
  · rw [ite_eq_right g'] at h1 h2; dsimp only at h1 h2
    have e := toNat_more (M := M) (N := N) (b := b) v (by omega) (by omega)
    omega

/-! ## Two runs -/

def Tie.Rel (M N : Mem) : Tie → UInt64 → UInt64 → Prop
  | .same, x, y => y = x
  | .moves b, x, y => y = x + more M N b
  | .any, _, _ => True

/-- The stores of the second run: each value with as much more as there is in the word it moves with. -/
def adjust (M N : Mem) : List (Option Nat) → List (Nat × MemWidth × UInt64) → List (Nat × MemWidth × UInt64)
  | some b :: m, q :: l => (q.1, q.2.1, q.2.2 + more M N b) :: adjust M N m l
  | none :: m, q :: l => q :: adjust M N m l
  | _, _ => []

/-- How much more is in a sum. -/
def moreSum (M N : Mem) (l : List (Nat × Nat)) : Int := (l.map fun q => moreInt M N q.2).sum

/-- The two runs after some operations. -/
structure Tied (t : FissionTape) (M N : Mem) (T : Array UInt64) (h : TieSt) (s s' : TSt) : Prop where
  size : h.ties.size = s.vals.size
  size' : s'.vals.size = s.vals.size
  final : ∀ a, a < s.vals.size → s.v a = T.getD a 0
  rel : ∀ a, (h.tie a).Rel M N (s.v a) (s'.v a)
  const : ∀ a, a < t.consts.size → h.tie a = .same
  small : s.acca < 2 ^ 128 ∧ s.accb < 2 ^ 128
  acca : (s'.acca : Int) = (s.acca + moreSum M N h.la) % 2 ^ 128
  accb : (s'.accb : Int) = (s.accb + moreSum M N h.lb) % 2 ^ 128
  outs : s'.outs = s.outs
  steps : s'.steps = s.steps
  units : s'.units = s.units
  stores : s'.stores = adjust M N h.marks s.stores

section
variable {Ps : Array Prog} {t : FissionTape} {ws : Std.HashSet Nat} {M N : Mem} {T : Array UInt64}

theorem Tied.lt {h : TieSt} {s s' : TSt} (H : Tied t M N T h s s') {a : Nat} (ha : h.tie a ≠ .same) : a < s.vals.size := by
  rcases Nat.lt_or_ge a s.vals.size with g | g
  · exact g
  · exact absurd (by unfold TieSt.tie; rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [H.size]; exact g)]; rfl) ha

theorem Tied.same {h : TieSt} {s s' : TSt} (H : Tied t M N T h s s') {a : Nat} (ha : h.tie a = .same) : s'.v a = s.v a := by
  have := H.rel a; rw [ha] at this; exact this

theorem Tied.moves {h : TieSt} {s s' : TSt} (H : Tied t M N T h s s') {a b : Nat} (ha : h.tie a = .moves b) : s'.v a = s.v a + more M N b := by
  have := H.rel a; rw [ha] at this; exact this

/-- One more value in both runs. -/
theorem Tied.push {h h' : TieSt} {s s' r r' : TSt} (H : Tied t M N T h s s') (hn : t.consts.size ≤ s.vals.size) {e : Tie} {x y : UInt64}
    (hd : h'.ties = h.ties.push e) (hv : r.vals = s.vals.push x) (hv' : r'.vals = s'.vals.push y) (hx : T.getD s.vals.size 0 = x) (he : e.Rel M N x y)
    (hl : r.acca < 2 ^ 128 ∧ r.accb < 2 ^ 128)
    (ha : (r'.acca : Int) = (r.acca + moreSum M N h'.la) % 2 ^ 128) (hb : (r'.accb : Int) = (r.accb + moreSum M N h'.lb) % 2 ^ 128)
    (ho : r'.outs = r.outs) (hs : r'.steps = r.steps) (hu : r'.units = r.units) (hm : r'.stores = adjust M N h'.marks r.stores) : Tied t M N T h' r r' := by
  refine ⟨by rw [hd, hv]; simp [H.size], by rw [hv, hv']; simp [H.size'], fun a ha => ?_, fun a => ?_, fun a ha => ?_, hl, ha, hb, ho, hs, hu, hm⟩
  · unfold TSt.v
    rw [hv] at ha ⊢
    rw [getD_push]
    split
    · rename_i e; rw [e, hx]
    · exact H.final a (by simp at ha; omega)
  · unfold TieSt.tie TSt.v
    rw [hd, hv, hv', getD_push, getD_push, getD_push, H.size, H.size']
    split
    · exact he
    · exact H.rel a
  · unfold TieSt.tie
    rw [hd, getD_push, ite_eq_right (by rw [H.size]; omega)]
    exact H.const a ha

theorem not_nil {h : TieSt} {l : List Nat} (hl : h.not l = []) : ∀ a ∈ l, h.tie a = .same := fun a ha => by
  have := List.filter_eq_nil_iff.mp hl a ha
  simpa using this

theorem tieBin_rel {h : TieSt} {s s' : TSt} (H : Tied t M N T h s s') (hC : ∀ a, a < t.consts.size → T.getD a 0 = t.consts.getD a 0) (hn : t.consts.size ≤ s.vals.size)
    (op : BinOp) (a b : Nat) (hN : ∀ n ∈ (tieBin t h op a b).2, n.Holds T M N) :
    (tieBin t h op a b).1.Rel M N (op.eval (s.v a) (s.v b)) (op.eval (s'.v a) (s'.v b)) := by
  have lt : ∀ {a k}, constAt t a = some k → a < t.consts.size := fun {a k} hk => by
    unfold constAt at hk; split at hk
    · assumption
    · cases hk
  have kv : ∀ {a k}, constAt t a = some k → s.v a = k := fun hk => by
    rw [H.final _ (by have := lt hk; omega)]; exact constAt_some hC hk
  have kv' : ∀ {a k}, constAt t a = some k → s'.v a = k := fun hk => (H.same (H.const _ (lt hk))).trans (kv hk)
  have cmp : ∀ {y x : Nat} {k : Nat}, h.tie y = .moves k → h.tie x = .same → x < h.ties.size → (Need.side y (some x) k).Holds T M N →
      (s.v y + more M N k < s.v x ↔ s.v y < s.v x) ∧ (s.v x < s.v y + more M N k ↔ s.v x < s.v y) ∧ (s.v y + more M N k = s.v x ↔ s.v y = s.v x) := fun {y x k} hy hx hl h =>
    Need.side_holds h (H.final y (H.lt (by rw [hy]; simp))).symm (by unfold sideAt natAt; rw [H.final x (by rw [← H.size]; exact hl)])
  unfold tieBin at hN ⊢
  split at hN <;> rename_i g1
  · rw [ite_eq_left g1]
    obtain ⟨k, hk, hi⟩ := any_some g1
    rw [kv hk, kv' hk, BinOp.idRight_eval hi, BinOp.idRight_eval hi]; exact H.rel a
  rw [ite_eq_right g1]
  split at hN <;> rename_i g2
  · rw [ite_eq_left g2]
    obtain ⟨k, hk, hi⟩ := any_some g2
    rw [kv hk, kv' hk, BinOp.idLeft_eval hi, BinOp.idLeft_eval hi]; exact H.rel b
  rw [ite_eq_right g2]
  split at hN <;> rename_i ha hb
  · rw [H.same ha, H.same hb]; rfl
  · -- one that moves, on the left
    rw [H.moves ha, H.same hb]
    split at hN <;> rename_i g
    · rw [ite_eq_left g]
      rcases g with rfl | rfl
      · show s.v a + _ + s.v b = s.v a + s.v b + _; ac_rfl
      · show s.v a + _ - s.v b = s.v a - s.v b + _; rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg]; ac_rfl
    rw [ite_eq_right g]
    split at hN <;> rename_i g'
    · rw [ite_eq_left g']
      obtain ⟨c1, c2, c3⟩ := cmp ha hb g'.2 (hN _ (List.mem_singleton.mpr rfl))
      have c4 := not_congr c2
      rw [UInt64.not_lt, UInt64.not_lt] at c4
      cases op <;> first | (exact absurd g'.1 (by decide)) | skip
      · show bit (s.v a + _ == s.v b) = bit (s.v a == s.v b); congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact c3
      · show bit (s.v a + _ != s.v b) = bit (s.v a != s.v b); congr 1; rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; exact not_congr c3
      · show bit (decide (s.v a + _ < s.v b)) = bit (decide (s.v a < s.v b)); congr 1; rw [decide_eq_decide]; exact c1
      · show bit (decide (s.v a + _ ≤ s.v b)) = bit (decide (s.v a ≤ s.v b)); congr 1; rw [decide_eq_decide]; exact c4
    · rw [ite_eq_right g']; trivial
  · -- on the right
    rw [H.same ha, H.moves hb]
    split at hN <;> rename_i g
    · rw [ite_eq_left g]
      subst g
      show s.v a + (s.v b + _) = s.v a + s.v b + _; ac_rfl
    rw [ite_eq_right g]
    split at hN <;> rename_i g'
    · rw [ite_eq_left g']
      obtain ⟨c1, c2, c3⟩ := cmp hb ha g'.2 (hN _ (List.mem_singleton.mpr rfl))
      have c4 := not_congr c1
      rw [UInt64.not_lt, UInt64.not_lt] at c4
      cases op <;> first | (exact absurd g'.1 (by decide)) | skip
      · show bit (s.v a == s.v b + _) = bit (s.v a == s.v b); congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm, c3, eq_comm]
      · show bit (s.v a != s.v b + _) = bit (s.v a != s.v b); congr 1; rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; exact not_congr (by rw [eq_comm, c3, eq_comm])
      · show bit (decide (s.v a < s.v b + _)) = bit (decide (s.v a < s.v b)); congr 1; rw [decide_eq_decide]; exact c2
      · show bit (decide (s.v a ≤ s.v b + _)) = bit (decide (s.v a ≤ s.v b)); congr 1; rw [decide_eq_decide]; exact c4
    · rw [ite_eq_right g']; trivial
  · -- both
    split at hN <;> rename_i g
    rotate_left
    · rw [ite_eq_right g]; trivial
    rw [ite_eq_left g]
    subst g
    rw [H.moves ha, H.moves hb]
    split at hN <;> rename_i g
    · rw [ite_eq_left g]
      subst g
      show s.v a + _ - (s.v b + _) = s.v a - s.v b
      generalize more M N _ = d
      rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.neg_add, UInt64.sub_eq_add_neg, show s.v a + d + (-s.v b + -d) = s.v a + -s.v b + (d + -d) by ac_rfl,
        UInt64.add_right_neg, UInt64.add_zero]
    rw [ite_eq_right g]
    split at hN <;> rename_i g'
    · rw [ite_eq_left g']
      have r1 := Need.range_holds (hN _ (List.mem_cons_self ..))
      have r2 := Need.range_holds (hN _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      rw [← H.final a (H.lt (by rw [ha]; simp))] at r1
      rw [← H.final b (H.lt (by rw [hb]; simp))] at r2
      cases op <;> first | (exact absurd g' (by decide)) | skip
      · show bit (s.v a + _ == s.v b + _) = bit (s.v a == s.v b); congr 1; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact add_right_inj'
      · show bit (s.v a + _ != s.v b + _) = bit (s.v a != s.v b); congr 1; rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; exact not_congr add_right_inj'
      · show bit (decide (s.v a + _ < s.v b + _)) = bit (decide (s.v a < s.v b)); congr 1; rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt]; omega
      · show bit (decide (s.v a + _ ≤ s.v b + _)) = bit (decide (s.v a ≤ s.v b)); congr 1; rw [decide_eq_decide, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]; omega
    · rw [ite_eq_right g']; trivial
  · trivial

theorem tieStep_mono {h : TieSt} {o : FissionOp} : ((tieStep t ws h o).bad = [] → h.bad = []) ∧ ∀ n ∈ h.needs, n ∈ (tieStep t ws h o).needs := by
  cases o <;> simp only [tieStep] <;> (repeat' split) <;> simp_all [TieSt.push]

theorem tieRun_mono : ∀ (l : List FissionOp) (h : TieSt), ((l.foldl (tieStep t ws) h).bad = [] → h.bad = []) ∧ ∀ n ∈ h.needs, n ∈ (l.foldl (tieStep t ws) h).needs
  | [], _ => ⟨id, fun _ => id⟩
  | _ :: l, _ => ⟨fun e => tieStep_mono.1 ((tieRun_mono l _).1 e), fun n hn => (tieRun_mono l _).2 n (tieStep_mono.2 n hn)⟩

theorem sum_perm {a b : List Nat} (h : a.Perm b) (f : Nat → Int) : (a.map f).sum = (b.map f).sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ i1 i2 => exact i1.trans i2

/-- What the second run reads. -/
def ReadsOk (ws : Std.HashSet Nat) (M N : Mem) (s : TSt) : FissionOp → Prop
  | .load w a => ¬(w = .b8 ∧ ws.contains a = true) → readM N a w = readM M a w
  | .loadx w at' b => readM N (atx at' (s.v b)) w = readM M (atx at' (s.v b)) w
  | _ => True

/-- **One operation.** -/
theorem tieStep_tied {h : TieSt} {s s' r : TSt} {o : FissionOp} (H : Tied t M N T h s s') (hC : ∀ a, a < t.consts.size → T.getD a 0 = t.consts.getD a 0)
    (hn : t.consts.size ≤ s.vals.size) (hb : (tieStep t ws h o).bad = []) (hN : ∀ n ∈ (tieStep t ws h o).needs, n.Holds T M N) (hR : ReadsOk ws M N s o)
    (ht : tstep Ps t M s o = some r) (hT : T.getD s.vals.size 0 = r.vals.getD s.vals.size 0) :
    ∃ r', tstep Ps t N s' o = some r' ∧ Tied t M N T (tieStep t ws h o) r r' := by
  have last : ∀ x : UInt64, r.vals = s.vals.push x → T.getD s.vals.size 0 = x := fun x hx => by rw [hT, hx, getD_push, ite_eq_left rfl]
  have plain : ∀ {h' : TieSt} {e : Tie} {x y : UInt64}, h'.ties = h.ties.push e → h'.la = h.la → h'.lb = h.lb → h'.marks = h.marks → r = s.push x → e.Rel M N x y →
      Tied t M N T h' r (s'.push y) := fun {h' e x y} e1 e2 e3 e4 e5 he => by
    subst e5
    exact H.push hn e1 rfl rfl (last _ rfl) he H.small (by rw [e2]; exact H.acca) (by rw [e3]; exact H.accb) H.outs H.steps H.units (by rw [e4]; exact H.stores)
  have P : ∀ x : Nat, x % 2 ^ 128 < 2 ^ 128 := fun x => Nat.mod_lt _ (by decide)
  have side0 : ∀ {a k}, h.tie a = .moves k → (Need.side a none k).Holds T M N → (s'.v a = 0 ↔ s.v a = 0) := fun ha hh => by
    rw [H.moves ha]; exact (Need.side_holds hh (H.final _ (H.lt (by rw [ha]; simp))).symm rfl).2.2
  have rng : ∀ {a k}, h.tie a = .moves k → (Need.range a k).Holds T M N → ((s'.v a).toNat : Int) = (s.v a).toNat + moreInt M N k := fun ha hh => by
    rw [H.moves ha, H.final _ (H.lt (by rw [ha]; simp))]; exact Need.range_holds hh
  cases o with
  | nop => cases ht; exact ⟨_, rfl, plain (e := .same) rfl rfl rfl rfl rfl rfl⟩
  | load w a =>
    cases ht
    refine ⟨_, rfl, plain rfl rfl rfl rfl rfl ?_⟩
    split
    · rename_i g
      obtain ⟨rfl, _⟩ := g
      show _ = _ + (_ - _)
      rw [UInt64.add_comm, UInt64.sub_add_cancel]
    · rename_i g; exact hR g
  | bin op a b =>
    cases ht
    exact ⟨_, rfl, plain rfl rfl rfl rfl rfl (tieBin_rel H hC hn op a b fun n hn => hN n (List.mem_append_left _ hn))⟩
  | un op a =>
    cases ht
    refine ⟨_, rfl, plain rfl rfl rfl rfl rfl ?_⟩
    split
    · rename_i ha; rw [H.same ha]; rfl
    · trivial
  | call i =>
    simp only [tstep] at ht ⊢
    simp only [tieStep] at hb hN ⊢
    split at ht
    · cases ht
    · rename_i k hk
      rw [hk] at hb hN ⊢
      simp only at hb hN ⊢
      have same := not_nil (List.append_eq_nil_iff.mp hb).1
      rw [show k.regs.map s'.v = k.regs.map s.v from Array.map_congr_left fun a ha => H.same (same a (List.mem_append_left _ (Array.mem_toList_iff.mpr ha))),
        show (k.ins.map fun q => s'.v q.2.2) = k.ins.map fun q => s.v q.2.2 from Array.map_congr_left fun q hq => H.same (same _ (List.mem_append_right _
          (List.mem_map.mpr ⟨q, Array.mem_toList_iff.mpr hq, rfl⟩)))]
      split at ht
      · cases ht
      · cases ht
        exact ⟨_, rfl, H.push hn (e := .same) rfl rfl rfl (last _ rfl) rfl H.small H.acca H.accb rfl rfl H.units H.stores⟩
  | callout k i => cases ht; refine ⟨_, rfl, plain (e := .same) rfl rfl rfl rfl rfl ?_⟩; rw [H.outs, H.steps]; rfl
  | accz =>
    cases ht
    exact ⟨_, rfl, H.push hn (e := .same) rfl rfl rfl (last _ rfl) rfl ⟨Nat.two_pow_pos 128, Nat.two_pow_pos 128⟩ (by simp [tieStep, TieSt.push, moreSum]) (by simp [tieStep, TieSt.push, moreSum]) H.outs H.steps H.units H.stores⟩
  | acca a =>
    cases ht
    simp only [tieStep] at hb hN ⊢
    refine ⟨_, rfl, ?_⟩
    have e1 := H.acca
    split at hb <;> rename_i ha
    · refine H.push hn (e := .same) rfl rfl rfl (last _ rfl) rfl ⟨P _, H.small.2⟩ ?_ H.accb H.outs H.steps H.units H.stores
      show (((s'.acca + (s'.v a).toNat) % 2 ^ 128 : Nat) : Int) = (((s.acca + (s.v a).toNat) % 2 ^ 128 : Nat) + moreSum M N h.la) % 2 ^ 128
      rw [H.same ha]; omega
    · refine H.push hn (e := .same) rfl rfl rfl (last _ rfl) rfl ⟨P _, H.small.2⟩ ?_ H.accb H.outs H.steps H.units H.stores
      rw [ha] at hN
      have r1 := rng ha (hN _ (List.mem_cons_self ..))
      show (((s'.acca + (s'.v a).toNat) % 2 ^ 128 : Nat) : Int) = (((s.acca + (s.v a).toNat) % 2 ^ 128 : Nat) + (moreInt M N _ + moreSum M N h.la)) % 2 ^ 128
      dsimp only
      omega
    · cases hb
  | accb a =>
    cases ht
    simp only [tieStep] at hb hN ⊢
    refine ⟨_, rfl, ?_⟩
    have e1 := H.accb
    split at hb <;> rename_i ha
    · refine H.push hn (e := .same) rfl rfl rfl (last _ rfl) rfl ⟨H.small.1, P _⟩ H.acca ?_ H.outs H.steps H.units H.stores
      show (((s'.accb + (s'.v a).toNat) % 2 ^ 128 : Nat) : Int) = (((s.accb + (s.v a).toNat) % 2 ^ 128 : Nat) + moreSum M N h.lb) % 2 ^ 128
      rw [H.same ha]; omega
    · refine H.push hn (e := .same) rfl rfl rfl (last _ rfl) rfl ⟨H.small.1, P _⟩ H.acca ?_ H.outs H.steps H.units H.stores
      rw [ha] at hN
      have r1 := rng ha (hN _ (List.mem_cons_self ..))
      show (((s'.accb + (s'.v a).toNat) % 2 ^ 128 : Nat) : Int) = (((s.accb + (s.v a).toNat) % 2 ^ 128 : Nat) + (moreInt M N _ + moreSum M N h.lb)) % 2 ^ 128
      dsimp only
      omega
    · cases hb
  | acceq =>
    cases ht
    simp only [tieStep] at hb hN ⊢
    split at hb <;> rename_i hp
    · rw [ite_eq_left hp]
      refine ⟨_, rfl, plain (e := .same) rfl rfl rfl rfl rfl ?_⟩
      have hs : moreSum M N h.la = moreSum M N h.lb := by
        have := sum_perm (List.isPerm_iff.mp hp) (moreInt M N)
        rw [List.map_map, List.map_map] at this
        exact this
      have e1 := H.acca; have e2 := H.accb; have e3 := H.small
      show bit _ = bit _
      congr 1
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      rw [hs] at e1
      generalize moreSum M N h.lb = z at e1 e2
      omega
    · have := List.append_eq_nil_iff.mp hb
      have := List.map_eq_nil_iff.mp this.1
      obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp this
      rw [h1, h2] at hp
      exact absurd rfl hp
  | guard a pol =>
    simp only [tstep] at ht ⊢
    simp only [tieStep] at hb hN ⊢
    split at ht
    · rename_i hg
      cases ht
      split at hb <;> rename_i ha
      · rw [H.same ha, ite_eq_left hg]; exact ⟨_, rfl, plain (e := .same) rfl rfl rfl rfl rfl rfl⟩
      · rw [ha] at hN
        have := side0 ha (hN _ (List.mem_cons_self ..))
        have : (s'.v a != 0) = (s.v a != 0) := by rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; exact not_congr this
        rw [this, ite_eq_left hg]; exact ⟨_, rfl, plain (e := .same) rfl rfl rfl rfl rfl rfl⟩
      · cases hb
    · cases ht
  | store w a at' =>
    cases ht
    simp only [tieStep] at hb hN ⊢
    have hb := (List.append_eq_nil_iff.mp hb).1
    refine ⟨_, rfl, H.push hn (e := .same) rfl rfl rfl (last _ rfl) rfl H.small H.acca H.accb H.outs H.steps H.units ?_⟩
    show (at', w, s'.v a) :: s'.stores = adjust M N ((tieStore h w a).1 :: h.marks) ((at', w, s.v a) :: s.stores)
    unfold tieStore at hb ⊢
    split at hb <;> rename_i ha
    · rw [H.same ha, H.stores]; rfl
    · split at hb <;> rename_i g
      · rw [ite_eq_left g, H.moves ha, H.stores]; rfl
      · cases hb
    · cases hb
  | storex w a b at' =>
    cases ht
    simp only [tieStep] at hb hN ⊢
    obtain ⟨hb', hb2⟩ := List.append_eq_nil_iff.mp hb
    obtain ⟨hb, hb1⟩ := List.append_eq_nil_iff.mp hb'
    refine ⟨_, rfl, H.push hn (e := .same) rfl rfl rfl (last _ rfl) rfl H.small H.acca H.accb H.outs H.steps H.units ?_⟩
    show (atx at' (s'.v b), w, s'.v a) :: s'.stores = adjust M N ((tieStore h w a).1 :: h.marks) ((atx at' (s.v b), w, s.v a) :: s.stores)
    rw [H.same (not_nil hb1 b (List.mem_singleton.mpr rfl))]
    unfold tieStore at hb ⊢
    split at hb <;> rename_i ha
    · rw [H.same ha, H.stores]; rfl
    · split at hb <;> rename_i g
      · rw [ite_eq_left g, H.moves ha, H.stores]; rfl
      · cases hb
    · cases hb
  | out a slot =>
    cases ht
    simp only [tieStep] at hb
    have ha := not_nil (List.append_eq_nil_iff.mp hb).1 a (List.mem_singleton.mpr rfl)
    refine ⟨_, rfl, H.push hn (e := .same) rfl rfl rfl (last _ rfl) rfl H.small H.acca H.accb H.outs H.steps ?_ H.stores⟩
    show (if slot = 0 then s'.v a else s'.units) = if slot = 0 then s.v a else s.units
    rw [H.same ha, H.units]
  | roload w a q =>
    simp only [tstep] at ht ⊢
    simp only [tieStep] at hb
    have ha := not_nil (List.append_eq_nil_iff.mp hb).1 a (List.mem_singleton.mpr rfl)
    rw [H.same ha]
    split at ht
    · cases ht
    · rename_i Q _
      generalize (if Q.p.version = .v3 then (0 : UInt64) else Q.roVaddr) = base at ht ⊢
      by_cases hx : base ≤ s.v a ∧ (s.v a - base).toNat + w.bytes.toNat ≤ Q.ro.size
      · rw [ite_eq_left hx] at ht ⊢; cases ht; exact ⟨_, rfl, plain (e := .same) rfl rfl rfl rfl rfl rfl⟩
      · rw [ite_eq_right hx] at ht; cases ht
  | range a b k =>
    simp only [tstep] at ht ⊢
    simp only [tieStep] at hb
    have hs := not_nil (List.append_eq_nil_iff.mp hb).1
    rw [H.same (hs a (by simp)), H.same (hs b (by simp)), H.same (hs k (by simp))]
    split at ht
    · rename_i g; rw [ite_eq_left g]; cases ht; exact ⟨_, rfl, plain (e := .same) rfl rfl rfl rfl rfl rfl⟩
    · cases ht
  | loadx w at' b =>
    cases ht
    simp only [tieStep] at hb
    have hs := not_nil (List.append_eq_nil_iff.mp hb).1 b (List.mem_singleton.mpr rfl)
    refine ⟨_, rfl, plain (e := .same) rfl rfl rfl rfl rfl ?_⟩
    rw [H.same hs]; exact hR

/-- **A whole run.** -/
theorem tiePass_tied {fin : TSt} (hr : trun Ps t M t.ops.toList { vals := t.consts } = some fin) (hb : (tiePass t ws).bad = [])
    (hN : ∀ n ∈ (tiePass t ws).needs, n.Holds fin.vals M N) (hR : ∀ i, i < t.ops.size → ∀ s, Before Ps t M fin.vals i s → ReadsOk ws M N s t.ops[i]!) :
    ∃ fin', trun Ps t N t.ops.toList { vals := t.consts } = some fin' ∧ Tied t M N fin.vals (tiePass t ws) fin fin' := by
  unfold tiePass at hb hN ⊢
  rw [← Array.foldl_toList] at hb hN ⊢
  have hC := (trun_vals _ _ _ hr).2
  have go : ∀ k, k ≤ t.ops.size → ∀ s, trun Ps t M (t.ops.toList.take k) { vals := t.consts } = some s →
      ∃ s', trun Ps t N (t.ops.toList.take k) { vals := t.consts } = some s' ∧ Tied t M N fin.vals ((t.ops.toList.take k).foldl (tieStep t ws) (.start t)) s s' := by
    intro k
    induction k with
    | zero =>
      intro _ s hs
      rw [List.take_zero] at hs ⊢; cases hs
      have hd : ∀ a, (TieSt.start t).tie a = .same := fun a => by
        simp only [TieSt.tie, TieSt.start, Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases t.consts[a]? <;> rfl
      exact ⟨_, rfl, by simp [TieSt.start], rfl, fun a ha => (hC a ha).symm, fun a => by rw [List.foldl_nil, hd a]; rfl, fun a _ => hd a, ⟨Nat.two_pow_pos 128, Nat.two_pow_pos 128⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      intro hk s hs
      obtain ⟨s0, s1, b0, b1, b2⟩ := before hr (i := k) hk
      have e : s1 = s := Option.some.inj (b1.run.symm.trans hs)
      subst e
      have hk' : k < t.ops.toList.length := by rw [Array.length_toList]; exact hk
      have eo : t.ops.toList[k] = t.ops[k]! := by rw [getElem!_pos t.ops k hk]; simp
      obtain ⟨s0', e0, H⟩ := ih (by omega) s0 b0.run
      have split : t.ops.toList = t.ops.toList.take (k + 1) ++ t.ops.toList.drop (k + 1) := (List.take_append_drop ..).symm
      rw [split, List.foldl_append] at hb hN
      have hb := (tieRun_mono _ _).1 hb
      have hN := fun n hn => hN n ((tieRun_mono _ _).2 n hn)
      rw [List.take_succ_eq_append_getElem hk', List.foldl_append, eo] at hb hN ⊢
      obtain ⟨x, hx⟩ := tstep_vals b2
      obtain ⟨s1', e1, H1⟩ := tieStep_tied H hC (by rw [b0.size]; omega) hb hN (hR k hk s0 b0) b2 (by rw [b1.vals _ (by rw [hx]; simp)])
      refine ⟨s1', ?_, H1⟩
      rw [trun_append, e0]
      simp only [Option.bind_some, trun, e1]
  have := go t.ops.size (Nat.le_refl _) fin (by rw [List.take_of_length_le (by simp)]; exact hr)
  rwa [List.take_of_length_le (by simp)] at this

end

/-! ## The rule -/

/-- What the RANGE let through, wherever its value is used. -/
theorem rangeOf_value {Ps : Array Prog} {t : FissionTape} {M : Mem} {fin s : TSt} (hr : trun Ps t M t.ops.toList { vals := t.consts } = some fin) {i b : Nat} (hi : i ≤ t.ops.size)
    (b0 : Before Ps t M fin.vals i s) {lo n : UInt64} (h : rangeOf t i b = some (lo, n)) : s.v b - lo ≤ n := by
  obtain ⟨c1, c2, x, l, k, hop, hl, hk⟩ := rangeOf_some h
  obtain ⟨r0, r1, d0, d1, d2⟩ := before hr (i := b - t.consts.size) (by omega)
  rw [hop] at d2
  simp only [tstep] at d2
  split at d2
  · rename_i hg
    cases d2
    have hv := defined d1 d0 rfl
    have hC := (trun_vals _ _ _ hr).2
    have kl := constAt_some hC hl
    have kn := constAt_some hC hk
    have in0 : ∀ {a k}, constAt t a = some k → a < t.consts.size := fun {a k} h => by
      unfold constAt at h; split at h
      · assumption
      · cases h
    rw [← hv, show t.consts.size + (b - t.consts.size) = b by omega, d0.v (a := l) (by have := in0 hl; omega), d0.v (a := k) (by have := in0 hk; omega), kl, kn] at hg
    rw [b0.v (by omega)]; exact hg
  · cases d2

/-- Every read starts at the first byte of the window plus the unsigned distance
    checked by RANGE. The displacement may wrap, but the address in the account cannot. -/
theorem windowIn_offset {at' w : Nat} {lo n v : UInt64} (h : windowIn at' w (some (lo, n)) = true) (hv : v - lo ≤ n) :
    atx at' v = atx at' lo + (v - lo).toNat := by
  have h := of_decide_eq_true h
  have hv := UInt64.le_iff_toNat_le.mp hv
  have e : (at' % 2 ^ 24).toUInt64 + v = ((at' % 2 ^ 24).toUInt64 + lo) + (v - lo) := by
    generalize (at' % 2 ^ 24).toUInt64 = x
    rw [UInt64.sub_eq_add_neg, show x + lo + (v + -lo) = x + v + (lo + -lo) by ac_rfl, UInt64.add_right_neg, UInt64.add_zero]
  unfold atx
  rw [e, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]

/-- A window that stays in its account. -/
theorem windowIn_atx {at' w : Nat} {lo n v : UInt64} (h : windowIn at' w (some (lo, n)) = true) (hv : v - lo ≤ n) :
    at' / 2 ^ 24 * 2 ^ 24 ≤ atx at' v ∧ atx at' v + w ≤ at' / 2 ^ 24 * 2 ^ 24 + 2 ^ 24 := by
  rw [windowIn_offset h hv]
  have := UInt64.le_iff_toNat_le.mp hv
  have := of_decide_eq_true h
  unfold atx
  omega

/-- **What a host compares**: the accounts `M` that the path ran on, the values `T` of that run, and the accounts `N` as they are now. -/
structure Agrees (F : Footprint) (T : Array UInt64) (M N : Mem) : Prop where
  reads : ∀ r ∈ F.reads, ∀ i, i < r.2 → N (r.1 + i) = M (r.1 + i)
  whole : ∀ u ∈ F.whole, ∀ i, i < 2 ^ 24 → N (u * 2 ^ 24 + i) = M (u * 2 ^ 24 + i)
  /-- Of a word that moves there is as much more or less as every need leaves room for. -/
  needs : ∀ n ∈ F.needs, (n.room T).1 ≤ moreInt M N n.word ∧ moreInt M N n.word ≤ (n.room T).2

/-- **A result that still stands.** The tape ran on `M`, to the state `fin`. If `N` agrees with `M` in what the tape reads, the tape runs on `N` as well, in the same compute
units, and leaves `N` with the same stores, where a value that moves with a word has as much more or less as there is in the word. -/
theorem take_sound {Ps : Array Prog} {t : FissionTape} {F : Footprint} {M N : Mem} {fin : TSt} (hF : footprint t = some F)
    (hr : trun Ps t M t.ops.toList { vals := t.consts } = some fin) (hA : Agrees F fin.vals M N) :
    evalTape Ps t N = some (applyStores N (adjust M N F.marks fin.stores), fin.units) := by
  unfold footprint at hF
  dsimp only at hF
  generalize movers t 16 _ = ws at hF
  split at hF
  · rename_i hw
    rw [Bool.and_eq_true, List.isEmpty_iff] at hw
    cases hF
    obtain ⟨A1, A2, A3⟩ := hA
    obtain ⟨fin', e1, H⟩ := tiePass_tied (N := N) hr hw.2 A3 fun i hi s b0 => by
      have hm : t.ops[i]! ∈ t.ops.toList := by rw [getElem!_pos t.ops i hi]; simp
      have hin := List.all_eq_true.mp hw.1 i (List.mem_range.mpr hi)
      generalize hop : t.ops[i]! = o at hm hin
      cases o with
      | load w a => exact fun g => readM_congr fun k hk => A1 (a, w.bytes.toNat) (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hm, by simp only [ite_eq_right g]⟩)) k hk
      | loadx w at' b =>
        refine readM_congr fun k hk => ?_
        dsimp only at hin
        cases hR : rangeOf t i b with
        | none => rw [hR] at hin; cases hin
        | some r =>
          obtain ⟨lo, n⟩ := r
          rw [hR] at hin
          have hv := rangeOf_value hr (by omega) b0 hR
          have dep : windowDep at' w.bytes.toNat (some (lo, n)) ∈ windowDeps t := by
            refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
            simp only [hop, hR]
          simp only [windowDep] at dep
          split at dep
          · have hread : (atx at' lo, n.toNat + w.bytes.toNat) ∈ (windowDeps t).filterMap Sum.getRight? :=
              List.mem_filterMap.mpr ⟨_, dep, rfl⟩
            rw [windowIn_offset hin hv, Nat.add_assoc]
            have := UInt64.le_iff_toNat_le.mp hv
            exact A1 _ (List.mem_append_right _ hread) _ (by dsimp only; omega)
          · have hu : at' / 2 ^ 24 ∈ (windowDeps t).filterMap Sum.getLeft? := List.mem_filterMap.mpr ⟨_, dep, rfl⟩
            have := windowIn_atx hin hv
            have := A2 _ hu (atx at' (s.v b) + k - at' / 2 ^ 24 * 2 ^ 24) (by omega)
            rwa [show at' / 2 ^ 24 * 2 ^ 24 + (atx at' (s.v b) + k - at' / 2 ^ 24 * 2 ^ 24) = atx at' (s.v b) + k by omega] at this
      | _ => trivial
    unfold evalTape
    rw [e1, Option.map_some, H.units, H.stores]
  · cases hF

/-- **What the programs do on the accounts as they are now.** The words are accepted by the checker, and their tape ran on `M`, to `fin`. If `N` agrees with `M` in what it reads, then the
programs, on the reference machine with all of their calls to each other, do on `N` what `take_sound` says, within the limit of compute units that `N` has. -/
theorem certified_take {Ps : Array Prog} {w : ByteArray} (h : certifyWords Ps w = 1) :
    ∃ c, parse w = .ok c ∧ ∀ (F : Footprint), footprint c.tape = some F → ∀ (base : Handlers) (M N : Mem) (fin : TSt),
      trun Ps c.tape M c.tape.ops.toList { vals := c.tape.consts } = some fin → Agrees F fin.vals M N →
        (∀ P ∈ Ps, ∀ n, BaseOk c.shape N P (base P n)) → Distinct c.shape N →
          ∀ L fuel, (readM N limitAt .b8).toNat = L → L < 2 ^ 40 → L ≤ fuel →
            fin.units.toNat ≤ L ∧ Promise base Ps fuel { c with limit := L } N (applyStores N (adjust M N F.marks fin.stores)) fin.units := by
  obtain ⟨c, hc, H⟩ := certifyWords_sound h
  exact ⟨c, hc, fun F hF base M N fin hr hA hB hD L fuel hL hL' hfu => H base N _ _ hB hD (take_sound hF hr hA) L fuel hL hL' hfu⟩

#trjitt_verify_axioms take_sound
#trjitt_verify_axioms certified_take

end Trjitt.Decompile.FissionCert
