-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionTree

/-!
# Guards that need not be evaluated again

Most guards of a kept path ask the same of the same bytes in every run: that an account is a mint, whose vault it is,
that a pool names these addresses. What such a guard finds, and what a call on such values gives, depends only on the
bytes it was computed from. `sim/pool_fission_memo.c` keeps those bytes from a run in which the path held, and leaves a
guard out while they are the same. This file says why that is right.

* `Foot`, `feet`: the bytes a value of the tape is computed from, when these are bytes at fixed places;
* `feet_same`: on two states of the accounts that agree on these bytes, the value is the same;
* `Hint`, `MTree`: a tree in which an operation may come with what it gave before: a guard that held, or the results of a call;
* `Earned`: a hint is one if an earlier run, on any state of the accounts, came to it that way and the bytes behind it are
  still what they were. Every hint may have a run of its own;
* `memoRun_eq`: **with earned hints a tree gives what it gives without**; so every theorem about trees and tapes holds for
  such runs, `guardSplit_memo_sound` and `guardSplit_words_sound` among them;
* how one knows that the bytes are the same: `agree_of_words`, by comparing them; `agree_of_stamps`, by a name for the
  account's state and a mask of the words written since. `named_stores`: the mask after a path that held.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls

/-! ## What a value is computed from -/

/-- Ranges of bytes, first and length; `none`: not only from bytes at fixed places. -/
abbrev Foot := Option (List (Nat × Nat))

/-- `A` and `B` have the same bytes in these ranges. -/
def AgreeOn (r : List (Nat × Nat)) (A B : Mem) : Prop := ∀ q ∈ r, ∀ i, i < q.2 → A (q.1 + i) = B (q.1 + i)

theorem AgreeOn.left {r s : List (Nat × Nat)} {A B : Mem} (h : AgreeOn (r ++ s) A B) : AgreeOn r A B := fun q hq => h q (List.mem_append_left _ hq)
theorem AgreeOn.right {r s : List (Nat × Nat)} {A B : Mem} (h : AgreeOn (r ++ s) A B) : AgreeOn s A B := fun q hq => h q (List.mem_append_right _ hq)

def Foot.join : Foot → Foot → Foot
  | some r, some s => some (r ++ s)
  | _, _ => none

/-- Of the values so far, and of the results of the last call. -/
structure Feet where
  vals : Array Foot
  call : Foot := none

def Feet.v (F : Feet) (a : Nat) : Foot := F.vals.getD a (some [])
def Feet.push (F : Feet) (f : Foot) : Feet := { F with vals := F.vals.push f }

def Feet.all (F : Feet) (l : List Nat) : Foot := l.foldr (fun a f => (F.v a).join f) (some [])

/-- What a call's arguments are computed from. -/
def Feet.args (F : Feet) (c : CallSpec) : Foot := (F.all c.regs.toList).join (F.all (c.ins.toList.map fun q => q.2.2))

def Feet.step (t : FissionTape) (F : Feet) : FissionOp → Feet
  | .load w a => F.push (some [(a, w.bytes.toNat)])
  | .bin _ a b => F.push ((F.v a).join (F.v b))
  | .un _ a => F.push (F.v a)
  | .call i =>
    let f := match t.calls[i]? with
      | some c => F.args c
      | none => none
    { F.push f with call := f }
  | .callout _ _ => F.push F.call
  | .acceq | .roload _ _ _ | .range _ _ _ | .loadx _ _ _ => F.push none
  | _ => F.push (some [])

/-- After the operations `l` of tape `t`. -/
def feet (t : FissionTape) (l : List FissionOp) : Feet := l.foldl (Feet.step t) { vals := t.consts.map fun _ => some [] }

/-- What `F` says of two states: values with a foot on which the accounts agree are equal. -/
structure Same (F : Feet) (A B : Mem) (s u : TSt) : Prop where
  sizeL : s.vals.size = F.vals.size
  sizeR : u.vals.size = F.vals.size
  vals : ∀ a r, F.v a = some r → AgreeOn r A B → s.v a = u.v a
  call : ∀ r, F.call = some r → AgreeOn r A B → s.outs = u.outs ∧ s.steps = u.steps

theorem Feet.push_v (F : Feet) (f : Foot) (a : Nat) : (F.push f).v a = if a = F.vals.size then f else F.v a := by
  unfold Feet.push Feet.v
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem TSt.push_v (s : TSt) (x : UInt64) (a : Nat) : (s.push x).v a = if a = s.vals.size then x else s.v a := by
  unfold TSt.push TSt.v
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

theorem Same.push {F : Feet} {A B : Mem} {s u s' u' : TSt} {f : Foot} {x y : UInt64} (h : Same F A B s u)
    (hs : s'.vals = s.vals.push x) (hu : u'.vals = u.vals.push y) (so : s'.outs = s.outs) (uo : u'.outs = u.outs) (ss : s'.steps = s.steps) (us : u'.steps = u.steps)
    (hv : ∀ r, f = some r → AgreeOn r A B → x = y) : Same (F.push f) A B s' u' where
  sizeL := by simp [hs, Feet.push, h.sizeL]
  sizeR := by simp [hu, Feet.push, h.sizeR]
  vals := fun a r hr hA => by
    have es : s'.v a = (s.push x).v a := by unfold TSt.v TSt.push; rw [hs]
    have eu : u'.v a = (u.push y).v a := by unfold TSt.v TSt.push; rw [hu]
    rw [es, eu, TSt.push_v, TSt.push_v, h.sizeL, h.sizeR]
    rw [Feet.push_v] at hr
    split
    · next e => rw [if_pos e] at hr; exact hv r hr hA
    · next e => rw [if_neg e] at hr; exact h.vals a r hr hA
  call := fun r hr hA => by rw [so, uo, ss, us]; exact h.call r hr hA

theorem join_some {f g : Foot} {r : List (Nat × Nat)} (h : f.join g = some r) : ∃ p q, f = some p ∧ g = some q ∧ r = p ++ q := by
  cases f <;> cases g <;> simp [Foot.join] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

theorem Same.all {F : Feet} {A B : Mem} {s u : TSt} (h : Same F A B s u) : ∀ (l : List Nat) (r : List (Nat × Nat)), F.all l = some r → AgreeOn r A B → l.map s.v = l.map u.v
  | [], _, _, _ => rfl
  | a :: l, r, hr, hA => by
    unfold Feet.all at hr
    rw [List.foldr_cons] at hr
    obtain ⟨p, q, hp, hq, rfl⟩ := join_some hr
    rw [List.map_cons, List.map_cons, h.vals a p hp hA.left, h.all l q hq hA.right]

theorem Same.args {F : Feet} {A B : Mem} {s u : TSt} (h : Same F A B s u) {c : CallSpec} {r : List (Nat × Nat)} (hr : F.args c = some r) (hA : AgreeOn r A B) :
    c.regs.map s.v = c.regs.map u.v ∧ (c.ins.map fun q => s.v q.2.2) = c.ins.map fun q => u.v q.2.2 := by
  obtain ⟨p, q, hp, hq, rfl⟩ := join_some hr
  constructor
  · apply Array.toList_inj.mp
    simpa using h.all _ p hp hA.left
  · apply Array.toList_inj.mp
    simpa [List.map_map, Function.comp_def] using h.all _ q hq hA.right

theorem readM_agree {A B : Mem} {a : Nat} {w : MemWidth} (h : ∀ i, i < w.bytes.toNat → A (a + i) = B (a + i)) : readM A a w = readM B a w :=
  (readM_is A a w).eq fun i hi => by
    rw [readM_is B a w i hi]
    split
    · next hw => exact (h i hw).symm
    · rfl

theorem Same.step {Ps : Array Prog} {t : FissionTape} {F : Feet} {A B : Mem} {s u s' u' : TSt} (h : Same F A B s u) {o : FissionOp}
    (hs : tstep Ps t A s o = some s') (hu : tstep Ps t B u o = some u') : Same (F.step t o) A B s' u' := by
  have zero : ∀ r : List (Nat × Nat), (some [] : Foot) = some r → AgreeOn r A B → (0 : UInt64) = 0 := fun _ _ _ => rfl
  have never : ∀ (x y : UInt64) (r : List (Nat × Nat)), (none : Foot) = some r → AgreeOn r A B → x = y := fun _ _ _ e => by cases e
  cases o with
  | nop | accz | acca _ | accb _ | store _ _ _ | out _ _ | storex _ _ _ _ =>
    simp only [tstep, Option.some.injEq] at hs hu
    subst hs hu
    exact h.push rfl rfl rfl rfl rfl rfl zero
  | acceq | loadx _ _ _ =>
    simp only [tstep, Option.some.injEq] at hs hu
    subst hs hu
    exact h.push rfl rfl rfl rfl rfl rfl (never _ _)
  | load w a =>
    simp only [tstep, Option.some.injEq] at hs hu
    subst hs hu
    refine h.push rfl rfl rfl rfl rfl rfl fun r hr hA => readM_agree fun i hi => ?_
    cases hr
    exact hA (a, w.bytes.toNat) (List.mem_singleton.mpr rfl) i hi
  | bin op a b =>
    simp only [tstep, Option.some.injEq] at hs hu
    subst hs hu
    refine h.push rfl rfl rfl rfl rfl rfl fun r hr hA => ?_
    obtain ⟨p, q, hp, hq, rfl⟩ := join_some hr
    rw [h.vals a p hp hA.left, h.vals b q hq hA.right]
  | un op a =>
    simp only [tstep, Option.some.injEq] at hs hu
    subst hs hu
    exact h.push rfl rfl rfl rfl rfl rfl fun r hr hA => by rw [h.vals a r hr hA]
  | guard a pol =>
    simp only [tstep] at hs hu
    split at hs <;> split at hu <;> simp only [Option.some.injEq, reduceCtorEq] at hs hu
    subst hs hu
    exact h.push rfl rfl rfl rfl rfl rfl zero
  | range a b c =>
    simp only [tstep] at hs hu
    split at hs <;> split at hu <;> simp only [Option.some.injEq, reduceCtorEq] at hs hu
    subst hs hu
    exact h.push rfl rfl rfl rfl rfl rfl (never _ _)
  | roload w a p =>
    simp only [tstep] at hs hu
    split at hs
    · cases hs
    · next P e =>
      simp only [e] at hu
      generalize (if P.p.version = .v3 then (0 : UInt64) else P.roVaddr) = base at hs hu
      split at hs <;> split at hu <;> simp only [Option.some.injEq, reduceCtorEq] at hs hu
      subst hs hu
      exact h.push rfl rfl rfl rfl rfl rfl (never _ _)
  | callout k i =>
    simp only [tstep, Option.some.injEq] at hs hu
    subst hs hu
    refine h.push rfl rfl rfl rfl rfl rfl fun r hr hA => ?_
    obtain ⟨e1, e2⟩ := h.call r hr hA
    rw [e1, e2]
  | call i =>
    simp only [tstep] at hs hu
    unfold Feet.step
    split at hs
    · cases hs
    · next c hc =>
      simp only [hc] at hu ⊢
      split at hs
      · cases hs
      · next k r0 outs e1 =>
        split at hu
        · cases hu
        · next k' r0' outs' e2 =>
          simp only [Option.some.injEq] at hs hu
          subst hs hu
          have same : ∀ r, F.args c = some r → AgreeOn r A B → k = k' ∧ r0 = r0' ∧ outs = outs' := fun r hr hA => by
            obtain ⟨a1, a2⟩ := h.args hr hA
            rw [a1, a2, e2] at e1
            simp only [Option.some.injEq, Prod.mk.injEq] at e1
            exact ⟨e1.1.symm, e1.2.1.symm, e1.2.2.symm⟩
          have vals := h.push (s' := s.push r0) (u' := u.push r0') (f := F.args c) rfl rfl rfl rfl rfl rfl fun r hr hA => (same r hr hA).2.1
          exact { sizeL := vals.sizeL, sizeR := vals.sizeR, vals := vals.vals, call := fun r hr hA => ⟨(same r hr hA).2.2, (same r hr hA).1⟩ }

theorem Same.run {Ps : Array Prog} {t : FissionTape} {A B : Mem} : ∀ {l : List FissionOp} {F : Feet} {s u s' u' : TSt}, Same F A B s u →
    trun Ps t A l s = some s' → trun Ps t B l u = some u' → Same (l.foldl (Feet.step t) F) A B s' u'
  | [], _, _, _, _, _, h, hs, hu => by
    simp only [trun, Option.some.injEq] at hs hu
    subst hs hu
    exact h
  | o :: l, _, _, _, _, _, h, hs, hu => by
    simp only [trun, Option.bind_eq_some_iff] at hs hu
    obtain ⟨s1, e1, hs⟩ := hs
    obtain ⟨u1, e2, hu⟩ := hu
    exact Same.run (F := Feet.step t _ o) (h.step e1 e2) hs hu

/-- The state in which a tape begins. -/
def TSt.init (t : FissionTape) : TSt := { vals := t.consts }

/-- **A value depends on its foot only.** Two runs of the same operations on two states of the accounts: values whose bytes are
the same are the same. -/
theorem feet_same {Ps : Array Prog} {t : FissionTape} {A B : Mem} {l : List FissionOp} {s u : TSt}
    (hs : trun Ps t A l (TSt.init t) = some s) (hu : trun Ps t B l (TSt.init t) = some u) : Same (feet t l) A B s u :=
  Same.run (F := { vals := t.consts.map fun _ => some [] })
    { sizeL := by simp [TSt.init], sizeR := by simp [TSt.init], vals := fun _ _ _ _ => rfl, call := fun _ h => by cases h } hs hu

/-! ## Runs with hints -/

/-- What is known of an operation before it is run: nothing, that the guard holds, or what the call gives. -/
inductive Hint where
  | run
  | held
  | result (steps : Nat) (r0 : UInt64) (outs : Array UInt64)

/-- An operation with a hint. -/
def mstep (Ps : Array Prog) (t : FissionTape) (M : Mem) (s : TSt) : FissionOp → Hint → Option TSt
  | .guard _ _, .held => some (s.push 0)
  | .call _, .result k r0 outs => some { s.push r0 with outs := outs, steps := k }
  | o, _ => tstep Ps t M s o

/-- A `Tree` with hints. -/
inductive MTree where
  | op (o : FissionOp) (h : Hint) (k : MTree)
  | branch (a : Nat) (yes no : MTree)
  | leaf (i : Nat)
  | miss

/-- The tree without them. -/
def MTree.plain : MTree → Tree
  | .op o _ k => .op o k.plain
  | .branch a yes no => .branch a yes.plain no.plain
  | .leaf i => .leaf i
  | .miss => .miss

def runMTree (Ps : Array Prog) (t : FissionTape) (M : Mem) : MTree → TSt → Option (Nat × TSt)
  | .op o h k, s => (mstep Ps t M s o h).bind (runMTree Ps t M k)
  | .branch a yes no, s => if s.v a != 0 then runMTree Ps t M yes (s.push 0) else runMTree Ps t M no (s.push 0)
  | .leaf i, s => some (i, s)
  | .miss, _ => none

/-- As `evalTree`. -/
def evalMTree (Ps : Array Prog) (t : FissionTape) (T : MTree) (M : Mem) : Option (Nat × Mem × UInt64) :=
  (runMTree Ps t M T (TSt.init t)).map fun (i, s) => (i, applyStores M s.stores, s.units)

/-- Hint `h` of operation `o`, which the operations `l` lead to, is good on the accounts `M`: some state of the accounts `A`, whose path came
by here too, gave it, and `M` has the bytes it was computed from. -/
def Earned (Ps : Array Prog) (t : FissionTape) (M : Mem) (l : List FissionOp) : FissionOp → Hint → Prop
  | .guard a pol, .held => ∃ A s r, trun Ps t A l (TSt.init t) = some s ∧ (s.v a != 0) = pol ∧ (feet t l).v a = some r ∧ AgreeOn r A M
  | .call i, .result k r0 outs => ∃ A s r c, trun Ps t A l (TSt.init t) = some s ∧ t.calls[i]? = some c ∧
      c.eval Ps (c.regs.map s.v) (c.ins.map fun q => s.v q.2.2) = some (k, r0, outs) ∧ (feet t l).args c = some r ∧ AgreeOn r A M
  | _, _ => True

/-- Every hint in the tree is. -/
def MTree.Earned (Ps : Array Prog) (t : FissionTape) (M : Mem) : List FissionOp → MTree → Prop
  | l, .op o h k => FissionCert.Earned Ps t M l o h ∧ MTree.Earned Ps t M (l ++ [o]) k
  | l, .branch a yes no => MTree.Earned Ps t M (l ++ [.guard a true]) yes ∧ MTree.Earned Ps t M (l ++ [.guard a false]) no
  | _, .leaf _ => True
  | _, .miss => True

theorem trun_snoc {Ps : Array Prog} {t : FissionTape} {M : Mem} {o : FissionOp} : ∀ {l : List FissionOp} {s : TSt},
    trun Ps t M (l ++ [o]) s = (trun Ps t M l s).bind fun u => tstep Ps t M u o
  | [], s => by simp only [List.nil_append, trun, Option.bind_some]; cases tstep Ps t M s o <;> rfl
  | p :: l, s => by
    simp only [List.cons_append, trun, Option.bind_assoc]
    congr 1
    funext u
    exact trun_snoc

/-- An earned hint says what the operation would have done. -/
theorem mstep_eq {Ps : Array Prog} {t : FissionTape} {M : Mem} {l : List FissionOp} {s : TSt} {o : FissionOp} {h : Hint}
    (hs : trun Ps t M l (TSt.init t) = some s) (he : Earned Ps t M l o h) : mstep Ps t M s o h = tstep Ps t M s o := by
  cases o <;> cases h <;> first | rfl | skip
  · obtain ⟨A, u, r, c, hu, hc, hev, hr, hA⟩ := he
    obtain ⟨e1, e2⟩ := (feet_same hu hs).args hr hA
    rw [e1, e2] at hev
    simp only [mstep, tstep, hc, hev]
  · obtain ⟨A, u, r, hu, hp, hr, hA⟩ := he
    rw [(feet_same hu hs).vals _ r hr hA] at hp
    simp only [mstep, tstep, hp, ite_true]

theorem runMTree_eq {Ps : Array Prog} {t : FissionTape} {M : Mem} : ∀ {T : MTree} {l : List FissionOp} {s : TSt},
    trun Ps t M l (TSt.init t) = some s → T.Earned Ps t M l → runMTree Ps t M T s = runTree Ps t M T.plain s
  | .leaf _, _, _, _, _ => rfl
  | .miss, _, _, _, _ => rfl
  | .op o h k, l, s, hs, he => by
    obtain ⟨h1, h2⟩ := he
    simp only [runMTree, MTree.plain, runTree, mstep_eq hs h1]
    cases e : tstep Ps t M s o with
    | none => rfl
    | some u => exact runMTree_eq (l := l ++ [o]) (by rw [trun_snoc, hs, Option.bind_some, e]) h2
  | .branch a yes no, l, s, hs, he => by
    obtain ⟨h1, h2⟩ := he
    simp only [runMTree, MTree.plain, runTree]
    split
    · next hv => exact runMTree_eq (l := l ++ [.guard a true]) (by rw [trun_snoc, hs, Option.bind_some]; simp only [tstep, hv, ite_true]) h1
    · next hv =>
      have hv' : (s.v a != 0) = false := by simpa using hv
      exact runMTree_eq (l := l ++ [.guard a false]) (by rw [trun_snoc, hs, Option.bind_some]; simp only [tstep, hv', ite_true]) h2

/-- **With earned hints a tree gives what it gives without.** -/
theorem memoRun_eq {Ps : Array Prog} {t : FissionTape} {T : MTree} {M : Mem} (h : T.Earned Ps t M []) : evalMTree Ps t T M = evalTree Ps t T.plain M := by
  unfold evalMTree evalTree
  rw [runMTree_eq (l := []) rfl h]
  rfl

/-- A certified tree does what the programs do, with hints too: `certifyFissionTree_sound`. -/
theorem guardSplit_memo_sound {Ps : Array Prog} {c : TreeCert} (hc : certifyFissionTree Ps c = true) {base : Handlers} {T : MTree} (hT : T.plain = c.tree) {M M' : Mem}
    (he : T.Earned Ps c.tape M []) {i : Nat} {u : UInt64} (hS : ∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n)) (hD : Distinct c.shape M)
    (ht : evalMTree Ps c.tape T M = some (i, M', u)) {fuel : Nat} (hfuel : c.limit ≤ fuel) :
    ∃ q, (i, q) ∈ c.tree.leaves c.tape ∧ u.toNat ≤ c.limit ∧ Promise base Ps fuel (c.at' i q) M M' u := by
  rw [memoRun_eq he, hT] at ht
  exact certifyFissionTree_sound hc hS hD ht hfuel

/-- One tape as a tree. -/
def Tree.ofOps : List FissionOp → Tree
  | [] => .leaf 0
  | o :: l => .op o (Tree.ofOps l)

theorem runTree_ofOps {Ps : Array Prog} {t : FissionTape} {M : Mem} : ∀ {l : List FissionOp} {s : TSt}, runTree Ps t M (.ofOps l) s = (trun Ps t M l s).map fun u => (0, u)
  | [], _ => rfl
  | o :: l, s => by
    simp only [Tree.ofOps, runTree, trun]
    cases tstep Ps t M s o with
    | none => rfl
    | some u => exact runTree_ofOps

theorem evalTree_ofOps {Ps : Array Prog} {t : FissionTape} {M : Mem} : evalTree Ps t (.ofOps t.ops.toList) M = (evalTape Ps t M).map fun r => (0, r) := by
  unfold evalTree evalTape
  rw [runTree_ofOps, Option.map_map, Option.map_map]
  rfl

/-- What the C interface accepts, `certifyWords_sound`, for a run with hints: whatever limit the transaction has, its programs do what the
run gives. -/
theorem guardSplit_words_sound {Ps : Array Prog} {w : ByteArray} (h : certifyWords Ps w = 1) :
    ∃ c, parse w = .ok c ∧
      ∀ (base : Handlers) (M M' : Mem) (T : MTree) (i : Nat) (u : UInt64), T.plain = .ofOps c.tape.ops.toList → T.Earned Ps c.tape M [] →
        (∀ P ∈ Ps, ∀ n, BaseOk c.shape M P (base P n)) → Distinct c.shape M → evalMTree Ps c.tape T M = some (i, M', u) →
        ∀ L fuel, (readM M limitAt .b8).toNat = L → L < 2 ^ 40 → L ≤ fuel → u.toNat ≤ L ∧ Promise base Ps fuel { c with limit := L } M M' u := by
  obtain ⟨c, hp, hs⟩ := certifyWords_sound h
  refine ⟨c, hp, fun base M M' T i u hT he hS hD ht => hs base M M' u hS hD ?_⟩
  rw [memoRun_eq he, hT, evalTree_ofOps, Option.map_eq_some_iff] at ht
  obtain ⟨r, hr, e⟩ := ht
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact hr

/-! ## How one knows that bytes are the same -/

/-- Byte `a` lies in one of these ranges. -/
def InRanges (r : List (Nat × Nat)) (a : Nat) : Prop := ∃ q ∈ r, q.1 ≤ a ∧ a < q.1 + q.2

theorem agree_iff {r : List (Nat × Nat)} {A B : Mem} : AgreeOn r A B ↔ ∀ a, InRanges r a → A a = B a := by
  constructor
  · rintro h a ⟨q, hq, h1, h2⟩
    have := h q hq (a - q.1) (by omega)
    rwa [Nat.add_sub_cancel' h1] at this
  · exact fun h q hq i hi => h _ ⟨q, hq, by omega, by omega⟩

/-- **By comparing**: words that cover the ranges, kept from `A` and found in `B` (`FxMemoPiece`). -/
theorem agree_of_words {r : List (Nat × Nat)} {A B : Mem} {ps : List (Nat × MemWidth)} (cover : ∀ a, InRanges r a → ∃ p ∈ ps, p.1 ≤ a ∧ a < p.1 + p.2.bytes.toNat)
    (same : ∀ p ∈ ps, readM A p.1 p.2 = readM B p.1 p.2) : AgreeOn r A B := by
  refine agree_iff.mpr fun a ha => ?_
  obtain ⟨p, hp, h1, h2⟩ := cover a ha
  have h8 : a - p.1 < 8 := by rcases width_cases p.2 with e | e | e | e <;> omega
  have ea := readM_is A p.1 p.2 (a - p.1) h8
  have eb := readM_is B p.1 p.2 (a - p.1) h8
  rw [same p hp, eb, if_pos (by omega), if_pos (by omega)] at ea
  simp only [Nat.add_sub_cancel' h1] at ea
  exact ea.symm

/-- `TrjittPathStamp`: a name for a state of an account, 0 for none, and which words may have been written since. Bit `i % 64` of
`dirty` is for the bytes `8 * i ..` of the account's lamports and data. -/
structure Stamp where
  version : UInt64
  dirty : Nat

/-- The bit of the byte at `a`. -/
def wordBit (a : Nat) : Nat := a % 2 ^ 24 / 8 % 64

/-- What a caller's versions say. `N v`: the state that `v` names, its lamports and data by offset, and its address. Accounts
of any slot, transaction and fork are named by one `N`. -/
structure Names where
  bytes : UInt64 → Nat → UInt8
  key : UInt64 → Nat → UInt8

/-- **What a stamp promises** of the account in slot `u`. -/
def Stamp.Good (N : Names) (u : Nat) (M : Mem) (st : Stamp) : Prop :=
  st.version ≠ 0 → (∀ o, o < 2 ^ 24 → st.dirty.testBit (o / 8 % 64) = false → M (u * 2 ^ 24 + o) = N.bytes st.version o) ∧
    ∀ j, j < 32 → M (126 * 2 ^ 24 + 32 * u + j) = N.key st.version j

/-- The bytes of a range that belong to slot `u` or its address, and no word of them is dirty. -/
def Stamp.Clean (u : Nat) (r : List (Nat × Nat)) (st : Stamp) : Prop :=
  ∀ a, InRanges r a → (slotOf a = u ∧ st.dirty.testBit (wordBit a) = false) ∨ (126 * 2 ^ 24 + 32 * u ≤ a ∧ a < 126 * 2 ^ 24 + 32 * u + 32)

/-- **By a stamp**: the account had this version when the guards held, and has it now, and none of the words they read was written
since it got it, neither time. -/
theorem agree_of_stamps {N : Names} {u : Nat} {r : List (Nat × Nat)} {A B : Mem} {sa sb : Stamp} (ha : sa.Good N u A) (hb : sb.Good N u B)
    (hv : sa.version = sb.version) (h0 : sa.version ≠ 0) (ca : sa.Clean u r) (cb : sb.Clean u r) : AgreeOn r A B := by
  refine agree_iff.mpr fun a hin => ?_
  obtain ⟨a1, a2⟩ := ha h0
  obtain ⟨b1, b2⟩ := hb (hv ▸ h0)
  rcases ca a hin with ⟨hs, da⟩ | ⟨k1, k2⟩
  · rcases cb a hin with ⟨-, db⟩ | ⟨k1, k2⟩
    · have hlt : a % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by decide)
      have e : u * 2 ^ 24 + a % 2 ^ 24 = a := by unfold slotOf at hs; omega
      have ea := a1 (a % 2 ^ 24) hlt da
      have eb := b1 (a % 2 ^ 24) hlt db
      rw [e] at ea eb
      rw [ea, eb, hv]
    · have ea := a2 (a - (126 * 2 ^ 24 + 32 * u)) (by omega)
      have eb := b2 (a - (126 * 2 ^ 24 + 32 * u)) (by omega)
      rw [Nat.add_sub_cancel' k1] at ea eb
      rw [ea, eb, hv]
  · have ea := a2 (a - (126 * 2 ^ 24 + 32 * u)) (by omega)
    have eb := b2 (a - (126 * 2 ^ 24 + 32 * u)) (by omega)
    rw [Nat.add_sub_cancel' k1] at ea eb
    rw [ea, eb, hv]

theorem applyStores_other {M : Mem} {a : Nat} : ∀ {l : List (Nat × MemWidth × UInt64)}, (∀ q ∈ l, ¬(q.1 ≤ a ∧ a < q.1 + q.2.1.bytes.toNat)) → applyStores M l a = M a
  | [], _ => rfl
  | (b, w, v) :: l, h => by
    have h1 := h (b, w, v) (List.mem_cons_self ..)
    simp only [applyStores, writeM]
    rw [if_neg h1]
    exact applyStores_other fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- **A path that held keeps the promise**, when the mask gets the words it wrote (`FxMemoWrote`) and it writes no address. -/
theorem named_stores {N : Names} {u : Nat} {M : Mem} {st : Stamp} (h : st.Good N u M) (hu : u < 126) {l : List (Nat × MemWidth × UInt64)} {wrote : Nat}
    (hw : ∀ q ∈ l, ∀ i, i < q.2.1.bytes.toNat → slotOf (q.1 + i) = u → wrote.testBit (wordBit (q.1 + i)) = true)
    (hk : ∀ q ∈ l, ∀ i, i < q.2.1.bytes.toNat → slotOf (q.1 + i) ≠ 126) : Stamp.Good N u (applyStores M l) { st with dirty := st.dirty ||| wrote } := by
  intro hv
  obtain ⟨h1, h2⟩ := h hv
  constructor
  · intro o ho hd
    simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hd
    rw [applyStores_other, h1 o ho hd.1]
    rintro q hq ⟨g1, g2⟩
    have hs : slotOf (u * 2 ^ 24 + o) = u := by unfold slotOf; omega
    have hb : wordBit (u * 2 ^ 24 + o) = o / 8 % 64 := by unfold wordBit; omega
    have := hw q hq (u * 2 ^ 24 + o - q.1) (by omega)
    rw [Nat.add_sub_cancel' g1, hb, hd.2] at this
    exact absurd (this hs) (by decide)
  · intro j hj
    rw [applyStores_other, h2 j hj]
    rintro q hq ⟨g1, g2⟩
    have := hk q hq (126 * 2 ^ 24 + 32 * u + j - q.1) (by omega)
    rw [Nat.add_sub_cancel' g1] at this
    exact this (by unfold slotOf; omega)

/-! ## An example

A vault: its owner's first word at 40, its balance at 72. The path holds for owner 7 and adds 1 to the balance. -/

namespace MemoExample

def tape : FissionTape := { consts := #[7, 1], ops := #[], calls := #[], ros := #[] }
def rest : MTree := .op (.load .b8 72) .run (.op (.bin .add 5 1) .run (.op (.store .b8 6 72) .run (.leaf 0)))
def swap (h : Hint) : MTree := .op (.load .b8 40) .run (.op (.bin .eq 2 0) .run (.op (.guard 3 true) h rest))
/-- The vault with this owner and balance, each below 256. -/
def vault (owner balance : UInt8) : Mem := fun a => if a = 40 then owner else if a = 72 then balance else 0
def balance (M : Mem) (h : Hint) : Option UInt64 := (evalMTree #[] tape (swap h) M).map fun r => readM r.2.1 72 .b8

/-- The guard's hint, from a run at balance 3, is earned at every balance: the foot of the guard is the owner. -/
theorem earned (c : UInt8) : (swap .held).Earned #[] tape (vault 7 c) [] := by
  refine ⟨trivial, trivial, ⟨vault 7 3, _, [(40, 8)], rfl, by decide +kernel, by decide +kernel, ?_⟩, trivial, trivial, trivial, trivial⟩
  intro q hq i hi
  rw [List.mem_singleton] at hq
  subst hq
  have hi : i < 8 := hi
  unfold vault
  split
  · rfl
  · rw [if_neg (by omega), if_neg (by omega)]

/-- So the run without the guard is the run with it. -/
example (c : UInt8) : evalMTree #[] tape (swap .held) (vault 7 c) = evalTree #[] tape (swap .held).plain (vault 7 c) := memoRun_eq (earned c)
example : balance (vault 7 41) .held = some 42 ∧ balance (vault 7 41) .run = some 42 := by decide +kernel
/-- With another owner the hint is not earned, and believing it would be wrong. -/
example : balance (vault 8 41) .held = some 42 ∧ balance (vault 8 41) .run = none := by decide +kernel

end MemoExample

end Trjitt.Decompile.FissionCert
