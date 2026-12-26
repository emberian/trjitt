-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindCodeSound

/-!
# Leaving out what nobody reads

`trim` drops operations whose values nobody reads and parameters that nobody needs. Which those are somebody else says (`Reads`), and nobody has to trust it: a
value that was dropped and is asked for after all makes that way a miss.

A node may get one more parameter that no operation reads (`Reads.extra`). Whoever writes code for the graph may keep something there, for example how far a
journal is, that differs from one way to the node to the other. What a jump passes for it does not matter (`ghost`).

`trim_answers`: **whatever was dropped and passed, the answers that are left are the graph's**.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

/-- What is needed: for every node which parameters, and which of its variables. -/
structure Reads where
  params : Array (Array Bool)
  vars : Array (Array Bool)
  /-- Nodes with one more parameter, the last. -/
  extra : Array Bool := #[]
  /-- How many parameters the first node has. It keeps all of them. -/
  first : Nat := 2
  deriving Inhabited

/-- The start has no more than the program gives. -/
def Reads.more (R : Reads) (j : Nat) : Bool := j != 0 && R.extra.getD j false

/-- The start has all its parameters. -/
def Reads.at_ (R : Reads) (j : Nat) : Array Bool := if j = 0 then Array.replicate R.first true else R.params.getD j #[]

/-- What an old variable is now. -/
abbrev Ren := Array (Option Vl)

def Ren.vl (ν : Ren) : Vl → Option Vl
  | .k c => some (.k c)
  | .v i c => (ν.getD i none).map (·.plus c)

def Ren.all (ν : Ren) (l : List Vl) : Option (List Vl) := l.mapM ν.vl

def pick {β : Type} : List Bool → List β → List β
  | b :: l, x :: xs => if b then x :: pick l xs else pick l xs
  | _, _ => []

/-- The parameters that are left, from number `n` on. -/
def firstRen : List Bool → Nat → List (Option Vl)
  | [], _ => []
  | b :: l, n => if b then some (.v n 0) :: firstRen l (n + 1) else none :: firstRen l n

/-- An operation that can not fail and changes nothing. -/
def GOp.mild : GOp → Bool
  | .alu _ _ op _ _ => calm op
  | .endian .. => true
  | _ => false

def GOp.ren (ν : Ren) : GOp → Option GOp
  | .alu w i op a b => (ν.vl a).bind fun a => (ν.vl b).map fun b => .alu w i op a b
  | .endian e a => (ν.vl a).map (.endian e)
  | .load w a => (ν.vl a).map (.load w)
  | .store w a x => (ν.vl a).bind fun a => (ν.vl x).map fun x => .store w a x

/-- The arguments that are left of a jump to node `j`. -/
def Reads.args (R : Reads) (ν : Ren) (j : Nat) (args : Array Vl) : Option (Array Vl) :=
  if args.size = (R.at_ j).size then (ν.all (pick (R.at_ j).toList args.toList)).map List.toArray else none

def GTree.size : GTree → Nat
  | .op _ k => 1 + k.size
  | .br _ _ _ _ y n => 1 + n.size + y.size
  | _ => 1

/-- One tree. `p`: the place in the old tree, for `ghost`; `n`: variables so far; `used`: which of the old ones somebody reads. -/
def GTree.trim (R : Reads) (ghost : Nat → Vl) (used : Array Bool) : GTree → Nat → Nat → Ren → GTree
  | .op o k, p, n, ν =>
    if o.val = 0 then match o.ren ν with
      | some o => .op o (k.trim R ghost used (p + 1) n ν)
      | none => .miss
    else if o.mild && !used.getD ν.size true then k.trim R ghost used (p + 1) n (ν.push none)
    else match o.ren ν with
      | some o => .op o (k.trim R ghost used (p + 1) (n + 1) (ν.push (some (.v n 0))))
      | none => .miss
  | .br w32 c a b y m, p, n, ν => match ν.vl a, ν.vl b with
    | some a, some b => .br w32 c a b (y.trim R ghost used (p + 1 + m.size) n ν) (m.trim R ghost used (p + 1) n ν)
    | _, _ => .miss
  | .jump j args, p, _, ν => match R.args ν j args with
    | some args => .jump j (if R.more j then args.push (ghost p) else args)
    | none => .miss
  | .done r u, _, _, ν => match ν.vl r, ν.vl u with
    | some r, some u => .done r u
    | _, _ => .miss
  | .call h regs u j args, p, n, ν => match ν.all regs.toList, ν.vl u, R.args ((ν.push (some (.v n 0))).push (some (.v (n + 1) 0))) j args with
    | some regs, some u, some args => .call h regs.toArray u j (if R.more j then args.push (ghost p) else args)
    | _, _, _ => .miss
  | .miss, _, _, _ => .miss

/-- `ghost j p`: what the jump at place `p` of node `j` passes for the parameter that nobody reads. -/
def Graph.trim (R : Reads) (ghost : Nat → Nat → Vl) (G : Graph) : Graph :=
  ⟨G.nodes.mapIdx fun j t => let l := (R.at_ j).toList; t.trim R (ghost j) (R.vars.getD j #[]) 0 (l.count true + if R.more j then 1 else 0) (firstRen l 0).toArray⟩

/-! ## Values -/

/-- What was renamed is worth the same. -/
structure RenIs (ν : Ren) (ρ ρ' : Vals) : Prop where
  size : ν.size = ρ.size
  is : ∀ i x, ν.getD i none = some x → x.ok ρ'.size = true ∧ x.ev ρ' = ρ.getD i 0

section
variable {ν : Ren} {ρ ρ' : Vals}

theorem RenIs.vl (h : RenIs ν ρ ρ') {x y : Vl} (e : ν.vl x = some y) : y.ok ρ'.size = true ∧ y.ev ρ' = x.ev ρ := by
  cases x with
  | k c => cases e; exact ⟨rfl, rfl⟩
  | v i c =>
    simp only [Ren.vl, Option.map_eq_some_iff] at e
    obtain ⟨z, hz, rfl⟩ := e
    obtain ⟨h1, h2⟩ := h.is i z hz
    exact ⟨Vl.ok_plus c h1, by rw [Vl.ev_plus, h2]; rfl⟩

theorem RenIs.all (h : RenIs ν ρ ρ') : ∀ {l l' : List Vl}, ν.all l = some l' → l'.map (·.ev ρ') = l.map (·.ev ρ)
  | [], l', e => by cases e; rfl
  | x :: l, l', e => by
    simp only [Ren.all, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨y, hy, ys, hys, rfl⟩ := e
    simp only [List.map_cons, (h.vl hy).2, h.all (l := l) hys]

/-- A dropped value. -/
theorem RenIs.skip (h : RenIs ν ρ ρ') (z : UInt64) : RenIs (ν.push none) (ρ.push z) ρ' where
  size := by simp [h.size]
  is := by
    intro i x e
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push] at e ⊢
    split at e
    · cases e
    · rename_i hi
      rw [ite_eq_right (by rw [← h.size]; exact hi)]
      simpa [Array.getD_eq_getD_getElem?] using h.is i x (by simpa [Array.getD_eq_getD_getElem?] using e)

theorem RenIs.push (h : RenIs ν ρ ρ') (z : UInt64) {n : Nat} (hn : n = ρ'.size) : RenIs (ν.push (some (.v n 0))) (ρ.push z) (ρ'.push z) where
  size := by simp [h.size]
  is := by
    intro i x e
    subst hn
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push] at e ⊢
    split at e
    · rename_i hi
      cases e
      refine ⟨by simp [Vl.ok], ?_⟩
      rw [Vl.ev_new, ite_eq_left (by rw [← h.size]; exact hi)]; rfl
    · rename_i hi
      obtain ⟨h1, h2⟩ := h.is i x (by simpa [Array.getD_eq_getD_getElem?] using e)
      rw [ite_eq_right (by rw [← h.size]; exact hi)]
      exact ⟨Vl.ok_mono h1 (by simp), by rw [Vl.ev_push h1, h2, Array.getD_eq_getD_getElem?]⟩

theorem pick_map {β γ : Type} (f : β → γ) : ∀ (l : List Bool) (xs : List β), (pick l xs).map f = pick l (xs.map f)
  | [], _ => by simp [pick]
  | _ :: _, [] => by simp [pick]
  | b :: l, x :: xs => by
    simp only [pick, List.map_cons]
    split
    · rw [List.map_cons, pick_map f l xs]
    · exact pick_map f l xs

theorem pick_length {β : Type} : ∀ (l : List Bool) (xs : List β), l.length = xs.length → (pick l xs).length = l.count true
  | [], _, _ => by simp [pick]
  | _ :: _, [], h => by cases h
  | b :: l, x :: xs, h => by
    have := pick_length l xs (by simpa using h)
    cases b <;> simp [pick, this]

theorem first_length : ∀ (l : List Bool) (n : Nat), (firstRen l n).length = l.length
  | [], _ => rfl
  | b :: l, n => by cases b <;> simp [firstRen, first_length l]

theorem firstRen_is : ∀ (l : List Bool) (xs pre : List UInt64) (i : Nat) (x : Vl), l.length = xs.length → (firstRen l pre.length)[i]? = some (some x) →
    ∃ k, x = .v k 0 ∧ (pre ++ pick l xs)[k]? = xs[i]? ∧ i < xs.length
  | [], _, _, _, _, _, h => by simp [firstRen] at h
  | _ :: _, [], _, _, _, e, _ => by cases e
  | true :: l, y :: xs, pre, 0, x, _, h => by
    simp only [firstRen, ↓reduceIte, List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨pre.length, h.symm, by simp [pick], by simp⟩
  | true :: l, y :: xs, pre, i + 1, x, e, h => by
    simp only [firstRen, ↓reduceIte, List.getElem?_cons_succ] at h
    obtain ⟨k, h1, h2, h3⟩ := firstRen_is l xs (pre ++ [y]) i x (by simpa using e) (by simpa using h)
    exact ⟨k, h1, by simpa [pick] using h2, by simpa using h3⟩
  | false :: l, y :: xs, pre, 0, x, _, h => by simp [firstRen] at h
  | false :: l, y :: xs, pre, i + 1, x, e, h => by
    simp only [firstRen, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ] at h
    obtain ⟨k, h1, h2, h3⟩ := firstRen_is l xs pre i x (by simpa using e) h
    exact ⟨k, h1, by simpa [pick] using h2, by simpa using h3⟩

/-- At a node. -/
theorem ren_first {l : List Bool} (h : l.length = ρ.size) {g : List UInt64} (hρ : ρ'.toList = pick l ρ.toList ++ g) : RenIs (firstRen l 0).toArray ρ ρ' where
  size := by simp [first_length, h]
  is := by
    intro i x e
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray] at e ⊢
    have e : (firstRen l 0)[i]? = some (some x) := by
      cases hc : (firstRen l 0)[i]? with
      | none => rw [hc] at e; cases e
      | some y => rw [hc] at e; exact congrArg some e
    obtain ⟨k, rfl, h2, h3⟩ := firstRen_is l ρ.toList [] i x (by simpa using h) (by simpa using e)
    simp only [List.nil_append] at h2
    have hk : (pick l ρ.toList)[k]? = some ρ.toList[i] := by rw [h2]; exact List.getElem?_eq_getElem h3
    have hlt : k < (pick l ρ.toList).length := (List.getElem?_eq_some_iff.mp hk).1
    have hk' : ρ'[k]? = some ρ.toList[i] := by rw [← Array.getElem?_toList, hρ, List.getElem?_append_left hlt]; exact hk
    refine ⟨by simpa [Vl.ok] using (Array.getElem?_eq_some_iff.mp hk').1, ?_⟩
    simp only [Vl.ev, Array.getD_eq_getD_getElem?, hk', Option.getD_some, UInt64.add_zero]
    have : ρ[i]? = some ρ.toList[i] := by rw [← Array.getElem?_toList]; exact List.getElem?_eq_getElem h3
    rw [this]; rfl

end

/-! ## A tree -/

/-- `ρ'` is what is left of the parameters `ρ` of node `j`, and perhaps one more. -/
def Reads.Left (R : Reads) (j : Nat) (ρ ρ' : Vals) : Prop :=
  ρ.size = (R.at_ j).size ∧ ∃ g : List UInt64, ρ'.toList = pick (R.at_ j).toList ρ.toList ++ g ∧ g.length = if R.more j then 1 else 0

/-- The same end, with what is left. -/
inductive Same (R : Reads) : Res → Res → Prop
  | jump {j ρ ρ' m} : R.Left j ρ ρ' → Same R (.jump j ρ m) (.jump j ρ' m)
  | done {r u m} : Same R (.done r u m) (.done r u m)
  | call {h regs u j args args' ρ ρ' m} : (∀ y z, R.Left j (args.map (·.ev ((ρ.push y).push z))) (args'.map (·.ev ((ρ'.push y).push z)))) →
      Same R (.call h regs u j args ρ m) (.call h regs u j args' ρ' m)

section
variable {R : Reads} {ver : Version}

theorem args_is {ν : Ren} {ρ ρ' : Vals} (h : RenIs ν ρ ρ') {j : Nat} {args args' : Array Vl} (e : R.args ν j args = some args') (g : Vl) :
    R.Left j (args.map (·.ev ρ)) ((if R.more j then args'.push g else args').map (·.ev ρ')) := by
  unfold Reads.args at e
  split at e
  · rename_i hs
    rw [Option.map_eq_some_iff] at e
    obtain ⟨l, hl, rfl⟩ := e
    refine ⟨by simpa using hs, if R.more j then [g.ev ρ'] else [], ?_, by split <;> rfl⟩
    split <;> simp [h.all hl, pick_map]
  · cases e

/-- An operation with its operands renamed gives the same. -/
theorem ren_gop {ν : Ren} {ρ ρ' : Vals} (h : RenIs ν ρ ρ') {o o' : GOp} (e : o.ren ν = some o') (m : GuestMem) :
    (o.val = 0 → ∀ q', gop ver ρ' m o' = some q' → q'.1 = ρ' ∧ gop ver ρ m o = some (ρ, q'.2)) ∧
    (o.val ≠ 0 → ∀ q', gop ver ρ' m o' = some q' → ∃ z, q' = (ρ'.push z, m) ∧ gop ver ρ m o = some (ρ.push z, m)) := by
  cases o <;> simp only [GOp.ren, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  case alu =>
    obtain ⟨a, ha, b, hb, rfl⟩ := e
    refine ⟨fun h => by simp [GOp.val] at h, fun _ q' hq => ?_⟩
    simp only [gop, (h.vl ha).2, (h.vl hb).2, Option.map_eq_some_iff] at hq ⊢
    obtain ⟨z, hz, rfl⟩ := hq
    exact ⟨z, rfl, z, hz, rfl⟩
  case endian =>
    obtain ⟨a, ha, rfl⟩ := e
    refine ⟨fun h => by simp [GOp.val] at h, fun _ q' hq => ?_⟩
    simp only [gop, (h.vl ha).2, Option.some.injEq] at hq ⊢
    subst hq
    exact ⟨_, rfl, rfl⟩
  case load =>
    obtain ⟨a, ha, rfl⟩ := e
    refine ⟨fun h => by simp [GOp.val] at h, fun _ q' hq => ?_⟩
    simp only [gop, (h.vl ha).2, Option.map_eq_some_iff] at hq ⊢
    obtain ⟨z, hz, rfl⟩ := hq
    exact ⟨z, rfl, z, hz, rfl⟩
  case store =>
    obtain ⟨a, ha, b, hb, rfl⟩ := e
    refine ⟨fun _ q' hq => ?_, fun h => by simp [GOp.val] at h⟩
    simp only [gop, (h.vl ha).2, (h.vl hb).2, Option.map_eq_some_iff] at hq ⊢
    obtain ⟨z, hz, rfl⟩ := hq
    exact ⟨rfl, z, hz, rfl⟩

theorem mild_gop {o : GOp} (h : o.mild = true) (ρ : Vals) (m : GuestMem) : ∃ z, gop ver ρ m o = some (ρ.push z, m) := by
  cases o with
  | alu w32 imm op a b =>
    obtain ⟨v, hv⟩ := calm_sound h ver w32 imm (a.ev ρ) (b.ev ρ)
    exact ⟨v, by simp only [gop, hv, Option.map_some]⟩
  | endian e a => exact ⟨_, rfl⟩
  | _ => cases h

theorem trim_tree (ghost : Nat → Vl) (used : Array Bool) : ∀ (t : GTree) (p n : Nat) (ν : Ren) (ρ ρ' : Vals) (m : GuestMem) (res' : Res), RenIs ν ρ ρ' → n = ρ'.size →
    gtree ver (t.trim R ghost used p n ν) ρ' m = some res' → ∃ res, gtree ver t ρ m = some res ∧ Same R res res'
  | .op o k, p, n, ν, ρ, ρ', m, res', h, hn, e => by
    unfold GTree.trim at e
    split at e
    · rename_i hv
      split at e
      · rename_i o' ho
        simp only [gtree, Option.bind_eq_some_iff] at e ⊢
        obtain ⟨q', hq, e⟩ := e
        obtain ⟨g1, g2⟩ := (ren_gop h ho m).1 hv q' hq
        rw [g1] at e
        obtain ⟨res, r1, r2⟩ := trim_tree ghost used k _ n ν ρ ρ' _ res' h hn e
        exact ⟨res, ⟨_, g2, r1⟩, r2⟩
      · cases e
    · rename_i hv
      split at e
      · rename_i hm
        rw [Bool.and_eq_true] at hm
        obtain ⟨z, hz⟩ := mild_gop (ver := ver) hm.1 ρ m
        obtain ⟨res, r1, r2⟩ := trim_tree ghost used k _ n _ _ ρ' m res' (h.skip z) hn e
        exact ⟨res, by simp only [gtree, hz, Option.bind_some]; exact r1, r2⟩
      · split at e
        · rename_i o' ho
          simp only [gtree, Option.bind_eq_some_iff] at e ⊢
          obtain ⟨q', hq, e⟩ := e
          obtain ⟨z, rfl, g2⟩ := (ren_gop h ho m).2 hv q' hq
          obtain ⟨res, r1, r2⟩ := trim_tree ghost used k _ (n + 1) _ _ _ m res' (h.push z hn) (by simp [hn]) e
          exact ⟨res, ⟨_, g2, r1⟩, r2⟩
        · cases e
  | .br w32 c a b y k, p, n, ν, ρ, ρ', m, res', h, hn, e => by
    unfold GTree.trim at e
    split at e
    · rename_i a' b' ha hb
      simp only [gtree, (h.vl ha).2, (h.vl hb).2] at e ⊢
      split at e
      · rename_i hj; rw [ite_eq_left hj]; exact trim_tree ghost used y _ n ν ρ ρ' m res' h hn e
      · rename_i hj; rw [ite_eq_right hj]; exact trim_tree ghost used k _ n ν ρ ρ' m res' h hn e
    · cases e
  | .jump j args, p, n, ν, ρ, ρ', m, res', h, hn, e => by
    unfold GTree.trim at e
    split at e
    · rename_i args' ha
      simp only [gtree, Option.some.injEq] at e
      subst e
      exact ⟨_, rfl, .jump (args_is h ha _)⟩
    · cases e
  | .done r u, p, n, ν, ρ, ρ', m, res', h, hn, e => by
    unfold GTree.trim at e
    split at e
    · rename_i r' u' hr hu
      simp only [gtree, (h.vl hr).2, (h.vl hu).2, Option.some.injEq] at e
      subst e
      exact ⟨_, rfl, .done⟩
    · cases e
  | .call x regs u j args, p, n, ν, ρ, ρ', m, res', h, hn, e => by
    unfold GTree.trim at e
    split at e
    · rename_i regs' u' args' hr hu ha
      have er : regs'.toArray.map (·.ev ρ') = regs.map (·.ev ρ) := by
        rw [List.map_toArray, h.all hr, ← Array.toList_map, Array.toArray_toList]
      simp only [gtree, er, (h.vl hu).2, Option.some.injEq] at e
      subst e
      exact ⟨_, rfl, .call fun y z => args_is ((h.push y hn).push z (by simp [hn])) ha _⟩
    · cases e
  | .miss, _, _, _, _, _, _, _, _, _, e => by cases e

/-! ## The graph -/

variable {ghost : Nat → Nat → Vl}

theorem trim_node (G : Graph) {j : Nat} {ρ ρ' : Vals} {m : GuestMem} {res' : Res} (hl : R.Left j ρ ρ') (e : gtree ver ((G.trim R ghost).nodes.getD j .miss) ρ' m = some res') :
    ∃ res, gtree ver (G.nodes.getD j .miss) ρ m = some res ∧ Same R res res' := by
  obtain ⟨hs, g, h1, h2⟩ := hl
  simp only [Graph.trim, Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx] at e ⊢
  cases hj : G.nodes[j]? with
  | none => rw [hj] at e; cases e
  | some t =>
    rw [hj] at e
    refine trim_tree _ _ t _ _ _ ρ _ m res' (ren_first (by simp [hs]) h1) ?_ e
    rw [← Array.length_toList, h1, List.length_append, h2, pick_length _ _ (show (R.at_ j).toList.length = ρ.toList.length by simp [hs])]

theorem trim_seg (G : Graph) : ∀ (f j : Nat) (ρ ρ' : Vals) (m : GuestMem) (res' : Res), R.Left j ρ ρ' → gseg ver (G.trim R ghost) f j ρ' m = some res' →
    ∃ res, gseg ver G f j ρ m = some res ∧ Same R res res'
  | 0, _, _, _, _, _, _, e => by cases e
  | f + 1, j, ρ, ρ', m, res', hs, e => by
    unfold gseg at e ⊢
    cases ht : gtree ver ((G.trim R ghost).nodes.getD j .miss) ρ' m with
    | none => rw [ht] at e; cases e
    | some r' =>
      obtain ⟨r, h1, h2⟩ := trim_node G hs ht
      rw [ht] at e
      rw [h1]
      cases h2 with
      | jump hj => exact trim_seg G f _ _ _ _ res' hj e
      | done => cases e; exact ⟨_, rfl, .done⟩
      | call h => cases e; exact ⟨_, rfl, .call h⟩

theorem trim_run {sys : SyscallHandler} (G : Graph) {f : Nat} {out : Outcome} : ∀ (n j : Nat) (ρ ρ' : Vals) (m : GuestMem) (rd rp : ByteArray), R.Left j ρ ρ' →
    grun ver sys (G.trim R ghost) f n j ρ' m rd rp = some out → grun ver sys G f n j ρ m rd rp = some out
  | 0, _, _, _, _, _, _, _, e => by cases e
  | n + 1, j, ρ, ρ', m, rd, rp, hs, e => by
    unfold grun at e ⊢
    cases ht : gseg ver (G.trim R ghost) f j ρ' m with
    | none => rw [ht] at e; cases e
    | some r' =>
      obtain ⟨r, h1, h2⟩ := trim_seg G f j ρ ρ' m r' hs ht
      rw [ht] at e
      rw [h1]
      cases h2 with
      | jump hj => cases e
      | done => exact e
      | call h =>
        dsimp only at e ⊢
        split at e
        · rename_i hu
          rw [ite_eq_left hu]
          split at e
          · rename_i q hq; exact trim_run G n _ _ _ _ _ _ (h q.regs[0]! q.cu.toUInt64) e
          · cases e
        · cases e

theorem pick_all {α : Type} : ∀ {n : Nat} {l : List α}, l.length = n → pick (List.replicate n true) l = l
  | 0, [], _ => rfl
  | n + 1, x :: l, h => by simp only [List.replicate_succ, pick, ↓reduceIte]; rw [pick_all (by simpa using h)]

/-- **Whatever was left out or passed on, the answers are the graph's.** -/
theorem trim_answers {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {G : Graph} {F : Nat} (h : Answers P sys L G F) (R : Reads) (hR : R.first = startSize L) (ghost : Nat → Nat → Vl) :
    Answers P sys L (G.trim R ghost) F := by
  intro p hp f n hf hcu out hg ho
  exact h hp hf hcu (trim_run (R := R) G n 0 _ _ _ _ _ ⟨by simp [Reads.at_, hR, startVals_size hp], [], by
    simp only [Reads.at_, ↓reduceIte, Array.toList_replicate, List.append_nil]
    rw [pick_all]; rw [Array.length_toList, startVals_size hp, hR], by simp [Reads.more]⟩ hg) ho

theorem trim_answersCut {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {c : HandoverCut} {G : Graph} {F : Nat} (h : AnswersCut P sys L c G F) (R : Reads) (hR : R.first = startSize L) (ghost : Nat → Nat → Vl) :
    AnswersCut P sys L c (G.trim R ghost) F := by
  intro p hp f n hf hcu out hg ho
  exact h hp hf hcu (trim_run (R := R) G n 0 _ _ _ _ _ ⟨by simp [Reads.at_, hR, startVals_size hp], [], by
    simp only [Reads.at_, ↓reduceIte, Array.toList_replicate, List.append_nil]
    rw [pick_all]; rw [Array.length_toList, startVals_size hp, hR], by simp [Reads.more]⟩ hg) ho

end
end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.trim_answers
#trjitt_verify_axioms Trjitt.Decompile.Kind.trim_answersCut
