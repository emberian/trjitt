-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindScribe
import Trjitt.SbpfEncode

/-!
# A place for every instruction

`assemble` puts the code of a graph's nodes (`CTree`) into one text. The code is cut into blocks (`cut`), the blocks get an order (`walk`: whatever it says, every block has its
place once, `whole`) and by that their places (`places`), and then every line is written as bytes, jumps with the offsets that the places give (`write`).

`assembled_placed`: **if the verifier takes the text, the code of every node lies in the program at the node's place.** Nobody has to look.
-/

namespace Trjitt.Decompile.Kind
open Sbpf Sbpf.Encode

/-! ## Blocks -/

/-- Where a jump goes: to another block of the same node, or to a node. -/
inductive Goal where
  | side (l : Nat)
  | node (j : Nat)
  deriving Inhabited

inductive Line where
  /-- An instruction that is written as it is. -/
  | ins (i : Insn)
  /-- A conditional jump, but for its offset. -/
  | jump (i : Insn) (g : Goal)
  /-- To node `j`. -/
  | go (j : Nat)
  deriving Inhabited

inductive End where | go (j : Nat) | exit | miss
  deriving Inhabited, DecidableEq

structure Block where
  lines : List Line
  last : End
  deriving Inhabited

def Line.slots : Line → Nat
  | .ins i => i.slots
  | _ => 1

def slotsOf (l : List Line) : Nat := (l.map Line.slots).sum

/-- The blocks so far, by number, and one of them that gives up. -/
structure Cut where
  blocks : Array Block := #[⟨[], .miss⟩]
  lost : Nat := 0
  /-- Lines since that one was made. -/
  far : Nat := 0
  deriving Inhabited

def Cut.add (s : Cut) (b : Block) : Cut := { s with blocks := s.blocks.push b, far := s.far + b.lines.length + 2 }

/-- Another block that gives up, now and then: jumps do not reach far. -/
def Cut.fresh (s : Cut) : Cut := if s.far < 6000 then s else { blocks := s.blocks.push ⟨[], .miss⟩, lost := s.blocks.size, far := 0 }

/-- Cut a tree: the block that it starts with; the others are added. -/
def cut : CTree → Cut → Block × Cut
  | .ins i k, s => let r := cut k s; (⟨.ins i :: r.1.lines, r.1.last⟩, r.2)
  | .log a b c k, s => let r := cut k s; (⟨.ins a :: .ins b :: .ins c :: r.1.lines, r.1.last⟩, r.2)
  | .call h k, s => let r := cut k s; (⟨.ins (.callSyscall h) :: r.1.lines, r.1.last⟩, r.2)
  | .fork i y n, s =>
    let r := cut n s
    match y with
    | .miss => (⟨.jump i (.side r.2.lost) :: r.1.lines, r.1.last⟩, r.2)
    | .goto j _ _ => (⟨.jump i (.node j) :: r.1.lines, r.1.last⟩, r.2)
    | y => let q := cut y r.2; (⟨.jump i (.side q.2.blocks.size) :: r.1.lines, r.1.last⟩, q.2.add q.1)
  | .goto j _ _, s => (⟨[], .go j⟩, s)
  | .exit, s => (⟨[], .exit⟩, s)
  | .miss, s => (⟨[], .miss⟩, s)

/-- The nodes one after the other: their blocks' numbers. -/
def cutAll : List CTree → Cut → Array Nat → Cut × Array Nat
  | [], s, a => (s, a)
  | .miss :: l, s, a => cutAll l s (a.push s.lost)
  | c :: l, s, a => let r := cut c s.fresh; cutAll l (r.2.add r.1) (a.push r.2.blocks.size)

/-- These lines and this end are the tree's code, its other blocks in `B`. -/
def Cuts (B : Array Block) : CTree → List Line → End → Prop
  | .ins i k, ls, e => ∃ r, ls = .ins i :: r ∧ Cuts B k r e
  | .log a b c k, ls, e => ∃ r, ls = .ins a :: .ins b :: .ins c :: r ∧ Cuts B k r e
  | .call h k, ls, e => ∃ r, ls = .ins (.callSyscall h) :: r ∧ Cuts B k r e
  | .fork i y n, ls, e => ∃ g r, ls = .jump i g :: r ∧ Cuts B n r e ∧ match g with
    | .node j => ∃ a s, y = .goto j a s
    | .side l => ∃ b, B[l]? = some b ∧ Cuts B y b.lines b.last
  | .goto j _ _, ls, e => ls = [] ∧ e = .go j
  | .exit, ls, e => ls = [] ∧ e = .exit
  | .miss, ls, e => ls = [] ∧ e = .miss

/-- `B'` has all of `B`. -/
def More (B B' : Array Block) : Prop := ∀ (l : Nat) (b : Block), B[l]? = some b → B'[l]? = some b

theorem More.push (B : Array Block) (b : Block) : More B (B.push b) := by
  intro l c h
  have hl := (Array.getElem?_eq_some_iff.mp h).1
  rw [Array.getElem?_push, ite_eq_right (by omega)]; exact h

theorem Cuts.more {B B' : Array Block} (h : More B B') : ∀ {c : CTree} {ls : List Line} {e : End}, Cuts B c ls e → Cuts B' c ls e
  | .ins .., _, _, ⟨r, h1, h2⟩ => ⟨r, h1, h2.more h⟩
  | .log .., _, _, ⟨r, h1, h2⟩ => ⟨r, h1, h2.more h⟩
  | .call .., _, _, ⟨r, h1, h2⟩ => ⟨r, h1, h2.more h⟩
  | .fork .., _, _, ⟨.node _, r, h1, h2, h3⟩ => ⟨.node _, r, h1, h2.more h, h3⟩
  | .fork .., _, _, ⟨.side _, r, h1, h2, b, h3, h4⟩ => ⟨.side _, r, h1, h2.more h, b, h _ _ h3, h4.more h⟩
  | .goto .., _, _, h => h
  | .exit, _, _, h => h
  | .miss, _, _, h => h

/-- There is a block that gives up. -/
def Cut.good (s : Cut) : Prop := s.blocks[s.lost]? = some ⟨[], .miss⟩

theorem fresh_good {s : Cut} (h : s.good) : s.fresh.good ∧ More s.blocks s.fresh.blocks := by
  unfold Cut.fresh; split
  · exact ⟨h, fun _ _ h => h⟩
  · exact ⟨by simp [Cut.good], More.push _ _⟩

theorem add_good {s : Cut} (h : s.good) (b : Block) : (s.add b).good ∧ More s.blocks (s.add b).blocks := ⟨More.push _ _ _ _ h, More.push _ _⟩

theorem cut_cuts : ∀ (c : CTree) (s : Cut), s.good → (cut c s).2.good ∧ More s.blocks (cut c s).2.blocks ∧ Cuts (cut c s).2.blocks c (cut c s).1.lines (cut c s).1.last
  | .ins _ k, s, h => let ⟨a, b, c⟩ := cut_cuts k s h; ⟨a, b, _, rfl, c⟩
  | .log _ _ _ k, s, h => let ⟨a, b, c⟩ := cut_cuts k s h; ⟨a, b, _, rfl, c⟩
  | .call _ k, s, h => let ⟨a, b, c⟩ := cut_cuts k s h; ⟨a, b, _, rfl, c⟩
  | .goto .., _, h => ⟨h, fun _ _ h => h, rfl, rfl⟩
  | .exit, _, h => ⟨h, fun _ _ h => h, rfl, rfl⟩
  | .miss, _, h => ⟨h, fun _ _ h => h, rfl, rfl⟩
  | .fork i y n, s, h => by
    obtain ⟨a, b, c⟩ := cut_cuts n s h
    have other : ∀ y, cut (.fork i y n) s = (let q := cut y (cut n s).2; (⟨.jump i (.side q.2.blocks.size) :: (cut n s).1.lines, (cut n s).1.last⟩, q.2.add q.1)) →
        ((cut y (cut n s).2).2.good ∧ More (cut n s).2.blocks (cut y (cut n s).2).2.blocks ∧ Cuts (cut y (cut n s).2).2.blocks y (cut y (cut n s).2).1.lines (cut y (cut n s).2).1.last) →
        (cut (.fork i y n) s).2.good ∧ More s.blocks (cut (.fork i y n) s).2.blocks ∧ Cuts (cut (.fork i y n) s).2.blocks (.fork i y n) (cut (.fork i y n) s).1.lines (cut (.fork i y n) s).1.last := by
      intro y e ⟨a', b', c'⟩
      rw [e]
      obtain ⟨g1, g2⟩ := add_good a' (cut y (cut n s).2).1
      refine ⟨g1, fun l x hx => g2 _ _ (b' _ _ (b _ _ hx)), .side _, _, rfl, c.more fun l x hx => g2 _ _ (b' _ _ hx), (cut y (cut n s).2).1, ?_, c'.more g2⟩
      simp [Cut.add]
    have hy := cut_cuts y (cut n s).2 a
    cases y with
    | miss => exact ⟨a, b, .side _, _, rfl, c, ⟨[], .miss⟩, a, rfl, rfl⟩
    | goto j x t => exact ⟨a, b, .node j, _, rfl, c, x, t, rfl⟩
    | ins => exact other _ rfl hy
    | log => exact other _ rfl hy
    | fork => exact other _ (by rw [cut] <;> simp) hy
    | call => exact other _ rfl hy
    | exit => exact other _ rfl hy

/-- What is known of the blocks of nodes. -/
def Known (B : Array Block) (a : Array Nat) (cs : List CTree) : Prop :=
  a.size = cs.length ∧ ∀ (j : Nat) (c : CTree), cs[j]? = some c → ∃ l b, a[j]? = some l ∧ B[l]? = some b ∧ Cuts B c b.lines b.last

theorem Known.step {B B' : Array Block} {a : Array Nat} {cs : List CTree} (h : Known B a cs) (hB : More B B') {c : CTree} {l : Nat} {b : Block} (hl : B'[l]? = some b)
    (hc : Cuts B' c b.lines b.last) : Known B' (a.push l) (cs ++ [c]) := by
  refine ⟨by simp [h.1], fun j d hj => ?_⟩
  by_cases e : j < cs.length
  · rw [List.getElem?_append_left e] at hj
    obtain ⟨l', b', h1, h2, h3⟩ := h.2 j d hj
    exact ⟨l', b', by rw [Array.getElem?_push, ite_eq_right (by rw [h.1]; omega)]; exact h1, hB _ _ h2, h3.more hB⟩
  · rw [List.getElem?_append_right (by omega)] at hj
    have e' : j = cs.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp only [List.length_cons, List.length_nil] at this; omega
    subst e'
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    exact ⟨l, b, by rw [← h.1]; simp, hl, hc⟩

theorem cutAll_known : ∀ (l : List CTree) (s : Cut) (a : Array Nat) (cs : List CTree), s.good → Known s.blocks a cs → Known (cutAll l s a).1.blocks (cutAll l s a).2 (cs ++ l)
  | [], s, a, cs, _, h => by simpa [cutAll] using h
  | c :: l, s, a, cs, hs, h => by
    have go : Known (cutAll l ((cut c s.fresh).2.add (cut c s.fresh).1) (a.push (cut c s.fresh).2.blocks.size)).1.blocks
        (cutAll l ((cut c s.fresh).2.add (cut c s.fresh).1) (a.push (cut c s.fresh).2.blocks.size)).2 (cs ++ c :: l) := by
      obtain ⟨f1, f2⟩ := fresh_good hs
      obtain ⟨a1, a2, a3⟩ := cut_cuts c _ f1
      obtain ⟨g1, g2⟩ := add_good a1 (cut c s.fresh).1
      have := cutAll_known l _ (a.push (cut c s.fresh).2.blocks.size) (cs ++ [c]) g1
        (h.step (fun _ _ hx => g2 _ _ (a2 _ _ (f2 _ _ hx))) (b := (cut c s.fresh).1) (by simp [Cut.add]) (a3.more g2))
      rwa [List.append_assoc, List.singleton_append] at this
    cases c with
    | miss =>
      have := cutAll_known l s (a.push s.lost) (cs ++ [.miss]) hs (h.step (c := .miss) (b := ⟨[], .miss⟩) (fun _ _ h => h) hs (And.intro rfl rfl))
      rwa [List.append_assoc, List.singleton_append] at this
    | _ => exact go

/-! ## An order -/

/-- `l` too, if it is a block that has no place yet. -/
def also (q : Array Bool × Array Nat) (l : Nat) : Array Bool × Array Nat := if q.1.getD l true then q else (q.1.setIfInBounds l true, q.2.push l)

/-- Every block of `n` once, in the order of `adv` as far as it goes. -/
def whole (n : Nat) (adv : List Nat) : List Nat := ((adv ++ List.range n).foldl also (Array.replicate n false, #[])).2.toList

/-- Those that were seen are those that have a place, once. -/
structure Once (n : Nat) (q : Array Bool × Array Nat) : Prop where
  size : q.1.size = n
  same : ∀ l, l ∈ q.2.toList ↔ l < n ∧ q.1.getD l true = true
  nodup : q.2.toList.Nodup

theorem also_once {n : Nat} {q : Array Bool × Array Nat} (h : Once n q) (l : Nat) :
    Once n (also q l) ∧ (l < n → l ∈ (also q l).2.toList) ∧ (∀ x, x ∈ q.2.toList → x ∈ (also q l).2.toList) ∧ q.2.toList <+: (also q l).2.toList := by
  unfold also
  split
  · rename_i hs; exact ⟨h, fun hl => (h.same l).mpr ⟨hl, hs⟩, fun _ h => h, List.prefix_refl _⟩
  · rename_i hs
    have hl : l < n := by
      rw [← h.size]
      refine Classical.byContradiction fun hc => hs ?_
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hc)]
    refine ⟨⟨by simp [h.size], fun x => ?_, ?_⟩, fun _ => by simp, fun x hx => by simp [hx], by simp⟩
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton, h.same x, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases e : l = x
      · subst e; simp [hl, h.size]
      · simp [e, Ne.symm e]
    · simp only [Array.toList_push]
      rw [List.nodup_append]
      refine ⟨h.nodup, by simp, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb; subst hb
      intro e; subst e; exact hs ((h.same _).mp ha).2

theorem all_once {n : Nat} : ∀ (ls : List Nat) (q : Array Bool × Array Nat), Once n q →
    Once n (ls.foldl also q) ∧ (∀ l ∈ ls, l < n → l ∈ (ls.foldl also q).2.toList) ∧ q.2.toList <+: (ls.foldl also q).2.toList
  | [], _, h => ⟨h, fun _ h => absurd h List.not_mem_nil, List.prefix_refl _⟩
  | l :: ls, q, h => by
    obtain ⟨a, b, -, d⟩ := also_once h l
    obtain ⟨a', b', d'⟩ := all_once ls _ a
    refine ⟨a', fun x hx hn => ?_, d.trans d'⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact d'.subset (b hn)
    · exact b' x hx hn

theorem none_once (n : Nat) : Once n (Array.replicate n false, #[]) :=
  ⟨by simp, fun l => by simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; intro h; simp [h], by simp⟩

theorem whole_spec (n : Nat) (adv : List Nat) : (whole n adv).Nodup ∧ ∀ l, l < n → l ∈ whole n adv := by
  obtain ⟨a, b, -⟩ := all_once (adv ++ List.range n) _ (none_once n)
  exact ⟨a.nodup, fun l hl => b l (by simp [hl]) hl⟩

theorem whole_first {n l : Nat} (hl : l < n) (adv : List Nat) : ∃ r, whole n (l :: adv) = l :: r := by
  obtain ⟨-, -, r, h⟩ := all_once (adv ++ List.range n) _ (also_once (none_once n) l).1
  have : (also (Array.replicate n false, #[]) l).2.toList = [l] := by simp [also, Array.getD_eq_getD_getElem?, hl]
  exact ⟨r, by unfold whole; rw [List.cons_append, List.foldl_cons, ← h, this]; rfl⟩

/-- A good order. A block is followed by the node that it ends with, if that has no place yet; the other sides come later, the last one first. `due`: a block that gives
up and has no place yet, and where it was needed first: it must not be too far away. Nobody relies on this. -/
def walk (B : Array Block) (a : Array Nat) : Nat → Nat → Array Bool → List Nat → Option (Nat × Nat) → Option Nat → Array Nat → Array Nat
  | 0, _, _, _, _, _, out => out
  | f + 1, p, seen, todo, due, now, out =>
    let old (l : Nat) : Bool := seen.getD l true
    match now with
    | some l =>
      if old l then walk B a f p seen todo due none out else
      match due with
      | some (d, q) => if p > q + 16000 && !old d then walk B a f (p + 2) (seen.setIfInBounds d true) todo none now (out.push d) else place f p seen todo due l out
      | none => place f p seen todo due l out
    | none => match todo with
      | [] => out
      | l :: todo => walk B a f p seen todo due (some l) out
where
  place (f p : Nat) (seen : Array Bool) (todo : List Nat) (due : Option (Nat × Nat)) (l : Nat) (out : Array Nat) : Array Nat :=
    let b := B.getD l default
    let (todo, due) := b.lines.foldl (init := (todo, due)) fun (todo, due) x => match x with
      | .jump _ (.side s) => match B[s]? with
        | some ⟨[], .miss⟩ => if seen.getD s true then (todo, due) else match due with
          | some (d, _) => if d = s then (todo, due) else (s :: todo, due)
          | none => (s :: todo, some (s, p))
        | _ => (s :: todo, due)
      | .jump _ (.node j) => (a.getD j 0 :: todo, due)
      | _ => (todo, due)
    let due := match due with | some (d, q) => if d = l then none else some (d, q) | none => none
    walk B a f (p + slotsOf b.lines + 2) (seen.setIfInBounds l true) todo due (match b.last with | .go j => a[j]? | _ => none) (out.push l)

/-! ## Places -/

/-- The end of a block. A jump to the block behind is left out, if the block has any instruction. -/
def End.lines (a : Array Nat) (ls : List Line) (next : Option Nat) : End → List Line
  | .go j => if !ls.isEmpty && next.isSome && a[j]? == next then [] else [.go j]
  | .exit => [.ins .exit]
  | .miss => [.ins (.alu64Imm .mov 0 0), .ins .exit]

/-- All lines of block `l`. -/
def linesOf (B : Array Block) (a : Array Nat) (l : Nat) (next : Option Nat) : List Line :=
  let b := B.getD l default
  b.lines ++ b.last.lines a b.lines next

def flat (B : Array Block) (a : Array Nat) : List Nat → List Line
  | [] => []
  | l :: r => linesOf B a l r.head? ++ flat B a r

/-- `flat`, behind `acc`. -/
def flatOnto (B : Array Block) (a : Array Nat) : List Nat → Array Line → Array Line
  | [], acc => acc
  | l :: r, acc => flatOnto B a r (acc ++ linesOf B a l r.head?)

theorem flatOnto_eq (B : Array Block) (a : Array Nat) : ∀ (o : List Nat) (acc : Array Line), (flatOnto B a o acc).toList = acc.toList ++ flat B a o
  | [], acc => by simp [flatOnto, flat]
  | l :: r, acc => by rw [flatOnto, flatOnto_eq B a r]; simp [flat]

/-- Where the blocks start, the first at `p`. -/
def places (B : Array Block) (a : Array Nat) : List Nat → Nat → Array Nat → Array Nat
  | [], _, ps => ps
  | l :: r, p, ps => places B a r (p + slotsOf (linesOf B a l r.head?)) (ps.setIfInBounds l p)

theorem places_size (B : Array Block) (a : Array Nat) : ∀ (o : List Nat) (p : Nat) (ps : Array Nat), (places B a o p ps).size = ps.size
  | [], _, _ => rfl
  | l :: r, p, ps => by rw [places, places_size B a r]; simp

theorem places_other (B : Array Block) (a : Array Nat) : ∀ (o : List Nat) (p : Nat) (ps : Array Nat) (l : Nat), l ∉ o → (places B a o p ps).getD l 0 = ps.getD l 0
  | [], _, _, _, _ => rfl
  | x :: r, p, ps, l, h => by
    rw [List.mem_cons, not_or] at h
    rw [places, places_other B a r _ _ l h.2]
    simp [Array.getD_eq_getD_getElem?, Ne.symm h.1]

theorem slotsOf_append (x y : List Line) : slotsOf (x ++ y) = slotsOf x + slotsOf y := by simp [slotsOf]

/-- The lines of a block start at its place. -/
theorem places_at (B : Array Block) (a : Array Nat) : ∀ (x : List Nat) (l : Nat) (r : List Nat) (p : Nat) (ps : Array Nat), (x ++ l :: r).Nodup → l < ps.size →
      ∃ pre, flat B a (x ++ l :: r) = pre ++ flat B a (l :: r) ∧ (places B a (x ++ l :: r) p ps).getD l 0 = p + slotsOf pre
  | [], l, r, p, ps, hn, hl => by
    rw [List.nil_append] at hn ⊢
    have h := places_other B a r (p + slotsOf (linesOf B a l r.head?)) (ps.setIfInBounds l p) l (List.nodup_cons.mp hn).1
    have e : (places B a (l :: r) p ps).getD l 0 = p := by rw [places, h]; simp [Array.getD_eq_getD_getElem?, hl]
    exact ⟨[], rfl, by rw [e]; rfl⟩
  | y :: x, l, r, p, ps, hn, hl => by
    rw [List.cons_append] at hn
    obtain ⟨pre, h1, h2⟩ := places_at B a x l r (p + slotsOf (linesOf B a y (x ++ l :: r).head?)) (ps.setIfInBounds y p) (List.nodup_cons.mp hn).2 (by simpa using hl)
    have h2 : (places B a (y :: x ++ l :: r) p ps).getD l 0 = p + slotsOf (linesOf B a y (x ++ l :: r).head? ++ pre) := by
      rw [slotsOf_append, ← Nat.add_assoc, ← h2]; rfl
    have h1 : flat B a (y :: x ++ l :: r) = linesOf B a y (x ++ l :: r).head? ++ pre ++ flat B a (l :: r) := by
      rw [List.cons_append, flat, h1, List.append_assoc]
    exact ⟨_, h1, h2⟩

/-! ## Bytes -/

def Insn.toward (i : Insn) (o : Int16) : Insn := match i with
  | .jcc64Imm c d _ v => .jcc64Imm c d o v
  | .jcc64Reg c d s _ => .jcc64Reg c d s o
  | .jcc32Imm c d _ v => .jcc32Imm c d o v
  | .jcc32Reg c d s _ => .jcc32Reg c d s o
  | .ja _ => .ja o
  | i => i

/-- The offset of a jump from `p` to `q`, if it is not too far. -/
def hop (p q : Nat) : Option Int16 :=
  let d : Int := (q : Int) - p - 1
  if -32768 ≤ d ∧ d ≤ 32767 then some (Int16.ofInt d) else none

theorem hop_lands {p q : Nat} {o : Int16} (h : hop p q = some o) : jumpTargetPc p o = q := by
  unfold hop at h
  dsimp only at h
  split at h
  · rename_i hd
    cases h
    unfold jumpTargetPc
    rw [Int16.toInt_ofInt_of_le (by simpa using hd.1) (by omega)]
    omega
  · cases h

/-- Where a jump goes. `at_`: the places of the nodes, `ps`: of the blocks. -/
def Goal.place (at_ ps : Array Nat) : Goal → Nat
  | .side l => ps.getD l 0
  | .node j => at_.getD j 0

/-- The instruction for a line at `p`. -/
def Line.insn (at_ ps : Array Nat) (p : Nat) : Line → Option Insn
  | .ins i => some i
  | .jump i g => (hop p (g.place at_ ps)).map (Insn.toward i)
  | .go j => (hop p (at_.getD j 0)).map .ja

/-- **The text**: the lines from slot `p` on, behind `b`. -/
def write (ver : Version) (at_ ps : Array Nat) : List Line → Nat → ByteArray → Except String ByteArray
  | [], _, b => .ok b
  | x :: r, p, b => match x.insn at_ ps p with
    | some i => write ver at_ ps r (p + x.slots) (pushInsn ver b i)
    | none => .error "a long jump"

/-- A line that can be written. -/
def Line.fits (ver : Version) : Line → Prop
  | .ins i => writable ver i = true
  | .jump i _ => writable ver i = true ∧ (jumpLike i i).isSome = true
  | .go _ => True

theorem jumpLike_toward {i : Insn} (h : (jumpLike i i).isSome = true) (o : Int16) : jumpLike i (Insn.toward i o) = some o ∧ (Insn.toward i o).slots = 1 := by
  cases i <;> simp_all [jumpLike, Insn.toward, Insn.slots]

theorem insn_fits {ver : Version} {at_ ps : Array Nat} {p : Nat} {x : Line} {i : Insn} (hf : x.fits ver) (h : x.insn at_ ps p = some i) : writable ver i = true ∧ i.slots = x.slots := by
  cases x with
  | ins j => cases h; exact ⟨hf, rfl⟩
  | jump j g =>
    rw [Line.insn, Option.map_eq_some_iff] at h
    obtain ⟨o, -, rfl⟩ := h
    refine ⟨?_, (jumpLike_toward hf.2 o).2⟩
    rw [← hf.1]; cases j <;> rfl
  | go j =>
    rw [Line.insn, Option.map_eq_some_iff] at h
    obtain ⟨o, -, rfl⟩ := h
    exact ⟨rfl, rfl⟩

theorem write_begins {ver : Version} {at_ ps : Array Nat} : ∀ (ls : List Line) (p : Nat) (b t : ByteArray), write ver at_ ps ls p b = .ok t → Begins b t
  | [], _, _, _, h => by cases h; exact .rfl
  | x :: r, p, b, t, h => by
    unfold write at h
    split at h
    · exact (insn_begins ..).trans (write_begins r _ _ _ h)
    · cases h

/-! ## What the verifier makes of it -/

/-- What was read stays. -/
theorem loop_keeps {ver : Version} {t : ByteArray} {n : Nat} {perm : Bool} : ∀ (k p : Nat) (a r : Array (Option Insn)), n - p ≤ k → verifyDecodeLoopWithMode ver t n p a perm = .ok r →
    ∀ q, q < p → r[q]! = a[q]!
  | k, p, a, r, hk, h, q, hq => by
    unfold verifyDecodeLoopWithMode at h
    split at h
    · rename_i hp
      split at h
      · cases h
      rename_i i _
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      have := i.slots_pos
      match k with
      | 0 => omega
      | k + 1 =>
        rw [loop_keeps k _ _ _ (by omega) h q (by omega)]
        simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, show ¬ p = q by omega]
    · cases h; rfl

/-- Where the verifier takes the text, it reads the lines. -/
theorem loop_reads {ver : Version} {at_ ps : Array Nat} {t : ByteArray} {perm : Bool} {res : Array (Option Insn)} :
    ∀ (ls : List Line) (p : Nat) (b : ByteArray) (ins : Array (Option Insn)), (∀ x ∈ ls, x.fits ver) → b.size = p * 8 → write ver at_ ps ls p b = .ok t → ins.size = t.size / 8 →
      verifyDecodeLoopWithMode ver t (t.size / 8) p ins perm = .ok res →
      ∀ u x v, ls = u ++ x :: v → ∃ i, x.insn at_ ps (p + slotsOf u) = some i ∧ p + slotsOf u < t.size / 8 ∧ res[p + slotsOf u]! = some i
  | [], _, _, _, _, _, _, _, _, u, x, v, e => by simp at e
  | y :: r, p, b, ins, hf, hb, hw, hn, h, u, x, v, e => by
    unfold write at hw
    split at hw
    · rename_i i hi
      obtain ⟨f1, f2⟩ := insn_fits (hf y List.mem_cons_self) hi
      have hB := write_begins _ _ _ _ hw
      have hs := pushInsn_size ver b i
      have hpos := i.slots_pos
      have hlt : p < t.size / 8 := by have := hB.1; omega
      unfold verifyDecodeLoopWithMode at h
      rw [dite_eq_left hlt, decode_pushed f1 hb hB] at h
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      rw [f2] at h
      cases u with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        refine ⟨i, by simpa [slotsOf] using hi, by simpa [slotsOf] using hlt, ?_⟩
        have := loop_keeps _ _ _ _ (Nat.le_refl _) h p (by omega)
        simp only [slotsOf, List.map_nil, List.sum_nil, Nat.add_zero]
        rw [this]
        simp [hn, hlt]
      | cons z u =>
        obtain ⟨rfl, e'⟩ := List.cons.inj e
        have := loop_reads r (p + y.slots) _ _ (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (by rw [hs, hb, f2]; omega) hw (by simpa using hn) h u x v e'
        simpa [slotsOf, Nat.add_assoc] using this
    · cases hw

/-! ## All of it -/

/-- **The code of a graph's nodes in one text**, and where the nodes are. -/
def assemble (ver : Version) (codes : Array CTree) : Except String (ByteArray × Array Nat) :=
  let r := cutAll codes.toList {} #[]
  let B := r.1.blocks
  let a := r.2
  let n := B.size
  let first := a.getD 0 0
  let o := whole n (first :: (walk B a 10000000 0 (Array.replicate n false) [] none (some first) #[]).toList)
  let ps := places B a o 0 (Array.replicate n 0)
  let at_ := a.map (ps.getD · 0)
  let ls := (flatOnto B a o #[]).toList
  match write ver at_ ps ls 0 (.emptyWithCapacity (8 * slotsOf ls)) with
  | .error e => .error e
  | .ok t => .ok (t, at_)

/-- All instructions of the code are such as the version has. -/
def CTree.fits (ver : Version) : CTree → Prop
  | .ins i k => writable ver i = true ∧ k.fits ver
  | .log a b c k => ((writable ver a = true ∧ a.slots = 1) ∧ (writable ver b = true ∧ b.slots = 1) ∧ writable ver c = true ∧ c.slots = 1) ∧ k.fits ver
  | .fork i y n => (writable ver i = true ∧ (jumpLike i i).isSome = true) ∧ y.fits ver ∧ n.fits ver
  | .call _ k => k.fits ver
  | _ => True

def Block.fits (ver : Version) (b : Block) : Prop := ∀ x ∈ b.lines, x.fits ver

theorem push_fits {ver : Version} {B : Array Block} {b : Block} (h : ∀ b ∈ B, b.fits ver) (hb : b.fits ver) : ∀ x ∈ B.push b, x.fits ver := by
  intro x hx; rcases Array.mem_push.mp hx with hx | rfl
  · exact h x hx
  · exact hb

theorem none_fits {ver : Version} : (⟨[], .miss⟩ : Block).fits ver := fun _ h => absurd h List.not_mem_nil

theorem cons_fits {ver : Version} {x : Line} {ls : List Line} {e e' : End} (hx : x.fits ver) (h : (⟨ls, e⟩ : Block).fits ver) : (⟨x :: ls, e'⟩ : Block).fits ver := by
  intro y hy; rcases List.mem_cons.mp hy with rfl | hy
  · exact hx
  · exact h y hy

theorem cut_fits {ver : Version} : ∀ (c : CTree) (s : Cut), c.fits ver → (∀ b ∈ s.blocks, b.fits ver) → (cut c s).1.fits ver ∧ ∀ b ∈ (cut c s).2.blocks, b.fits ver
  | .ins _ k, s, hc, h => let ⟨a, b⟩ := cut_fits k s hc.2 h; ⟨cons_fits hc.1 a, b⟩
  | .log _ _ _ k, s, hc, h => let ⟨a, b⟩ := cut_fits k s hc.2 h; ⟨cons_fits hc.1.1.1 (e := .exit) (cons_fits hc.1.2.1.1 (e := .exit) (cons_fits (e' := .exit) hc.1.2.2.1 a)), b⟩
  | .call _ k, s, hc, h => let ⟨a, b⟩ := cut_fits k s hc h; ⟨cons_fits (x := .ins (.callSyscall _)) rfl a, b⟩
  | .goto .., _, _, h => ⟨none_fits, h⟩
  | .exit, _, _, h => ⟨none_fits, h⟩
  | .miss, _, _, h => ⟨none_fits, h⟩
  | .fork i y n, s, hc, h => by
    obtain ⟨a, b⟩ := cut_fits n s hc.2.2 h
    have hy := cut_fits y (cut n s).2 hc.2.1 b
    have hi : ∀ g, (Line.jump i g).fits ver := fun _ => hc.1
    cases y with
    | miss => exact ⟨cons_fits (hi _) a, b⟩
    | goto => exact ⟨cons_fits (hi _) a, b⟩
    | fork =>
      rw [cut]
      · exact ⟨cons_fits (hi _) a, push_fits hy.2 hy.1⟩
      all_goals simp
    | _ => exact ⟨cons_fits (hi _) a, push_fits hy.2 hy.1⟩

theorem cutAll_fits {ver : Version} : ∀ (l : List CTree) (s : Cut) (a : Array Nat), (∀ c ∈ l, c.fits ver) → (∀ b ∈ s.blocks, b.fits ver) → ∀ b ∈ (cutAll l s a).1.blocks, b.fits ver
  | [], _, _, _, h => h
  | c :: l, s, a, hc, h => by
    have go : ∀ b ∈ (cutAll l ((cut c s.fresh).2.add (cut c s.fresh).1) (a.push (cut c s.fresh).2.blocks.size)).1.blocks, b.fits ver := by
      have hf : ∀ b ∈ s.fresh.blocks, b.fits ver := by
        unfold Cut.fresh; split
        · exact h
        · exact push_fits h none_fits
      obtain ⟨a1, a2⟩ := cut_fits c _ (hc c List.mem_cons_self) hf
      exact cutAll_fits l _ _ (fun c h => hc c (List.mem_cons_of_mem _ h)) (push_fits a2 a1)
    cases c with
    | miss => exact cutAll_fits l _ _ (fun c h => hc c (List.mem_cons_of_mem _ h)) h
    | _ => exact go

theorem flat_fits {ver : Version} {B : Array Block} {a : Array Nat} (h : ∀ b ∈ B, b.fits ver) : ∀ (o : List Nat), ∀ x ∈ flat B a o, x.fits ver
  | [], _, h => absurd h List.not_mem_nil
  | l :: r, x, hx => by
    rcases List.mem_append.mp hx with hx | hx
    · unfold linesOf at hx
      rcases List.mem_append.mp hx with hx | hx
      · by_cases e : l < B.size
        · refine h B[l] (Array.getElem_mem e) x ?_
          simpa [Array.getD_eq_getD_getElem?, e] using hx
        · have : B[l]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt e)
          rw [Array.getD_eq_getD_getElem?, this] at hx
          exact absurd hx List.not_mem_nil
      · cases he : (B.getD l default).last <;> rw [he] at hx <;> simp only [End.lines] at hx
        · split at hx
          · cases hx
          · rw [List.mem_singleton] at hx; subst hx; trivial
        · rw [List.mem_singleton] at hx; subst hx; rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> rfl
    · exact flat_fits h r x hx

section
variable {Q : VerifiedProgram} {B : Array Block} {a at_ ps : Array Nat}

/-- These lines lie in the program from slot `p` on. -/
def Lie (Q : VerifiedProgram) (at_ ps : Array Nat) (p : Nat) (ls : List Line) : Prop :=
  ∀ u x v, ls = u ++ x :: v → ∃ i, x.insn at_ ps (p + slotsOf u) = some i ∧ lies Q (p + slotsOf u) i = true

theorem Lie.head {p : Nat} {x : Line} {r : List Line} (h : Lie Q at_ ps p (x :: r)) : ∃ i, x.insn at_ ps p = some i ∧ lies Q p i = true := h [] x r rfl
theorem Lie.tail {p : Nat} {x : Line} {r : List Line} (h : Lie Q at_ ps p (x :: r)) : Lie Q at_ ps (p + x.slots) r := by
  intro u y v e
  have := h (x :: u) y v (by rw [e]; rfl)
  simpa [slotsOf, Nat.add_assoc] using this

theorem Lie.part {p : Nat} : ∀ {u l v : List Line}, Lie Q at_ ps p (u ++ l ++ v) → Lie Q at_ ps (p + slotsOf u) l := by
  intro u l v h w x r e
  have := h (u ++ w) x (r ++ v) (by rw [e]; simp)
  rwa [slotsOf_append, ← Nat.add_assoc] at this

/-- What lies behind a block's lines `ls` from `p` on: its end, or it is left out and the next node is there. -/
def Closes (at_ : Array Nat) (p : Nat) (mv : Bool) (ls tail : List Line) : End → Prop
  | .go j => tail = [.go j] ∨ (mv = true ∨ ls ≠ []) ∧ p + slotsOf ls = at_.getD j 0
  | .exit => tail = [.ins .exit]
  | .miss => tail = [.ins (.alu64Imm .mov 0 0), .ins .exit]

theorem Closes.tail {p : Nat} {mv : Bool} {x : Line} {ls tail : List Line} {e : End} (h : Closes at_ p mv (x :: ls) tail e) : Closes at_ (p + x.slots) true ls tail e := by
  cases e with
  | go j => rcases h with h | h
            · exact .inl h
            · exact .inr ⟨.inl rfl, by rw [← h.2]; simp [slotsOf, Nat.add_assoc]⟩
  | exit => exact h
  | miss => exact h

/-- **The code of a tree lies where its block lies.** -/
theorem placed_of (hB : ∀ (l : Nat) (b : Block), B[l]? = some b → ∃ tail, Lie Q at_ ps (ps.getD l 0) (b.lines ++ tail) ∧ Closes at_ (ps.getD l 0) false b.lines tail b.last) {ver : Version} :
    ∀ (c : CTree) (ls : List Line) (e : End) (p : Nat) (mv : Bool) (tail : List Line), c.fits ver → Cuts B c ls e → Lie Q at_ ps p (ls ++ tail) → Closes at_ p mv ls tail e →
      placed Q at_ c mv p = true
  | .ins i k, _, e, p, mv, tail, hf, ⟨r, rfl, hc⟩, hl, he => by
    obtain ⟨_, h1, h2⟩ := hl.head
    cases h1
    simp only [placed, Bool.and_eq_true]
    exact ⟨h2, placed_of hB k r e _ _ tail hf.2 hc hl.tail he.tail⟩
  | .call h k, _, e, p, mv, tail, hf, ⟨r, rfl, hc⟩, hl, he => by
    obtain ⟨_, h1, h2⟩ := hl.head
    cases h1
    simp only [placed, Bool.and_eq_true]
    exact ⟨h2, placed_of hB k r e _ _ tail hf hc hl.tail he.tail⟩
  | .log a b c k, _, e, p, mv, tail, hf, ⟨r, rfl, hc⟩, hl, he => by
    obtain ⟨⟨⟨-, sa⟩, ⟨-, sb⟩, -, sc⟩, hk⟩ := hf
    have l2 := hl.tail; have l3 := l2.tail
    obtain ⟨_, h1, h2⟩ := hl.head
    obtain ⟨_, h3, h4⟩ := l2.head
    obtain ⟨_, h5, h6⟩ := l3.head
    cases h1; cases h3; cases h5
    have := placed_of hB k r e _ _ tail hk hc l3.tail he.tail.tail.tail
    simp only [Line.slots, sa, sb, sc] at h4 h6 this
    simp only [placed, Bool.and_eq_true]
    exact ⟨⟨⟨h2, h4⟩, h6⟩, this⟩
  | .fork i y n, _, e, p, mv, tail, hf, ⟨g, r, rfl, hc, hg⟩, hl, he => by
    obtain ⟨j, h1, h2⟩ := hl.head
    rw [Line.insn, Option.map_eq_some_iff] at h1
    obtain ⟨o, ho, rfl⟩ := h1
    obtain ⟨l1, l2⟩ := lies_ok h2
    simp only [placed, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨l1, ?_⟩
    rw [l2, Option.bind_some, (jumpLike_toward hf.1.2 o).1]
    dsimp only
    rw [Bool.and_eq_true, hop_lands ho]
    refine ⟨?_, placed_of hB n r e _ _ tail hf.2.2 hc hl.tail he.tail⟩
    cases g with
    | node j => obtain ⟨_, _, rfl⟩ := hg; simp [placed, Goal.place]
    | side l =>
      obtain ⟨b, h3, h4⟩ := hg
      obtain ⟨t, h5, h6⟩ := hB l b h3
      refine placed_of hB y b.lines b.last _ true t hf.2.1 h4 h5 ?_
      cases hl : b.last with
      | go j => rw [hl] at h6; rcases h6 with h6 | h6
                · exact .inl h6
                · exact .inr ⟨.inl rfl, h6.2⟩
      | exit => rw [hl] at h6; exact h6
      | miss => rw [hl] at h6; exact h6
  | .goto j _ _, _, _, p, mv, tail, _, ⟨rfl, rfl⟩, hl, he => by
    simp only [placed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    rcases he with rfl | ⟨h1, h2⟩
    · right
      obtain ⟨_, h1, h2⟩ := hl.head
      rw [Line.insn, Option.map_eq_some_iff] at h1
      obtain ⟨o, ho, rfl⟩ := h1
      obtain ⟨l1, l2⟩ := lies_ok h2
      unfold leads
      rw [ite_eq_left l1, l2]
      exact congrArg some (hop_lands ho)
    · left
      exact ⟨by simpa using h1, by simpa [slotsOf] using h2⟩
  | .exit, _, _, p, mv, tail, _, ⟨rfl, rfl⟩, hl, he => by
    cases he
    obtain ⟨_, h1, h2⟩ := hl.head
    cases h1; exact h2
  | .miss, _, _, p, mv, tail, _, ⟨rfl, rfl⟩, hl, he => by
    cases he
    obtain ⟨_, h1, h2⟩ := hl.head
    obtain ⟨_, h3, h4⟩ := hl.tail.head
    cases h1; cases h3
    obtain ⟨l1, l2⟩ := lies_ok h2
    obtain ⟨l3, l4⟩ := lies_ok h4
    simp only [Line.slots, Insn.slots] at l3 l4
    simp [placed, missAt, l2, l3, l4]

end

theorem link_fits {ver : Version} {Y : Lay} {E : Array QSt} : ∀ c : CTree, (c.link ver Y E).fits ver
  | .ins i k => by
    unfold CTree.link; split
    · rename_i h; exact ⟨h, link_fits k⟩
    · trivial
  | .log a b c k => by
    unfold CTree.link; split
    · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨⟨h.1.1, h.1.2, h.2⟩, link_fits k⟩
    · trivial
  | .fork i y n => by
    unfold CTree.link; split
    · rename_i h; exact ⟨by simpa using h, link_fits y, link_fits n⟩
    · trivial
  | .call _ k => link_fits k
  | .goto .. => by
    unfold CTree.link; split
    · split <;> trivial
    · trivial
  | .exit => trivial
  | .miss => trivial

/-- **The verifier's program is the code**: where it takes the text, the code of every node lies at the node's place, and the program starts with the first node. -/
theorem assembled_placed {ver : Version} {codes : Array CTree} (hf : ∀ c ∈ codes, c.fits ver) {t : ByteArray} {at_ : Array Nat} (h : assemble ver codes = .ok (t, at_)) {cfg : AgaveConfig}
    {Q : VerifiedProgram} (hQ : verifyProgramWithConfig ver t 0 cfg = .ok Q) :
    at_.size = codes.size ∧ Q.entryPc = at_.getD 0 0 ∧ ∀ (j : Nat) (c : CTree), codes[j]? = some c → placed Q at_ c false (at_.getD j 0) = true := by
  obtain ⟨-, -, hE, hN, hL⟩ := verified_reads hQ
  unfold assemble at h
  dsimp only at h
  have hK := cutAll_known codes.toList {} #[] [] rfl ⟨rfl, fun j c h => by simp at h⟩
  have hF := cutAll_fits (ver := ver) codes.toList {} #[] (fun c h => hf c (by simpa using h)) (by intro b hb; have hb : b ∈ (#[⟨[], .miss⟩] : Array Block) := hb; simp at hb; subst hb; exact none_fits)
  rw [List.nil_append] at hK
  generalize cutAll codes.toList {} #[] = r at h hK hF
  obtain ⟨⟨B, lost, far⟩, a⟩ := r
  dsimp only at h hK hF
  obtain ⟨hs, hK⟩ := hK
  generalize hadv : (walk B a 10000000 0 (Array.replicate B.size false) [] none (some (a.getD 0 0)) #[]).toList = adv at h
  generalize ho : whole B.size (a.getD 0 0 :: adv) = o at h
  generalize hps : places B a o 0 (Array.replicate B.size 0) = ps at h
  rw [flatOnto_eq, List.nil_append] at h
  split at h
  · cases h
  rename_i t' hw
  injection h with h
  injection h with h1 h2
  subst h1
  obtain ⟨o1, o2⟩ := whole_spec B.size (a.getD 0 0 :: adv)
  rw [ho] at o1 o2
  have hat : ∀ (j l : Nat), a[j]? = some l → at_.getD j 0 = ps.getD l 0 := by
    intro j l hj
    rw [← h2, Array.getD_eq_getD_getElem?, Array.getElem?_map, hj]; rfl
  -- every line lies in the program
  have all : Lie Q at_ ps 0 (flat B a o) := by
    intro u x v e
    rw [h2] at hw
    obtain ⟨i, i1, i2, i3⟩ := loop_reads (flat B a o) 0 _ _ (flat_fits hF o) (by rfl) hw (by simp) hL u x v e
    exact ⟨i, i1, by unfold lies; rw [hN, i3, decide_eq_true i2]; simp⟩
  have hB : ∀ (l : Nat) (b : Block), B[l]? = some b → ∃ tail, Lie Q at_ ps (ps.getD l 0) (b.lines ++ tail) ∧ Closes at_ (ps.getD l 0) false b.lines tail b.last := by
    intro l b hb
    have hl := (Array.getElem?_eq_some_iff.mp hb).1
    obtain ⟨x, y, hxy⟩ := List.append_of_mem (o2 l hl)
    obtain ⟨pre, p1, p2⟩ := places_at B a x l y 0 (Array.replicate B.size 0) (hxy ▸ o1) (by simpa using hl)
    rw [← hxy, hps, Nat.zero_add] at p2
    rw [← hxy] at p1
    have hd : B.getD l default = b := by rw [Array.getD_eq_getD_getElem?, hb]; rfl
    have hlo : linesOf B a l y.head? = b.lines ++ b.last.lines a b.lines y.head? := by unfold linesOf; rw [hd]
    refine ⟨b.last.lines a b.lines y.head?, ?_, ?_⟩
    · rw [p1, flat, ← List.append_assoc] at all
      have := all.part
      rwa [Nat.zero_add, ← p2, hlo] at this
    · cases hlast : b.last with
      | exit => rfl
      | miss => rfl
      | go j =>
        by_cases hc : (!b.lines.isEmpty && y.head?.isSome && a[j]? == y.head?) = true
        · right
          have hc' := hc
          rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at hc'
          obtain ⟨⟨c1, c2⟩, c3⟩ := hc'
          refine ⟨.inr (by intro e; rw [e] at c1; cases c1), ?_⟩
          cases y with
          | nil => cases c2
          | cons m y =>
            rw [hat j m c3]
            have hm : m < B.size := by
              have : m ∈ whole B.size (a.getD 0 0 :: adv) := by rw [ho, hxy]; simp
              exact ((all_once _ _ (none_once B.size)).1.same m).mp this |>.1
            obtain ⟨pre', q1, q2⟩ := places_at B a (x ++ [l]) m y 0 (Array.replicate B.size 0) (by simpa using hxy ▸ o1) (by simpa using hm)
            have e : x ++ [l] ++ m :: y = o := by rw [hxy]; simp
            rw [e, hps, Nat.zero_add] at q2
            rw [e, p1, flat, ← List.append_assoc] at q1
            have q1 := List.append_cancel_right q1
            rw [q2, ← q1, slotsOf_append, ← p2, hlo, hlast]
            rw [show End.lines a b.lines (m :: y).head? (.go j) = [] from ite_eq_left hc, List.append_nil]
        · left; exact ite_eq_right hc
  refine ⟨by rw [← h2]; simpa using hs, ?_, fun j c hj => ?_⟩
  · rw [hE]
    by_cases h0 : 0 < a.size
    · have ha : a[0]? = some (a.getD 0 0) := by simp [Array.getD_eq_getD_getElem?, h0]
      rw [hat 0 _ ha]
      have hc : ∃ c, codes.toList[0]? = some c := ⟨codes.toList[0]'(by rw [← hs]; exact h0), List.getElem?_eq_getElem _⟩
      obtain ⟨c, hc⟩ := hc
      obtain ⟨l, b, k1, k2, -⟩ := hK 0 c hc
      rw [ha] at k1; cases k1
      have hl := (Array.getElem?_eq_some_iff.mp k2).1
      obtain ⟨r, hr⟩ := whole_first hl adv
      rw [ho] at hr
      rw [← hps, hr, places, places_other]
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, ite_eq_left rfl, ite_eq_left (by simpa using hl)]; rfl
      · rw [hr] at o1; exact (List.nodup_cons.mp o1).1
    · rw [← h2]; simp [Array.getD_eq_getD_getElem?, Nat.eq_zero_of_not_pos h0]
  · obtain ⟨l, b, k1, k2, k3⟩ := hK j c (by simpa using hj)
    rw [hat j l k1]
    obtain ⟨tail, t1, t2⟩ := hB l b k2
    exact placed_of hB c _ _ _ _ tail (hf c (Array.mem_of_getElem? hj)) k3 t1 t2

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.assembled_placed
