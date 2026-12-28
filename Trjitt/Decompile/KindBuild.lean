-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindTrace
import Trjitt.Decompile.KindSift
import Trjitt.Decompile.KindWeave
import Trjitt.Decompile.KindTable

/-!
# Building a merged graph

From what some runs did (`Seen`) to a graph. All here is advice, and nothing is trusted: `weave` writes the trees and `knit` joins them, so every graph that
comes out follows the program (`build_answers`).

A node is an instruction that runs reached from more than one place, or the one behind a system call, at a depth of calls. `advise` says for each
instruction which operation the graph should have. What is known at a node is what all ways to it agree on (`join`), so nodes are written again until nothing
changes. A store to the stack or the heap is left out, unless a load or a system call turns out to need it (`keep`): then all starts again.

At last, questions that are answered already go (`sift`), and values that nobody reads (`trim`).
-/

namespace Trjitt.Decompile.Kind
open Sbpf

structure BEnv where
  P : VerifiedProgram
  L : Lims
  S : CallSpec
  seen : Seen
  keep : List (Nat × Nat)
  /-- A function has a copy of its own for every chain of calls that leads to it. -/
  apart : Bool
  /-- Instructions to follow at most. -/
  most : Nat
  /-- How often the way to this node came to a place, by the place and who is waiting. -/
  visits : Std.HashMap (Nat × List UInt64) Nat := {}
  /-- By node (`NKey`): words that not all ways to it know. A way that has left out such a store makes up for it before it goes there. -/
  dues : Std.HashMap (Nat × List UInt64) (List (Nat × Nat)) := {}

/-- What came up on the way: ranges of the program's own memory that have to be stored, and instructions followed. -/
structure BLog where
  need : List (Nat × Nat) := []
  steps : Nat := 0
  why : Array String := #[]
  /-- Where other nodes begin, on ways that only pretend that something was stored too: what is behind them has its needs as well. -/
  ends : List KSt := []
  /-- Where on the stack addresses may be that only have a bound. -/
  roams : List (Nat × Nat) := []

/-- What the adviser remembers along a way. -/
structure Way where
  /-- No instruction since the node or the last question: here is no other node. -/
  here : Bool := true
  /-- The regions still to ask for: what holds of an address outside of the region. -/
  areas : List (JmpCond × Vl × UInt64) := []
  /-- What a target was not. -/
  past : List UInt64 := []
  /-- An address of this instruction was in one of several regions: the ways meet again behind it, if the node is long. -/
  split : Bool := false
  /-- Questions asked at this instruction. -/
  asks : Nat := 0
  /-- Both sides of a branch are followed since the node: the ways may meet again. -/
  forked : Bool := false
  deriving Inhabited

abbrev BM := StateM BLog

/-- Who is waiting: how many callers, or which. -/
def callersOf (E : BEnv) (σ : KSt) : List UInt64 := if E.apart then σ.frames.map fun f => match f.ret with | .k c => c | .v .. => 0 else [σ.frames.length.toUInt64]

/-- Who is waiting, as runs were noted; 0 where a caller is not known. -/
def chainAt (σ : KSt) : UInt64 :=
  go σ.frames chainStart
where
  go : List KFrame → UInt64 → UInt64
    | [], h => h ||| 1
    | f :: l, h => match f.ret with
      | .k c => go l (chainStep h c)
      | .v .. => 0

/-- A place that runs came to a few times has a node for each time: what is known there differs. A loop with many rounds, or more than the runs had, meets itself. -/
def visitOf (E : BEnv) (σ : KSt) (pc : Nat) : Nat :=
  let most := (E.seen.comes.getD (pc, chainAt σ) 0 + E.seen.runs - 1) / max 1 E.seen.runs
  if most > 48 then 0 else min most (E.visits.getD (pc, callersOf E σ) 0 + 1)
/-- Advice, and what to remember where the condition holds and where not. -/
abbrev Say := Advice × (Way × Way)

/-- Instructions in all ways through one node, at most. -/
def nodeSteps : Nat := 200000

/-- As long as no branch goes both ways, so many instructions of a node are followed past places that are reached from elsewhere too: a loop with a known number of rounds is
written out, and what is known in one round is not lost to the others. -/
def unroll : Nat := 100000

section
variable (E : BEnv)

def ownRange (l : Nat) : Bool := let r := l >>> 32; r = 2 || r = 3

def say (a : Advice) (y m : Way) : BM Say := return (a, (y, m))
def giveUp (s : String) : BM Say := do modify fun g => { g with why := g.why.push s }; return (.stop, ({}, {}))
def want (l h : Nat) : BM Unit := modify fun g => { g with need := (l, h) :: g.need }

/-- An access somewhere in `[l, h)`: the code's own words have to be elsewhere. -/
def roam (l h : Nat) : BM Unit := if l >>> 32 = 2 then modify fun g => { g with roams := spillIn g.roams l h } else pure ()

/-- The ranges of stale bytes that an access in `[l, h)` might read have to be stored. The state as if they had been: all starts again anyway. -/
def wantIn (σ : KSt) (l h : Nat) : BM KSt := do
  if !overlaps σ.stale l h then return σ
  for s in σ.stale do if s.1 < h && l < s.2 then want (max s.1 l) (min s.2 h)
  return { σ with stale := cutRange l h σ.stale }

/-- A word that the program has stored and the graph has not, with a byte in `[l, h)`: its value is known, so the graph may store it now. -/
def KSt.debt (L : Lims) (σ : KSt) (l h : Nat) : Option (MemWidth × Vl × Vl) :=
  if !overlaps σ.stale l h then none else
  let near := σ.stale.filter fun s => decide (s.1 < h + 8 ∧ l < s.2 + 8)
  go near (if l < 2 ^ 64 then l.toUInt64 else 0xffffffffffffffff) (if h < 2 ^ 64 then h.toUInt64 else 0xffffffffffffffff) σ.cells
where
  go (near : List (Nat × Nat)) (l h : UInt64) : List Cell → Option (MemWidth × Vl × Vl)
    | [] => none
    | c :: cs => match c.a with
      | .k a =>
        if a < h then
          let r := a >>> 32
          if r == 2 || r == 3 then
            let n := c.w.bytes
            if l < a + n then
              let s := a.toNat; let n := n.toNat
              if L.own s n && overlaps near s (s + n) then some (c.w, c.a, c.x) else go near l h cs
            else go near l h cs
          else go near l h cs
        else go near l h cs
      | .v .. => go near l h cs

/-- A fact that a call may have changed since: the widest word of facts that `w` bytes at `a` of the input are in, and what it was. The graph may ask whether it still is. -/
def Lims.once (L : Lims) (a : UInt64) (w : MemWidth) : Option (UInt64 × MemWidth × UInt64) :=
  if a < 0x400000000 then none else
  let b := a - a % 8
  if a % 8 + w.bytes ≤ 8 && L.given b.toNat 8 then some (b, .b8, L.word b.toNat .b8)
  else if L.given a.toNat w.bytes.toNat then some (a, w, L.word a.toNat w) else none

/-- The first word that is looked at and not known. -/
def Rd.lost (ld : UInt64 → Option UInt64) : Rd → Option UInt64
  | .stop => none
  | .take _ _ k => k.lost ld
  | .look a k => match ld a with
    | some v => (k v).lost ld
    | none => some a

/-- Where on the stack an address may be, as a start and a length: anywhere that was used, if that leaves enough words that `r10` reaches for the code; else
the frames where this address was, and one more on each side. -/
def stackRoom (E : BEnv) (k : Nat × Nat) : UInt64 × UInt64 :=
  let deep := E.seen.deep / 4096 * 4096 + 4096
  let (l, h) := if deep ≤ 0x200008000 then (0x200000000, deep) else
    match E.seen.onStack[k]? with
    | some (l, h) => (max 0x200000000 (l / 4096 * 4096 - 4096), h / 4096 * 4096 + 8192)
    | none => (0x200000000, 0x200001000)
  (l, min h (0x200000000 + E.L.stack.toUInt64) - l)

/-- Where addresses pointed before, as a start and a length less one. `k`: which address it is. -/
def areas (E : BEnv) (k : Nat × Nat) (a : UInt8) : List (UInt64 × UInt64) :=
  (if a &&& 8 != 0 then [(0x400000000, 0x7fffffff)] else []) ++ (if a &&& 1 != 0 then let (l, n) := stackRoom E k; [(l, n - 1)] else []) ++
  (if a &&& 2 != 0 then [(0x300000000, E.L.heap.toUInt64 - 1)] else []) ++ (if a &&& 4 != 0 then [(0x100000000, 0x7fffffff)] else []) ++
  (if a &&& 16 != 0 then [(0, 0x7fffffff)] else [])

/-- A bound for a length: the next power of two. -/
def lengthBound (n : UInt64) : UInt64 := if n ≤ 64 then 64 else if n ≤ 1024 then 1024 else if n ≤ 16384 then 16384 else 0x7fffffff

/-- A bound for an index: no program has as many bytes in one region, and a pointer and twice as many stays between two regions. -/
def farthest : UInt64 := 0x7fffffff

/-- The next power of two, from 64 on: for lengths where a wide bound would reach past the end of the heap. -/
def tightBound (n : UInt64) : UInt64 := if n ≤ 64 then 64 else if n ≤ 0x2000000 then 1 <<< ((n - 1).log2 + 1) else 0x7fffffff

/-- Where an address may be, if that is known well enough to tell regions apart. -/
def KSt.close (σ : KSt) (a : Vl) : Option (Nat × Nat) :=
  -- all from the input on is as good as one region: no word of the program's own is there
  (σ.span a).bind fun s => if s.1 >>> 32 = s.2 >>> 32 || (s.1 ≥ 0x400000000 && s.2 < 2 ^ 64 - 2 ^ 33) then some s else none

/-- What is asked to learn that `a` is in the region of `n + 1` bytes from `lo`: one comparison, where one side is known. -/
def outside (σ : KSt) (a : Vl) (lo n : UInt64) : JmpCond × Vl × UInt64 :=
  match σ.span a with
  | some (l, h) => if lo.toNat ≤ l then (.gt, a, lo + n) else if h ≤ (lo + n).toNat then (.lt, a, lo) else (.gt, a.plus (0 - lo), n)
  | none => (.gt, a.plus (0 - lo), n)

/-- What the graph does for a part of a known word (`stepPart`). -/
def partOps (σ : KSt) (x : Vl) (w : MemWidth) (n i : Nat) : List GOp :=
  match x with
  | .k _ => []
  | .v .. =>
    let s := if i = 0 then [] else [GOp.alu false true .rsh x (.k (8 * i).toUInt64)]
    let y := if i = 0 then x else .v σ.n 0
    s ++ if i + w.bytes.toNat = n then [] else [maskOp y w]

def unitsAt (σ : KSt) : Vl := (σ.units.getD (.k 0)).plus (0 - 1)

/-- The operations for `w` bytes at `a`, or `none`, where the graph's memory does not have them. -/
def wordOps (L : Lims) (σ : KSt) (a : Vl) (w : MemWidth) : Option (List GOp) :=
  if (σ.find a w).isSome || (σ.first L a w).isSome then some [] else match σ.around a w with
    | some (x, n, i) => some (partOps σ x w n i)
    | none => if σ.fresh a w.bytes.toNat then some [.load w a] else none

/-- Widths for the next word, the widest first; words of the program's own lie at multiples of their width. Read-only data is read at any address. -/
def widths (a : Vl) (left : Nat) : List MemWidth :=
  let r := if fits .b1 1 then [MemWidth.b1] else []
  let r := if fits .b2 2 then .b2 :: r else r
  let r := if fits .b4 4 then .b4 :: r else r
  if fits .b8 8 then .b8 :: r else r
where
  @[inline] fits (_ : MemWidth) (n : UInt64) : Bool :=
    if n.toNat ≤ left then match a with
      | .k c => if c &&& (n - 1) == 0 then true else let r := c >>> 32; if r ≤ 1 then true else if r == 4 then left % 8 = 0 else false
      | .v .. => true
    else false

/-- Pieces of `left` bytes at `a` for `getWords`, and the state behind them. -/
def getPlan (L : Lims) : Nat → KSt → Vl → Nat → Option (List Piece × KSt)
  | 0, σ, _, left => if left = 0 then some ([], σ) else none
  | f + 1, σ, a, left => if left = 0 then some ([], σ) else do
    let (w, os) ← (widths a left).findSome? fun w => (wordOps L σ a w).map (w, ·)
    let (τ, _) ← getWord L σ w a os
    let (l, τ) ← getPlan L f τ (a.plus w.bytes) (left - w.bytes.toNat)
    return ({ w, get := os } :: l, τ)

/-- Pieces of `left` bytes with nothing to load. -/
def setPlan : Nat → Vl → Nat → List Piece
  | 0, _, _ => []
  | f + 1, a, left => match (widths a left).head? with
    | some w => { w } :: setPlan f (a.plus w.bytes) (left - w.bytes.toNat)
    | none => []

/-- Is the address in one of these regions? The way that runs took most is asked for first. -/
def askArea (forked split : Bool) (asks : Nat) : List (JmpCond × Vl × UInt64) → BM Say
  | [] => return (.stop, ({}, {}))
  | (c, a, n) :: rest =>
    let split := split || !rest.isEmpty
    say (.ask false c a (.k n) (!rest.isEmpty) true) { areas := rest, split, asks := asks + 1, forked := forked || !rest.isEmpty } { split, asks := asks + 1, forked := forked || !rest.isEmpty }

/-! ## What to do at an instruction

One function for each sort of instruction. Who is waiting (`chainAt`) is only asked where the answer matters. -/

/-- What a way remembers behind an instruction, and behind a question of the builder. -/
@[inline] def Way.on (b : Way) : Way := { here := false, split := b.split, forked := b.forked }
@[inline] def Way.asked (b : Way) : Way := { split := b.split, asks := b.asks + 1, forked := b.forked }

@[inline] def doOps (b : Way) (os : List GOp) : BM Say := say (.ops os) b.on b.on

/-- Where a node begins, on a way that only pretends. -/
def noteEnd (σ : KSt) : BM Unit := modify fun g => { g with ends := σ :: g.ends }

/-- What this way has to store before it goes to a node at `to`. -/
def owedAt (σ : KSt) (to : Nat) : Option (MemWidth × Vl × Vl) :=
  if E.dues.isEmpty then none else
  (E.dues[(to, (visitOf E σ to).toUInt64 :: callersOf E σ)]?).bind fun z => z.findSome? fun s => σ.debt E.L s.1 s.2

/-- A word that every run found here as it was at its start. -/
def stays (σ : KSt) (q : UInt64 × MemWidth × UInt64) : Bool :=
  let chain := chainAt σ
  let word (a : UInt64) := (σ.pc, chain, a - a % 8)
  !E.seen.moved.contains (word q.1) && !E.seen.moved.contains (word (q.1 + q.2.1.bytes - 1))

/-- Only regions that the address can be in. -/
def reachable (s : Option (Nat × Nat)) : List (UInt64 × UInt64) → List (UInt64 × UInt64)
  | [] => []
  | (lo, n) :: rs =>
    let keep := match s with | some (l, h) => l ≤ (lo + n).toNat && lo.toNat ≤ h || (lo = 0x400000000 && h ≥ lo.toNat) | none => true
    if keep then (lo, n) :: reachable s rs else reachable s rs

def askWithin (σ : KSt) (b : Way) (a : Vl) (rs : List (UInt64 × UInt64)) : BM Say := do
  let s := σ.span a
  let rs := reachable s rs
  -- a range without a number in it: no run comes this way
  let empty := match s with | some (l, h) => l > h | none => false
  if empty || rs.isEmpty then return ← giveUp s!"{σ.pc}: an address where no run had one"
  for (l, n) in rs do roam l.toNat (l.toNat + n.toNat + 1)
  -- not below the input, as a signed number: that is an upper bound as well
  askArea b.forked b.split b.asks (rs.map fun (lo, n) => if lo = 0x400000000 then (.slt, a, lo) else outside σ a lo n)

def askSeen (σ : KSt) (b : Way) (a : Vl) : BM Say := askWithin σ b a (areas E (σ.pc, accessKey) (E.seen.area.get! σ.pc))

/-- A pointer and an index: with a bound for the index the sum has one. -/
def indexOf (σ : KSt) (a b : Vl) : Option Vl :=
  match a, b with
  | .v .., .v .. => match σ.close a, σ.close b with
    | some s, none => if s.1 ≥ 2 ^ 32 then some b else none
    | none, some s => if s.1 ≥ 2 ^ 32 then some a else none
    | _, _ => none
  | .k c, x@(.v ..) | x@(.v ..), .k c => if c < 0x100000000 || c ≥ 0x500000000 || (σ.close x).isSome then none else some x
  | _, _ => none

def adviseAlu (σ : KSt) (w : Way) (w32 imm : Bool) (op : AluOp) (d : Reg) (b : Option Vl) : BM Say :=
  match (if op = .mov then some (Vl.k 0) else σ.reg d), b with
  | some a, some b =>
    if (σ.foldIn E.P.version w32 imm op a b).isSome then doOps w [] else
    match (if w32 || op != .add then none else indexOf σ a b) with
    | some x => if (E.seen.given.getD (σ.pc, 0) (0, 0xffffffffffffffff)).2 ≤ farthest then say (.ask false .gt x (.k farthest) false true) w.asked w.asked else doOps w [.alu w32 imm op a b]
    | none => doOps w [.alu w32 imm op a b]
  | _, _ => doOps w []

/-- A range that starts in the heap and reaches past its end. -/
def pastHeap (l h : Nat) (w : MemWidth) : Bool :=
  if l < h then if 0x300000000 ≤ l then l + w.bytes.toNat ≤ 0x300000000 + E.L.heap && h + w.bytes.toNat > 0x300000000 + E.L.heap else false else false

/-- An address that only has a bound: a question that makes its range narrower, where it reaches past the end of the heap or the frames where runs had it. -/
def tighter (σ : KSt) (b : Way) (a : Vl) (l h : Nat) (w : MemWidth) : Option (BM Say) :=
  if l < h then
    if pastHeap E l h w then some (say (.ask false .gt (a.plus (0 - l.toUInt64)) (.k (0x300000000 + E.L.heap - w.bytes.toNat - l).toUInt64) false true) b.asked b.asked)
    else if l >>> 32 = 2 then
      let frames := stackRoom E (σ.pc, accessKey)
      if l < frames.1.toNat || h ≥ (frames.1 + frames.2).toNat then
        let (c, x, n) := outside σ a frames.1 (frames.2 - 1)
        some (say (.ask false c x (.k n) false true) b.asked b.asked)
      else none
    else none
  else none

def adviseStore (σ : KSt) (b : Way) (w : MemWidth) (a x : Option Vl) : BM Say := match a with
  | none => giveUp s!"{σ.pc}: store to nowhere known"
  | some a => match σ.close a with
    | none => askSeen E σ b a
    | some (l, h) => match tighter E σ b a l h w with
      | some s => s
      | none => do
        let h' := h + w.bytes.toNat
        if l < h then roam l h'
        let rest : BM Say :=
          if l = h && E.L.own l (h' - l) && !overlaps E.keep l h' then doOps b []
          else match x with
            | some x => doOps b [.store w a x]
            | none => giveUp s!"{σ.pc}: store of an unknown value"
        -- a word that this store changes in part, and any word that it may change where nobody knows which: the graph stores those first, or their other bytes were lost
        match σ.debt E.L l h' with
        | some (w', a', x') =>
          let e := match a' with | .k c => c.toNat | .v .. => 0
          if l < h || !(l ≤ e && e + w'.bytes.toNat ≤ h') then say (.pay w' a' x') b b else rest
        | none => rest

def adviseBranch (σ : KSt) (w : Way) (w32 : Bool) (c : JmpCond) (a b : Option Vl) : BM Say := match a, b with
  | some (.k _), some (.k _) => doOps w []
  | some a, some b =>
    let sides := E.seen.sides.getD (σ.pc, chainAt σ) (E.seen.flags.get! σ.pc)
    let on := { w.on with forked := w.forked || sides &&& 6 == 6 }
    say (.branch w32 c a b (sides &&& 2 != 0) (sides &&& 4 != 0)) on on
  | _, _ => giveUp s!"{σ.pc}: branch on an unknown value"

/-- One of the values that were seen. -/
def oneOf (σ : KSt) (b : Way) (x : Vl) : BM Say := match (E.seen.goes.getD σ.pc #[]).toList.filter fun c => !b.past.contains c with
  | [c] => say (.ask false .eq x (.k c) true false) { forked := b.forked } {}
  | c :: _ => say (.ask false .eq x (.k c) true true) { forked := true } { b with past := c :: b.past, forked := true }
  | [] => giveUp s!"{σ.pc}: a target that no run had"

/-- A call: no deeper into itself than the runs were. -/
def adviseEnter (σ : KSt) (b : Way) (nx : Nat) : BM Say :=
  let ret := nx.toUInt64
  let n := σ.frames.foldl (fun n f => match f.ret with | .k c => if c == ret then n + 1 else n | .v .. => n) 1
  if n ≤ E.seen.again.getD nx 0 then doOps b [] else giveUp s!"{σ.pc}: a call deeper into itself than the runs"

/-- A word that says where things are in the input: with its value, what is behind it has a constant address. -/
def layoutWord (σ : KSt) (c : UInt64) (w : MemWidth) : Option (UInt64 × MemWidth × UInt64) :=
  ((E.seen.fixed[c]?).filter (stays E σ) |>.orElse fun _ => (E.L.once c w).filter (stays E σ)).filter fun q =>
    c + w.bytes - q.1 ≤ q.2.1.bytes && σ.fresh (.k q.1) q.2.1.bytes.toNat && (σ.find (.k q.1) q.2.1).isNone

def adviseLoad (σ : KSt) (b : Way) (w : MemWidth) (a : Option Vl) : BM Say := match a with
  | none => giveUp s!"{σ.pc}: load from nowhere known"
  | some a =>
    if (σ.find a w).isSome || (σ.first E.L a w).isSome then doOps b [] else
    match σ.around a w with
    | some (x, n, i) => doOps b (partOps σ x w n i)
    | none =>
      match (match a with | .k c => layoutWord E σ c w | .v .. => none) with
      | some (c, w', x) => say (.peek w' (.k c)) { b with areas := [(.ne, .v σ.n 0, x)] } {}
      | none => match σ.close a with
        | none => askSeen E σ b a
        | some (l, h) => match tighter E σ b a l h w with
          | some s => s
          | none => do
            if l < h then roam l (h + w.bytes.toNat)
            if σ.fresh a w.bytes.toNat then doOps b [.load w a] else
            match σ.debt E.L l (h + w.bytes.toNat) with
            | some (w, a, x) => say (.pay w a x) b b
            | none => say (.pretend (← wantIn σ l (h + w.bytes.toNat))) {} {}

def adviseExit (σ : KSt) (b : Way) : BM Say := match σ.frames with
  | [] => match σ.reg 0 with
    | some r => say (.done r (unitsAt σ)) {} {}
    | none => giveUp s!"{σ.pc}: result not known"
  | fr :: _ => match fr.ret with
    | .k _ => doOps b []
    | x => oneOf E σ b x

/-! ### System calls

Each step below either says what to do or leaves it to the next. -/

/-- Everything that was stored has to be there: store it, or start again with it stored. -/
def payAll (σ : KSt) (b : Way) : BM Say :=
  match σ.stale.findSome? fun s => σ.debt E.L s.1 s.2 with
  | some (w, a, x) => say (.pay w a x) b b
  | none => do
    for s in σ.stale do want s.1 s.2
    say (.pretend { σ with stale := [] }) {} {}

/-- The call ends the tree. -/
def makeCall (σ : KSt) (b : Way) (h : UInt32) (nx : Nat) : BM Say :=
  match owedAt E σ nx with
  | some (w, a, x) => say (.pay w a x) b b
  | none => do
    let visit := visitOf E σ nx
    noteEnd { σ.after E.S h with visit }
    say (.call h ((List.range 5).map fun i => (σ.regs.getD (i + 1) none).getD (.k 0)).toArray (unitsAt σ) visit) {} {}

/-- A word that the runtime follows for a call into another program has to be known: one of the values that it had. -/
def ledTo (σ : KSt) (b : Way) (x : Vl) (a : UInt64) : BM Say :=
  let s := σ.span x
  match (E.seen.led.getD (σ.pc, chainAt σ, a) #[]).toList.filter fun c => !b.past.contains c && (match s with | some (l, h) => l ≤ c.toNat && c.toNat ≤ h | none => true) with
  | [c] => say (.ask false .eq x (.k c) true false) b.asked {}
  | c :: _ => say (.ask false .eq x (.k c) true true) b.asked { b with past := c :: b.past }
  | [] => giveUp s!"{σ.pc}: a value that a call follows and no run had"

/-- For a call into another program: its arguments, and the words that the runtime looks at. -/
def followInvoke (σ : KSt) (b : Way) (h : UInt32) (rust : Bool) : BM (Option Say) :=
  match [1, 2, 3, 4, 5].find? fun i => match σ.regs.getD i none with | some (.k _) => false | _ => true with
  | some i => match σ.regs.getD i none with
    | some x => some <$> ledTo E σ b x i.toUInt64
    | none => some <$> giveUp s!"{σ.pc}: argument {i} of call {h} is not known"
  | none => match σ.reg 1, σ.reg 2, σ.reg 3, σ.reg 4, σ.reg 5 with
    | some (.k r1), some (.k r2), some (.k r3), some (.k r4), some (.k r5) =>
      match (invokeRd rust r1 r2 r3 r4 r5).lost fun a => match σ.find (.k a) .b8 with | some (.k v) => some v | _ => none with
      | none => return none
      | some a => some <$> match σ.find (.k a) .b8 with
        | some x => ledTo E σ b x a
        | none =>
          if σ.fresh (.k a) 8 then say (.peek .b8 (.k a)) b.asked b.asked else
          match σ.debt E.L a.toNat (a.toNat + 8) with
          | some (w, a, x) => say (.pay w a x) b b
          | none => do say (.pretend (← wantIn σ a.toNat (a.toNat + 8))) {} {}
    | _, _, _, _, _ => return none

/-- An entry of a table that nobody knows. -/
def blindIn (σ : KSt) (a : Vl) : Nat → Nat → Option Vl
  | 0, _ => none
  | n + 1, i =>
    let b := a.plus (8 * i).toUInt64
    if (σ.find b .b8).isNone && (σ.span b).isSome then some b else blindIn σ a n (i + 1)

/-- The entries of a table that nobody knows are loaded. -/
def loadTable (σ : KSt) (ps : List Part) : BM (Option Say) :=
  let blind := ps.findSome? fun q => match q with
    | .slices r l => match σ.reg r, σ.reg l with
      | some a, some (.k n) => blindIn σ a (2 * min 64 n.toNat) 0
      | _, _ => none
    | _ => none
  match blind with
  | none => return none
  | some b => some <$> do
    if σ.fresh b 8 then say (.peek .b8 b) {} {} else
    let τ ← match σ.span b with | some (lo, hi) => wantIn σ lo (hi + 8) | none => pure σ
    say (.pretend (τ.peek .b8 b)) {} {}

/-- An argument of which too little is known: which one, whether it is a length, and what it is. -/
def vagueIn (σ : KSt) (i : Nat) (len : Bool) (x : Option Vl) : Option (Nat × Bool × Vl) := match x with
  | some x => if (σ.close x).isNone then some (i, len, x) else none
  | none => none

def vagueSlices (σ : KSt) (a : Vl) : Nat → Nat → Option (Nat × Bool × Vl)
  | 0, _ => none
  | n + 1, i => match vagueIn σ (8 + i) false (σ.find (a.plus (16 * i).toUInt64) .b8) with
    | some q => some q
    | none => match vagueIn σ (8 + i) true (σ.find (a.plus (16 * i + 8).toUInt64) .b8) with
      | some q => some q
      | none => vagueSlices σ a n (i + 1)

def Part.vague (σ : KSt) : Part → Option (Nat × Bool × Vl)
  | .fixed r _ => vagueIn σ r.toNat false (σ.reg r)
  | .upTo r l | .table r l => (vagueIn σ r.toNat false (σ.reg r)).orElse fun _ => vagueIn σ l.toNat true (σ.reg l)
  | .place .. | .invoke _ => none
  | .slices r l => match σ.reg r, σ.reg l with
    | some a, some (.k n) => vagueSlices σ a (min 64 n.toNat) 0
    | _, _ => none

def boundArgs (σ : KSt) (b : Way) (h : UInt32) (ps : List Part) : BM (Option Say) :=
  match ((ps ++ (E.S.writes h).getD []).flatMap Part.all).findSome? (Part.vague σ) with
  | none => return none
  | some (i, len, x) =>
    let (r, n) := E.seen.given.getD (σ.pc, i) (0, 0)
    some <$> if len then say (.ask false .gt x (.k (lengthBound n)) false true) b.asked b.asked else askWithin σ b x (areas E (σ.pc, i) r)

/-- A fact in the `n` bytes at `c` that nobody has loaded. -/
def factIn (σ : KSt) (c : UInt64) (n : Nat) : Nat → Nat → Option (UInt64 × MemWidth × UInt64)
  | 0, _ => none
  | k + 1, i =>
    let a := c - c % 8 + (8 * i).toUInt64
    let end_ := c + n.toUInt64
    if a ≥ end_ then factIn σ c n k (i + 1) else
    let lo := max a c; let hi := min (a + 8) end_
    let w := if hi - lo ≥ 8 then MemWidth.b8 else .b1
    match (E.L.once lo w).filter (stays E σ) with
    | some q => if (σ.find (.k q.1) q.2.1).isNone && (σ.around (.k lo) w).isNone && σ.fresh (.k q.1) q.2.1.bytes.toNat then some q else factIn σ c n k (i + 1)
    | none => factIn σ c n k (i + 1)

/-- Facts that the call reads: what it moves is known then. -/
def loadFacts (σ : KSt) (b : Way) (ps : List Part) : BM (Option Say) :=
  if E.L.facts.isEmpty then return none else
  let fact := ps.findSome? fun q => match σ.part q with
    | some l => l.findSome? fun r => match r.1 with
      | .k c => if c < 0x400000000 || r.2 > 4096 then none else factIn E σ c r.2 ((r.2 + 14) / 8) 0
      | .v .. => none
    | none => none
  match fact with
  | some (c, w', x) => some <$> say (.peek w' (.k c)) { b with areas := [(.ne, .v σ.n 0, x)] } {}
  | none => return none

/-- How many bytes are moved: where runs always had the same number, that one; and not past the end of the heap. -/
def boundLength (σ : KSt) (b : Way) : BM (Option Say) :=
  let same : Option (Vl × UInt64) := match σ.reg 3 with
    | some x@(.v ..) => match E.seen.lens[(σ.pc, chainAt σ)]? with
      | some (some n) => if n ≤ 4096 && (match σ.span x with | some (l, u) => l ≤ n.toNat && n.toNat ≤ u | none => true) then some (x, n) else none
      | _ => none
    | _ => none
  match same with
  | some (x, n) => some <$> say (.ask false .eq x (.k n) true false) b.asked b.asked
  | none => match σ.reg 1, σ.reg 3 with
    | some a, some n => match σ.close a with
      | none => return none
      | some (l, u) =>
        let last := 0x300000000 + E.L.heap
        if !(0x300000000 ≤ l && u < 0x400000000) then return none else
        let most := match σ.span n with | some s => s.2 | none => 2 ^ 64
        if u + most > last then
          let t := match n with | .k _ => most | .v .. => min (tightBound (E.seen.given.getD (σ.pc, 3) (0, 0)).2).toNat (if l = u then last - l else 2 ^ 64)
          if t < most then some <$> say (.ask false .gt n (.k t.toUInt64) false true) b.asked b.asked
          else if l < u && l + most ≤ last then some <$> say (.ask false .gt (a.plus (0 - l.toUInt64)) (.k (last - most - l).toUInt64) false true) b.asked b.asked
          else return none
        else return none
    | _, _ => return none

/-- The bytes at `a` are the program's own, and nobody needs them stored. -/
def ownPlace (σ : KSt) (a : Vl) (n : Nat) : Bool := match σ.span a with | some (l, h) => l = h && E.L.own l n && !overlaps E.keep l (l + n) | none => false
def onePlace (σ : KSt) (a : Vl) : Bool := match σ.span a with | some (l, h) => l = h || l ≥ 0x400000000 | none => false

/-- The pieces with stores of the values `xs`. -/
def putting : List Piece → List Vl → Vl → List Piece
  | q :: ps, x :: xs, a => { q with put := [.store q.w a x] } :: putting ps xs (a.plus q.w.bytes)
  | _, _, _ => []
def puts (σ : KSt) (a : Vl) (xs : List Vl) (n : Nat) (ps : List Piece) : List Piece := if ownPlace E σ a n then ps else putting ps xs a

/-- The value of `w` bytes, if the graph knows it. -/
def valueAt (σ : KSt) (c : Vl) (w : MemWidth) : Option Vl := match σ.find c w with
  | some x => some x
  | none => match σ.first E.L c w with
    | some z => some (.k z)
    | none => match σ.around c w with
      | some (.k z, _, i) => some (.k ((z >>> (8 * i).toUInt64) &&& top w))
      | _ => none

/-- What comes of comparing two ranges word by word: something to do first; or the pieces, and the two bytes that differ where runs had them; or it is a call. -/
inductive Compared where
  | first (s : BM Say)
  | words (ps : List Piece) (parted : Option (Vl × Vl))
  | call

/-- `same`: 1 where the runs always had the same bytes, 2 where never. `part`: then the first two that differed were always so many bytes in: that byte is a word of its own, and what is
before it has to be the same again. `at_`: bytes that are compared, `left`: bytes that are not. -/
def compareWords (σ : KSt) (w₀ : Way) (same : UInt8) (part : Option Nat) : Nat → (a b : Vl) → (at_ left : Nat) → Array Piece → Option (Vl × Vl) → Compared
  | 0, _, _, _, left, ps, parted => if left = 0 then .words ps.toList parted else .call
  | f + 1, a, b, at_, left, ps, parted =>
    if left = 0 then .words ps.toList parted else
    let most := match part with | some k => if at_ < k then k - at_ else if at_ = k then 1 else left | none => left
    match (widths a (min left most)).find? fun w => (wordOps E.L σ a w).isSome && (wordOps E.L σ b w).isSome with
    | none => .call
    | some w =>
      let next (parted : Option (Vl × Vl)) := compareWords σ w₀ same part f (a.plus w.bytes) (b.plus w.bytes) (at_ + w.bytes.toNat) (left - w.bytes.toNat) (ps.push { w }) parted
      match valueAt E σ a w, valueAt E σ b w with
      | some x, some y =>
        let consts := match x, y with | .k _, .k _ => true | _, _ => false
        if part == some at_ then
          -- the two bytes that differ: two values, of which the graph takes the difference
          if x == y then .call else next (some (x, y))
        else if parted.isNone && x != y && !consts then
          -- the variable first: what is known of the other one becomes known of it
          if same = 1 || part.isSome then
            let (p, q) := match x with | .k _ => (y, x) | .v .. => (x, y)
            .first (say (.ask false .ne p q false true) w₀.on w₀)
          else .call
        else next parted
      | x, _ =>
        if same != 1 && part.isNone then .call else
        let c := if x.isNone then a else b
        if σ.fresh c w.bytes.toNat then .first (say (.peek w c) w₀ w₀) else .call

/-- A call that compares bytes, done by the graph. -/
def directCompare (σ : KSt) (b₀ : Way) (a b : Vl) (n : Nat) : BM (Option Say) :=
  let site := (σ.pc, chainAt σ)
  let same := E.seen.same.getD site 0
  let part : Option Nat := if same = 2 then (match E.seen.parts[site]? with | some (some k) => some k | _ => none) else none
  match compareWords E σ b₀ same part n a b 0 n #[] none with
  | .first s => some <$> s
  | .call => return none
  | .words ps parted => match σ.reg 4 with
    | some (.k r) => if !(part.isNone || parted.isSome) then return none else
      -- what is stored: zero, or the difference, which needs an operation or is a value already (`aluVal`)
      let z : Vl := match parted with
        | some (x, y) => (fold E.P.version false false .sub x y).getD (.v σ.n 0)
        | none => .k 0
      let last : List GOp := if ownPlace E σ (.k r) 4 then [] else [.store .b4 (.k r) z]
      if (direct E.P E.L E.S σ ps last).isSome then some <$> say (.bytes ps last) b₀.on b₀.on else return none
    | _ => return none

/-- A call that the graph can do itself. -/
def directCall (σ : KSt) (b₀ : Way) (f : MemFn) : BM (Option Say) :=
  match σ.reg 1, σ.reg 2, σ.reg 3 with
  | some a, some b, some (.k n) =>
    let n := n.toNat
    if !(0 < n && n ≤ 1024) then return none else
    if !onePlace σ a then return none else
    -- A copy that the graph writes out word by word: into an account every word is saved for the journal first, which costs more than the call from 64 bytes
    -- on; into the stack or the heap a word is one or two instructions, and the call that is gone would have ended the tree
    let short := match σ.span a with | some (l, _) => if ownRange l then 256 else 64 | none => 64
    if !(n ≤ short || ownPlace E σ a n) then return none else
    match f, b with
    | .set, .k x =>
      let ps := setPlan n a n
      let ps := puts E σ a (ps.map fun q => .k (fill x.toUInt8 q.w)) n ps
      if (direct E.P E.L E.S σ ps []).isSome then some <$> say (.bytes ps []) b₀.on b₀.on else return none
    | .set, _ => return none
    | .compare, _ => if onePlace σ b then directCompare E σ b₀ a b n else return none
    | _, _ => if !onePlace σ b then return none else
      match getPlan E.L n σ b n with
      | none => return none
      | some (ps, _) => match getWords E.L (·.get) ps σ b with
        | none => return none
        | some (_, xs) =>
          let ps := puts E σ a xs n ps
          if (direct E.P E.L E.S σ ps []).isSome then some <$> say (.bytes ps []) b₀.on b₀.on else return none
  | _, _, _ => return none

/-- A word that the call may write: the graph stores it first, or nobody knew afterwards what is there. -/
def payWritten (σ : KSt) (h : UInt32) : Option (MemWidth × Vl × Vl) :=
  if σ.stale.isEmpty then none else
  ((E.S.writes h).getD []).findSome? fun q => ((σ.part q).getD []).findSome? fun r => match σ.span r.1 with
    | some (lo, hi) => if lo < 0x400000000 then σ.debt E.L lo (hi + r.2) else none
    | none => none

/-- What a call reads. -/
inductive ReadBy where
  /-- This word has to be stored first. -/
  | pay (w : MemWidth) (a x : Vl)
  /-- The state as if all had been stored; `all`: every part is known. -/
  | done (τ : KSt) (all : Bool)

def readRanges (σ : KSt) : List (Vl × Nat) → KSt → BM (Except (MemWidth × Vl × Vl) KSt)
  | [], τ => return .ok τ
  | r :: l, τ => match σ.span r.1 with
    | none => readRanges σ l τ
    | some (lo, hi) => do
      if lo < hi || r.2 > 4096 then roam lo (hi + r.2)
      if σ.fresh r.1 r.2 then readRanges σ l τ else
      match σ.debt E.L lo (hi + r.2) with
      | some q => return .error q
      | none => readRanges σ l (← wantIn τ lo (hi + r.2))

def readParts (σ : KSt) : List Part → KSt → Bool → BM ReadBy
  | [], τ, all => return .done τ all
  | q :: l, τ, all => match σ.part q with
    | none => readParts σ l τ false
    | some rs => do match ← readRanges E σ rs τ with
      | .ok τ => readParts σ l τ all
      | .error (w, a, x) => return .pay w a x

/-- What the call reads has to be stored; then the call ends the tree. -/
def finishCall (σ : KSt) (b : Way) (h : UInt32) (nx : Nat) (ps : List Part) : BM Say :=
  match payWritten E σ h with
  | some (w, a, x) => say (.pay w a x) b b
  | none => do match ← readParts E σ (ps.flatMap Part.all) σ true with
    | .pay w a x => say (.pay w a x) b b
    | .done τ all =>
      if !all then giveUp s!"{σ.pc}: what call {h} reads is not known"
      else if τ.stale != σ.stale then say (.pretend τ) {} {}
      else makeCall E σ b h nx

@[inline] def orElseSay (x : BM (Option Say)) (y : Unit → BM Say) : BM Say := do match ← x with
  | some s => return s
  | none => y ()

def adviseCall (σ : KSt) (b : Way) (h : UInt32) (nx : Nat) : BM Say :=
  if !E.seen.has nx 1 then giveUp s!"{σ.pc}: no run came back from call {h}" else
  if (List.range (E.S.args h)).any fun i => (σ.regs.getD (i + 1) none).isNone then giveUp s!"{σ.pc}: an argument is not known" else
  match E.S.reads h with
  | none =>
    if (E.S.writes h).isNone then giveUp s!"{σ.pc}: system call {h}" else
    -- it may look at anything: all that was stored has to be there
    if σ.stale.isEmpty then makeCall E σ b h nx else payAll E σ b
  | some ps =>
    orElseSay (match ps with | .invoke rust :: _ => followInvoke E σ b h rust | _ => return none) fun _ =>
    orElseSay (loadTable σ ps) fun _ =>
    orElseSay (boundArgs E σ b h ps) fun _ =>
    orElseSay (loadFacts E σ b ps) fun _ =>
    match E.S.direct h with
    | none => finishCall E σ b h nx ps
    | some f =>
      orElseSay (boundLength E σ b) fun _ =>
      orElseSay (directCall E σ b f) fun _ =>
      finishCall E σ b h nx ps

/-- At the place where the graph hands over. -/
def adviseCut (σ : KSt) (b : Way) (cut : HandoverCut) : BM Say :=
  if !σ.stale.isEmpty then payAll E σ b else
  match cutVals E.L σ cut, σ.units with
  | some vs, some u => say (.cut vs u) {} {}
  | _, _ => giveUp s!"{σ.pc}: cannot hand over at cut"

def adviseInsn (σ : KSt) (b : Way) (i : Insn) : BM Say :=
  match i with
  | .alu64Imm op d imm => adviseAlu E σ b false true op d (some (.k (sext32To64 imm)))
  | .alu64Reg op d s => adviseAlu E σ b false false op d (σ.reg s)
  | .alu32Imm op d imm => adviseAlu E σ b true true op d (some (.k (sext32To64 imm)))
  | .alu32Reg op d s => adviseAlu E σ b true false op d (σ.reg s)
  | .endian e d => match σ.reg d with
    | some (.v i c) => doOps b [.endian e (.v i c)]
    | _ => doOps b []
  | .lddw .. | .ja .. => doOps b []
  | .callImm .. => adviseEnter E σ b (σ.pc + i.slots)
  | .ldx w _ s off => adviseLoad E σ b w ((σ.reg s).map (·.plus (offV off)))
  | .stx w d s off => adviseStore E σ b w ((σ.reg d).map (·.plus (offV off))) (σ.reg s)
  | .stImm w d off imm => adviseStore E σ b w ((σ.reg d).map (·.plus (offV off))) (some (.k (sext32To64 imm)))
  | .jcc64Imm c d _ imm => adviseBranch E σ b false c (σ.reg d) (some (.k (sext32To64 imm)))
  | .jcc64Reg c d s _ => adviseBranch E σ b false c (σ.reg d) (σ.reg s)
  | .jcc32Imm c d _ imm => adviseBranch E σ b true c (σ.reg d) (some (.k (sext32To64 imm)))
  | .jcc32Reg c d s _ => adviseBranch E σ b true c (σ.reg d) (σ.reg s)
  | .callReg r => match σ.reg r with
    | some (.k _) => adviseEnter E σ b (σ.pc + i.slots)
    | some x => oneOf E σ b x
    | none => giveUp s!"{σ.pc}: callx to nowhere known"
  | .exit => adviseExit E σ b
  | .callSyscall h => adviseCall E σ b h (σ.pc + i.slots)

/-- What to do at the instruction that `σ` is at. -/
def advise (σ : KSt) (b : Way) : BM Say := do
  if !b.areas.isEmpty then askArea b.forked b.split b.asks b.areas else
  let pc := σ.pc
  if let some cut := E.L.cut then
    if pc == cut.pc && σ.frames.length == cut.frames.length then return ← adviseCut E σ b cut
  let steps := (← get).steps
  if !b.here && ((E.seen.has pc 8 && (b.forked || steps > unroll)) || (b.split && steps > 300)) then
    match owedAt E σ pc with
    | some (w, a, x) => say (.pay w a x) b b
    | none =>
      let visit := visitOf E σ pc
      noteEnd { σ with visit }
      say (.edge visit) {} {}
  else
    modify fun g => { g with steps := g.steps + 1 }
    if b.asks > 400 then giveUp s!"{pc}: questions without an end" else
    if steps + 1 > nodeSteps then giveUp s!"{pc}: a node without an end" else
    match E.P.insns[pc]! with
    | some i => adviseInsn E σ b i
    | none => giveUp s!"{pc}: no instruction"

end

/-! ## What is known at a node -/

/-- Where a value is. -/
inductive Loc where
  | reg (r : Nat)
  | saved (k r : Nat)
  | units
  | cell (a : UInt64) (w : MemWidth)
  /-- A cell at a parameter and a constant. -/
  | at_ (p : Nat) (c : UInt64) (w : MemWidth)
  deriving BEq, Inhabited, Repr

def KFrame.get (f : KFrame) : Nat → Option Vl
  | 0 => some f.ret | 1 => f.r6 | 2 => f.r7 | 3 => f.r8 | _ => f.r9

/-- A node: what is known, and where its parameters are in a state that arrives. -/
structure Tmpl where
  σ : KSt
  params : Array Loc
  /-- How often its bounds have grown. -/
  grown : Nat := 0
  deriving Inhabited

/-- The value at a place, in a state; `args`: the parameters there. -/
def KSt.at_ (L : Lims) (σ : KSt) (ix : Index) (args : Array Vl) : Loc → Option Vl
  | .reg r => σ.regs.getD r none
  | .saved k r => (σ.frames[k]?).bind (·.get r)
  | .units => σ.units
  | .cell a w => match ix.findAt 0 a w with
    | some x => some x
    | none => (σ.first L (.k a) w).map .k
  | .at_ p c w => match args[p]? with
    | some a => ix.findAt a.who (a.off + c) w
    | none => none

def argsOf (L : Lims) (t : Tmpl) (σ : KSt) (ix : Index) : Array Vl := t.params.foldl (fun as l => as.push ((σ.at_ L ix as l).getD (.k 0))) (Array.mkEmpty t.params.size)

/-- Which parameter a pair of values gets, by the variables of both and how far they are from each other; and what the parameters are on both sides. -/
structure Pairs where
  /-- Empty where there are few pairs. -/
  ids : Flat
  params : Array Loc
  olds : Array Vl
  news : Array Vl

/-- For at most `n` pairs. -/
def Pairs.new (n : Nat) : Pairs := ⟨if n ≤ 16 then .empty else Flat.new n, #[], #[], #[]⟩

/-- One word for a pair. Two pairs with one word would only give a graph that misses. -/
@[inline] def pairKey (i j d : UInt64) : UInt64 :=
  let h := ((i <<< 32) ^^^ j) * 0x9e3779b97f4a7c15
  let h := ((h ^^^ (h >>> 29)) ^^^ d) * 0xbf58476d1ce4e5b9
  h ^^^ (h >>> 32)

/-- The number of the pair among the parameters plus one, or 0. -/
def pairIn (olds news : Array Vl) (i j d : UInt64) : Nat → UInt64
  | 0 => 0
  | n + 1 =>
    let x := olds.getD n (.k 0); let y := news.getD n (.k 0)
    if x.off - y.off == d then if x.who == i then if y.who == j then n.toUInt64 + 1 else pairIn olds news i j d n else pairIn olds news i j d n else pairIn olds news i j d n

/-- The value of both, in the parameters: the same constant, a parameter that is there already moved by a constant, or a new one. -/
def Pairs.of (g : Pairs) (l : Loc) (x y : Vl) : Vl × Pairs :=
  let i := x.who; let c := x.off; let j := y.who; let d := y.off
  if (i ||| j) == 0 && c == d then (.k c, g) else
  match g with
  | ⟨ids, params, olds, news⟩ =>
    let few := ids.size = 0
    let k := if few then 0 else pairKey i j (c - d)
    let p := if few then pairIn olds news i j (c - d) params.size else ids.get k
    if p == 0 then
      let n := params.size
      (.v n 0, ⟨if few then ids else ids.add k n.toUInt64, params.push l, olds.push x, news.push y⟩)
    else
      let q := (p - 1).toNat
      let c0 := (olds.getD q (.k 0)).off
      (.v q (c - c0), ⟨ids, params, olds, news⟩)

/-- The pair is there already (for addresses). -/
def Pairs.look (g : Pairs) (x y : Vl) : Option Vl :=
  let i := x.who; let c := x.off; let j := y.who; let d := y.off
  if (i ||| j) == 0 then (if c == d then some (.k c) else none) else
  let p := if g.ids.size = 0 then pairIn g.olds g.news i j (c - d) g.params.size else g.ids.get (pairKey i j (c - d))
  if p == 0 then none else let q := (p - 1).toNat; some (.v q (c - (g.olds.getD q (.k 0)).off))

@[inline] def Pairs.opt (g : Pairs) (l : Loc) (x y : Option Vl) : Option Vl × Pairs := match x with
  | some x => match y with
    | some y => let (v, g) := g.of l x y; (some v, g)
    | none => (none, g)
  | none => (none, g)

/-- Bounds `l` and `h` that keep growing, to `l'` and `h'`: the side that grew goes in steps of pages, and a little behind one (a pointer that was asked for and moved
on is there), and at last to the end of its region. -/
def widen (steps : Bool) (l h l' h' : Nat) : Option (Nat × Nat) :=
  let up (e : Nat) : Nat := if h' = h then h else if !steps then e else if h' % 4096 < 64 then h' / 4096 * 4096 + 63 else h' / 4096 * 4096 + 4095
  if l' ≥ 0x400000000 then some (if l' = l then l else 0x400000000, if h' = h then h else 2 ^ 64 - 1)
  else
    let at_ := l' >>> 32
    if at_ = h' >>> 32 then
      let start := at_ <<< 32
      let last := start + 0xffffffff
      some (if l' = l then l else start, min (up last) last)
    else none

def meetRegs (a b : Array (Option Vl)) : Nat → Nat → Array (Option Vl) → Pairs → Array (Option Vl) × Pairs
  | 0, _, out, g => (out, g)
  | n + 1, r, out, g => let (v, g) := g.opt (.reg r) (a.getD r none) (b.getD r none); meetRegs a b n (r + 1) (out.push v) g

def meetFrames : List KFrame → List KFrame → Nat → List KFrame → Pairs → List KFrame × Pairs
  | f :: fs, hs, k, out, g =>
    let h := hs.head?
    let (ret, g) := g.opt (.saved k 0) (some f.ret) (h.map (·.ret))
    let (r6, g) := g.opt (.saved k 1) f.r6 (h.bind (·.r6))
    let (r7, g) := g.opt (.saved k 2) f.r7 (h.bind (·.r7))
    let (r8, g) := g.opt (.saved k 3) f.r8 (h.bind (·.r8))
    let (r9, g) := g.opt (.saved k 4) f.r9 (h.bind (·.r9))
    meetFrames fs hs.tail (k + 1) ({ ret := ret.getD (.k 0), r6, r7, r8, r9, r10 := f.r10 } :: out) g
  | [], _, _, out, g => (out.reverse, g)

/-- The words at constant addresses. A way that knows the word only because nobody wrote there has no such cell to show; both know that much by `zero`. -/
def meetConsts (ix : Index) : List Cell → List Cell → Pairs → List Cell × Pairs
  | [], out, g => (out, g)
  | c :: l, out, g => match c.a with
    | .k a => match ix.findAt 0 a c.w with
      | some y => let (v, g) := g.of (.cell a c.w) c.x y; meetConsts ix l (⟨c.a, c.w, v⟩ :: out) g
      | none => meetConsts ix l out g
    | .v .. => meetConsts ix l out g

/-- The words at variable addresses, where the parameters that hold these are there. -/
def meetVars (ix : Index) (args : Array Vl) : List Cell → List Cell → Pairs → List Cell × Pairs
  | [], out, g => (out, g)
  | c :: l, out, g => match c.a with
    | .k _ => meetVars ix args l out g
    | .v p d => match args[p]? with
      | none => meetVars ix args l out g
      | some y =>
        let y := y.plus d
        match g.look c.a y with
        | some a@(.v q e) => match ix.find y c.w with
          | some y => let (v, g) := g.of (.at_ q e c.w) c.x y; meetVars ix args l (⟨a, c.w, v⟩ :: out) g
          | none => meetVars ix args l out g
        | _ => meetVars ix args l out g

/-- The bounds of the parameters that both sides have one for, and whether one of them grew. -/
def meetBounds (A B : Bounds) (g : Pairs) (grown : Nat) : Nat → Nat → List Bnd → Bool → List Bnd × Bool
  | 0, _, out, grew => (out, grew)
  | n + 1, p, out, grew =>
    match A.span (g.olds.getD p (.k 0)), B.span (g.news.getD p (.k 0)) with
    | some (l, h), some (l', h') =>
      let a := min l l'; let b := max h h'
      let same := a = l && b = h
      let r := if same || grown < 3 then some (a, b) else widen (grown < 10 && a >>> 32 = 2) l h a b
      let out := match r with
        | some (a, b) => if a > 0 || b < 2 ^ 64 - 1 then ⟨.v p 0, a.toUInt64, b.toUInt64⟩ :: out else out
        | none => out
      meetBounds A B g grown n (p + 1) out (grew || !same)
    | _, _ => meetBounds A B g grown n (p + 1) out grew

/-- How many values a state has at most. -/
def KSt.size (σ : KSt) : Nat := 12 + 5 * σ.frames.length + σ.cells.length

/-- What both the node (`t`) and a state that arrives (`σ`) know. -/
def join (t : Tmpl) (σ : KSt) (ix : Index) (args : Array Vl) : Tmpl :=
  let τ := t.σ
  let (regs, g) := meetRegs τ.regs σ.regs 11 0 #[] (Pairs.new τ.size)
  let (frames, g) := meetFrames τ.frames σ.frames 0 [] g
  let (units, g) := g.opt .units τ.units σ.units
  -- constant addresses first, so that the parameters they hold are there for the others
  let (cells, g) := meetConsts ix τ.cells [] g
  let (cells, g) := meetVars ix args τ.cells cells g
  let (bnds, grew) := meetBounds τ.bounds σ.bounds g t.grown g.params.size 0 [] false
  { σ := { pc := τ.pc, regs, frames, units, cells := cells.reverse, stale := tidy (τ.stale ++ σ.stale), bnds, zero := meetRanges τ.zero σ.zero, n := g.params.size },
    params := g.params, grown := if grew then t.grown + 1 else t.grown }

/-! Most ways that arrive know all that the node says, and then nothing changes: `join` would give the node again. -/

def framesMeet (args : Array Vl) : List KFrame → List KFrame → Bool
  | f :: fs, h :: hs => if f.ret.meets args h.ret && optMeets args f.r6 h.r6 && optMeets args f.r7 h.r7 && optMeets args f.r8 h.r8 && optMeets args f.r9 h.r9 then framesMeet args fs hs else false
  | [], [] => true
  | _, _ => false

def regsMeet (args : Array Vl) (a b : Array (Option Vl)) : Nat → Bool
  | 0 => true
  | r + 1 => if optMeets args (a.getD r none) (b.getD r none) then regsMeet args a b r else false

def cellsMeet (args : Array Vl) (ix : Index) : List Cell → Bool
  | [] => true
  | c :: l =>
    let y := match c.a with
      | .k a => ix.findAt 0 a c.w
      | .v p d => match args[p]? with | some a => ix.findAt a.who (a.off + d) c.w | none => none
    match y with
    | some y => if c.x.meets args y then cellsMeet args ix l else false
    | none => false

def boundsMeet (args : Array Vl) (B : Bounds) : List Bnd → Bool
  | [] => true
  | b :: l => match B.span (b.a.sub args) with
    | some (x, y) => if b.lo.toNat ≤ x && y ≤ b.hi.toNat then boundsMeet args B l else false
    | none => false

/-- `join` changes nothing. -/
def Tmpl.keeps (t : Tmpl) (σ : KSt) (ix : Index) (args : Array Vl) : Bool :=
  let τ := t.σ
  if !regsMeet args τ.regs σ.regs 11 then false else
  if !optMeets args τ.units σ.units then false else
  if !framesMeet args τ.frames σ.frames then false else
  if !cellsMeet args ix τ.cells then false else
  if !(σ.stale.all fun s => τ.stale.any fun t => decide (t.1 ≤ s.1 ∧ s.2 ≤ t.2)) then false else
  if !withinRanges (τ.zero.length + σ.zero.length) τ.zero σ.zero then false else
  τ.bnds.isEmpty || boundsMeet args σ.bounds τ.bnds

def firstVars : List Cell → List Cell → Pairs → List Cell × Pairs
  | [], out, g => (out, g)
  | c :: l, out, g => match c.a with
    | .k _ => firstVars l out g
    | .v .. => match g.look c.a c.a with
      | some a@(.v q e) => let (v, g) := g.of (.at_ q e c.w) c.x c.x; firstVars l (⟨a, c.w, v⟩ :: out) g
      | _ => firstVars l out g

def firstConsts : List Cell → List Cell → Pairs → List Cell × Pairs
  | [], out, g => (out, g)
  | c :: l, out, g => match c.a with
    | .k a => let (v, g) := g.of (.cell a c.w) c.x c.x; firstConsts l (⟨c.a, c.w, v⟩ :: out) g
    | .v .. => firstConsts l out g

def firstBounds (B : Bounds) (vals : Array Vl) : Nat → Nat → List Bnd → List Bnd
  | 0, _, out => out
  | n + 1, p, out => firstBounds B vals n (p + 1) <| match B.span (vals.getD p (.k 0)) with
    | some (a, b) => if a > 0 || b < 2 ^ 64 - 1 then ⟨.v p 0, a.toUInt64, b.toUInt64⟩ :: out else out
    | none => out

/-- The node as the first state that arrives has it. -/
def Tmpl.first (σ : KSt) : Tmpl :=
  let (regs, g) := meetRegs σ.regs σ.regs 11 0 #[] (Pairs.new σ.size)
  let (frames, g) := meetFrames σ.frames σ.frames 0 [] g
  let (units, g) := g.opt .units σ.units σ.units
  let (cells, g) := firstConsts σ.cells [] g
  let (cells, g) := firstVars σ.cells cells g
  { σ := { pc := σ.pc, regs, frames, units, cells := cells.reverse, stale := tidy σ.stale, bnds := firstBounds σ.bounds g.news g.params.size 0 [], zero := tidy σ.zero, n := g.params.size },
    params := g.params }

def sameTmpl (a b : Tmpl) : Bool :=
  a.params == b.params && a.σ.regs == b.σ.regs && a.σ.frames == b.σ.frames && a.σ.units == b.σ.units && a.σ.cells == b.σ.cells && a.σ.stale == b.σ.stale && a.σ.zero == b.σ.zero && a.σ.bnds == b.σ.bnds

/-- The instruction, how often a way was there, and who is waiting. -/
abbrev NKey := Nat × List UInt64

def keyOf (E : BEnv) (σ : KSt) : NKey :=
  (σ.pc, σ.visit.toUInt64 :: callersOf E σ)

def BTree.edges : BTree → List KSt
  | .op _ k => k.edges
  | .br _ _ _ _ y n => y.edges ++ n.edges
  | .edge σ | .call _ _ _ σ => [σ]
  | _ => []

/-- Instructions and questions that a node has at most. -/
def nodeFuel : Nat := 1000000

abbrev Tree (E : BEnv) := Woven E.P E.L E.S nodeFuel

structure Work (E : BEnv) where
  ids : Std.HashMap NKey Nat := {}
  tmpls : Array Tmpl := #[]
  /-- By node: how often its way came to a place. -/
  visits : Array (Std.HashMap (Nat × List UInt64) Nat) := #[]
  /-- What was lost where ways met (`BEnv.dues`). -/
  dues : List (NKey × List (Nat × Nat)) := []
  trees : Array (Tree E) := #[]
  need : List (Nat × Nat) := []
  why : Array String := #[]
  steps : Nat := 0
  roams : List (Nat × Nat) := []
  /-- It took too long. -/
  late : Bool := false

/-- What a state that arrives at a node brings: no words that runs never read again from there on. All known words are parameters otherwise, hundreds in a large program, at every node. -/
def bring (E : BEnv) (σ : KSt) : KSt :=
  let runs := E.seen.after σ.pc
  { σ with cells := filterShare (fun c => match c.a with | .k a => needsIn runs a c.w.bytes | .v .. => true) σ.cells }

/-- Words of the stack and the heap that a state knows and has not stored, and that `ix` knows nothing of. -/
def KSt.lost (σ : KSt) (ix : Index) : List (Nat × Nat) := if σ.stale.isEmpty then [] else σ.cells.filterMap fun c => match c.a with
  | .k a => let r := a >>> 32
    if r == 2 || r == 3 then
      let l := a.toNat; let h := l + c.w.bytes.toNat
      if overlaps σ.stale l h && (ix.findAt 0 a c.w).isNone then some (l, h) else none
    else none
  | .v .. => none

/-- Emit nodes until what is known at them does not change. -/
def settle (E : BEnv) : Nat → List Nat → Work E → Work E
  | 0, _, w => { w with why := w.why.push "no end" }
  | _, [], w => w
  | f + 1, j₀ :: todo₀, w => Id.run do
    if w.steps > E.most then return { w with late := true }
    -- the one that runs came to first: what is behind it is then written once
    let when_ (j : Nat) : Nat := E.seen.last[(w.tmpls[j]!).σ.pc]!
    let j := todo₀.foldl (fun j i => if when_ i < when_ j then i else j) j₀
    let todo := (j₀ :: todo₀).filter (· != j)
    let (tree, g) := Woven.make E.P E.L E.S (fun σ b g => let r := (advise { E with visits := w.visits.getD j {} } σ b).run g; (r.1.1, r.1.2, r.2)) nodeFuel w.tmpls[j]!.σ {} {}
    let mut w := { w with trees := w.trees.set! j tree, need := g.need ++ w.need, why := w.why ++ g.why, steps := w.steps + g.steps, roams := g.roams.foldl (fun z s => spillIn z s.1 s.2) w.roams, late := g.steps > nodeSteps }
    if w.late then return w
    let mut todo := todo
    -- where something has to be stored all starts again: then the ways that pretend are followed too, to find all of that at once
    for σ in (if w.need.isEmpty then tree.tree.edges else g.ends.reverse) do
      let σ := bring E σ
      match w.ids[keyOf E σ]? with
      | none =>
        let i := w.tmpls.size
        w := { w with ids := w.ids.insert (keyOf E σ) i, tmpls := w.tmpls.push (Tmpl.first σ), trees := w.trees.push default, visits := w.visits.push ((w.visits.getD j {}).insert (σ.pc, callersOf E σ) σ.visit) }
        todo := i :: todo
      | some i =>
        let t := w.tmpls[i]!
        let ix := σ.index
        let args := argsOf E.L t σ ix
        if t.keeps σ ix args then continue
        let t' := join t σ ix args
        if !sameTmpl t t' then
          let ix := t'.σ.index
          let z := t.σ.lost ix ++ σ.lost ix
          w := { w with tmpls := w.tmpls.set! i t', dues := if z.isEmpty then w.dues else (keyOf E σ, z) :: w.dues }
          if !todo.contains i then todo := todo ++ [i]
    return settle E f todo w

/-! ## Only what is read -/

/-- Which variables of a tree are read, from its end. `live j p`: parameter `p` of node `j` is. Gives the set, as an array by variable. -/
def GTree.reads (live : Nat → Nat → Bool) : GTree → Nat → Array Bool → Array Bool
  | .op o k, n, s =>
    let s := k.reads live (n + o.val) s
    if o.mild && !s.getD n false then s else match o with
      | .alu _ _ _ a b => mark (mark s a) b
      | .endian _ a | .load _ a => mark s a
      | .store _ a x => mark (mark s a) x
  | .br _ _ a b y m, n, s => mark (mark (m.reads live n (y.reads live n s)) a) b
  | .jump j args, _, s => into s j args
  | .done r u, _, s => mark (mark s r) u
  | .call _ regs u j args, _, s => regs.foldl mark (mark (into s j args) u)
  | .miss, _, s => s
where
  mark (s : Array Bool) : Vl → Array Bool
    | .k _ => s
    | .v i _ => if i < s.size then s.setIfInBounds i true else (s ++ Array.replicate (i - s.size) false).push true
  into (s : Array Bool) (j : Nat) (args : Array Vl) : Array Bool :=
    (List.range args.size).foldl (fun s p => if live j p then mark s args[p]! else s) s

/-- Who reads what: from the ends back until nothing changes. `size j`: how many parameters node `j` has. -/
def Graph.reads (G : Graph) (size : Nat → Nat) : Reads := Id.run do
  let all := List.range G.nodes.size
  let mut params := (all.map fun j => Array.replicate (size j) false).toArray
  let mut vars := (all.map fun _ => (#[] : Array Bool)).toArray
  let mut todo := true
  for _ in List.range (4 * G.nodes.size + 8) do
    if !todo then break
    todo := false
    for j in all.reverse do
      let now := params
      let s := G.nodes[j]!.reads (fun i p => (now[i]!).getD p false) (size j) #[]
      let l := (List.range (size j)).map (fun p => s.getD p false) |>.toArray
      vars := vars.set! j (if s.size < 1 then #[false] else s)
      if l != params[j]! then params := params.set! j l; todo := true
  return { params, vars }

/-- A node's state without what is known in terms of parameters that are gone. -/
def Tmpl.cut (t : Tmpl) (live : Array Bool) : KSt := Id.run do
  let mut new := #[]
  let mut n := 0
  for p in List.range t.params.size do
    new := new.push n
    if live.getD p false then n := n + 1
  let ok (x : Vl) : Bool := match x with | .k _ => true | .v i _ => live.getD i false
  let m (x : Vl) : Vl := match x with | .k c => .k c | .v i c => .v (new.getD i 0) c
  let o (x : Option Vl) : Option Vl := x.bind fun x => if ok x then some (m x) else none
  let σ := t.σ
  return { σ with regs := σ.regs.map o, frames := σ.frames.map fun f => { f with ret := (o (some f.ret)).getD (.k 0), r6 := o f.r6, r7 := o f.r7, r8 := o f.r8, r9 := o f.r9 },
                  units := o σ.units, cells := (σ.cells.filter fun c => ok c.a && ok c.x).map fun c => ⟨m c.a, c.w, m c.x⟩,
                  bnds := (σ.bnds.filter fun b => ok b.a).map fun b => ⟨m b.a, b.lo, b.hi⟩, n }

structure Built where
  /-- The graph with all its values, and which of them somebody reads. -/
  whole : Graph
  reads : Reads
  /-- What is known at the nodes, in the parameters that are left. -/
  hints : Array KSt
  ops : Nat
  /-- Why parts of the program are missing. -/
  why : Array String
  rounds : Nat
  steps : Nat
  /-- Where on the stack addresses may be that only have a bound. -/
  roams : List (Nat × Nat) := []

/-- The graph with only what somebody reads. `extra`: nodes with one more parameter, and `ghost` what is passed for it. -/
def Built.graph (B : Built) (extra : Array Bool := #[]) (ghost : Nat → Nat → Vl := fun _ _ => .k 0) : Graph := B.whole.trim { B.reads with extra } ghost

def GTree.ops : GTree → Nat
  | .op _ k => 1 + k.ops
  | .br _ _ _ _ y n => 1 + y.ops + n.ops
  | _ => 0

/-- Why a way that arrives with `σ` can not go to the node that knows `τ` (`entails`): it is a miss then. -/
def misfit (σ τ : KSt) (args : Array Vl) : Option String :=
  if entails σ τ args then none else
  if σ.pc != τ.pc || args.size != τ.n || !args.all (·.ok σ.n) then some "parameters" else
  match (List.range 11).find? fun r => !entReg args (τ.regs.getD r none) (σ.regs.getD r none) with
  | some r => some s!"r{r} {repr (σ.regs.getD r none)}"
  | none =>
  if σ.frames.length != τ.frames.length || !(τ.frames.zip σ.frames).all (fun q => entFrame args q.1 q.2) then some "a caller" else
  if !entReg args τ.units σ.units then some "units" else
  match τ.cells.find? fun c => σ.find (c.a.sub args) c.w != some (c.x.sub args) with
  | some c => some s!"word {repr (c.a.sub args)} of {c.w.bytes}: {repr (σ.find (c.a.sub args) c.w)}, there {repr (c.x.sub args)}"
  | none =>
  match σ.stale.find? fun s => !τ.stale.any fun t => decide (t.1 ≤ s.1 ∧ s.2 ≤ t.2) with
  | some s => some s!"owes {s}"
  | none => if !τ.zero.all fun s => σ.zero.any fun t => decide (t.1 ≤ s.1 ∧ s.2 ≤ t.2) then some "untouched memory" else some "a bound"

/-- The trees as a graph, and only what somebody reads of it. -/
def finish (E : BEnv) (w : Work E) (rounds : Nat) : Built :=
  let tgt (σ : KSt) : Nat × Array Vl := let j := w.ids.getD (keyOf E σ) 0; (j + 1, argsOf E.L w.tmpls[j]! σ σ.index)
  let size := fun j => if j = 0 then startSize E.L else (w.tmpls[j - 1]!).params.size
  let G := (knit w.trees tgt).1.sift E.P.version (startSize E.L) size fun j => (w.tmpls[j - 1]!).σ.bnds
  let R := { G.reads size with first := startSize E.L }
  { whole := G, reads := R, hints := (List.range G.nodes.size).toArray.map fun j => if j = 0 then startSt E.P E.L else (w.tmpls[j - 1]!).cut (R.at_ j), ops := (G.trim R fun _ _ => .k 0).nodes.foldl (fun n t => n + t.ops) 0,
    why := w.trees.foldl (init := w.why) fun y t => t.tree.edges.foldl (init := y) fun y σ =>
      let q := tgt σ
      match misfit σ (if q.1 = 0 then startSt E.P E.L else (w.tmpls[q.1 - 1]!).σ) q.2 with
      | some m => y.push s!"{t.σ.pc} to {σ.pc} does not fit: {m}"
      | none => y, rounds, steps := w.steps,
    roams := w.roams }

/-- A graph that says nothing. -/
def Built.nothing (P : VerifiedProgram) (L : Lims) (why : Array String) (rounds : Nat) : Built :=
  { whole := ⟨#[.miss]⟩, reads := { (default : Reads) with first := startSize L }, hints := #[startSt P L], ops := 0, why, rounds, steps := 0 }

/-- **The graph of what was seen.** `left`: instructions to follow at most, in all rounds. -/
def build (P : VerifiedProgram) (L : Lims) (S : CallSpec) (seen : Seen) (apart : Bool) : Nat → Nat → List (Nat × Nat) → Nat → (dues : Std.HashMap NKey (List (Nat × Nat)) := {}) → Built
  | 0, _, _, r, _ => .nothing P L #["no end of keeping"] r
  | f + 1, left, keep, r, dues =>
    let E : BEnv := { P, L, S, seen, keep, apart, most := left, dues }
    let s0 := startSt P L
    let w := settle E 20000 [0] { ids := ({} : Std.HashMap NKey Nat).insert (keyOf E s0) 0, tmpls := #[Tmpl.first s0], trees := #[default], visits := #[{}] }
    if w.late then .nothing P L (w.why.push "too many instructions to follow") r
    else if w.need.isEmpty then finish E w r else
    -- a word was lost where ways met: the next time those that know it store it. If that is not it, or does not come to an end, every store there is kept
    let more := w.dues.foldl (init := dues) fun m (k, z) => m.insert k (tidy (z ++ m.getD k []))
    let grew := r < 3 && w.dues.any fun (k, _) => more.getD k [] != dues.getD k []
    build P L S seen apart f (left - w.steps) (if grew then keep else tidy (w.need ++ keep)) (r + 1) more

theorem nothing_answers {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} (why : Array String) (r : Nat) : Answers P sys L (Built.nothing P L why r).whole nodeFuel := by
  intro p hp f n hf hcu out h ho
  exfalso
  have key : ∀ f' ρ m, gseg P.version ⟨#[.miss]⟩ f' 0 ρ m = none := by
    intro f' ρ m; cases f' <;> simp [gseg, gtree]
  cases n with
  | zero => cases h
  | succ n => unfold grun at h; rw [show (Built.nothing P L why r).whole = ⟨#[.miss]⟩ from rfl, key] at h; cases h

theorem nothing_answersCut {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {c : HandoverCut} (why : Array String) (r : Nat) :
    AnswersCut P sys L c (Built.nothing P L why r).whole nodeFuel := by
  intro p hp f n hf hcu out h ho
  exfalso
  have key : ∀ f' ρ m, gseg P.version ⟨#[.miss]⟩ f' 0 ρ m = none := by
    intro f' ρ m; cases f' <;> simp [gseg, gtree]
  cases n with
  | zero => cases h
  | succ n => unfold grun at h; rw [show (Built.nothing P L why r).whole = ⟨#[.miss]⟩ from rfl, key] at h; cases h

/-- **Every graph that is built gives the program's answers**, whatever the runs were that it was built from. -/
theorem build_answers {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {S : CallSpec} (hg : P.cfg.enableStackFrameGaps = false) (hS : Obeys sys S) (seen : Seen) (apart : Bool)
    (extra : Array Bool) (ghost : Nat → Nat → Vl) (hcut : L.cut = none := by rfl) :
    ∀ (f left : Nat) (keep : List (Nat × Nat)) (r : Nat) (dues : Std.HashMap NKey (List (Nat × Nat))), Answers P sys L ((build P L S seen apart f left keep r dues).graph extra ghost) nodeFuel
  | 0, _, _, _, _ => trim_answers (nothing_answers _ _) _ rfl _
  | f + 1, left, keep, r, dues => by
    unfold build
    dsimp only
    split
    · exact trim_answers (nothing_answers _ _) _ rfl _
    split
    · exact trim_answers (sift_answers ((knit_follows (P := P) (L := L) (C := S) hg _ _).answers hS hcut) _ _) _ rfl _
    · exact build_answers hg hS seen apart extra ghost hcut f _ _ _ _

/-- **Every handover-cut graph (`G_pre`) that is built gives the program's answers or exact handover state.** -/
theorem build_answersCut {P : VerifiedProgram} {sys : SyscallHandler} {L : Lims} {c : HandoverCut} {S : CallSpec} (hg : P.cfg.enableStackFrameGaps = false) (hS : Obeys sys S) (hcut : L.cut = some c)
    (seen : Seen) (apart : Bool) (extra : Array Bool) (ghost : Nat → Nat → Vl) :
    ∀ (f left : Nat) (keep : List (Nat × Nat)) (r : Nat) (dues : Std.HashMap NKey (List (Nat × Nat))), AnswersCut P sys L c ((build P L S seen apart f left keep r dues).graph extra ghost) nodeFuel
  | 0, _, _, _, _ => trim_answersCut (nothing_answersCut _ _) _ rfl _
  | f + 1, left, keep, r, dues => by
    unfold build
    dsimp only
    split
    · exact trim_answersCut (nothing_answersCut _ _) _ rfl _
    split
    · exact trim_answersCut (sift_answersCut ((knit_follows (P := P) (L := L) (C := S) hg _ _).answersCut hS hcut) _ _) _ rfl _
    · exact build_answersCut hg hS hcut seen apart extra ghost f _ _ _ _

end Trjitt.Decompile.Kind

#trjitt_verify_axioms Trjitt.Decompile.Kind.build_answers
#trjitt_verify_axioms Trjitt.Decompile.Kind.build_answersCut
