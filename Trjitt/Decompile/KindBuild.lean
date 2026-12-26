-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.KindTrace
import Trjitt.Decompile.KindSift
import Trjitt.Decompile.KindWeave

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
  if σ.frames.all (fun f => match f.ret with | .k _ => true | .v .. => false) then chainKey (σ.frames.map fun f => match f.ret with | .k c => c | .v .. => 0) else 0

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

def overlaps (z : List (Nat × Nat)) (l h : Nat) : Bool := z.any fun s => decide (s.1 < h ∧ l < s.2)

def ownRange (l : Nat) : Bool := l / 2 ^ 32 == 2 || l / 2 ^ 32 == 3

def say (a : Advice) (y m : Way) : BM Say := return (a, (y, m))
def giveUp (s : String) : BM Say := do modify fun g => { g with why := g.why.push s }; return (.stop, ({}, {}))
def want (l h : Nat) : BM Unit := modify fun g => { g with need := (l, h) :: g.need }

/-- An access somewhere in `[l, h)`: the code's own words have to be elsewhere. -/
def roam (l h : Nat) : BM Unit := if l / 2 ^ 32 = 2 then modify fun g => { g with roams := spillIn g.roams l h } else pure ()

/-- The ranges of stale bytes that an access in `[l, h)` might read have to be stored. The state as if they had been: all starts again anyway. -/
def wantIn (σ : KSt) (l h : Nat) : BM KSt := do
  for s in σ.stale do if s.1 < h && l < s.2 then want (max s.1 l) (min s.2 h)
  return { σ with stale := cutRange l h σ.stale }

/-- A word that the program has stored and the graph has not, with a byte in `[l, h)`: its value is known, so the graph may store it now. -/
def KSt.debt (L : Lims) (σ : KSt) (l h : Nat) : Option (MemWidth × Vl × Vl) :=
  if !σ.stale.any fun s => decide (s.1 < h ∧ l < s.2) then none else
  σ.cells.findSome? fun c => match c.a with
    | .k a =>
      let e := a.toNat + c.w.bytes.toNat
      if a.toNat < h && l < e && L.own a.toNat c.w.bytes.toNat && σ.stale.any (fun s => decide (s.1 < e ∧ a.toNat < s.2)) then some (c.w, c.a, c.x) else none
    | .v .. => none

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
def tightBound (n : UInt64) : UInt64 := ((List.range 20).map fun i => (64 : UInt64) <<< i.toUInt64).find? (n ≤ ·) |>.getD 0x7fffffff

/-- Where an address may be, if that is known well enough to tell regions apart. -/
def KSt.close (σ : KSt) (a : Vl) : Option (Nat × Nat) :=
  -- all from the input on is as good as one region: no word of the program's own is there
  (σ.span a).bind fun s => if s.1 / 2 ^ 32 = s.2 / 2 ^ 32 || (s.1 ≥ 0x400000000 && s.2 < 2 ^ 64 - 2 ^ 33) then some s else none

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
def widths (a : Vl) (left : Nat) : List MemWidth := [MemWidth.b8, .b4, .b2, .b1].filter fun w => w.bytes.toNat ≤ left && match a with | .k c => c.toNat % w.bytes.toNat = 0 || left % 8 = 0 && c.toNat / 2 ^ 32 = 4 || c.toNat / 2 ^ 32 ≤ 1 | .v .. => true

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

/-- What to do at the instruction that `σ` is at. -/
def advise (σ : KSt) (b : Way) : BM Say := do
    let b0 := b
    if !b.areas.isEmpty then return ← askArea b.forked b.split b.asks b.areas
    let pc := σ.pc
    if let some cut := E.L.cut then
      if pc == cut.pc && σ.frames.length == cut.frames.length then
        if !σ.stale.isEmpty then
          if let some (w, a, x) := σ.stale.findSome? fun s => σ.debt E.L s.1 s.2 then
            return ← say (.pay w a x) b0 b0
          for s in σ.stale do want s.1 s.2
          return ← say (.pretend { σ with stale := [] }) {} {}
        match cutVals E.L σ cut, σ.units with
        | some vs, some u => return ← say (.cut vs u) {} {}
        | _, _ => return ← giveUp s!"{pc}: cannot hand over at cut"
    -- who is waiting, where every caller is known: what runs did here they did for this chain of callers
    let site : Nat × UInt64 := (pc, chainAt σ)
    -- a word that every run found here as it was at its start
    let stays (q : UInt64 × MemWidth × UInt64) : Bool :=
      let word (a : UInt64) := (pc, site.2, a - a % 8)
      !E.seen.moved.contains (word q.1) && !E.seen.moved.contains (word (q.1 + q.2.1.bytes - 1))
    let ends (σ : KSt) : BM Unit := modify fun g => { g with ends := σ :: g.ends }
    -- what this way has to store before it goes to a node at `to`
    let due (to : Nat) : Option (MemWidth × Vl × Vl) :=
      (E.dues[(to, (visitOf E σ to).toUInt64 :: callersOf E σ)]?).bind fun z => z.findSome? fun s => σ.debt E.L s.1 s.2
    if !b.here && ((E.seen.has pc 8 && (b.forked || (← get).steps > unroll)) || (b.split && (← get).steps > 300)) then
      if let some (w, a, x) := due pc then return ← say (.pay w a x) b0 b0
      ends { σ with visit := visitOf E σ pc }; return ← say (.edge (visitOf E σ pc)) {} {}
    modify fun g => { g with steps := g.steps + 1 }
    if b.asks > 400 then return ← giveUp s!"{pc}: questions without an end"
    if (← get).steps > nodeSteps then return ← giveUp s!"{pc}: a node without an end"
    let some i := E.P.insns[pc]! | giveUp s!"{pc}: no instruction"
    let nx := pc + i.slots
    let on : Way := { here := false, split := b.split, forked := b.forked }
    let asked : Way := { split := b.split, asks := b.asks + 1, forked := b.forked }
    let go (os : List GOp) : BM Say := say (.ops os) on on
    -- a range without a number in it: no run comes this way
    let empty (a : Vl) : Bool := match σ.span a with | some (l, h) => l > h | none => false
    let within (a : Vl) (rs : List (UInt64 × UInt64)) : BM Say := do
      -- only regions that it can be in
      let rs := rs.filter fun (lo, n) => match σ.span a with | some (l, h) => l ≤ (lo + n).toNat && lo.toNat ≤ h || (lo = 0x400000000 && h ≥ lo.toNat) | none => true
      if empty a || rs.isEmpty then return ← giveUp s!"{pc}: an address where no run had one"
      for (l, n) in rs do roam l.toNat (l.toNat + n.toNat + 1)
      -- not below the input, as a signed number: that is an upper bound as well
      askArea b.forked b.split b.asks (rs.map fun (lo, n) => if lo = 0x400000000 then (.slt, a, lo) else outside σ a lo n)
    let guard (a : Vl) : BM Say := within a (areas E (pc, accessKey) (E.seen.area.get! pc))
    let alu (w32 imm : Bool) (op : AluOp) (d : Reg) (b : Option Vl) : BM Say :=
      match (if op = .mov then some (Vl.k 0) else σ.reg d), b with
      | some a, some b =>
        if (σ.foldIn E.P.version w32 imm op a b).isSome then go [] else
        -- a pointer and an index: with a bound for the index the sum has one
        let index := match a, b with
          | .v .., .v .. => if w32 || op != .add then none else match σ.close a, σ.close b with
            | some s, none => if s.1 ≥ 2 ^ 32 then some b else none
            | none, some s => if s.1 ≥ 2 ^ 32 then some a else none
            | _, _ => none
          | .k c, x@(.v ..) | x@(.v ..), .k c => if w32 || op != .add || c < 0x100000000 || c ≥ 0x500000000 || (σ.close x).isSome then none else some x
          | _, _ => none
        match index with
        | some x => if (E.seen.given.getD (pc, 0) (0, 0xffffffffffffffff)).2 ≤ farthest then say (.ask false .gt x (.k farthest) false true) asked asked else go [.alu w32 imm op a b]
        | none => go [.alu w32 imm op a b]
      | _, _ => go []
    -- a range that starts in the heap and reaches past its end
    let edge (l h : Nat) (w : MemWidth) : Bool := l < h && 0x300000000 ≤ l && l + w.bytes.toNat ≤ 0x300000000 + E.L.heap && h + w.bytes.toNat > 0x300000000 + E.L.heap
    let tighten (a : Vl) (l : Nat) (w : MemWidth) : BM Say :=
      say (.ask false .gt (a.plus (0 - l.toUInt64)) (.k (0x300000000 + E.L.heap - w.bytes.toNat - l).toUInt64) false true) asked asked
    -- a range on the stack that is wider than the frames where runs had it
    let frames := stackRoom E (pc, accessKey)
    let wide (l h : Nat) : Bool := l < h && l / 2 ^ 32 = 2 && (l < frames.1.toNat || h ≥ (frames.1 + frames.2).toNat)
    let narrow (a : Vl) : BM Say := let (c, x, n) := outside σ a frames.1 (frames.2 - 1); say (.ask false c x (.k n) false true) asked asked
    let store (w : MemWidth) (a x : Option Vl) : BM Say := match a with
      | none => giveUp s!"{pc}: store to nowhere known"
      | some a => match σ.close a with
        | none => guard a
        | some (l, h) => do
          if edge l h w then return ← tighten a l w
          if wide l h then return ← narrow a
          let h' := h + w.bytes.toNat
          if l < h then roam l h'
          -- a word that this store changes in part, and any word that it may change where nobody knows which: the graph stores those first, or their other bytes were lost
          if let some (w', a', x') := σ.debt E.L l h' then
            let e := match a' with | .k c => c.toNat | .v .. => 0
            if l < h || !(l ≤ e && e + w'.bytes.toNat ≤ h') then
              return ← say (.pay w' a' x') b0 b0
          if l = h && E.L.own l (h' - l) && !overlaps E.keep l h' then go []
          else match x with
            | some x => go [.store w a x]
            | none => giveUp s!"{pc}: store of an unknown value"
    let branch (w32 : Bool) (c : JmpCond) (a b : Option Vl) : BM Say := match a, b with
      | some (.k _), some (.k _) => go []
      | some a, some b => do
        let sides := E.seen.sides.getD site (E.seen.flags.get! pc)
        let both := sides &&& 6 == 6
        say (.branch w32 c a b (sides &&& 2 != 0) (sides &&& 4 != 0)) { on with forked := b0.forked || both } { on with forked := b0.forked || both }
      | _, _ => giveUp s!"{pc}: branch on an unknown value"
    -- one of the values that were seen
    let oneOf (x : Vl) : BM Say := match (E.seen.goes.getD pc #[]).toList.filter fun c => !b.past.contains c with
      | [c] => say (.ask false .eq x (.k c) true false) { forked := b.forked } {}
      | c :: _ => say (.ask false .eq x (.k c) true true) { forked := true } { b with past := c :: b.past, forked := true }
      | [] => giveUp s!"{pc}: a target that no run had"
    -- a call: no deeper into itself than the runs were
    let enter : BM Say :=
      if σ.frames.foldl (fun n f => if f.ret == .k nx.toUInt64 then n + 1 else n) 1 ≤ E.seen.again.getD nx 0 then go [] else giveUp s!"{pc}: a call deeper into itself than the runs"
    match i with
    | .alu64Imm op d imm => alu false true op d (some (.k (sext32To64 imm)))
    | .alu64Reg op d s => alu false false op d (σ.reg s)
    | .alu32Imm op d imm => alu true true op d (some (.k (sext32To64 imm)))
    | .alu32Reg op d s => alu true false op d (σ.reg s)
    | .endian e d => match σ.reg d with
      | some (.v i c) => go [.endian e (.v i c)]
      | _ => go []
    | .lddw .. | .ja .. => go []
    | .callImm .. => enter
    | .ldx w _ s off => match (σ.reg s).map (·.plus (offV off)) with
      | none => giveUp s!"{pc}: load from nowhere known"
      | some a =>
        if (σ.find a w).isSome || (σ.first E.L a w).isSome then go [] else
        match σ.around a w with
        | some (x, n, i) => go (partOps σ x w n i)
        | none =>
        -- a word that says where things are in the input: with its value, what is behind it has a constant address
        let word := match a with | .k c => ((E.seen.fixed[c]?).filter stays |>.orElse fun _ => (E.L.once c w).filter stays).filter fun q => c + w.bytes - q.1 ≤ q.2.1.bytes && σ.fresh (.k q.1) q.2.1.bytes.toNat && (σ.find (.k q.1) q.2.1).isNone | .v .. => none
        if let some (c, w', x) := word then say (.peek w' (.k c)) { b with areas := [(.ne, .v σ.n 0, x)] } {} else
        match σ.close a with
          | none => guard a
          | some (l, h) => do
            if edge l h w then return ← tighten a l w
            if wide l h then return ← narrow a
            if l < h then roam l (h + w.bytes.toNat)
            if σ.fresh a w.bytes.toNat then go [.load w a] else if let some (w, a, x) := σ.debt E.L l (h + w.bytes.toNat) then say (.pay w a x) b b else say (.pretend (← wantIn σ l (h + w.bytes.toNat))) {} {}
    | .stx w d s off => store w ((σ.reg d).map (·.plus (offV off))) (σ.reg s)
    | .stImm w d off imm => store w ((σ.reg d).map (·.plus (offV off))) (some (.k (sext32To64 imm)))
    | .jcc64Imm c d _ imm => branch false c (σ.reg d) (some (.k (sext32To64 imm)))
    | .jcc64Reg c d s _ => branch false c (σ.reg d) (σ.reg s)
    | .jcc32Imm c d _ imm => branch true c (σ.reg d) (some (.k (sext32To64 imm)))
    | .jcc32Reg c d s _ => branch true c (σ.reg d) (σ.reg s)
    | .callReg r => match σ.reg r with
      | some (.k _) => enter
      | some x => oneOf x
      | none => giveUp s!"{pc}: callx to nowhere known"
    | .exit => match σ.frames with
      | [] => match σ.reg 0 with
        | some r => say (.done r (unitsAt σ)) {} {}
        | none => giveUp s!"{pc}: result not known"
      | fr :: _ => match fr.ret with
        | .k _ => go []
        | x => oneOf x
    | .callSyscall h =>
      if !E.seen.has nx 1 then return ← giveUp s!"{pc}: no run came back from call {h}"
      if (List.range (E.S.args h)).any fun i => (σ.regs.getD (i + 1) none).isNone then return ← giveUp s!"{pc}: an argument is not known"
      let some ps := E.S.reads h |
        if (E.S.writes h).isNone then giveUp s!"{pc}: system call {h}" else
        -- it may look at anything: all that was stored has to be there
        if σ.stale.isEmpty then
          if let some (w, a, x) := due nx then return ← say (.pay w a x) b b
          ends { σ.after E.S h with visit := visitOf E σ nx }
          return ← say (.call h ((List.range 5).map fun i => (σ.regs.getD (i + 1) none).getD (.k 0)).toArray (unitsAt σ) (visitOf E σ nx)) {} {}
        if let some (w, a, x) := σ.stale.findSome? fun s => σ.debt E.L s.1 s.2 then return ← say (.pay w a x) b b
        for s in σ.stale do want s.1 s.2
        say (.pretend { σ with stale := [] }) {} {}
      -- a word that the runtime follows for a call into another program has to be known: one of the values that it had
      let one (x : Vl) (a : UInt64) : BM Say :=
        match (E.seen.led.getD (pc, site.2, a) #[]).toList.filter fun c => !b.past.contains c && (match σ.span x with | some (l, h) => l ≤ c.toNat && c.toNat ≤ h | none => true) with
        | [c] => say (.ask false .eq x (.k c) true false) { asked with past := [] } {}
        | c :: _ => say (.ask false .eq x (.k c) true true) { asked with past := [] } { b with past := c :: b.past }
        | [] => giveUp s!"{pc}: a value that a call follows and no run had"
      if let .invoke rust :: _ := ps then
        if let some i := [1, 2, 3, 4, 5].find? fun i => match σ.regs.getD i none with | some (.k _) => false | _ => true then
          let some x := σ.regs.getD i none | return ← giveUp s!"{pc}: argument {i} of call {h} is not known"
          return ← one x i.toUInt64
        if let (some (.k r1), some (.k r2), some (.k r3), some (.k r4), some (.k r5)) := (σ.reg 1, σ.reg 2, σ.reg 3, σ.reg 4, σ.reg 5) then
          let known (a : UInt64) : Option UInt64 := match σ.find (.k a) .b8 with | some (.k v) => some v | _ => none
          if let some a := (invokeRd rust r1 r2 r3 r4 r5).lost known then
            match σ.find (.k a) .b8 with
            | some x => return ← one x a
            | none =>
              if σ.fresh (.k a) 8 then return ← say (.peek .b8 (.k a)) asked asked
              if let some (w, a, x) := σ.debt E.L a.toNat (a.toNat + 8) then return ← say (.pay w a x) b b
              return ← say (.pretend (← wantIn σ a.toNat (a.toNat + 8))) {} {}
      -- the entries of a table that nobody knows are loaded
      let blind := ps.flatMap fun q => match q with
        | .slices r l => match σ.reg r, σ.reg l with
          | some a, some (.k n) => (List.range (2 * min 64 n.toNat)).filterMap fun i =>
              let b := a.plus (8 * i).toUInt64
              if (σ.find b .b8).isNone && (σ.span b).isSome then some b else none
          | _, _ => []
        | _ => []
      if let b :: _ := blind then
        if σ.fresh b 8 then return ← say (.peek .b8 b) {} {}
        else return ← say (.pretend ((← match σ.span b with | some (lo, hi) => wantIn σ lo (hi + 8) | none => pure σ).peek .b8 b)) {} {}
      -- an argument of which too little is known: a pointer (`false`) or a length
      let open_ (i : Nat) (len : Bool) (x : Option Vl) : List (Nat × Bool × Vl) := match x with
        | some x => if (σ.close x).isNone then [(i, len, x)] else []
        | none => []
      let vague := ((ps ++ (E.S.writes h).getD []).flatMap Part.all).flatMap fun q => match q with
        | .fixed r _ => open_ r.toNat false (σ.reg r)
        | .upTo r l | .table r l => open_ r.toNat false (σ.reg r) ++ open_ l.toNat true (σ.reg l)
        | .place .. | .invoke _ => []
        | .slices r l => match σ.reg r, σ.reg l with
          | some a, some (.k n) => (List.range (min 64 n.toNat)).flatMap fun i =>
              open_ (8 + i) false (σ.find (a.plus (16 * i).toUInt64) .b8) ++ open_ (8 + i) true (σ.find (a.plus (16 * i + 8).toUInt64) .b8)
          | _, _ => []
      if let (i, len, x) :: _ := vague then
        let (r, n) := E.seen.given.getD (pc, i) (0, 0)
        if len then return ← say (.ask false .gt x (.k (lengthBound n)) false true) asked asked else return ← within x (areas E (pc, i) r)
      -- facts that the call reads: what it moves is known then
      let facts := ps.flatMap fun q => match σ.part q with
        | some l => l.filterMap fun r => match r.1 with
          | .k c => if c < 0x400000000 || r.2 > 4096 then none else
            (List.range ((r.2 + 14) / 8)).findSome? fun i =>
              let a := c - c % 8 + (8 * i).toUInt64
              if a ≥ c + r.2.toUInt64 then none else
              let lo := max a c; let hi := min (a + 8) (c + r.2.toUInt64)
              let w := if hi - lo ≥ 8 then MemWidth.b8 else .b1
              ((E.L.once lo w).filter stays).bind fun q => if (σ.find (.k q.1) q.2.1).isNone && (σ.around (.k lo) w).isNone && σ.fresh (.k q.1) q.2.1.bytes.toNat then some q else none
          | .v .. => none
        | none => []
      if let (c, w', x) :: _ := facts then return ← say (.peek w' (.k c)) { b with areas := [(.ne, .v σ.n 0, x)] } {}
      -- how many bytes are moved: where runs always had the same number, that one
      if let (some _, some x@(.v ..), some (some n)) := (E.S.direct h, σ.reg 3, E.seen.lens[site]?) then
        if n ≤ 4096 && (match σ.span x with | some (l, u) => l ≤ n.toNat && n.toNat ≤ u | none => true) then return ← say (.ask false .eq x (.k n) true false) asked asked
      -- and not past the end of the heap
      if let (some _, some a, some n) := (E.S.direct h, σ.reg 1, σ.reg 3) then if let some (l, u) := σ.close a then
        let last := 0x300000000 + E.L.heap
        let most := ((σ.span n).map (·.2)).getD (2 ^ 64)
        if 0x300000000 ≤ l && u < 0x400000000 && u + most > last then
          let t := match n with | .k _ => most | .v .. => min (tightBound (E.seen.given.getD (pc, 3) (0, 0)).2).toNat (if l = u then last - l else 2 ^ 64)
          if t < most then return ← say (.ask false .gt n (.k t.toUInt64) false true) asked asked
          if l < u && l + most ≤ last then return ← say (.ask false .gt (a.plus (0 - l.toUInt64)) (.k (last - most - l).toUInt64) false true) asked asked
      -- a call that the graph can do itself
      let own (a : Vl) (n : Nat) : Bool := match σ.span a with | some (l, h) => l = h && E.L.own l n && !overlaps E.keep l (l + n) | none => false
      let mine (a : Vl) : Bool := match σ.span a with | some (l, h) => l = h || l ≥ 0x400000000 | none => false
      let puts (a : Vl) (xs : List Vl) (n : Nat) (ps : List Piece) : List Piece :=
        if own a n then ps else (ps.zip xs).foldl (init := (([] : List Piece), a)) (fun (l, a) (q, x) => (l ++ [{ q with put := [.store q.w a x] }], a.plus q.w.bytes)) |>.1
      if let (some f, some a, some b, some (.k n)) := (E.S.direct h, σ.reg 1, σ.reg 2, σ.reg 3) then
        let n := n.toNat
        -- A copy that the graph writes out word by word: into an account every word is saved for the journal first, which costs more than the call from 64 bytes
        -- on; into the stack or the heap a word is one or two instructions, and the call that is gone would have ended the tree
        let short := match σ.span a with | some (l, _) => if l / 2 ^ 32 = 2 || l / 2 ^ 32 = 3 then 256 else 64 | none => 64
        if 0 < n && n ≤ 1024 && mine a && (own a n || n ≤ short) then match f, b with
          | .set, .k x =>
            let ps := setPlan n a n
            let ps := puts a (ps.map fun q => .k (fill x.toUInt8 q.w)) n ps
            if (direct E.P E.L E.S σ ps []).isSome then return ← say (.bytes ps []) on on
          | .set, _ => pure ()
          | .compare, _ => if mine b then
              let same := E.seen.same.getD site 0
              -- the bytes were never all the same, and the first two that differed were always so many bytes in: that byte is a word of its own, and what is
              -- before it has to be the same again
              let part : Option Nat := if same = 2 then (match E.seen.parts[site]? with | some (some k) => some k | _ => none) else none
              let mut a' := a; let mut b' := b; let mut left := n; let mut ps := #[]; let mut open_ := false; let mut parted : Option (Vl × Vl) := none
              for _ in List.range n do
                if left > 0 && !open_ then
                  let at_ := n - left
                  let most := match part with | some k => if at_ < k then k - at_ else if at_ = k then 1 else left | none => left
                  match (widths a' (min left most)).find? fun w => (wordOps E.L σ a' w).isSome && (wordOps E.L σ b' w).isSome with
                  | none => open_ := true
                  | some w =>
                    let val (c : Vl) : Option Vl := match σ.find c w with
                      | some x => some x
                      | none => if let some z := σ.first E.L c w then some (.k z) else match σ.around c w with
                        | some (.k z, _, i) => some (.k ((z >>> (8 * i).toUInt64) &&& top w))
                        | _ => none
                    match val a', val b' with
                    | some x, some y =>
                      let consts := match x, y with | .k _, .k _ => true | _, _ => false
                      if part == some at_ then
                        -- the two bytes that differ: two values, of which the graph takes the difference
                        if x == y then open_ := true else parted := some (x, y)
                      else if parted.isNone && x != y && !consts then
                        -- the variable first: what is known of the other one becomes known of it
                        if same = 1 || part.isSome then
                          let (p, q) := match x with | .k _ => (y, x) | .v .. => (x, y)
                          return ← say (.ask false .ne p q false true) on b0
                        else open_ := true
                      ps := ps.push ({ w } : Piece); a' := a'.plus w.bytes; b' := b'.plus w.bytes; left := left - w.bytes.toNat
                    | x, _ =>
                      if same != 1 && part.isNone then open_ := true else
                      let c := if x.isNone then a' else b'
                      if σ.fresh c w.bytes.toNat then return ← say (.peek w c) b0 b0 else open_ := true
              if let some (.k r) := σ.reg 4 then if !open_ && (part.isNone || parted.isSome) then
                -- what is stored: zero, or the difference, which needs an operation or is a value already (`aluVal`)
                let z : Vl := match parted with
                  | some (x, y) => (fold E.P.version false false .sub x y).getD (.v σ.n 0)
                  | none => .k 0
                let last : List GOp := if own (.k r) 4 then [] else [.store .b4 (.k r) z]
                if (direct E.P E.L E.S σ ps.toList last).isSome then return ← say (.bytes ps.toList last) on on
          | _, _ => if mine b then if let some (ps, _) := getPlan E.L n σ b n then if let some (_, xs) := getWords E.L (·.get) ps σ b then
              let ps := puts a xs n ps
              if (direct E.P E.L E.S σ ps []).isSome then return ← say (.bytes ps []) on on
      -- a word that the call may write: the graph stores it first, or nobody knew afterwards what is there
      for q in (E.S.writes h).getD [] do
        for r in (σ.part q).getD [] do
          if let some (lo, hi) := σ.span r.1 then if lo < 0x400000000 then
            if let some (w, a, x) := σ.debt E.L lo (hi + r.2) then
              return ← say (.pay w a x) b b
      let mut σ' := σ
      let mut known := true
      for q in ps.flatMap Part.all do
        match σ.part q with
        | none => known := false
        | some l => for r in l do
            if let some (lo, hi) := σ.span r.1 then
              if lo < hi || r.2 > 4096 then roam lo (hi + r.2)
              if !σ.fresh r.1 r.2 then
                if let some (w, a, x) := σ.debt E.L lo (hi + r.2) then
                  return ← say (.pay w a x) b b
                σ' ← wantIn σ' lo (hi + r.2)
      if !known then giveUp s!"{pc}: what call {h} reads is not known"
      else if σ'.stale != σ.stale then say (.pretend σ') {} {}
      else
        if let some (w, a, x) := due nx then return ← say (.pay w a x) b b
        ends { σ.after E.S h with visit := visitOf E σ nx }
        say (.call h ((List.range 5).map fun i => (σ.regs.getD (i + 1) none).getD (.k 0)).toArray (unitsAt σ) (visitOf E σ nx)) {} {}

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

/-- The known words of a state by their address, to look many of them up. Two addresses with one key are not worth a thought: all here is advice. -/
abbrev Index := Std.HashMap UInt64 Vl

def cellKey (a : Vl) (w : MemWidth) : UInt64 := (match a with | .k c => c | .v i c => c + (i.toUInt64 + 1) * 0x9e3779b97f4a7c15) * 8 + (match w with | .b1 => 0 | .b2 => 1 | .b4 => 2 | .b8 => 3)
def KSt.index (σ : KSt) : Index := σ.cells.foldl (fun m c => m.insertIfNew (cellKey c.a c.w) c.x) (.emptyWithCapacity 256)
def Index.find (m : Index) (a : Vl) (w : MemWidth) : Option Vl := m[cellKey a w]?

/-- The value at a place, in a state; `args`: the parameters there. -/
def KSt.at_ (L : Lims) (σ : KSt) (ix : Index) (args : Array Vl) : Loc → Option Vl
  | .reg r => σ.regs.getD r none
  | .saved k r => (σ.frames[k]?).bind (·.get r)
  | .units => σ.units
  | .cell a w => match ix.find (.k a) w with
    | some x => some x
    | none => (σ.first L (.k a) w).map .k
  | .at_ p c w => (args[p]?).bind fun a => ix.find (a.plus c) w

def argsOf (L : Lims) (t : Tmpl) (σ : KSt) (ix : Index) : Array Vl := t.params.foldl (fun as l => as.push ((σ.at_ L ix as l).getD (.k 0))) #[]

/-- Which parameter a pair of values gets. -/
structure Pairs where
  ids : Std.HashMap (Option Nat × Option Nat × UInt64) (Nat × UInt64) := {}
  params : Array Loc := #[]

def Vl.base : Vl → Option Nat × UInt64
  | .k c => (none, c)
  | .v i c => (some i, c)

/-- The value of both, in the parameters: the same constant, a parameter that is there already moved by a constant, or a new one. -/
def Pairs.of (g : Pairs) (l : Loc) (x y : Vl) : Vl × Pairs :=
  let (i, c) := x.base
  let (j, d) := y.base
  if i.isNone && j.isNone && c = d then (.k c, g) else
  match g.ids[(i, j, c - d)]? with
  | some (p, c0) => (.v p (c - c0), g)
  | none => (.v g.params.size 0, { ids := g.ids.insert (i, j, c - d) (g.params.size, c), params := g.params.push l })

/-- The pair is there already (for addresses). -/
def Pairs.look (g : Pairs) (x y : Vl) : Option Vl :=
  let (i, c) := x.base
  let (j, d) := y.base
  if i.isNone && j.isNone then (if c = d then some (.k c) else none) else (g.ids[(i, j, c - d)]?).map fun (p, c0) => .v p (c - c0)

def meetRanges (a b : List (Nat × Nat)) : List (Nat × Nat) := a.flatMap fun s => b.filterMap fun t => if max s.1 t.1 < min s.2 t.2 then some (max s.1 t.1, min s.2 t.2) else none

/-- Ranges in order, those that touch as one. -/
def tidy (z : List (Nat × Nat)) : List (Nat × Nat) :=
  ((z.toArray.qsort fun a b => a.1 < b.1).foldl (init := []) fun (l : List (Nat × Nat)) s => match l with
    | t :: r => if s.1 ≤ t.2 then (t.1, max t.2 s.2) :: r else s :: l
    | [] => [s]).reverse

/-- Bounds `l` and `h` that keep growing, to `l'` and `h'`: the side that grew goes in steps of pages, and a little behind one (a pointer that was asked for and moved
on is there), and at last to the end of its region. -/
def widen (steps : Bool) (l h l' h' : Nat) : Option (Nat × Nat) :=
  let up (e : Nat) : Nat := if h' = h then h else if !steps then e else if h' % 4096 < 64 then h' / 4096 * 4096 + 63 else h' / 4096 * 4096 + 4095
  if l' ≥ 0x400000000 then some (if l' = l then l else 0x400000000, if h' = h then h else 2 ^ 64 - 1)
  else if l' / 2 ^ 32 = h' / 2 ^ 32 then some (if l' = l then l else l' / 2 ^ 32 * 2 ^ 32, min (up (l' / 2 ^ 32 * 2 ^ 32 + 0xffffffff)) (l' / 2 ^ 32 * 2 ^ 32 + 0xffffffff)) else none

/-- What both the node (`t`) and a state that arrives (`σ`) know. The first time `t` is that state. -/
def join (L : Lims) (t : Tmpl) (σ : KSt) : Tmpl := Id.run do
  let τ := t.σ
  let ix := σ.index
  let args := argsOf L t σ ix
  let mut g : Pairs := {}
  let both (g : Pairs) (l : Loc) (x : Option Vl) : Option Vl × Pairs := match x, σ.at_ L ix args l with
    | some x, some y => let (v, g) := g.of l x y; (some v, g)
    | _, _ => (none, g)
  let mut regs := #[]
  for r in List.range 11 do
    let (v, g') := both g (.reg r) (τ.regs.getD r none)
    g := g'; regs := regs.push v
  let mut frames := #[]
  let mut k := 0
  for f in τ.frames do
    let (ret, g1) := both g (.saved k 0) (some f.ret)
    let (r6, g2) := both g1 (.saved k 1) f.r6
    let (r7, g3) := both g2 (.saved k 2) f.r7
    let (r8, g4) := both g3 (.saved k 3) f.r8
    let (r9, g5) := both g4 (.saved k 4) f.r9
    g := g5; k := k + 1
    frames := frames.push { ret := ret.getD (.k 0), r6, r7, r8, r9, r10 := f.r10 : KFrame }
  let (units, g') := both g .units τ.units
  g := g'
  let mut cells := #[]
  -- constant addresses first, so that the parameters they hold are there for the others
  for c in τ.cells do
    if let .k a := c.a then
      -- a way that knows the word only because nobody wrote there has no such cell to show; both know that much by `zero`
      if (ix.find (.k a) c.w).isSome then
        let (v, g') := both g (.cell a c.w) (some c.x)
        if let some v := v then g := g'; cells := cells.push { a := .k a, w := c.w, x := v : Cell }
  for c in τ.cells do
    if let .v p d := c.a then
      if let some y := args[p]? then
        if let some a := g.look c.a (y.plus d) then
          if let some y := ix.find (y.plus d) c.w then
            if let .v q e := a then
              let (v, g') := g.of (.at_ q e c.w) c.x y
              g := g'; cells := cells.push { a, w := c.w, x := v }
  -- bounds
  let mut bnds := []
  let ix' := τ.index
  let olds := g.params.foldl (fun (as : Array Vl × Array (Option Vl)) l => let x := τ.at_ L ix' as.1 l; (as.1.push (x.getD (.k 0)), as.2.push x)) (#[], #[])
  let news := g.params.foldl (fun (as : Array Vl) l => as.push ((σ.at_ L ix as l).getD (.k 0))) #[]
  let mut grew := false
  for p in List.range g.params.size do
    let x := olds.2[p]!
    let y := news[p]!
    if let (some (l, h), some (l', h')) := (x.bind τ.span, σ.span y) then
      let (a, b) := (min l l', max h h')
      let r := if a = l && b = h then some (a, b) else if t.grown < 3 then some (a, b) else widen (t.grown < 10 && a / 2 ^ 32 = 2) l h a b
      if !(a = l && b = h) then grew := true
      if let some (a, b) := r then if a > 0 || b < 2 ^ 64 - 1 then bnds := ⟨.v p 0, a.toUInt64, b.toUInt64⟩ :: bnds
  return { σ := { pc := τ.pc, regs, frames := frames.toList, units, cells := cells.toList, stale := tidy (τ.stale ++ σ.stale), bnds, zero := tidy (meetRanges τ.zero σ.zero), n := g.params.size },
           params := g.params, grown := if grew then t.grown + 1 else t.grown }

/-- The node as the first state that arrives has it. -/
def Tmpl.first (L : Lims) (σ : KSt) : Tmpl :=
  let t : Tmpl := { σ, params := #[] }
  Id.run do
    let mut g : Pairs := {}
    let put (g : Pairs) (l : Loc) (x : Option Vl) : Option Vl × Pairs := match x with
      | some x => let (v, g) := g.of l x x; (some v, g)
      | none => (none, g)
    let mut regs := #[]
    for r in List.range 11 do
      let (v, g') := put g (.reg r) (σ.regs.getD r none)
      g := g'; regs := regs.push v
    let mut frames := #[]
    let mut k := 0
    for f in σ.frames do
      let (ret, g1) := put g (.saved k 0) (some f.ret)
      let (r6, g2) := put g1 (.saved k 1) f.r6
      let (r7, g3) := put g2 (.saved k 2) f.r7
      let (r8, g4) := put g3 (.saved k 3) f.r8
      let (r9, g5) := put g4 (.saved k 4) f.r9
      g := g5; k := k + 1
      frames := frames.push { ret := ret.getD (.k 0), r6, r7, r8, r9, r10 := f.r10 : KFrame }
    let (units, g') := put g .units σ.units
    g := g'
    let mut cells := #[]
    for c in σ.cells do
      if let .k a := c.a then
        let (v, g') := g.of (.cell a c.w) c.x c.x
        g := g'; cells := cells.push { a := .k a, w := c.w, x := v : Cell }
    for c in σ.cells do
      if let .v .. := c.a then
        if let some (.v q e) := g.look c.a c.a then
          let (v, g') := g.of (.at_ q e c.w) c.x c.x
          g := g'; cells := cells.push { a := .v q e, w := c.w, x := v }
    let mut bnds := []
    let ix := σ.index
    let vals := g.params.foldl (fun (as : Array Vl) l => as.push ((σ.at_ L ix as l).getD (.k 0))) #[]
    for p in List.range g.params.size do
      if let some (a, b) := σ.span vals[p]! then if a > 0 || b < 2 ^ 64 - 1 then bnds := ⟨.v p 0, a.toUInt64, b.toUInt64⟩ :: bnds
    return { t with σ := { pc := σ.pc, regs, frames := frames.toList, units, cells := cells.toList, stale := tidy σ.stale, bnds, zero := tidy σ.zero, n := g.params.size }, params := g.params }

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
def bring (E : BEnv) (σ : KSt) : KSt := { σ with cells := σ.cells.filter fun c => match c.a with | .k a => E.seen.needs σ.pc a c.w.bytes.toNat | .v .. => true }

/-- Words of the stack and the heap that a state knows and has not stored, and that `ix` knows nothing of. -/
def KSt.lost (σ : KSt) (ix : Index) : List (Nat × Nat) := σ.cells.filterMap fun c => match c.a with
  | .k a => let l := a.toNat; let h := l + c.w.bytes.toNat; if ownRange l && overlaps σ.stale l h && (ix.find c.a c.w).isNone then some (l, h) else none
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
        w := { w with ids := w.ids.insert (keyOf E σ) i, tmpls := w.tmpls.push (Tmpl.first E.L σ), trees := w.trees.push default, visits := w.visits.push ((w.visits.getD j {}).insert (σ.pc, callersOf E σ) σ.visit) }
        todo := i :: todo
      | some i =>
        let t := w.tmpls[i]!
        let t' := join E.L t σ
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
    let w := settle E 20000 [0] { ids := ({} : Std.HashMap NKey Nat).insert (keyOf E s0) 0, tmpls := #[Tmpl.first L s0], trees := #[default], visits := #[{}] }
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
