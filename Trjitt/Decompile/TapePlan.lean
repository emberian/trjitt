-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeCopy

/-!
# Paths of one structure, merged

`mergeTapes` puts the values of some tapes into one graph, each value once, and what the tapes rest on into one tree: facts that all paths
below share are tested once, and where two paths want the opposite of one value the tree forks. A path that cannot be joined with the
first is left out. Nothing here is trusted: `codeOk` holds the result against every tape.
-/

namespace Trjitt.Decompile.FissionCert
deriving instance Hashable for BinOp
deriving instance Hashable for UnOp
deriving instance Hashable for FissionOp
deriving instance Hashable for CallSpec
end Trjitt.Decompile.FissionCert

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert
deriving instance Hashable for Nd
deriving instance Hashable for Fact

structure DagSt where
  consts : Array UInt64 := #[]
  cidx : Std.HashMap UInt64 Nat := {}
  nds : Array Nd := #[]
  nidx : Std.HashMap Nd Nat := {}

def DagSt.const (s : DagSt) (c : UInt64) : DagSt :=
  if s.cidx.contains c then s else
    let i := s.consts.size
    { s with consts := s.consts.push c, cidx := s.cidx.insert c i }

/-- The number of a node, a new one if it is not there. -/
def nodeNum (n : Nd) : StateM DagSt Nat := do
  let s ← get
  match s.nidx[n]? with
  | some i => return s.consts.size + i
  | none =>
    -- the sizes first: who still has `s` behind `set` makes it copy all nodes
    let i := s.nds.size
    let nc := s.consts.size
    set { s with nds := s.nds.push n, nidx := s.nidx.insert n i }
    return nc + i

/-- A tape in the graph: its numbers, and what it rests on, in order. -/
def placeTape (t : FissionTape) (zero : Nat) : ExceptT String (StateM DagSt) (Num × Array Fact) := do
  let s ← get
  let mut num : Num := t.consts.map fun c => s.cidx.getD c 0
  let nc := s.consts.size
  let mut facts : Array Fact := #[]
  let mut seen : Std.HashMap Fact Unit := {}
  let mut m : Sums := {}
  for o in t.ops do
    let r := at! num
    let mut x := zero
    let mut f : Option Fact := none
    match o with
    | .load .. => x ← nodeNum (.op o)
    | .bin op a b => x ← nodeNum (.op (.bin op (r a) (r b)))
    | .un op a => x ← nodeNum (.op (.un op (r a)))
    | .loadx w a b => x ← nodeNum (.op (.loadx w a (r b)))
    | .range a b c => x := r a; f := some (.within (r a) (r b) (r c))
    | .guard a pol => f := some (.cond (r a) pol)
    | .call j => match t.calls[j]? with
      | some c => x ← nodeNum (.call (renamed num c)); f := some (.called (x - nc)); m := { m with cur := some (j, x - nc) }
      | none => throw "a call of nothing"
    | .callout q _ => match m.cur with
      | some (_, n) => x ← nodeNum (.res q n)
      | none => throw "a result of nothing"
    | .accz => m := { m with a := [], b := [] }
    | .acca a => m := { m with a := r a :: m.a }
    | .accb a => m := { m with b := r a :: m.b }
    | .acceq => x ← nodeNum (.sumeq m.a m.b)
    | .roload w a p => x ← nodeNum (.ro w (r a) (t.ros.getD p 0)); f := some (.inData (x - nc))
    | .nop | .store .. | .storex .. | .out .. => pure ()
    num := num.push x
    if let some g := f then if !seen.contains g then
      seen := seen.insert g ()
      facts := facts.push g
  return (num, facts)

inductive Tr where
  | leaf (n : Nat)
  | test (f : Fact) (k : Tr)
  | fork (a : Nat) (pol : Bool) (go jump : Tr)
  deriving Inhabited

def Fact.opposite : Fact → Option Fact
  | .cond a pol => some (.cond a !pol)
  | _ => none

/-- A path on its way: its number and what it still rests on. -/
abbrev Way := Nat × List Fact

partial def growTree : List Way → Tr
  | [] => .leaf 0
  | [(n, fs)] => fs.foldr .test (.leaf n)
  | (n, []) :: _ => .leaf n
  | (n, f :: fs) :: ws =>
    let has (g : Fact) (w : Way) := w.2.contains g
    if ws.all (has f) then .test f (growTree ((n, fs) :: ws.map fun w => (w.1, w.2.erase f)))
    else
      -- the first of what the first path rests on that settles something; a call that is not made by all comes after it
      let settles (g : Fact) : Bool := match g.opposite with
        | some o => ws.any (has o) && ws.all fun w => has g w || has o w
        | none => false
      -- nothing it needs may still be to come: only what stands before the next call may be drawn forward
      let near := (f :: fs).takeWhile fun g => match g with | .called _ | .inData _ | .within .. => false | _ => true
      match near.find? settles with
      | some (.cond a pol) =>
        let g := Fact.cond a pol
        let o := Fact.cond a !pol
        let same := ws.filter (has g)
        let other := ws.filter (has o)
        .fork a pol (growTree ((n, (f :: fs).erase g) :: same.map fun w => (w.1, w.2.erase g))) (growTree (other.map fun w => (w.1, w.2.erase o)))
      | _ =>
        let stay := ws.filter (has f)
        .test f (growTree ((n, fs) :: stay.map fun w => (w.1, w.2.erase f)))

def Tr.leaves : Tr → List Nat
  | .leaf n => [n]
  | .test _ k => k.leaves
  | .fork _ _ a b => a.leaves ++ b.leaves

structure Plan where
  dag : Dag
  paths : Array Path
  tree : Tr
  deriving Inhabited

def mergeTapes (ts : Array FissionTape) : Except String Plan := do
  let s0 := ts.foldl (fun s t => t.consts.foldl DagSt.const s) (({} : DagSt).const 0)
  let go : ExceptT String (StateM DagSt) (Array (Num × Array Fact)) := ts.mapM fun t => placeTape t (s0.cidx.getD 0 0)
  let (r, s) := go.run.run s0
  let ps ← r
  let ways := (List.range ps.size).map fun i => (i, ps[i]!.2.toList)
  return { dag := { consts := s.consts, nds := s.nds }, paths := (Array.range ts.size).map fun i => { t := ts[i]!, num := ps[i]!.1 }, tree := growTree ways }

end Trjitt.Decompile.TapeCode
