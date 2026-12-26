-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionTapeWitness
import Trjitt.Decompile.FissionTreeWitness
import Trjitt.Decompile.TapeHost
import Trjitt.Decompile.TapeWitness

/-! What the values of a graph read of the accounts (`pureReads` of `Trjitt/Decompile/TapeStampSpec.lean`, one pass over the nodes)
    against a walk of every value as a tree, which is what the table stands for and takes exponential time where nodes are shared;
    and paths of values that share much, lowered with their stamped entry. Run with
    tests/run_lean.sh tests/TapeStampReads.lean -/

open Trjitt.Sbpf Trjitt.Decompile.FissionCert Trjitt.Decompile.TapeCode
open Trjitt.Decompile.FissionCert.Witness (certOf tape low)

def seqM (l : List (Option (List (Nat × UInt64)))) : Option (List (Nat × UInt64)) :=
  l.foldl (fun a b => match a, b with | some a, some b => some (a ++ b) | _, _ => none) (some [])

/-- The leaves of `v` as a tree, each load by itself. -/
partial def treeReads (D : Dag) (v : Nat) : Option (List (Nat × UInt64)) :=
  if v < D.nc then some []
  else match D.nds[v - D.nc]? with
    | some (.op (.load w a)) =>
      let slot := a / 2 ^ 24
      let off := a % 2 ^ 24
      let n := w.bytes.toNat
      if slot < 126 && 8 ≤ off && off + n ≤ 2 ^ 24 then some [(slot, (List.range n).foldl (fun m i => m ||| ((1 : UInt64) <<< ((off + i) / 8 % 64).toUInt64)) 0)]
      else if slot == 126 && off / 32 < 126 && off % 32 + n ≤ 32 then some [(off / 32, 0)]
      else none
    | some (.op (.bin _ a b)) => if a < v && b < v then seqM [treeReads D a, treeReads D b] else none
    | some (.op (.un _ a)) => if a < v then treeReads D a else none
    | some (.sumeq A B) => if (A ++ B).all (· < v) then seqM ((A ++ B).map (treeReads D)) else none
    | _ => none

/-- A list of reads as a function of the account. -/
def asSet (l : List (Nat × UInt64)) : List (Option UInt64) :=
  (List.range 128).map fun a => (l.filter (·.1 == a)).foldl (fun m r => some (m.getD 0 ||| r.2)) none

def once (l : List (Nat × UInt64)) : Bool := (l.map (·.1)).eraseDups.length == l.length

/-- How many values are pure, or `none` where the table and the trees differ. -/
def agree (D : Dag) : Option Nat :=
  let R := pureReads D
  if R.size != D.nds.size then none
  else (List.range (D.nc + D.nds.size + 2)).foldl (init := some 0) fun n v => match n, valReads D.nc R v, treeReads D v with
    | some n, some a, some b => if once a && asSet a == asSet b then some (n + 1) else none
    | some n, none, none => some n
    | _, _, _ => none

def widths : Array MemWidth := #[.b1, .b2, .b4, .b8]

/-- A graph whose operands are mostly the last few values: heavy sharing. Now and then a load that is not pure, or an operand that
    comes later. -/
def randomDag (g0 : StdGen) (n : Nat) : Dag × StdGen := Id.run do
  let mut g := g0
  let mut nds : Array Nd := #[]
  let nc := 3
  for i in [0:n] do
    let mut r : Array Nat := #[]
    for _ in [0:6] do
      let (x, g') := stdNext g
      g := g'
      r := r.push (x / 7)
    let v := nc + i
    let near (x : Nat) : Nat := if x % 97 == 0 then v + x % 3 else if x % 5 == 0 then x / 5 % v else v - 1 - (x / 5 % min 3 v)
    let w := widths[r[1]! % 4]!
    nds := nds.push <| match r[0]! % 12 with
      | 0 | 1 => .op (.load w (r[2]! % 4 * 2 ^ 24 + 8 + r[3]! % 600))
      | 2 => .op (.load w (126 * 2 ^ 24 + r[2]! % 160))
      | 3 => if r[2]! % 8 == 0 then .op (.load w (r[3]! % 3 * 2 ^ 24 + r[4]! % 12)) else .op (.un .neg (near r[3]!))
      | 4 => .sumeq [near r[1]!, near r[2]!, near r[3]!] [near r[4]!, near r[5]!]
      | 5 => .op (.un .neg (near r[1]!))
      | _ => .op (.bin .add (near r[1]!) (near r[2]!))
  return ({ consts := #[0, 1, 2], nds }, g)

/-- A load of account 2 and `n` nodes, each of the one before it twice. -/
def chain (n : Nat) : Dag :=
  { consts := #[0], nds := (Array.range n).foldl (fun a i => a.push (.op (.bin .add (1 + i) (1 + i)))) #[.op (.load .b8 (2 * 2 ^ 24 + 16))] }

/-- The path `Witness.up`, on account 1, behind a guard on such a chain over the word at `off` of account 2. -/
def deepTape (n off : Nat) : FissionTape :=
  let c := 3
  let chain := (Array.range n).map fun i => FissionOp.bin .add (c + i) (c + i)
  let v := c + 1 + n
  let word := 2 ^ 24 + 8
  { consts := #[200, 1, 6]
    ops := #[.load .b8 (2 * 2 ^ 24 + off)] ++ chain ++ #[.bin .ltu (v - 1) 0, .guard v true, .load .b8 word, .bin .ltu (v + 2) 0, .guard (v + 3) true, .bin .add (v + 2) 1, .store .b8 (v + 5) word, .out 2 0]
    calls := #[], ros := #[] }

def say (n : String) (ok : Bool) : IO UInt32 := do IO.println s!"{n}: {if ok then "ok" else "WRONG"}"; return if ok then 0 else 1

def main : IO UInt32 := do
  let mut bad : UInt32 := 0
  let cw := Trjitt.Decompile.TapeCode.Witness.dag
  bad := bad ||| (← say "the graph of TapeWitness" (agree cw == some 7))
  for (n, ts) in [("TapeWitness", #[Trjitt.Decompile.TapeCode.Witness.up, Trjitt.Decompile.TapeCode.Witness.full]), ("FissionTapeWitness", #[(certOf tape 6 #[] 0).tape]),
      ("FissionTapeWitness, both ways", #[(certOf tape 6 #[] 0).tape, (certOf low 4 #[] 1).tape])] do
    match mergeTapes ts with
    | .ok p => bad := bad ||| (← say s!"the tapes of {n}" ((agree p.dag).any (· > p.dag.nc)))
    | .error e => bad := bad ||| (← say s!"the tapes of {n}: {e}" false)
  let mut g := mkStdGen 20261226
  let mut pure := 0
  let mut all := 0
  let mut wrong := 0
  for i in [0:4000] do
    let (D, g') := randomDag g (4 + i % 13)
    g := g'
    all := all + D.nds.size
    match agree D with
    | some n => pure := pure + (n - D.nc)
    | none => wrong := wrong + 1
  bad := bad ||| (← say s!"4000 random graphs, {pure} of {all} nodes pure" (wrong == 0 && pure * 4 > all && pure < all))
  let D := chain 40
  bad := bad ||| (← say "a chain of 40 nodes, each used twice, reads one word" (valReads D.nc (pureReads D) (D.nc + 40) == some [(2, 4)]))
  let D := chain 20000
  bad := bad ||| (← say "and one of 20000" (valReads D.nc (pureReads D) (D.nc + 20000) == some [(2, 4)]))
  -- the masks as a host has them: bit i % 64 for the word at 8 * i, also behind the first 512 bytes
  for (off, mask) in [(16, (4 : UInt64)), (504, 0x8000000000000000), (512, 1), (560, 64), (4660, 192)] do
    match lowerTapes #[] #[deepTape 40 off] with
    | .error e => bad := bad ||| (← say s!"a path behind such a chain over the word at {off}: {e}" false)
    | .ok r => bad := bad ||| (← say s!"a path behind such a chain over the word at {off} has a stamped entry" (r.stamped.any fun s => s.accts == #[(2, mask)] && s.assumed.length == 1))
  return bad
