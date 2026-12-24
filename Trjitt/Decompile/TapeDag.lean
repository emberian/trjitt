-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.FissionTapeCheck

/-!
# The values of kept paths, as one graph

Paths of one structure share much of what they compute. `Dag` has every value once, whichever path needs it, and says nothing of
which path is taken: that is in facts (`Fact`), which the code of a path tests as it goes. `leafOk` says that a tape is a path of
the graph: each of its operations is a node of it, and all that the tape's guards ask for is among the facts tested.
`TapeDagSound.lean` proves what that is worth.
-/

namespace Trjitt.Decompile.FissionCert
deriving instance DecidableEq for CallSpec
end Trjitt.Decompile.FissionCert

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

/-- Where the stack of a run starts, and how long it is. (Not to be unfolded in proofs that do not ask for it.) -/
@[irreducible] def stackAt : Nat := 0x200000000
@[irreducible] def stackLen : Nat := 262144

/-- A value. Operands are value numbers: the constants, then the nodes. -/
inductive Nd where
  /-- A LOAD, LOADX, or an operation of one or two operands. -/
  | op (o : FissionOp)
  /-- Whether two sums of words are the same modulo `2^128`; the last term of each first. -/
  | sumeq (A B : List Nat)
  /-- What a call gives in `r0`. -/
  | call (c : CallSpec)
  /-- Result `k` of the call at node `i`, or, past the last, the instructions it took. -/
  | res (k i : Nat)
  /-- Read-only data of program `p` at the address `a`. -/
  | ro (w : MemWidth) (a p : Nat)
  deriving DecidableEq, Inhabited

structure Dag where
  consts : Array UInt64
  nds : Array Nd
  deriving Inhabited

def Dag.nc (D : Dag) : Nat := D.consts.size

/-- What a path rests on. -/
inductive Fact where
  | cond (a : Nat) (pol : Bool)
  /-- `a - b ≤ c`. -/
  | within (a b c : Nat)
  /-- The call at node `i` ends as calls of its kind do. -/
  | called (i : Nat)
  /-- The address at node `i` is one of the data. -/
  | inData (i : Nat)
  deriving DecidableEq, Repr, Inhabited

def pureOp : FissionOp → Bool
  | .load .. | .bin .. | .un .. | .loadx .. => true
  | _ => false

def Nd.refs : Nd → List Nat
  | .op o => o.refs
  | .sumeq A B => A ++ B
  | .call c => c.regs.toList ++ c.ins.toList.map (·.2.2)
  | .res .. => []
  | .ro _ a _ => [a]

/-- Every node is made of what comes before it. -/
def Dag.ok (D : Dag) : Bool :=
  (List.range D.nds.size).all fun i => (D.nds[i]!.refs.all fun a => a < D.nc + i) &&
    match D.nds[i]! with
    | .op o => pureOp o
    | .res _ j => decide (j < i) && (match D.nds[j]! with | .call _ => true | _ => false)
    | _ => true

/-! ## A tape as a path of the graph -/

/-- The number in the graph of the tape's value `k`. -/
abbrev Num := Array Nat
def at! (num : Num) (k : Nat) : Nat := num.getD k 0

def renamed (num : Num) (c : CallSpec) : CallSpec :=
  { c with regs := c.regs.map (at! num), ins := c.ins.map fun q => (q.1, q.2.1, at! num q.2.2) }

/-- Value `x` of the graph is the node `n`. -/
def isNode (D : Dag) (x : Nat) (n : Nd) : Bool := decide (D.nc ≤ x ∧ x - D.nc < D.nds.size) && decide (D.nds[x - D.nc]! = n)
def isZero (D : Dag) (x : Nat) : Bool := decide (x < D.nc) && D.consts.getD x 1 == 0

/-- Where the walk over a tape stands: the sums since the last ACCZ and the last call, as its number and its node. -/
structure Sums where
  a : List Nat := []
  b : List Nat := []
  cur : Option (Nat × Nat) := none

/-- Operation `o` of the tape, which defines the value `k`. -/
def embOp (D : Dag) (t : FissionTape) (num : Num) (fs : List Fact) (k : Nat) (m : Sums) (o : FissionOp) : Option Sums :=
  let x := at! num k
  let r := at! num
  match o with
  | .load w a => if isNode D x (.op (.load w a)) then some m else none
  | .bin op a b => if isNode D x (.op (.bin op (r a) (r b))) then some m else none
  | .un op a => if isNode D x (.op (.un op (r a))) then some m else none
  | .loadx w at' b => if isNode D x (.op (.loadx w at' (r b))) then some m else none
  | .range a b c => if x = r a ∧ fs.contains (.within (r a) (r b) (r c)) then some m else none
  | .guard a pol => if isZero D x ∧ fs.contains (.cond (r a) pol) then some m else none
  | .call j => match t.calls[j]? with
    | some c => if isNode D x (.call (renamed num c)) ∧ fs.contains (.called (x - D.nc)) then some { m with cur := some (j, x - D.nc) } else none
    | none => none
  | .callout q j => match m.cur with
    | some (j', n) => if j = j' ∧ isNode D x (.res q n) then some m else none
    | none => none
  | .accz => if isZero D x then some { m with a := [], b := [] } else none
  | .acca a => if isZero D x then some { m with a := r a :: m.a } else none
  | .accb a => if isZero D x then some { m with b := r a :: m.b } else none
  | .acceq => if isNode D x (.sumeq m.a m.b) then some m else none
  | .roload w a p => if isNode D x (.ro w (r a) (t.ros.getD p 0)) ∧ fs.contains (.inData (x - D.nc)) then some m else none
  | .nop | .store .. | .storex .. | .out .. => if isZero D x then some m else none

def emb (D : Dag) (t : FissionTape) (num : Num) (fs : List Fact) : List FissionOp → Nat → Sums → Bool
  | [], _, _ => true
  | o :: l, k, m => match embOp D t num fs k m o with
    | some m => emb D t num fs l (k + 1) m
    | none => false

/-- **The tape is a path of the graph**, on which the facts `fs` have been tested. -/
def leafOk (D : Dag) (t : FissionTape) (num : Num) (fs : List Fact) : Bool :=
  tapeOk t && (List.range t.consts.size).all (fun k => decide (at! num k < D.nc) && D.consts.getD (at! num k) 0 == t.consts.getD k 0) &&
    emb D t num fs t.ops.toList t.consts.size { a := [], b := [], cur := none }

end Trjitt.Decompile.TapeCode
