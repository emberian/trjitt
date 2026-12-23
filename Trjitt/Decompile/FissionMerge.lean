-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.FissionRecord
import Trjitt.Decompile.FissionTree

/-!
# Recordings into a tree

Two recordings of one program on accounts of one shape do the same until a comparison comes out
differently, or a value was fixed that differs. `mergeCerts` puts them into one `Tree`
(`FissionTree.lean`) that has their common beginning once. Where one fixed a value to `k` and another did
not, the tree asks whether it is `k`: so the second path learns one thing more than it was recorded
with, which leaves it as true as it was.

Neither is trusted: the tree is for `certifyFissionTree` to judge.
-/

namespace Trjitt.Decompile.FissionCert.Record

/-- The operands of an operation, each changed by `f`. -/
def mapRefs (f : Nat → Nat) : FissionOp → FissionOp
  | .bin op a b => .bin op (f a) (f b)
  | .un op a => .un op (f a)
  | .acca a => .acca (f a)
  | .accb a => .accb (f a)
  | .guard a p => .guard (f a) p
  | .store w a at' => .store w (f a) at'
  | .out a s => .out (f a) s
  | .roload w a p => .roload w (f a) p
  | .range a b c => .range (f a) (f b) (f c)
  | .loadx w at' b => .loadx w at' (f b)
  | .storex w a b at' => .storex w (f a) (f b) at'
  | o => o

/-- A recording on its way into a tree: its operations with the common constants, those from where the
tree stands on, and how far their values have moved: a value from number `«from»` on is `by'` further. -/
structure Path where
  leaf : Nat
  ops : Array FissionOp
  i : Nat := 0
  /-- The value number the tree gave each of its operations so far. -/
  num : Array Nat := #[]

def Path.next (p : Path) (nc : Nat) : Option FissionOp :=
  (p.ops[p.i]?).map (mapRefs fun a => if a < nc then a else p.num.getD (a - nc) 0)

def Path.step (p : Path) (n : Nat) : Path := { p with i := p.i + 1, num := p.num.push n }

/-- A path that fixes a value next: the operation that compares, and the guard on it. -/
def Path.fixes (p : Path) (nc : Nat) : Option (Nat × Nat) :=
  match p.next nc, p.ops[p.i + 1]? with
  | some (.bin .eq x k), some (.guard g true) => if k < nc ∧ g = nc + p.i then some (x, k) else none
  | _, _ => none

/-- The tree of the paths `ps`, whose next value is number `n`. The first is the one that goes on where nothing tells
them apart. -/
def build (nc : Nat) : Nat → Nat → List Path → Tree
  | 0, _, _ => .miss
  | _, _, [] => .miss
  | fuel + 1, n, p :: ps =>
    match p.next nc with
    | none => .leaf p.leaf
    | some (.guard a pol) =>
      let same := ps.filter fun q => q.next nc = some (.guard a pol)
      let other := ps.filter fun q => q.next nc = some (.guard a (!pol))
      if other.isEmpty then .op (.guard a pol) (build nc fuel (n + 1) ((p :: same).map (·.step n)))
      else
        let x := build nc fuel (n + 1) ((p :: same).map (·.step n))
        let y := build nc fuel (n + 1) (other.map (·.step n))
        if pol then .branch a x y else .branch a y x
    | some o =>
      let same := ps.filter fun q => q.next nc = some o
      match p.fixes nc with
      | none => .op o (build nc fuel (n + 1) ((p :: same).map (·.step n)))
      | some (x, _) =>
        -- the others that fix the same value, to something else
        let other := ps.filter fun q => q.next nc ≠ some o ∧ (q.fixes nc).any (·.1 = x)
        if other.isEmpty then .op o (build nc fuel (n + 1) ((p :: same).map (·.step n)))
        else .op o (.branch n (build nc fuel (n + 2) ((p :: same).map fun q => (q.step n).step (n + 1))) (build nc fuel (n + 2) other))

/-- One table of constants for all, and the operations renumbered to it. -/
def shareConsts (ts : Array FissionTape) : Array UInt64 × Array (Array FissionOp) :=
  let (cs, idx) := ts.foldl (init := (#[], ({} : Std.HashMap UInt64 Nat))) fun a t =>
    t.consts.foldl (init := a) fun (cs, idx) c => if idx.contains c then (cs, idx) else (cs.push c, idx.insert c cs.size)
  (cs, ts.map fun t => t.ops.map (mapRefs fun a => if a < t.consts.size then idx.getD (t.consts.getD a 0) 0 else cs.size + (a - t.consts.size)))

/-- The recordings `cs`, all of one shape, as one tree; its leaf `i` is recording `i`. -/
def mergeCerts (cs : Array Cert) : TreeCert :=
  let (consts, ops) := shareConsts (cs.map (·.tape))
  let c := cs.getD 0 default
  let paths := (List.range cs.size).map fun i => { leaf := i, ops := ops.getD i #[] : Path }
  let fuel := ops.foldl (fun n o => n + o.size) 1 + cs.size
  { tape := { consts, ops := #[], calls := #[], ros := c.tape.ros }, tree := build consts.size fuel consts.size paths, shape := c.shape
    limit := cs.foldl (fun n c => max n c.limit) 0, ends := cs.map fun c => (c.wins, c.code) }

end Trjitt.Decompile.FissionCert.Record
