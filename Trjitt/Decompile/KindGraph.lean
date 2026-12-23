-- SPDX-License-Identifier: Apache-2.0
import Trjitt.SbpfSem

/-!
# Merged graphs

What a kept kind of runs is made of: nodes where paths meet, and between them trees of operations on values and on guest memory. A
branch keeps both sides where both were seen; a side nobody saw, and a check that fails, is a `miss`.

* `Vl`: a constant, or a variable plus a constant. Variables belong to one node: its parameters, then what its operations give.
* `GTree`: operations, branches, and an end: a jump to a node with its arguments, the program's end, or a miss. A branch need not be the
  program's: it may ask for a return address, the target of a `callx` or a range, so that what follows knows it. So a function that several
  places call is nodes like any other, with the place to return to as a parameter.
* `call`: a system call ends a tree. Its handler sees `r1` to `r5`, the units, the graph's memory and the return data; what it answers and
  the units it leaves are two more parameters of the node that goes on.
* `grun`: the graph on a memory. `none` is a miss (or the end of the fuel): then the graph says nothing.
-/

namespace Trjitt.Decompile.Kind
open Sbpf

inductive Vl where
  | k (c : UInt64)
  | v (i : Nat) (c : UInt64)
  deriving DecidableEq, Repr, Inhabited

abbrev Vals := Array UInt64

def Vl.ev (ρ : Vals) : Vl → UInt64
  | .k c => c
  | .v i c => ρ.getD i 0 + c

/-- The value and a constant. -/
def Vl.plus : Vl → UInt64 → Vl
  | .k c, d => .k (c + d)
  | .v i c, d => .v i (c + d)

/-- Its variable is one of the first `n`. -/
def Vl.ok (n : Nat) : Vl → Bool
  | .k _ => true
  | .v i _ => i < n

inductive GOp where
  /-- An operation of the machine (`imm`: its second operand was in the instruction); a miss where the machine faults. -/
  | alu (w32 imm : Bool) (op : AluOp) (a b : Vl)
  | endian (e : EndianKind) (a : Vl)
  | load (w : MemWidth) (a : Vl)
  | store (w : MemWidth) (a x : Vl)
  deriving DecidableEq, Repr, Inhabited

inductive GTree where
  | op (o : GOp) (k : GTree)
  | br (w32 : Bool) (c : JmpCond) (a b : Vl) (yes no : GTree)
  | jump (j : Nat) (args : Array Vl)
  | done (r0 units : Vl)
  /-- System call `h` with `regs` in `r1 .. r5`; then node `j`, where `.v n` and `.v (n + 1)` of `args` are the answer and the units,
  `n` the number of variables here. -/
  | call (h : UInt32) (regs : Array Vl) (units : Vl) (j : Nat) (args : Array Vl)
  | miss
  deriving Repr, Inhabited

/-- Node 0 is where the program starts. -/
structure Graph where
  nodes : Array GTree
  deriving Inhabited

/-! ## What a graph does -/

def aluV (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : UInt64) : Option UInt64 :=
  if w32 then evalAlu32 ver op imm a b else evalAlu64 ver op imm a b

def jccV (w32 : Bool) (c : JmpCond) (a b : UInt64) : Bool := if w32 then evalJcc32 c a b else evalJcc64 c a b

def gop (ver : Version) (ρ : Vals) (m : GuestMem) : GOp → Option (Vals × GuestMem)
  | .alu w32 imm op a b => (aluV ver w32 imm op (a.ev ρ) (b.ev ρ)).map fun x => (ρ.push x, m)
  | .endian e a => some (ρ.push (evalEndian e (a.ev ρ)), m)
  | .load w a => (m.load w (a.ev ρ)).map fun x => (ρ.push x, m)
  | .store w a x => (m.store w (a.ev ρ) (x.ev ρ)).map fun m' => (ρ, m')

inductive Res where
  | jump (j : Nat) (ρ : Vals) (m : GuestMem)
  | done (r0 units : UInt64) (m : GuestMem)
  | call (h : UInt32) (regs : Array UInt64) (units : UInt64) (j : Nat) (args : Array Vl) (ρ : Vals) (m : GuestMem)

def gtree (ver : Version) : GTree → Vals → GuestMem → Option Res
  | .op o t, ρ, m => (gop ver ρ m o).bind fun q => gtree ver t q.1 q.2
  | .br w32 c a b yes no, ρ, m => if jccV w32 c (a.ev ρ) (b.ev ρ) then gtree ver yes ρ m else gtree ver no ρ m
  | .jump j args, ρ, m => some (.jump j (args.map (·.ev ρ)) m)
  | .done r u, ρ, m => some (.done (r.ev ρ) (u.ev ρ) m)
  | .call h regs u j args, ρ, m => some (.call h (regs.map (·.ev ρ)) (u.ev ρ) j args ρ m)
  | .miss, _, _ => none

/-- From node to node, up to a call or the end. -/
def gseg (ver : Version) (G : Graph) : Nat → Nat → Vals → GuestMem → Option Res
  | 0, _, _, _ => none
  | n + 1, j, ρ, m =>
    match gtree ver (G.nodes.getD j .miss) ρ m with
    | some (.jump j' ρ' m') => gseg ver G n j' ρ' m'
    | r => r

/-- What a system call finds: `r1 .. r5`, the units, the memory and the return data. -/
def seen (regs : Array UInt64) (units : UInt64) (m : GuestMem) (rd rp : ByteArray) : VmState :=
  { regs := #[0, regs.getD 0 0, regs.getD 1 0, regs.getD 2 0, regs.getD 3 0, regs.getD 4 0, 0, 0, 0, 0, 0], pc := 0, cu := units.toInt64, frames := #[], mem := m,
    returnData := rd, returnProgramId := rp }

/-- What a graph gives. -/
structure Outcome where
  r0 : UInt64
  units : UInt64
  mem : GuestMem
  returnData : ByteArray
  returnProgramId : ByteArray

/-- **The graph**: what the program returns, the units left, the memory and the return data, or a miss. `f`: fuel between calls. -/
def grun (ver : Version) (sys : SyscallHandler) (G : Graph) (f : Nat) : Nat → Nat → Vals → GuestMem → ByteArray → ByteArray → Option Outcome
  | 0, _, _, _, _, _ => none
  | n + 1, j, ρ, m, rd, rp =>
    match gseg ver G f j ρ m with
    | some (.done r u m') => some ⟨r, u, m', rd, rp⟩
    | some (.call h regs u j' args ρ' m') =>
      if u.toNat < 2 ^ 63 then
        match sys h (seen regs u m' rd rp) with
        | .cont q => grun ver sys G f n j' (args.map (·.ev ((ρ'.push q.regs[0]!).push q.cu.toUInt64))) q.mem q.returnData q.returnProgramId
        | .halt _ _ => none
      else none
    | _ => none

end Trjitt.Decompile.Kind
