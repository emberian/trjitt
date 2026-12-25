-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapeCallee

/-!
# The code of kept paths, and its check

What runs when paths are compiled: a program that computes the values of a graph (`Dag`) that its paths need, tests what they rest on,
and ends with `r0 = 1 + n` when path `n` holds, or with 0. It works on `r0 .. r9` and the 512 words of one stack frame; it reads the
accounts from a copy of their words in that frame, or where they are mapped (`accountsAt`), and it writes only the stack: what a path
stores is in the frame when it ends (`Leaf.puts`).

The notes that come with the code (`Acts`) say what each piece is for, and `walk` follows the code with them, over both sides of
every fork. `codeOk` is the check, and is all that has to be believed. `TapeSym.lean` .. `TapeCompiled.lean` prove what it is worth
(`code_sound`).
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

/-! ## What a place holds -/

inductive Sx where
  | v (k : Nat)
  | lit (c : UInt64)
  /-- `w` bytes of the accounts' memory. -/
  | mem (w : MemWidth) (a : Nat)
  | alu (w32 imm : Bool) (op : AluOp) (a b : Sx)
  | endian (e : EndianKind) (a : Sx)
  deriving DecidableEq, Repr, Inhabited

def aluVal (w32 imm : Bool) (op : AluOp) (a b : UInt64) : UInt64 :=
  ((if w32 then evalAlu32 .v0 op imm a b else evalAlu64 .v0 op imm a b)).getD 0

/-- Registers `r0 .. r9`, the frame's words, and words of the stack above the frame, by offset. `none`: not known. -/
structure SSt where
  regs  : Array (Option Sx)
  frame : Array (Option Sx)
  cells : List (Nat × MemWidth × Sx) := []
  deriving Inhabited

def SSt.reg (σ : SSt) (r : Reg) : Option Sx := if r.toNat < 10 then σ.regs.getD r.toNat none else none
def SSt.set (σ : SSt) (r : Reg) (x : Option Sx) : SSt := { σ with regs := σ.regs.setIfInBounds r.toNat x }
def SSt.word (σ : SSt) (j : Nat) : Option Sx := σ.frame.getD j none
def SSt.setWord (σ : SSt) (j : Nat) (x : Option Sx) : SSt := { σ with frame := σ.frame.setIfInBounds j x }

/-- The place `[r10 + off, + w)` as a word of the frame and an offset in it. -/
def placeOf (w : MemWidth) (off : Int16) : Option (Nat × Nat) :=
  let o := off.toInt + 4096
  if 0 ≤ o ∧ o < 4096 ∧ o.toNat % 8 + w.bytes.toNat ≤ 8 then some (o.toNat / 8, o.toNat % 8) else none

/-- A read of `w` bytes, `i` bytes into a word that holds `x`. -/
def readOf (x : Sx) (w : MemWidth) (i : Nat) : Option Sx :=
  match w, i, x with
  | .b8, 0, x => some x
  | w, i, .mem .b8 a => some (.mem w (a + i))
  | _, _, _ => none

/-- The stack offset `[d + off]` above the frame, `base` the frame's own. -/
def SSt.above (σ : SSt) (base : Nat) (d : Reg) (off : Int16) (w : MemWidth) : Option Nat :=
  let b := if d = 10 then some (0x200000000 + (base + 4096).toUInt64) else match σ.reg d with | some (.lit c) => some c | _ => none
  b.bind fun b =>
    let a := (b + offU off).toNat
    if stackAt + base + 4096 ≤ a ∧ a + w.bytes.toNat ≤ stackAt + stackLen then some (a - stackAt) else none

/-- One instruction, unless it is a jump or something that only a note explains. -/
def sstep (base : Nat) (σ : SSt) : Insn → Option SSt
  | .alu64Imm op d imm => if d.toNat < 10 then
      if op = .mov then some (σ.set d (some (.lit (sext32To64 imm))))
      else (σ.reg d).map fun a => σ.set d (some (.alu false true op a (.lit (sext32To64 imm))))
    else none
  | .alu64Reg op d r => if d.toNat < 10 then
      if op = .mov then (σ.reg r).map fun b => σ.set d (some b)
      else match σ.reg d, σ.reg r with
        | some a, some b => some (σ.set d (some (.alu false false op a b)))
        | _, _ => none
    else none
  | .alu32Reg op d r => if d.toNat < 10 then
      if op = .mov then (σ.reg r).map fun b => σ.set d (some (.alu true false .mov (.lit 0) b))
      else match σ.reg d, σ.reg r with
        | some a, some b => some (σ.set d (some (.alu true false op a b)))
        | _, _ => none
    else none
  | .endian e d => if d.toNat < 10 then (σ.reg d).map fun a => σ.set d (some (.endian e a)) else none
  | .lddw d c => if d.toNat < 10 then some (σ.set d (some (.lit c))) else none
  | .ldx w d r off => if d.toNat < 10 then
      match if r = 10 then placeOf w off else none with
      | some p => (σ.word p.1).bind fun x => (readOf x w p.2).map fun y => σ.set d (some y)
      | none => (σ.above base r off w).bind fun o => (σ.cells.find? fun e => decide (e.1 = o ∧ e.2.1 = w)).map fun e => σ.set d (some e.2.2)
    else none
  | .stx .b8 d r off => (σ.reg r).bind fun x =>
      match if d = 10 then placeOf .b8 off else none with
      | some p => some (σ.setWord p.1 (some x))
      | none => (σ.above base d off .b8).map fun o =>
        { σ with cells := (o, .b8, x) :: σ.cells.filter fun e => decide (e.1 + e.2.1.bytes.toNat ≤ o ∨ o + 8 ≤ e.1) }
  | .stImm .b8 d off imm => if d = 10 then (placeOf .b8 off).map fun p => σ.setWord p.1 (some (.lit (sext32To64 imm))) else none
  | _ => none

/-! ## Operations as code computes them -/

/-- An operand as the code may hold it: the value itself, or the constant it is. -/
def isRef (D : Dag) (a : Nat) (x : Sx) : Bool := decide (x = .v a) || (decide (a < D.nc) && decide (x = .lit (D.consts.getD a 0)))

/-- The instruction that computes an operation of two operands. -/
def aluOf : BinOp → Option (Bool × AluOp)
  | .add => some (false, .add) | .sub => some (false, .sub) | .mul => some (false, .mul) | .or => some (false, .or)
  | .and => some (false, .and) | .xor => some (false, .xor) | .shl => some (false, .lsh) | .shr => some (false, .rsh)
  | .sar => some (false, .arsh) | .div => some (false, .div) | .mod => some (false, .mod)
  | .div32 => some (true, .div) | .mod32 => some (true, .mod)
  | .shl32 => some (true, .lsh) | .shr32 => some (true, .rsh) | .sar32 => some (true, .arsh)
  | _ => none

def commutes : BinOp → Bool
  | .add | .mul | .or | .and | .xor => true
  | _ => false

def endianOf : UnOp → Option EndianKind
  | .bswap16 => some .be16 | .bswap32 => some .be32 | .bswap64 => some .be64 | _ => none

/-- Whether an operand was in the instruction makes no difference to its value. -/
def Sx.strip : Sx → Sx
  | .alu w imm op a b => .alu w (imm && op == .uhmul) op a.strip b.strip
  | .endian e a => .endian e a.strip
  | x => x

def bin' (op : AluOp) (a b : Sx) : Sx := .alu false false op a b

/-- 1 if `x` is not zero, else 0. -/
def neZero (x : Sx) : Sx := bin' .rsh (bin' .or x (bin' .neg x (.lit 0))) (.lit 63)

/-- The top bit of `a - b` with the borrow of the unsigned (`z = b`) or signed (`z = a`) comparison. -/
def below (a b z : Sx) : Sx :=
  let d := bin' .sub a b
  bin' .rsh (bin' .xor d (bin' .and (bin' .xor a b) (bin' .xor d z))) (.lit 63)

def flip (x : Sx) : Sx := bin' .xor x (.lit 1)

/-- Comparisons as values, without a jump. -/
def boolOf (op : BinOp) (a b : Sx) : Option Sx :=
  let d := if b = .lit 0 then a else bin' .xor a b
  match op with
  | .ne => some (neZero d)
  | .eq => some (flip (neZero d))
  | .set => some (neZero (bin' .and a b))
  | .ltu => some (below a b b)
  | .leu => some (flip (below b a a))
  | .lts => some (below a b a)
  | .les => some (flip (below b a b))
  | _ => none

/-- How the code may hold an operand. -/
def refsTo (D : Dag) (a : Nat) : List Sx := .v a :: if a < D.nc then [.lit (D.consts.getD a 0)] else []

/-- The low half of a word. -/
def low32 (x : Sx) : Sx := .alu true false .mov (.lit 0) x
/-- `(l, h)` with `l + 2^32 h` the sum of the words `ts`, the last first: the halves are added up on their own. -/
def halves (D : Dag) : List Nat → Sx × Sx
  | [] => (.lit 0, .lit 0)
  | a :: l => let r := halves D l; let x := (if a < D.nc then .lit (D.consts.getD a 0) else .v a : Sx)
    (bin' .add r.1 (low32 x), bin' .add r.2 (bin' .rsh x (.lit 32)))
/-- Whether two such sums are the same: the low halves without what they carry, and the high ones with it. -/
def sameSum (D : Dag) (A B : List Nat) : Sx :=
  let p := halves D A
  let q := halves D B
  let hi := fun (r : Sx × Sx) => bin' .add r.2 (bin' .rsh r.1 (.lit 32))
  flip (neZero (bin' .or (bin' .xor (low32 p.1) (low32 q.1)) (bin' .xor (hi p) (hi q))))

/-- One round of finding the first byte that differs: `x`, `a`, `b` moved down by `n` bits if the low `n` bits of `x` are zero. -/
def bringDown (n : UInt64) (r : Sx × Sx × Sx) : Sx × Sx × Sx :=
  let s := bin' .mul (flip (neZero (bin' .lsh r.1 (.lit (64 - n))))) (.lit n)
  (bin' .rsh r.1 s, bin' .rsh r.2.1 s, bin' .rsh r.2.2 s)
/-- `cmp8`: bytes 0 of both, once the bytes that agree are out of the way. -/
def cmp8Of (a b : Sx) : Sx :=
  let r := bringDown 8 (bringDown 16 (bringDown 32 (bin' .xor a b, a, b)))
  bin' .sub (bin' .and r.2.1 (.lit 255)) (bin' .and r.2.2 (.lit 255))

/-- `a cmp8 b` compared with 0 is `a` compared with `b`. -/
def asWords (D : Dag) (op : BinOp) (a b : Nat) : Option (Nat × Nat) :=
  if (op = .eq ∨ op = .ne) ∧ b < D.nc ∧ D.consts.getD b 1 = 0 ∧ D.nc ≤ a ∧ a - D.nc < D.nds.size then
    match D.nds[a - D.nc]! with | .op (.bin .cmp8 p q) => some (p, q) | _ => none
  else none

/-- `x` is the value of the operation, computed by one instruction. -/
def isOp1 (D : Dag) : FissionOp → Sx → Bool
  | .load w a, .mem w' a' => decide (w = w') && decide (a = a')
  | .bin op a b, .alu w32 _ o x y => decide (aluOf op = some (w32, o)) && ((isRef D a x && isRef D b y) || (commutes op && isRef D a y && isRef D b x))
  | .un op a, .endian e x => decide (endianOf op = some e) && isRef D a x
  | .un .zext32 a, .alu true false .mov _ x => isRef D a x
  | .un .neg a, .alu false _ .neg x _ => isRef D a x
  | _, _ => false

def isBoolOp (D : Dag) (op : BinOp) (a b : Nat) (x : Sx) : Bool :=
  ((refsTo D a).any fun p => (refsTo D b).any fun q => boolOf op p q == some x || (op == .cmp8 && cmp8Of p q == x)) ||
    match asWords D op a b with
    | some (p, q) => (refsTo D p).any fun p => (refsTo D q).any fun q => boolOf op p q == some x
    | none => false

/-- `x` is the value of node `n`. -/
def isNd (D : Dag) (n : Nd) (x : Sx) : Bool :=
  match n with
  | .op o => isOp1 D o x || match o with
    | .bin op a b => isBoolOp D op a b x.strip
    | _ => false
  | .sumeq A B => decide (A.length < 2 ^ 20 ∧ B.length < 2 ^ 20) && x.strip == sameSum D A B
  -- a derivation's units: 1500 for every bump it tried, down from 255
  | .res k i => match D.nds[i]! with
    | .call c => match c.derive with
      | some (true, _) => decide (k = c.nres) && x.strip == bin' .mul (bin' .sub (.lit 256) (.v (D.nc + i))) (.lit 1500)
      | some (false, _) => decide (k = c.nres) && x == .lit 1500
      | none => false
    | _ => false
  | _ => false

/-! ## Tests -/

/-- The jumps that leave when a comparison does not come out as `pol`: condition, and whether the operands are swapped. -/
def leaves : BinOp → Bool → List (JmpCond × Bool)
  | .eq, true => [(.ne, false), (.ne, true)] | .eq, false => [(.eq, false), (.eq, true)]
  | .ne, true => [(.eq, false), (.eq, true)] | .ne, false => [(.ne, false), (.ne, true)]
  | .ltu, true => [(.ge, false), (.le, true)] | .ltu, false => [(.lt, false), (.gt, true)]
  | .leu, true => [(.gt, false), (.lt, true)] | .leu, false => [(.le, false), (.ge, true)]
  | .lts, true => [(.sge, false), (.sle, true)] | .lts, false => [(.slt, false), (.sgt, true)]
  | .les, true => [(.sgt, false), (.slt, true)] | .les, false => [(.sle, false), (.sge, true)]
  | .set, false => [(.set, false)]
  | _, _ => []

/-- The jump `if c x y` is taken when value `a` is not `pol`, and only then. -/
def testsCond (D : Dag) (a : Nat) (pol : Bool) (c : JmpCond) (x y : Sx) : Bool :=
  (isRef D a x && decide (y = .lit 0) && decide (c = if pol then .eq else .ne)) ||
    (decide (D.nc ≤ a ∧ a - D.nc < D.nds.size) && match D.nds[a - D.nc]! with
      | .op (.bin op p q) =>
        let pq := (asWords D op p q).getD (p, q)
        (leaves op pol).any fun l => decide (l.1 = c) && if l.2 then isRef D pq.1 y && isRef D pq.2 x else isRef D pq.1 x && isRef D pq.2 y
      | _ => false)

/-- Where the code finds the accounts' memory, and the data of programs behind it, each in the space of a slot. -/
def accountsAt : UInt64 := 0x400000000
def dataSlot (p : Nat) : Nat := (200 + p) * 2 ^ 24
def dataBase (P : Prog) : UInt64 := if P.p.version = .v3 then 0 else P.roVaddr
/-- Program `p` has data the code can read: it fits the space of its slot. -/
def dataOk (Ps : Array Prog) (p : Nat) : Bool := decide (p < 56) && match Ps[p]? with | some P => decide (P.ro.size ≤ 2 ^ 24 ∧ (dataBase P).toNat ≤ 2 ^ 40) | none => false

/-- `x` is value `a` less what the literal says. -/
def isLess (D : Dag) (a : Nat) (b : UInt64) (x : Sx) : Bool :=
  (match x with | .alu false _ .sub p (.lit c) => isRef D a p && decide (c = b) | _ => false) || (isRef D a x && decide (b = 0))

/-- Going on behind the jump `if c x y goto fail` shows `f`. -/
def tests (Ps : Array Prog) (D : Dag) (f : Fact) (c : JmpCond) (x y : Sx) : Bool :=
  match f with
  | .cond a pol => testsCond D a pol c x y
  | .within a b z => decide (c = .gt) && isRef D z y && ((match x with | .alu false _ .sub p q => isRef D a p && isRef D b q | _ => false) || (isRef D a x && isRef D b (.lit 0)))
  | .inData i => match D.nds[i]! with
    | .ro w a p => dataOk Ps p && match Ps[p]? with
      | some P => decide (c = .gt) && isLess D a (dataBase P) x && decide (w.bytes.toNat ≤ P.ro.size ∧ y = .lit (P.ro.size - w.bytes.toNat).toUInt64)
      | none => false
    | _ => false
  | .called _ => false

/-! ## The walk -/

/-- A piece of code that does more than one instruction says by itself. -/
inductive Act where
  | step
  /-- Register `r` has the value of node `i` now. -/
  | bind (r : Reg) (i : Nat)
  /-- A jump to `fail` unless `f`. -/
  | test (f : Fact)
  /-- A load of the value of node `i` from where the accounts or a program's data are mapped. -/
  | far (i : Nat)
  /-- Node `i`, a callee, by its copy number `n`; the counter goes to register `r`, the value of node `st`; the results are the nodes `rs`. -/
  | call (i n : Nat) (r : Reg) (st : Nat) (rs : List Nat)
  /-- Node `i`, an address: the seeds and the program's address lie from word `sw` of the frame on, the table of seeds from `tw`; the
  address goes to the words from `ow`, the nodes `rs`, and the bump to `bw`. -/
  | derive (i sw tw ow bw : Nat) (rs : List Nat)
  deriving Repr, Inhabited

inductive Acts where
  | stop (leaf : Nat)
  | seq (a : Act) (k : Acts)
  /-- A jump that is taken when value `a` is not `pol`: the way that goes on, and the one that jumps. -/
  | fork (a : Nat) (pol : Bool) (go jump : Acts)
  deriving Inhabited

/-- The copy of a callee: the values its registers are known to hold, where it starts, the states it goes through. -/
structure Copy where
  c : CallSpec
  args : List AV
  pc : Nat
  nodes : Array Node
  deriving Inhabited

/-- Where a result is: a word of the frame, or known beforehand. -/
inductive Src where
  | word (j : Nat)
  | lit (c : UInt64)
  deriving Repr, Inhabited, DecidableEq

/-- A result to write: `w` bytes of `x` at address `a`, moved by `d` when the place is computed. -/
structure Put where
  w : MemWidth
  a : Nat
  x : Src
  d : Option Src
  deriving Repr, Inhabited

structure Leaf where
  puts  : List Put
  units : Src
  /-- Values of the tape that are wanted beside the results, by number, and where they lie. -/
  rets  : List (Nat × Src) := []
  deriving Repr, Inhabited

structure PathCode where
  /-- The frame is that of the call at this depth: the code starts with as many calls, so that the frames of callees are in reach. -/
  nest   : Nat := 0
  /-- Word `j` of the frame starts as the eight bytes at `a`. -/
  inputs : Array (Nat × Nat)
  /-- Where the code goes to give up. -/
  fail   : Nat
  acts   : Acts
  copies : Array Copy := #[]
  /-- The words of the counter and of a register put aside. -/
  cw     : Nat := 0
  tw     : Nat := 0
  leaves : Array Leaf
  /-- The program whose data the copies of its functions read where it has them. -/
  data   : Option Nat := none
  deriving Inhabited

def PathCode.base (C : PathCode) : Nat := 4096 * C.nest

/-- The words of the counter and of the spare one lie in the frame of the path's code, or behind it, in the frame that a copy is entered with and does not use: there its own
code reaches them without a look at where they are. -/
def PathCode.inCopy (C : PathCode) : Bool := decide (512 ≤ C.cw ∧ 512 ≤ C.tw)

/-- Where the copies of callees find their things. -/
def siteOf (P : Prog) (Q : VerifiedProgram) (C : PathCode) (c : CallSpec) : Site :=
  { P := P, Q := Q, c := c, fp0 := stackAt + C.base + 8192, low := stackAt + C.base + (if C.inCopy then 8192 else 4096), cnt := stackAt + C.base + 8 * C.cw, tmp := stackAt + C.base + 8 * C.tw, mapped := decide (C.data = some c.prog) }

/-- `mov64 r0, v; exit` lies at `pc`. -/
def endsWith (prog : VerifiedProgram) (pc : Nat) (v : Int32) : Bool :=
  decide (prog.insns[pc]! = some (.alu64Imm .mov 0 v)) && decide (prog.insns[pc + 1]! = some .exit)

/-- The jump at `pc`, if it is one: condition, the two sides, where it goes. -/
def jumpAt (σ : SSt) (pc : Nat) : Insn → Option (JmpCond × Sx × Sx × Nat)
  | .jcc64Imm c d off imm => (σ.reg d).map fun x => (c, x, .lit (sext32To64 imm), jumpTargetPc pc off)
  | .jcc64Reg c d r off => match σ.reg d, σ.reg r with
    | some x, some y => some (c, x, y, jumpTargetPc pc off)
    | _, _ => none
  | _ => none

/-- An address as a value, or none, and a constant. -/
def Sx.sum : Sx → Option Nat × UInt64
  | .v k => (some k, 0)
  | .lit c => (none, c)
  | .alu false _ .add (.v k) (.lit c) => (some k, c)
  | .alu false _ .add (.lit c) (.v k) => (some k, c)
  | _ => (none, 0)

/-- The window at `a`, moved by value `b`, stays in its slot: `b` is at least the constant `l`, by at most the constant `s`. -/
def staysIn (D : Dag) (fs : List Fact) (w : MemWidth) (a b : Nat) : Bool :=
  fs.any fun f => match f with
    | .within a' l s => decide (a' = b ∧ l < D.nc ∧ s < D.nc) &&
        decide (((a % 2 ^ 24).toUInt64 + D.consts.getD l 0).toNat + (D.consts.getD s 0).toNat + w.bytes.toNat ≤ 2 ^ 24)
    | _ => false

/-- A load from the address `x` gives the value of node `n`. -/
def farOk (Ps : Array Prog) (D : Dag) (fs : List Fact) (i : Nat) (w : MemWidth) (x : Option Nat × UInt64) : Bool :=
  match D.nds[i]!, x with
  | .op (.load w' a), (none, c) => decide (w = w' ∧ a + 8 ≤ 200 * 2 ^ 24 ∧ c = accountsAt + a.toUInt64)
  | .op (.loadx w' a b), (some b', c) => decide (w = w' ∧ b = b' ∧ a + 8 ≤ 199 * 2 ^ 24 ∧ c = accountsAt + a.toUInt64) && staysIn D fs w a b
  | .ro w' a p, (some a', c) => decide (w = w' ∧ a = a') && fs.contains (.inData i) && dataOk Ps p &&
      match Ps[p]? with
      | some P => decide (c = accountsAt + (dataSlot p).toUInt64 - dataBase P)
      | none => false
  | _, _ => false

/-- The registers hold what the notes on the copy say of them. -/
def argsOk (D : Dag) (σ : SSt) (regs : Array Nat) (args : List AV) : Bool :=
  (List.range 5).all fun j => match args.getD j .unset with
    | .unset => true
    | .any => match σ.reg (j + 1).toUInt8 with | some x => isRef D (regs.getD j 0) x | none => false
    | .k c => decide (σ.reg (j + 1).toUInt8 = some (.lit c)) && isRef D (regs.getD j 0) (.lit c)

/-- The caller's cells hold what goes in. -/
def cellsHold (D : Dag) (σ : SSt) (ins : Array (UInt64 × MemWidth × Nat)) : Bool :=
  ins.toList.all fun q => σ.cells.any fun e => decide (e.1 + stackAt = q.1.toNat ∧ e.2.1 = q.2.1) && isRef D q.2.2 e.2.2

/-- The nodes `rs` are results `0, 1, ..` of node `i`. -/
def resultsAre (D : Dag) (i : Nat) (rs : List Nat) (n : Nat) : Bool :=
  decide (rs.length = n) && (List.range n).all fun k => decide (rs.getD k 0 < D.nds.size) && decide (D.nds[rs.getD k 0]! = .res k i)

/-- The results of a call in the caller's cells: the nodes `rs`. -/
def outCells (D : Dag) (c : CallSpec) (rs : List Nat) : List (Nat × MemWidth × Sx) :=
  (List.range c.outs.size).map fun k => ((c.outs[k]! : UInt64 × MemWidth).1.toNat - stackAt, (c.outs[k]! : UInt64 × MemWidth).2, Sx.v (D.nc + rs.getD k 0))

/-- `r0` as the callee left it, and `r1 .. r5` unknown. -/
def SSt.returned (σ : SSt) (x : Option Sx) : SSt := (((((σ.set 0 x).set 1 none).set 2 none).set 3 none).set 4 none).set 5 none

/-- The registers behind the call of a copy, but for further results: `r` has the count. -/
def SSt.behind (σ : SSt) (D : Dag) (i : Nat) (r : Reg) (st : Nat) (g : Bool) : SSt := (σ.returned (if g then some (.v (D.nc + i)) else none)).set r (some (.v (D.nc + st)))

/-- The registers `l` have the results from the `k`-th on. -/
def setRets (D : Dag) (rs : List Nat) : Nat → List Reg → SSt → SSt
  | _, [], σ => σ
  | k, q :: l, σ => setRets D rs (k + 1) l (σ.set q (some (.v (D.nc + rs.getD k 0))))

/-- What the places hold behind the call. -/
def afterCall (D : Dag) (C : PathCode) (σ : SSt) (i : Nat) (r : Reg) (st : Nat) (rs : List Nat) (c : CallSpec) (g : Bool) : SSt :=
  { regs := (setRets D rs c.outs.size c.rets (σ.behind D i r st g)).regs
    frame := ((σ.setWord C.cw none).setWord C.tw none).frame
    cells := outCells D c rs }

/-- `[r10 + off]` is word `j`, of the frame or of the next one. -/
def wordAt (j : Nat) (off : Int16) : Bool := decide (placeOf .b8 off = some (j, 0)) || decide (512 ≤ j ∧ j < 1024 ∧ 0 ≤ off.toInt ∧ off.toInt + 4096 = 8 * j)

/-- Word `j` holds 1. -/
def oneAt (base : Nat) (σ : SSt) (j : Nat) : Bool := decide (σ.word j = some (.lit 1)) || σ.cells.any fun e => decide (e.1 = base + 8 * j ∧ e.2.1 = .b8 ∧ e.2.2 = .lit 1)

/-- A call by its copy: `call; ldxdw r, [cnt]; jgt r, limit, fail`. -/
def callStep (Ps : Array Prog) (Q : VerifiedProgram) (D : Dag) (C : PathCode) (pc : Nat) (σ : SSt) (i n : Nat) (r : Reg) (st : Nat) (rs : List Nat) : Option SSt :=
  let P := C.copies.getD n default
  match D.nds[i]!, Ps[P.c.prog]?, Q.insns[pc]!, Q.insns[pc + 1]!, Q.insns[pc + 2]! with
  | .call c, some prog, some (.callImm t), some (.ldx .b8 a 10 o), some (.jcc64Imm .gt b off m) =>
    if i < D.nds.size ∧ n < C.copies.size ∧ renamed #[] c = P.c ∧ c.regs.size = 5 ∧ t = P.pc ∧ a = r ∧ b = r ∧ r.toNat < 10 ∧ wordAt C.cw o = true ∧
        jumpTargetPc (pc + 2) off = C.fail ∧ sext32To64 m = replayLimit.toUInt64 ∧ oneAt C.base σ C.cw = true ∧ argsOk D σ c.regs P.args ∧ cellsHold D σ c.ins ∧
        st < D.nds.size ∧ D.nds[st]! = .res c.nres i ∧ resultsAre D i rs c.nres = true ∧
        (c.rets.all fun q => decide (1 ≤ q.toNat ∧ q.toNat ≤ 5 ∧ q ≠ r) && gives (siteOf prog Q C P.c) P.nodes q) = true then
      some (afterCall D C σ i r st rs c (gives (siteOf prog Q C P.c) P.nodes 0))
    else none
  | _, _, _, _, _ => none

/-- Slices of at most 32 bytes that make up `n` bytes. -/
def slicesOf (n : Nat) : List (Nat × Nat) := (List.range ((n + 31) / 32)).map fun k => (32 * k, min 32 (n - 32 * k))

/-- An address by the system call: `call; jne r0, 0, fail`. -/
def deriveStep (Q : VerifiedProgram) (D : Dag) (C : PathCode) (pc : Nat) (σ : SSt) (i sw tw ow bw : Nat) (rs : List Nat) : Option SSt :=
  let at' (o : Nat) : Sx := .lit (0x200000000 + (C.base + o).toUInt64)
  match D.nds[i]!, Q.insns[pc]!, Q.insns[pc + 1]! with
  | .call c, some (.callSyscall h), some (.jcc64Imm .ne 0 off 0) => match c.derive with
    | none => none
    | some (find, n) =>
      let sl := slicesOf n
      if i < D.nds.size ∧ h = (if find then SvmSyscalls.SYS_SOL_TRY_FIND_PROGRAM_ADDRESS else SvmSyscalls.SYS_SOL_CREATE_PROGRAM_ADDRESS) ∧
          jumpTargetPc (pc + 1) off = C.fail ∧ c.nres = 4 ∧ n + 32 ≤ 8 * c.ins.size ∧ sl.length ≤ 15 ∧ 0 < n ∧
          sw + c.ins.size ≤ 512 ∧ tw + 2 * sl.length ≤ 512 ∧ ow + 4 ≤ 512 ∧ bw < 512 ∧ (bw < ow ∨ ow + 4 ≤ bw) ∧
          (List.range c.ins.size).all (fun k => match σ.word (sw + k) with | some x => isRef D c.ins[k]!.2.2 x | none => false) ∧
          (List.range sl.length).all (fun k => decide (σ.word (tw + 2 * k) = some (at' (8 * sw + sl[k]!.1)) ∧ σ.word (tw + 2 * k + 1) = some (.lit sl[k]!.2.toUInt64))) ∧
          σ.reg 1 = some (at' (8 * tw)) ∧ σ.reg 2 = some (.lit sl.length.toUInt64) ∧ σ.reg 3 = some (at' (8 * sw + n)) ∧ σ.reg 4 = some (at' (8 * ow)) ∧
          (find = true → σ.reg 5 = some (at' (8 * bw)) ∧ σ.word bw = some (.lit 0)) ∧ resultsAre D i rs 4 then
        let σ := (List.range 4).foldl (fun (σ : SSt) k => σ.setWord (ow + k) (some (.v (D.nc + rs.getD k 0)))) (σ.set 0 (some (.lit 0)))
        some (if find then σ.setWord bw (some (.v (D.nc + i))) else σ)
      else none
  | _, _, _ => none

/-- A path as the walk leaves it: its number, what the places hold, and the facts tested on the way. -/
abbrev End := Nat × SSt × List Fact

/-- A result of a call is asked for behind the call. -/
def wasCalled (fs : List Fact) : Nd → Bool
  | .res _ j => fs.contains (.called j)
  | _ => true

/-- One piece: where the code goes on, what the places hold then, and the facts. -/
def actStep (Ps : Array Prog) (Q : VerifiedProgram) (D : Dag) (C : PathCode) (pc : Nat) (σ : SSt) (fs : List Fact) : Act → Option (Nat × SSt × List Fact)
  | .step => match Q.insns[pc]! with
    | some i => (sstep C.base σ i).map fun σ' => (pc + i.slots, σ', fs)
    | none => none
  | .bind r i => match σ.reg r with
    | some x => if i < D.nds.size ∧ r.toNat < 10 ∧ isNd D D.nds[i]! x = true ∧ wasCalled fs D.nds[i]! = true then some (pc, σ.set r (some (.v (D.nc + i))), fs) else none
    | none => none
  | .test f => match Q.insns[pc]! with
    | some q => match jumpAt σ pc q with
      | some (c, x, y, to) => if to = C.fail ∧ tests Ps D f c x y = true then some (pc + 1, σ, f :: fs) else none
      | none => none
    | none => none
  | .far i => match Q.insns[pc]! with
    | some (.ldx w d r off) => match σ.reg r with
      | some x => if i < D.nds.size ∧ d.toNat < 10 ∧ farOk Ps D fs i w (x.sum.1, x.sum.2 + offU off) = true ∧ (x.sum ≠ (none, 0)) then some (pc + 1, σ.set d (some (.v (D.nc + i))), fs) else none
      | none => none
    | _ => none
  | .call i n r st rs => (callStep Ps Q D C pc σ i n r st rs).map fun σ' => (pc + 3, σ', .called i :: fs)
  | .derive i sw tw ow bw rs => (deriveStep Q D C pc σ i sw tw ow bw rs).map fun σ' => (pc + 2, σ', .called i :: fs)

def walk (Ps : Array Prog) (Q : VerifiedProgram) (D : Dag) (C : PathCode) : Acts → Nat → SSt → List Fact → Option (List End)
  | .stop n, pc, σ, fs => if n < 1000 ∧ endsWith Q pc (Int32.ofNat (n + 1)) = true then some [(n, σ, fs)] else none
  | .seq a k, pc, σ, fs => match actStep Ps Q D C pc σ fs a with
    | some (pc, σ, fs) => walk Ps Q D C k pc σ fs
    | none => none
  | .fork a pol go jump, pc, σ, fs => match Q.insns[pc]! with
    | some q => match jumpAt σ pc q with
      | some (c, x, y, to) => if testsCond D a pol c x y = true then
          match walk Ps Q D C go (pc + 1) σ (.cond a pol :: fs), walk Ps Q D C jump to σ (.cond a (!pol) :: fs) with
          | some l, some r => some (l ++ r)
          | _, _ => none
        else none
      | none => none
    | none => none

/-! ## The check -/

def Src.read (S : Mem) (base : Nat) : Src → UInt64
  | .word j => readM S (base + 8 * j) .b8
  | .lit c => c

def Put.write (S : Mem) (base : Nat) (p : Put) : Nat × MemWidth × UInt64 :=
  (match p.d with | none => p.a | some y => atx p.a (y.read S base), p.w, p.x.read S base)

/-- The symbolic state the code starts in. -/
def PathCode.start (C : PathCode) : SSt :=
  { regs := Array.replicate 10 none, frame := C.inputs.foldl (fun f p => f.setIfInBounds p.1 (some (.mem .b8 p.2))) (Array.replicate 512 none) }

/-- The place holds the value `a` of the graph. -/
def srcOk (D : Dag) (σ : SSt) (a : Nat) : Src → Bool
  | .lit c => isRef D a (.lit c)
  | .word j => match σ.word j with
    | some x => isRef D a x || (decide (D.nc ≤ a ∧ a - D.nc < D.nds.size) && (match D.nds[a - D.nc]! with | .op o => isNd D (.op o) x | _ => false))
    | none => false

def putsOk (D : Dag) (num : Num) (σ : SSt) : List FissionOp → List Put → Bool
  | [], [] => true
  | .store w a at' :: l, p :: ps => decide (p.w = w ∧ p.a = at' ∧ p.d = none) && srcOk D σ (at! num a) p.x && putsOk D num σ l ps
  | .storex w a b at' :: l, p :: ps => decide (p.w = w ∧ p.a = at') && srcOk D σ (at! num a) p.x && (match p.d with | some y => srcOk D σ (at! num b) y | none => false) && putsOk D num σ l ps
  | .store .. :: _, [] | .storex .. :: _, [] | [], _ :: _ => false
  | _ :: l, ps => putsOk D num σ l ps

/-- A tape that the code has, and which value of the graph each of its values is. -/
structure Path where
  t : FissionTape
  num : Num
  deriving Inhabited

/-- What the walk found at the end of a path is what its tape says. -/
def endOk (D : Dag) (paths : Array Path) (C : PathCode) (e : End) : Bool :=
  let p := paths[e.1]!
  let L := C.leaves[e.1]!
  decide (e.1 < paths.size ∧ e.1 < C.leaves.size) && leafOk D p.t p.num e.2.2 && putsOk D p.num e.2.1 p.t.ops.toList L.puts &&
    (match unitsAt p.t.ops.toList none with
      | some u => srcOk D e.2.1 (at! p.num u) L.units
      | none => false) && L.rets.all fun q => decide (q.1 < p.t.consts.size + p.t.ops.size) && srcOk D e.2.1 (at! p.num q.1) q.2

/-- The code starts with `n` calls, each to the next instruction but one: behind every call lies an exit. -/
def nestOk (Q : VerifiedProgram) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, pc => decide (Q.insns[pc]! = some (.callImm (pc + 2)) ∧ Q.insns[pc + 1]! = some .exit) && nestOk Q n (pc + 2)

/-- **The check.** -/
def codeOk (Ps : Array Prog) (Q : VerifiedProgram) (D : Dag) (paths : Array Path) (C : PathCode) : Bool :=
  D.ok && decide (Q.version = .v0 ∧ C.nest ≤ 8 ∧ C.cw < 1024 ∧ C.tw < 1024 ∧ paths.size ≤ 1000) && !Q.cfg.enableStackFrameGaps && decide (Q.cfg.stackFrameSize = 4096) && nestOk Q C.nest Q.entryPc && endsWith Q C.fail 0 &&
    C.copies.all (fun K => match Ps[K.c.prog]? with | some P => calleeOk (siteOf P Q C K.c) K.args K.pc K.nodes | none => false) &&
    match walk Ps Q D C C.acts (Q.entryPc + 2 * C.nest) C.start [] with
    | none => false
    | some l => l.all (endOk D paths C)

end Trjitt.Decompile.TapeCode
