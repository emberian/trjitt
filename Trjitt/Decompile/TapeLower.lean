-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.TapePlan
import Trjitt.Decompile.KindNextUse

/-!
# Code for paths

`lower` writes a plan as an sBPF program for the proved compiler, on the registers `r0 .. r9` and the words of one stack frame. The
caller puts the accounts' words that are read into the frame, and finds the results there.

Values are computed where they are first needed; loads again when they had to go; a comparison that only a test reads becomes the
test's jump; when a register is needed, the value that is read again last gives up its own.

None of it is trusted. `lower` notes beside each instruction what it is for (`Act`), and `codeOk` (`TapeCode.lean`) follows the program
the verifier makes of the text, with these notes, and accepts it only if it computes the paths.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert

/-! ## Encoding -/

def pushWord (b : ByteArray) (opc : UInt8) (dst src : UInt8) (off : Int16) (imm : UInt32) : ByteArray :=
  let o := off.toUInt16
  let b := (((b.push opc).push (dst ||| (src <<< 4))).push o.toUInt8).push (o >>> 8).toUInt8
  (((b.push imm.toUInt8).push (imm >>> 8).toUInt8).push (imm >>> 16).toUInt8).push (imm >>> 24).toUInt8

/-- The high half of an arithmetic opcode. -/
def aluNibble : AluOp → UInt8
  | .add => 0x00 | .sub => 0x10 | .mul => 0x20 | .div => 0x30 | .or => 0x40 | .and => 0x50 | .lsh => 0x60 | .rsh => 0x70
  | .neg => 0x80 | .mod => 0x90 | .xor => 0xa0 | .mov => 0xb0 | .arsh => 0xc0 | _ => 0xf0

def jccNibble : JmpCond → UInt8
  | .eq => 0x10 | .gt => 0x20 | .ge => 0x30 | .set => 0x40 | .ne => 0x50 | .sgt => 0x60 | .sge => 0x70
  | .lt => 0xa0 | .le => 0xb0 | .slt => 0xc0 | .sle => 0xd0

def widthBits : MemWidth → UInt8
  | .b4 => 0x00 | .b2 => 0x08 | .b1 => 0x10 | .b8 => 0x18

/-- An instruction of the kinds the code of paths has, at slot `pc`, for version 0. -/
def pushInsn (b : ByteArray) (pc : Nat) : Insn → ByteArray
  | .alu64Imm op d imm => pushWord b (0x07 ||| aluNibble op) d 0 0 imm.toUInt32
  | .alu64Reg op d s => pushWord b (0x0f ||| aluNibble op) d s 0 0
  | .alu32Imm op d imm => pushWord b (0x04 ||| aluNibble op) d 0 0 imm.toUInt32
  | .alu32Reg op d s => pushWord b (0x0c ||| aluNibble op) d s 0 0
  | .endian k d => match k with
    | .be16 => pushWord b 0xdc d 0 0 16 | .be32 => pushWord b 0xdc d 0 0 32 | .be64 => pushWord b 0xdc d 0 0 64
    | .le16 => pushWord b 0xd4 d 0 0 16 | .le32 => pushWord b 0xd4 d 0 0 32 | .le64 => pushWord b 0xd4 d 0 0 64
  | .lddw d v => pushWord (pushWord b 0x18 d 0 0 v.toUInt32) 0 0 0 0 (v >>> 32).toUInt32
  | .ldx w d s off => pushWord b (0x61 ||| widthBits w) d s off 0
  | .stx w d s off => pushWord b (0x63 ||| widthBits w) d s off 0
  | .stImm w d off imm => pushWord b (0x62 ||| widthBits w) d 0 off imm.toUInt32
  | .ja off => pushWord b 0x05 0 0 off 0
  | .jcc64Imm c d off imm => pushWord b (0x05 ||| jccNibble c) d 0 off imm.toUInt32
  | .jcc64Reg c d s off => pushWord b (0x0d ||| jccNibble c) d s off 0
  | .callImm t => pushWord b 0x85 0 1 0 (Int32.ofInt ((t : Int) - pc - 1)).toUInt32
  | .callSyscall h => pushWord b 0x85 0 0 0 h
  | .exit => pushWord b 0x95 0 0 0 0
  | _ => b

/-! ## What happens in which order -/

/-- A step of the code: a value, a test, a way that ends or forks (with the number of the step where the other side starts). -/
inductive Todo where
  | value (i : Nat)
  | fact (f : Fact)
  | fork (a : Nat) (pol : Bool) (other : Nat)
  | leaf (n : Nat)
  deriving Inhabited, Repr

structure Sched where
  todo : Array Todo := #[]

/-- A node whose value its fact brings: calls with what they give, but for a derivation's units. -/
def byFact (D : Dag) (i : Nat) : Bool := match D.nds[i]! with
  | .call _ => true
  | .res k j => match D.nds[j]! with | .call c => !(c.derive.isSome && k = c.nres) | _ => true
  | _ => false

/-- The operands of a comparison that code compares in its place (`asWords`). -/
def compared (D : Dag) (op : BinOp) (a b : Nat) : Nat × Nat := (asWords D op a b).getD (a, b)

def isCompare : BinOp → Bool
  | .eq | .ne | .ltu | .leu | .lts | .les | .set => true
  | _ => false

/-- What computing a node reads. -/
def ndReads (D : Dag) (i : Nat) : List Nat := match D.nds[i]! with
  | .op (.bin op a b) => let p := compared D op a b; [p.1, p.2]
  | .res k j => match D.nds[j]! with | .call c => if c.derive.isSome && k = c.nres then [D.nc + j] else [] | _ => []
  | n => n.refs

/-- What is known of a callee's arguments. -/
def argsOf (D : Dag) (c : CallSpec) : List AV := c.regs.toList.mapIdx fun j a => if c.unread.contains j then .unset else if a < D.nc then .k (D.consts.getD a 0) else .any

/-- The comparison a test makes itself, when nothing else wants its value. -/
def fusedAt (D : Dag) (whole : Std.HashMap Nat Unit) (a : Nat) : Option (BinOp × Nat × Nat) :=
  if a < D.nc || whole.contains a then none else match D.nds[a - D.nc]! with
    | .op (.bin op p q) => if isCompare op then (let r := compared D op p q; some (op, r.1, r.2)) else none
    | _ => none

/-- `leaves` has a jump for every comparison but one. -/
def canFuse (op : BinOp) (pol : Bool) : Bool := !(leaves op pol).isEmpty

def factReads (D : Dag) (whole : Std.HashMap Nat Unit) : Fact → List Nat
  | .cond a pol => match fusedAt D whole a with
    | some (op, p, q) => if canFuse op pol then [p, q] else [a]
    | none => [a]
  | .within a b c => [a, b, c]
  | .called i => D.nds[i]!.refs
  | .inData i => D.nds[i]!.refs

/-- The values a path leaves. -/
def leafReads (p : Path) : List Nat := p.t.ops.toList.foldr (init := []) fun o l => match o with
  | .store _ a _ | .out a _ => at! p.num a :: l
  | .storex _ a b _ => at! p.num a :: at! p.num b :: l
  | _ => l

/-- Everything in the order of the code: a value stands before the first step on its way that reads it. -/
partial def schedule (D : Dag) (paths : Array Path) (whole : Std.HashMap Nat Unit) : Tr → Array Bool → Array Todo → Array Todo
  | tr, done, out =>
    let rec need (st : Array Bool × Array Todo) (a : Nat) : Array Bool × Array Todo :=
      if a < D.nc then st else
      let i := a - D.nc
      if st.1.getD i true || byFact D i then st else
      let (done, out) := (ndReads D i).foldl need st
      (done.set! i true, out.push (.value i))
    match tr with
    | .leaf n =>
      let (_, out) := (leafReads paths[n]!).foldl need (done, out)
      out.push (.leaf n)
    | .test f k =>
      let (done, out) := (factReads D whole f).foldl need (done, out)
      schedule D paths whole k done (out.push (.fact f))
    | .fork a pol go jump =>
      let (done, out) := (factReads D whole (.cond a pol)).foldl need (done, out)
      let at' := out.size
      let out := schedule D paths whole go done (out.push (.fork a pol 0))
      let out := out.set! at' (.fork a pol out.size)
      schedule D paths whole jump done out

/-! ## The state of the allocator -/

inductive Held where
  | free
  | val (v : Nat)
  | lit (c : UInt64)
  deriving Inhabited, DecidableEq

/-- What is left when the other side of a fork is written is what was there at the fork. -/
structure Here where
  regs : Array Held := Array.replicate 10 .free
  /-- Where a value was put in the frame. -/
  spill : Std.HashMap Nat Nat := {}
  /-- Constants that lie in words of the frame. -/
  lits : Std.HashMap Nat UInt64 := {}
  deriving Inhabited

structure LowSt where
  code : Array Insn := #[]
  /-- Slots written. -/
  pc : Nat := 0
  here : Here := {}
  /-- Where an account word lies in the frame, by address. -/
  inWord : Std.HashMap Nat Nat := {}
  inputs : Array (Nat × Nat) := #[]
  words : Nat := 0
  leaves : Array Leaf := #[]
  copies : Array Copy := #[]
  /-- Copies' code, to be put behind the rest: instructions by copy. -/
  tails : Array (Array Insn) := #[]
  /-- Jumps to be filled in: instruction number, its slot, and the step it goes to (`none`: to give up). -/
  jumps : Array (Nat × Nat × Option Nat) := #[]
  /-- Calls to be filled in: instruction number and copy. -/
  calls : Array (Nat × Nat) := #[]
  /-- Where steps that are jumped to start. -/
  starts : Std.HashMap Nat Nat := {}
  /-- The shared words of derivations: seeds and table. -/
  seedW : Option Nat := none
  tableW : Option Nat := none
  cw : Option Nat := none
  tw : Nat := 0
  data : Option Nat := none

abbrev LowM := StateT LowSt (Except String)

/-- What the whole lowering looks at. -/
structure LowEnv where
  Ps : Array Prog
  D : Dag
  paths : Array Path
  nest : Nat
  todo : Array Todo
  /-- For every value, the steps whose code reads it, in order. -/
  uses : Array (Array Nat)
  whole : Std.HashMap Nat Unit
  /-- Its callees. -/
  known : Array Explored
  /-- Words of the frame for inputs: what is more than these is loaded from where the accounts are mapped. -/
  room : Nat
  /-- Result node index for `(callNode, resIdx)` in `O(1)`. -/
  resAt : Std.HashMap (Nat × Nat) Nat := {}

def LowEnv.base (E : LowEnv) : Nat := 4096 * E.nest

abbrev Notes := Array Act

/-- The notes are collected apart, since they make a tree. -/
abbrev PieceM := StateT Notes LowM

def emit (i : Insn) : PieceM Unit := do modifyThe LowSt fun s => { s with code := s.code.push i, pc := s.pc + i.slots }
/-- A jump, to be filled in. Where it is comes first: whoever still reads the old state behind the `push` makes it copy all the code. -/
def emitJump (i : Insn) (to : Option Nat) : PieceM Unit := modifyThe LowSt fun s =>
  let here := (s.code.size, s.pc, to)
  { s with code := s.code.push i, pc := s.pc + i.slots, jumps := s.jumps.push here }
def emitStep (i : Insn) : PieceM Unit := do emit i; modify (·.push .step)
def note (a : Act) : PieceM Unit := modify (·.push a)

def freshWords (n : Nat) : PieceM Nat := do
  let s ← getThe LowSt
  if s.words + n > 512 then throw "the frame is full"
  set { s with words := s.words + n }
  return s.words

def wordOff (j i : Nat) : Int16 := Int16.ofInt ((8 * j + i : Nat) - 4096 : Int)

section
variable (E : LowEnv)

def LowEnv.nc : Nat := E.D.nc
def LowEnv.const? (a : Nat) : Option UInt64 := if a < E.nc then E.D.consts[a]? else none

/-- When a value is read next, from step `i` on, before step `hi`. -/
def LowEnv.nextUse (v i hi : Nat) : Option Nat := nextBefore (E.uses.getD v #[]) i hi

def LowEnv.load? (v : Nat) : Option (MemWidth × Nat) := if v < E.nc then none else match E.D.nds[v - E.nc]? with | some (.op (.load w a)) => some (w, a) | _ => none

def imm32 (c : UInt64) : Option Int32 :=
  let i := Int32.ofUInt32 c.toUInt32
  if sext32To64 i = c then some i else none

/-- The word of the frame that has the accounts' eight bytes at `a`. -/
def inputWord (a : Nat) : PieceM Nat := do
  match (← getThe LowSt).inWord[a]? with
  | some j => return j
  | none =>
    let j ← freshWords 1
    modifyThe LowSt fun s => { s with inWord := s.inWord.insert a j, inputs := s.inputs.push (j, a) }
    return j

/-- The lamports of an account: the host does not have them next to its data, so they are never loaded from where accounts are mapped. -/
def isLamports (a : Nat) : Bool := a / 2 ^ 24 < 126 && a % 2 ^ 24 < 8

/-- Whether a load of `w` bytes at `a` finds, or can still get, a word of the frame. -/
def inFrame (w : MemWidth) (a : Nat) : PieceM Bool := do
  let s ← getThe LowSt
  let i := a % 8
  let at' := if i + w.bytes.toNat ≤ 8 then a - i else a
  return s.inputs.size < E.room || isLamports a || s.inWord.contains at'

/-- Where a load of `w` bytes at `a` reads the frame: the word around it, or a word of its own. -/
def loadPlace (w : MemWidth) (a : Nat) : PieceM (Nat × Nat) := do
  let i := a % 8
  if i + w.bytes.toNat ≤ 8 then return (← inputWord (a - i), i) else return (← inputWord a, 0)

def setReg (r : Nat) (h : Held) : PieceM Unit := modifyThe LowSt fun s => { s with here := { s.here with regs := s.here.regs.setIfInBounds r h } }
def heldBy (r : Nat) : PieceM Held := do return (← getThe LowSt).here.regs.getD r .free

/-- Step `i` is being written, on a way that ends before step `hi`. -/
structure Now where
  i : Nat
  hi : Nat
  /-- The step itself, when `i` looks past it: what it reads is still wanted. -/
  step : Nat := i

/-- A word for a value: one whose value is not read again on this way, or a new one. -/
def valueWord (n : Now) : PieceM Nat := do
  let s ← getThe LowSt
  if s.words < 440 then freshWords 1 else
    match s.here.spill.toList.find? fun (v, _) => (E.nextUse v n.step n.hi).isNone with
    | some (v, j) =>
      modifyThe LowSt fun s => { s with here := { s.here with spill := s.here.spill.erase v } }
      return j
    | none => freshWords 1

/-- Put the value in register `r` into the frame, if it is not there. -/
def save (n : Now) (v r : Nat) : PieceM Nat := do
  match (← getThe LowSt).here.spill[v]? with
  | some j => return j
  | none =>
    let j ← valueWord E n
    emitStep (.stx .b8 10 r.toUInt8 (wordOff j 0))
    modifyThe LowSt fun s => { s with here := { s.here with spill := s.here.spill.insert v j } }
    return j

/-- Register `r` is needed: what is in it and will be read again goes to the frame. -/
def vacate (n : Now) (r : Nat) : PieceM Unit := do
  if let .val v ← heldBy r then
    if (E.nextUse v n.i n.hi).isSome && (E.load? v).isNone then let _ ← save E n v r
  setReg r .free

/-- A register for something new, none of those in `keep`. -/
def alloc (n : Now) (keep : List Nat) : PieceM Nat := do
  let regs := (← getThe LowSt).here.regs
  let far (r : Nat) : Nat := match regs.getD r .free with
    | .free => 4000000002
    | .lit _ => 4000000000
    | .val v => match E.nextUse v n.i n.hi with | some n => 2 * n + (if (E.load? v).isSome then 1 else 0) | none => 4000000001
  let best := (List.range 10).foldl (init := none) fun (b : Option (Nat × Nat)) r =>
    if keep.contains r then b else match b with
      | some (_, f) => if f < far r then some (r, far r) else b
      | none => some (r, far r)
  let some (r, _) := best | throw "no register"
  vacate E n r
  return r

def findReg (h : Held) : PieceM (Option Nat) := do
  let regs := (← getThe LowSt).here.regs
  return (List.range 10).find? fun r => regs.getD r .free = h

def putLit (r : Nat) (c : UInt64) : PieceM Unit := match imm32 c with
  | some v => emitStep (.alu64Imm .mov r.toUInt8 v)
  | none => emitStep (.lddw r.toUInt8 c)

/-- A register that holds the constant `c`. -/
def litReg (n : Now) (keep : List Nat) (c : UInt64) : PieceM Nat := do
  if let some r ← findReg (.lit c) then return r
  let r ← alloc E n keep
  putLit r c
  setReg r (.lit c)
  return r

/-- Bring value `v`, which is in no register, into the empty register `r`. -/
def bring (r v : Nat) : PieceM Unit := do
  if let some c := E.const? v then putLit r c else
    match (← getThe LowSt).here.spill[v]? with
    | some j => emitStep (.ldx .b8 r.toUInt8 10 (wordOff j 0))
    | none => match E.load? v with
      | some (w, a) =>
        if ← inFrame E w a then
          let (j, k) ← loadPlace w a
          emitStep (.ldx w r.toUInt8 10 (wordOff j k))
          note (.bind r.toUInt8 (v - E.nc))
        else
          emitStep (.lddw r.toUInt8 (accountsAt + a.toUInt64))
          emit (.ldx w r.toUInt8 r.toUInt8 0)
          note (.far (v - E.nc))
      | none => throw s!"value {v} was lost: {match E.D.nds[v - E.nc]! with | .op o => reprStr o | .sumeq .. => "sums" | .call c => s!"call {repr c.derive}" | .res k j => s!"result {k} of {j}" | .ro .. => "data"} read at {E.uses.getD v #[]}"

/-- A register that holds value `v` (a node's, or a constant). -/
def valReg (n : Now) (keep : List Nat) (v : Nat) : PieceM Nat := do
  if let some c := E.const? v then return ← litReg E n keep c
  if let some r ← findReg (.val v) then return r
  let r ← alloc E n keep
  bring E r v
  setReg r (.val v)
  return r

/-- A register with a copy of `v` that may be overwritten; `v`'s own when nobody reads it after this step. -/
def copyReg (n : Now) (keep : List Nat) (v : Nat) : PieceM Nat := do
  match E.const? v with
  | some c =>
    let r ← alloc E n keep
    putLit r c
    return r
  | none =>
    let r ← valReg E n keep v
    if (E.nextUse v (n.i + 1) n.hi).isNone && !keep.contains r then
      setReg r .free
      return r
    let d ← alloc E n (r :: keep)
    emitStep (.alu64Reg .mov d.toUInt8 r.toUInt8)
    return d

/-- Register `d` has the value of node `i` now. -/
def bindTo (d i : Nat) : PieceM Unit := do
  note (.bind d.toUInt8 i)
  setReg d (.val (E.nc + i))

/-- Node `i`, of two operands that one instruction computes. -/
def lowBin (n : Now) (i : Nat) (op : BinOp) (a b : Nat) : PieceM Unit := do
  let some (w32, o) := aluOf op | throw s!"operation {repr op}"
  -- a constant, or the operand that lives on, goes on the right
  let later (v : Nat) := (E.nextUse v (n.i + 1) n.hi).isSome
  let (a, b) := if commutes op && ((E.const? a).isSome || ((E.const? b).isNone && later a && !later b)) then (b, a) else (a, b)
  let small := if w32 then none else (E.const? b).bind fun c => if (o = .div ∨ o = .mod) ∧ c = 0 then none else imm32 c
  match small with
  | some x =>
    let d ← copyReg E n [] a
    emitStep (.alu64Imm o d.toUInt8 x)
    bindTo E d i
  | none =>
    let r ← valReg E n [] b
    let d ← copyReg E n [r] a
    emitStep (if w32 then .alu32Reg o d.toUInt8 r.toUInt8 else .alu64Reg o d.toUInt8 r.toUInt8)
    bindTo E d i

/-- An operand of several instructions: a small constant, or a register that keeps it. -/
inductive Arg where
  | small (v : Int32)
  | reg (r : Nat)

def Arg.keep : Arg → List Nat
  | .small _ => []
  | .reg r => [r]

def argOf (n : Now) (keep : List Nat) (v : Nat) : PieceM Arg := do
  match (E.const? v).bind imm32 with
  | some c => return .small c
  | none => return .reg (← valReg E n keep v)

def emitArg (op : AluOp) (d : Nat) : Arg → PieceM Unit
  | .small v => emitStep (.alu64Imm op d.toUInt8 v)
  | .reg r => emitStep (.alu64Reg op d.toUInt8 r.toUInt8)

/-- `d` becomes 1 if it was not zero, else 0 (`neZero`); `e` is lost. -/
def emitNeZero (d e : Nat) : PieceM Unit := do
  emitStep (.alu64Reg .mov e.toUInt8 d.toUInt8)
  emitStep (.alu64Imm .neg e.toUInt8 0)
  emitStep (.alu64Reg .or d.toUInt8 e.toUInt8)
  emitStep (.alu64Imm .rsh d.toUInt8 63)

/-- `cmp8Of`. -/
def lowCmp8 (n : Now) (i a b : Nat) : PieceM Unit := do
  let p ← copyReg E n [] a
  let q ← copyReg E n [p] b
  let x ← alloc E n [p, q]
  emitStep (.alu64Reg .mov x.toUInt8 p.toUInt8)
  emitStep (.alu64Reg .xor x.toUInt8 q.toUInt8)
  let t ← alloc E n [p, q, x]
  let e ← alloc E n [p, q, x, t]
  for k in [32, 16, 8] do
    emitStep (.alu64Reg .mov t.toUInt8 x.toUInt8)
    emitStep (.alu64Imm .lsh t.toUInt8 (Int32.ofNat (64 - k)))
    emitNeZero t e
    emitStep (.alu64Imm .xor t.toUInt8 1)
    emitStep (.alu64Imm .mul t.toUInt8 (Int32.ofNat k))
    for r in [x, p, q] do emitStep (.alu64Reg .rsh r.toUInt8 t.toUInt8)
  emitStep (.alu64Imm .and p.toUInt8 255)
  emitStep (.alu64Imm .and q.toUInt8 255)
  emitStep (.alu64Reg .sub p.toUInt8 q.toUInt8)
  bindTo E p i

/-- Node `i`, a comparison, as a value (`boolOf`). -/
def lowBool (n : Now) (i : Nat) (op : BinOp) (a b : Nat) : PieceM Unit := do
  let zero := E.const? b = some 0
  let x ← argOf E n [] a
  let y ← argOf E n x.keep b
  let keep := x.keep ++ y.keep
  let d ← alloc E n keep
  match op with
  | .ne | .eq | .set =>
    emitArg .mov d x
    if op = .set then emitArg .and d y else unless zero do emitArg .xor d y
    let e ← alloc E n (d :: keep)
    emitNeZero d e
    if op = .eq then emitStep (.alu64Imm .xor d.toUInt8 1)
  | _ =>
    -- `below p q z`
    let (p, q, z, turned) := match op with | .ltu => (x, y, y, false) | .leu => (y, x, x, true) | .lts => (x, y, x, false) | _ => (y, x, y, true)
    emitArg .mov d p
    emitArg .sub d q
    let m ← alloc E n (d :: keep)
    emitArg .mov m p
    emitArg .xor m q
    let e ← alloc E n (d :: m :: keep)
    emitStep (.alu64Reg .mov e.toUInt8 d.toUInt8)
    emitArg .xor e z
    emitStep (.alu64Reg .and m.toUInt8 e.toUInt8)
    emitStep (.alu64Reg .xor d.toUInt8 m.toUInt8)
    emitStep (.alu64Imm .rsh d.toUInt8 63)
    if turned then emitStep (.alu64Imm .xor d.toUInt8 1)
  bindTo E d i

def lowUn (n : Now) (i : Nat) (op : UnOp) (a : Nat) : PieceM Unit := do
  match op with
  | .zext32 =>
    let r ← valReg E n [] a
    let d ← if (E.nextUse a (n.i + 1) n.hi).isNone && (E.const? a).isNone then pure r else alloc E n [r]
    emitStep (.alu32Reg .mov d.toUInt8 r.toUInt8)
    bindTo E d i
  | .neg =>
    let d ← copyReg E n [] a
    emitStep (.alu64Imm .neg d.toUInt8 0)
    bindTo E d i
  | _ =>
    let some k := endianOf op | throw s!"operation {repr op}"
    let d ← copyReg E n [] a
    emitStep (.endian k d.toUInt8)
    bindTo E d i

/-- `sameSum`. -/
def lowSums (n : Now) (i : Nat) (A B : List Nat) : PieceM Unit := do
  let half (keep : List Nat) (ts : List Nat) : PieceM (Nat × Nat) := do
    let lo ← alloc E n keep
    emitStep (.alu64Imm .mov lo.toUInt8 0)
    let hi ← alloc E n (lo :: keep)
    emitStep (.alu64Imm .mov hi.toUInt8 0)
    for a in ts.reverse do
      let r ← valReg E n (lo :: hi :: keep) a
      let t ← alloc E n (lo :: hi :: r :: keep)
      emitStep (.alu32Reg .mov t.toUInt8 r.toUInt8)
      emitStep (.alu64Reg .add lo.toUInt8 t.toUInt8)
      emitStep (.alu64Reg .mov t.toUInt8 r.toUInt8)
      emitStep (.alu64Imm .rsh t.toUInt8 32)
      emitStep (.alu64Reg .add hi.toUInt8 t.toUInt8)
    let t ← alloc E n (lo :: hi :: keep)
    emitStep (.alu64Reg .mov t.toUInt8 lo.toUInt8)
    emitStep (.alu64Imm .rsh t.toUInt8 32)
    emitStep (.alu64Reg .add hi.toUInt8 t.toUInt8)
    emitStep (.alu32Reg .mov lo.toUInt8 lo.toUInt8)
    return (lo, hi)
  let (l1, h1) ← half [] A
  let (l2, h2) ← half [l1, h1] B
  emitStep (.alu64Reg .xor l1.toUInt8 l2.toUInt8)
  emitStep (.alu64Reg .xor h1.toUInt8 h2.toUInt8)
  emitStep (.alu64Reg .or l1.toUInt8 h1.toUInt8)
  let e ← alloc E n [l1]
  emitNeZero l1 e
  emitStep (.alu64Imm .xor l1.toUInt8 1)
  bindTo E l1 i

/-- `d := a + c`, for an address. -/
def lowAddr (n : Now) (a : Nat) (c : UInt64) : PieceM Nat := do
  let r ← valReg E n [] a
  let d ← alloc E n [r]
  putLit d c
  emitStep (.alu64Reg .add d.toUInt8 r.toUInt8)
  return d

/-- The value of node `i`. -/
def lowNode (n : Now) (i : Nat) : PieceM Unit := do
  match E.D.nds[i]! with
  | .op (.load ..) => pure ()
  | .op (.bin op a b) =>
    if (aluOf op).isSome then lowBin E n i op a b
    else if op = .cmp8 then lowCmp8 E n i a b
    else if isCompare op then (let p := compared E.D op a b; lowBool E n i op p.1 p.2)
    else throw s!"operation {repr op}"
  | .op (.un op a) => lowUn E n i op a
  | .op (.loadx w a b) =>
    let d ← lowAddr E n b (accountsAt + a.toUInt64)
    emit (.ldx w d.toUInt8 d.toUInt8 0)
    note (.far i)
    setReg d (.val (E.nc + i))
  | .op o => throw s!"operation {repr o}"
  | .sumeq A B => lowSums E n i A B
  | .ro w a p =>
    let some P := E.Ps[p]? | throw "no such program"
    let d ← lowAddr E n a (accountsAt + (dataSlot p).toUInt64 - dataBase P)
    emit (.ldx w d.toUInt8 d.toUInt8 0)
    note (.far i)
    setReg d (.val (E.nc + i))
  | .res _ j => match E.D.nds[j]! with
    | .call c => match c.derive with
      | some (true, _) =>
        let r ← valReg E n [] (E.nc + j)
        let d ← alloc E n [r]
        emitStep (.alu64Imm .mov d.toUInt8 256)
        emitStep (.alu64Reg .sub d.toUInt8 r.toUInt8)
        emitStep (.alu64Imm .mul d.toUInt8 1500)
        bindTo E d i
      | some (false, _) =>
        let d ← alloc E n []
        emitStep (.alu64Imm .mov d.toUInt8 1500)
        bindTo E d i
      | none => throw "a result that its call did not leave"
    | _ => throw "a result of nothing"
  | .call _ => throw "a call out of its place"

/-- A jump, to be filled in, that is taken when `if c x y`. -/
def lowJump (n : Now) (c : JmpCond) (x y : Nat) (to : Option Nat) : PieceM Unit := do
  let r ← valReg E n [] x
  match (E.const? y).bind imm32 with
  | some v => emitJump (.jcc64Imm c r.toUInt8 0 v) to
  | none => emitJump (.jcc64Reg c r.toUInt8 (← valReg E n [r] y).toUInt8 0) to

/-- The jump that is taken when value `a` is not `pol`. -/
def lowCond (n : Now) (a : Nat) (pol : Bool) (to : Option Nat) : PieceM Unit := do
  let whole : PieceM Unit := do
    let r ← valReg E n [] a
    emitJump (.jcc64Imm (if pol then .eq else .ne) r.toUInt8 0 0) to
  match fusedAt E.D E.whole a with
  | some (op, p, q) =>
    let ways := leaves op pol
    -- the side that is a constant on the right
    match ways.find? (fun l => (E.const? (if l.2 then p else q)).isSome) <|> ways.head? with
    | some (c, sw) => if sw then lowJump E n c q p to else lowJump E n c p q to
    | none => whole
  | none => whole

/-- `[r10 + off]` for the stack offset `o` above the frame, when within signed 16-bit reach. -/
def aboveOff? (o : Nat) : Option Int16 :=
  let d : Int := (o : Int) - (E.base + 4096)
  if 0 ≤ d ∧ d + 8 ≤ 32767 then some (Int16.ofInt d) else none

/-- Everything that is read later and lies in `r0 .. r5` goes to the frame. -/
def clearLow (n : Now) : PieceM Unit := do for r in List.range 6 do vacate E { n with i := n.i + 1 } r

/-- Value `v` into register `r`, which is free. -/
def loadInto (r v : Nat) : PieceM Unit := do
  match ← findReg (.val v) with
  | some q => emitStep (.alu64Reg .mov r.toUInt8 q.toUInt8)
  | none => bring E r v

/-- An error that comes of a callee names it: the recorder can follow it instead of re-running it (`fx_slicer_avoid`). -/
def ofCallee {α : Type} (c : CallSpec) (x : Except String α) : Except String α :=
  match x with
  | .ok a => .ok a
  | .error e => .error s!"callee {c.prog} {c.entry}: {e}"

/-- The same callee on the same known arguments has one copy, written once at slot 0 and relocated when placed. -/
def copyFor (c : CallSpec) (args : List AV) : PieceM Nat := do
  let k := renamed #[] c
  let s ← getThe LowSt
  match (List.range s.copies.size).find? fun j => s.copies[j]!.c = k && s.copies[j]!.args = args with
  | some j => return j
  | none =>
    let some P := E.Ps[c.prog]? | throw "no such program"
    let some x := E.known.find? fun x => x.c = k && x.args = args | throw "a callee that was not explored"
    let o ← ofCallee c (copyOf P x E.nest (stackAt + E.base + 4096))
    let s ← getThe LowSt
    if o.reads && s.data.isSome && s.data ≠ some c.prog then throw "data of two programs"
    set { s with copies := s.copies.push o.copy, tails := s.tails.push o.code, data := if o.reads then some c.prog else s.data }
    return s.copies.size

def lowCall (n : Now) (i : Nat) (c : CallSpec) : PieceM Unit := do
  let D := E.D
  let node (k : Nat) : Option Nat := E.resAt[(i, k)]?
  let some st := node c.nres | throw "a call that nobody counts"
  let some rs := (List.range c.nres).mapM node | throw "a call without its results"
  -- a register for the count that has no result
  let some q := [1, 2, 3, 4, 5].find? fun q : Nat => !c.rets.contains q.toUInt8 | ofCallee c (.error "results in all registers")
  let args := argsOf D c
  let k ← copyFor E c args
  -- what goes in through the caller's cells
  for cell in c.ins do
    if cell.2.1 ≠ .b8 then ofCallee c (.error "a narrow cell")
    if cell.1.toNat < stackAt + E.base + 4096 then throw s!"at depth {E.nest} the cell {cell.1.toNat - stackAt} is out of reach"
    let r ← valReg E n [] cell.2.2
    match aboveOff? E (cell.1.toNat - stackAt) with
    | some off => emitStep (.stx .b8 10 r.toUInt8 off)
    | none =>
      let b ← litReg E n [r] cell.1
      emitStep (.stx .b8 b.toUInt8 r.toUInt8 0)
  -- arguments that lie in registers the others go to are put away first
  for r in List.range 6 do
    if let .val v ← heldBy r then if c.regs.contains v && (E.load? v).isNone then let _ ← save E n v r
  clearLow E n
  for j in List.range 5 do unless c.unread.contains j do loadInto E (j + 1) (c.regs.getD j 0)
  let K := (← getThe LowSt).copies[k]!
  modifyThe LowSt fun s => { s with calls := s.calls.push (s.code.size, k) }
  emit (.callImm 0)
  emit (.lddw q.toUInt8 K.cnt.toUInt64)
  emit (.ldx .b8 q.toUInt8 q.toUInt8 0)
  emitJump (.jcc64Imm .gt q.toUInt8 0 (Int32.ofNat replayLimit)) none
  note (.call i k q.toUInt8 st rs)
  let later (v : Nat) := (E.nextUse v (n.i + 1) n.hi).isSome
  if later (E.nc + st) then setReg q (.val (E.nc + st))
  for j in List.range c.rets.length do
    let v := E.nc + rs.getD (c.outs.size + j) 0
    if later v then setReg (c.rets.getD j 0).toNat (.val v)
  if later (E.nc + i) then
    let some prog := E.Ps[c.prog]? | throw "no such program"
    if gives { P := prog, Q := prog.p, c := K.c, fp0 := 0, low := 0, cnt := 0, tmp := 0 } K.nodes 0 then setReg 0 (.val (E.nc + i)) else throw "a result that the callee does not give"
  for j in List.range c.outs.size do
    let v := E.nc + rs.getD j 0
    if later v then
      let (va, w) := c.outs[j]!
      if va.toNat < stackAt + E.base + 4096 then throw s!"at depth {E.nest} the cell {va.toNat - stackAt} is out of reach"
      let d ← alloc E { n with i := n.i + 1 } []
      match aboveOff? E (va.toNat - stackAt) with
      | some off => emitStep (.ldx w d.toUInt8 10 off)
      | none =>
        putLit d va
        emitStep (.ldx w d.toUInt8 d.toUInt8 0)
      setReg d (.val v)

/-- Word `j` of the frame has the constant `c`. -/
def litWord (n : Now) (j : Nat) (c : UInt64) : PieceM Unit := do
  if (← getThe LowSt).here.lits[j]? = some c then return
  match imm32 c with
  | some v => emitStep (.stImm .b8 10 (wordOff j 0) v)
  | none =>
    let r ← litReg E n [] c
    emitStep (.stx .b8 10 r.toUInt8 (wordOff j 0))
  modifyThe LowSt fun s => { s with here := { s.here with lits := s.here.lits.insert j c } }

def lowDerive (n : Now) (i : Nat) (c : CallSpec) (find : Bool) (len : Nat) : PieceM Unit := do
  let node (k : Nat) : Option Nat := E.resAt[(i, k)]?
  let some rs := (List.range 4).mapM node | throw "a derivation without its address"
  let sl := slicesOf len
  let shared (get : LowSt → Option Nat) (put : LowSt → Nat → LowSt) (k : Nat) : PieceM Nat := do
    match get (← getThe LowSt) with
    | some w => return w
    | none => let w ← freshWords k; modifyThe LowSt fun s => put s w; return w
  if c.ins.size > 40 || sl.length > 9 then throw "long seeds"
  let sw ← shared (·.seedW) (fun s w => { s with seedW := some w }) 40
  let tw ← shared (·.tableW) (fun s w => { s with tableW := some w }) 18
  let ow ← freshWords 5
  let bw := ow + 4
  let at' (o : Nat) : UInt64 := 0x200000000 + (E.base + o).toUInt64
  for k in List.range c.ins.size do
    match (E.const? c.ins[k]!.2.2).bind imm32 with
    | some v => emitStep (.stImm .b8 10 (wordOff (sw + k) 0) v)
    | none =>
      let r ← valReg E n [] c.ins[k]!.2.2
      emitStep (.stx .b8 10 r.toUInt8 (wordOff (sw + k) 0))
  for k in List.range sl.length do
    litWord E n (tw + 2 * k) (at' (8 * sw + sl[k]!.1))
    litWord E n (tw + 2 * k + 1) sl[k]!.2.toUInt64
  if find then emitStep (.stImm .b8 10 (wordOff bw 0) 0)
  clearLow E n
  putLit 1 (at' (8 * tw))
  putLit 2 sl.length.toUInt64
  putLit 3 (at' (8 * sw + len))
  putLit 4 (at' (8 * ow))
  if find then putLit 5 (at' (8 * bw))
  emit (.callSyscall (if find then SvmSyscalls.SYS_SOL_TRY_FIND_PROGRAM_ADDRESS else SvmSyscalls.SYS_SOL_CREATE_PROGRAM_ADDRESS))
  emitJump (.jcc64Imm .ne 0 0 0) none
  note (.derive i sw tw ow bw rs)
  modifyThe LowSt fun s => { s with here := { s.here with
    spill := let m := (List.range 4).foldl (fun m k => m.insert (E.nc + rs.getD k 0) (ow + k)) s.here.spill; if find then m.insert (E.nc + i) bw else m } }

def lowFact (n : Now) (f : Fact) : PieceM Unit := do
  match f with
  | .cond a pol => lowCond E n a pol none; note (.test f)
  | .within a b c =>
    if E.const? b = some 0 then lowJump E n .gt a c none
    else
      let y ← argOf E n [] c
      let bv ← argOf E n y.keep b
      let d ← copyReg E n (y.keep ++ bv.keep) a
      emitArg .sub d bv
      match y with
      | .small v => emitJump (.jcc64Imm .gt d.toUInt8 0 v) none
      | .reg r => emitJump (.jcc64Reg .gt d.toUInt8 r.toUInt8 0) none
      setReg d .free
    note (.test f)
  | .inData i => match E.D.nds[i]! with
    | .ro w a p =>
      let some P := E.Ps[p]? | throw "no such program"
      if !dataOk E.Ps p || P.ro.size < w.bytes.toNat then throw "data the code cannot read"
      let some last := imm32 (P.ro.size - w.bytes.toNat).toUInt64 | throw "much data"
      let r ← valReg E n [] a
      let d ← if dataBase P = 0 then pure r else do
        let b ← litReg E n [r] (dataBase P)
        let d ← alloc E n [r, b]
        emitStep (.alu64Reg .mov d.toUInt8 r.toUInt8)
        emitStep (.alu64Reg .sub d.toUInt8 b.toUInt8)
        pure d
      emitJump (.jcc64Imm .gt d.toUInt8 0 last) none
      if dataBase P ≠ 0 then setReg d .free
      note (.test f)
    | _ => throw "no data"
  | .called i => match E.D.nds[i]! with
    | .call c => match c.derive with
      | some (find, len) => lowDerive E n i c find len
      | none => lowCall E n i c
    | _ => throw "no call"

/-- A value as a result: a constant, or a word of the frame that has it. -/
def result (n : Now) (a : Nat) : PieceM Src := do
  if let some c := E.const? a then return .lit c
  if let some j := (← getThe LowSt).here.spill[a]? then return .word j
  if let some (.b8, b) := E.load? a then if b % 8 = 0 && (← inFrame E .b8 b) then return .word (← inputWord b)
  let r ← valReg E n [] a
  return .word (← save E n a r)

def lowLeaf (n : Now) (k : Nat) : PieceM Unit := do
  let p := E.paths[k]!
  let mut puts : Array Put := #[]
  let mut units : Src := .lit 0
  let mut rets : Array (Nat × Src) := #[]
  for o in p.t.ops do
    match o with
    | .store w a at' => puts := puts.push { w, a := at', x := ← result E n (at! p.num a), d := none }
    | .storex w a b at' => puts := puts.push { w, a := at', x := ← result E n (at! p.num a), d := some (← result E n (at! p.num b)) }
    | .out a slot => if slot = 0 then units := ← result E n (at! p.num a) else rets := rets.push (a, ← result E n (at! p.num a))
    | _ => pure ()
  modifyThe LowSt fun s => { s with leaves := s.leaves.setIfInBounds k { puts := puts.toList, units, rets := rets.toList } }
  emit (.alu64Imm .mov 0 (Int32.ofNat (k + 1)))
  emit .exit

def seqAll (l : Notes) (k : Acts) : Acts := l.foldr .seq k

/-- The steps from `i` to `hi`, which are one way through the tree, and what branches off it. -/
partial def lowWay (i hi : Nat) : LowM Acts := do
  let rec go (i : Nat) (acc : Notes) : LowM Acts := do
    match E.todo[i]! with
    | .value k => let ((), l) ← (lowNode E ⟨i, hi, i⟩ k).run acc; go (i + 1) l
    | .fact f => let ((), l) ← (lowFact E ⟨i, hi, i⟩ f).run acc; go (i + 1) l
    | .leaf k => let ((), l) ← (lowLeaf E ⟨i, hi, i⟩ k).run acc; return seqAll l (.stop k)
    | .fork a pol other =>
      let ((), l) ← (lowCond E ⟨i, hi, i⟩ a pol (some other)).run acc
      let here := (← get).here
      let x ← lowWay (i + 1) other
      modify fun s => { s with here, starts := s.starts.insert other s.pc }
      let y ← lowWay other hi
      return seqAll l (.fork a pol x y)
  go i #[]

end

/-- Values that something else than a test reads: they need a register. -/
def wholeOf (D : Dag) (paths : Array Path) (leavesUsed : List Nat) (tr : Tr) : Std.HashMap Nat Unit :=
  let m := D.nds.foldl (init := ({} : Std.HashMap Nat Unit)) fun m n => match n with
    | .op (.bin op a b) => let p := compared D op a b; (m.insert p.1 ()).insert p.2 ()
    | .res .. => m
    | n => n.refs.foldl (fun m a => m.insert a ()) m
  let m := leavesUsed.foldl (fun m l => (leafReads paths[l]!).foldl (fun m a => m.insert a ()) m) m
  let rec go : Tr → Std.HashMap Nat Unit → Std.HashMap Nat Unit
    | .leaf _, m => m
    | .test (.within a b c) k, m => go k (((m.insert a ()).insert b ()).insert c ())
    | .test _ k, m => go k m
    | .fork _ _ a b, m => go b (go a m)
  go tr m

structure Lowered where
  text : ByteArray
  code : PathCode

/-- **The code of a plan**, and the notes for `codeOk`. -/
def lower (Ps : Array Prog) (p : Plan) (known : Array Explored) (room nest : Nat) : Except String Lowered := do
  let D := p.dag
  let whole := wholeOf D p.paths p.tree.leaves p.tree
  let todo := schedule D p.paths whole p.tree (Array.replicate D.nds.size false) #[]
  let n := D.nc + D.nds.size
  let uses := (Array.range todo.size).foldl (init := Array.replicate n (#[] : Array Nat)) fun m i =>
    let add (m : Array (Array Nat)) (v : Nat) := m.modify v fun l => if l.back? = some i then l else l.push i
    match todo[i]! with
    | .value k => (ndReads D k).foldl add m
    | .fact f => (factReads D whole f).foldl add m
    | .fork a pol _ => (factReads D whole (.cond a pol)).foldl add m
    | .leaf k => (leafReads p.paths[k]!).foldl add m
  let resAt : Std.HashMap (Nat × Nat) Nat := (Array.range D.nds.size).foldl (init := {}) fun m j => match D.nds[j]! with
    | .res k i => m.insert (i, k) j
    | _ => m
  -- pre-order account words that are read so adjacent words of an account share one `memcpy` in `fx_proved_run`
  let loadAddrs : Array Nat := ((Array.range D.nds.size).foldl (init := ({} : Std.HashMap Nat Unit)) fun m j =>
    if (uses.getD (D.nc + j) #[]).isEmpty then m else match D.nds[j]! with
      | .op (.load w a) =>
        let i := a % 8
        m.insert (if i + w.bytes.toNat ≤ 8 then a - i else a) ()
      | _ => m).toList.map (·.1) |>.toArray.qsort (· < ·)
  let (inWord0, inputs0, words0) := loadAddrs.foldl (init := (({} : Std.HashMap Nat Nat), (#[] : Array (Nat × Nat)), 0)) fun (iw, ins, w) a =>
    if (ins.size < room || isLamports a) && w < 512 then (iw.insert a w, ins.push (w, a), w + 1) else (iw, ins, w)
  let E : LowEnv := { Ps, D, paths := p.paths, nest, todo, uses, whole, known, room, resAt }
  let head : Array Insn := (Array.range nest).flatMap fun k => #[Insn.callImm (2 * k + 2), .exit]
  let (acts, s) ← (lowWay E 0 todo.size).run { code := head, pc := 2 * nest, inWord := inWord0, inputs := inputs0, words := words0, leaves := Array.replicate p.paths.size { puts := [], units := .lit 0 } }
  let fail := s.pc
  let mut code := s.code ++ #[.alu64Imm .mov 0 0, .exit]
  let mut pc := s.pc + 2
  -- relocate each copy once to its slot
  let mut copies : Array Copy := #[]
  for idx in [:s.copies.size] do
    let (cCode, cCopy) := relocateCopy s.tails[idx]! s.copies[idx]! pc
    copies := copies.push cCopy
    code := code ++ cCode
    pc := cCode.foldl (fun n i => n + i.slots) pc
  for (i, at', to) in s.jumps do
    let t := match to with | none => fail | some k => s.starts.getD k 0
    let off := (t : Int) - at' - 1
    if off > 32767 then throw "a long jump"
    code := code.modify i fun
      | .jcc64Imm c d _ v => .jcc64Imm c d (Int16.ofInt off) v
      | .jcc64Reg c d r _ => .jcc64Reg c d r (Int16.ofInt off)
      | i => i
  for (i, k) in s.calls do code := code.modify i fun _ => .callImm copies[k]!.pc
  let (text, _) := code.foldl (init := (ByteArray.empty, 0)) fun (b, pc) i => (pushInsn b pc i, pc + i.slots)
  return { text, code := { nest, inputs := s.inputs, fail, acts, copies, cw := s.cw.getD 0, tw := s.tw, leaves := s.leaves, data := s.data } }

/-- The least depth at which everything the code touches is in reach, and as many inputs in the frame as leave room for the values. -/
def lowerAt (Ps : Array Prog) (p : Plan) (known : Array Explored) : Nat → Nat → Nat → Except String Lowered
  | 0, room, nest => lower Ps p known room nest
  | k + 1, room, nest => match lower Ps p known room nest with
    | .ok L => .ok L
    | .error e =>
      if e.endsWith "out of reach" then lowerAt Ps p known k room (nest + 1)
      else if e = "the frame is full" && room > 0 then lowerAt Ps p known k (if room > 100 then 100 else 0) nest
      else .error e

/-- What the callees of the graph do, each looked at once. It does not depend on the tree. -/
def exploredOf (Ps : Array Prog) (D : Dag) : Except String (Array Explored) :=
  D.nds.foldlM (init := (#[] : Array Explored)) fun l n => match n with
    | .call c =>
      let k := renamed #[] c
      let args := argsOf D c
      if c.derive.isSome || l.any (fun x => x.c = k && x.args = args) then pure l else match Ps[c.prog]? with
        | some P => do pure (l.push (← ofCallee c (exploreCallee P k args)))
        | none => throw "no such program"
    | _ => pure l

def lowerWith (Ps : Array Prog) (known : Array Explored) (p : Plan) : Except String Lowered := lowerAt Ps p known 10 224 0

def lowerDeep (Ps : Array Prog) (p : Plan) : Except String Lowered := do lowerWith Ps (← exploredOf Ps p.dag) p

/-- The program the verifier makes of the code, when the code is right. -/
def lowerChecked (Ps : Array Prog) (p : Plan) : Except String (Lowered × VerifiedProgram) := do
  let L ← lowerDeep Ps p
  match verifyProgramWithConfig .v0 L.text 0 (.forVersion .v0) with
  | .error e => throw s!"verifier: {repr e}"
  | .ok prog => if codeOk Ps prog p.dag p.paths L.code then return (L, prog) else throw "code that is not the paths"

end Trjitt.Decompile.TapeCode
