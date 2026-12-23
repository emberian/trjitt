-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.TapeCode

/-!
# Code for a tape

`lower` writes a tape as an sBPF program for the proved compiler, on the registers `r0 .. r9` and the words of one stack
frame. The caller puts the accounts' words the tape reads into the frame, and finds the results there.

Loads happen where a value is first needed, and again when it had to go; a comparison that only a guard reads becomes the
guard's jump; when a register is needed, the value that is read again last gives up its own.

None of it is trusted. `lower` notes beside each instruction what it is for (`Act`), and `codeOk` (`TapeCompiled.lean`) follows
the program the verifier makes of the text, with these notes, and accepts it only if it computes the tape.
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

/-- An instruction of the kinds `lower` writes, for version 0. -/
def pushInsn (b : ByteArray) : Insn → ByteArray
  | .alu64Imm op d imm => pushWord b (0x07 ||| aluNibble op) d 0 0 imm.toUInt32
  | .alu64Reg op d s => pushWord b (0x0f ||| aluNibble op) d s 0 0
  | .alu32Reg op d s => pushWord b (0x0c ||| aluNibble op) d s 0 0
  | .endian k d => match k with
    | .be16 => pushWord b 0xdc d 0 0 16 | .be32 => pushWord b 0xdc d 0 0 32 | .be64 => pushWord b 0xdc d 0 0 64
    | .le16 => pushWord b 0xd4 d 0 0 16 | .le32 => pushWord b 0xd4 d 0 0 32 | .le64 => pushWord b 0xd4 d 0 0 64
  | .lddw d v => pushWord (pushWord b 0x18 d 0 0 v.toUInt32) 0 0 0 0 (v >>> 32).toUInt32
  | .ldx w d s off => pushWord b (0x61 ||| widthBits w) d s off 0
  | .stx w d s off => pushWord b (0x63 ||| widthBits w) d s off 0
  | .jcc64Imm c d off imm => pushWord b (0x05 ||| jccNibble c) d 0 off imm.toUInt32
  | .jcc64Reg c d s off => pushWord b (0x0d ||| jccNibble c) d s off 0
  | .exit => pushWord b 0x95 0 0 0 0
  | _ => b

/-! ## The state of the allocator -/

inductive Held where
  | free
  | val (v : Nat)
  | lit (c : UInt64)
  deriving Inhabited, DecidableEq

structure LowSt where
  code : Array Insn := #[]
  acts : Array Act := #[]
  /-- Slots written. -/
  pc : Nat := 0
  regs : Array Held := Array.replicate 10 .free
  /-- Where an account word lies in the frame, by address. -/
  inWord : Std.HashMap Nat Nat := {}
  inputs : Array (Nat × Nat) := #[]
  /-- Where a value was put in the frame. -/
  spill : Std.HashMap Nat Nat := {}
  words : Nat := 0
  puts : Array Put := #[]
  units : Src := .lit 0
  rets : Array (Nat × Src) := #[]

abbrev LowM := StateT LowSt (Except String)

/-- What the whole lowering looks at. -/
structure LowEnv where
  t : FissionTape
  /-- For every value, the operations whose code reads it, in order. -/
  uses : Array (Array Nat)
  /-- Comparisons that only guards read: no code of their own. -/
  fused : Array Bool

def emit (i : Insn) (a : Act) : LowM Unit := modify fun s => { s with code := s.code.push i, acts := s.acts.push a, pc := s.pc + i.slots }
def note (a : Act) : LowM Unit := modify fun s => { s with acts := s.acts.push a }

def freshWord : LowM Nat := do
  let s ← get
  if s.words ≥ 512 then throw "the frame is full"
  set { s with words := s.words + 1 }
  return s.words

def wordOff (j i : Nat) : Int16 := Int16.ofInt ((8 * j + i : Nat) - 4096 : Int)

section
variable (E : LowEnv)

def LowEnv.nc : Nat := E.t.consts.size
def LowEnv.const? (a : Nat) : Option UInt64 := if a < E.nc then E.t.consts[a]? else none
def LowEnv.op? (a : Nat) : Option FissionOp := if a < E.nc then none else E.t.ops[a - E.nc]?

/-- When a value is read next, from operation `i` on. -/
def LowEnv.nextUse (v i : Nat) : Option Nat := (E.uses.getD v #[]).find? (i ≤ ·)

def LowEnv.isLoad (v : Nat) : Bool := match E.op? v with | some (.load ..) => true | _ => false

def imm32 (c : UInt64) : Option Int32 :=
  let i := Int32.ofUInt32 c.toUInt32
  if sext32To64 i = c then some i else none

/-- The word of the frame that has the accounts' eight bytes at `a`. -/
def inputWord (a : Nat) : LowM Nat := do
  match (← get).inWord[a]? with
  | some j => return j
  | none =>
    let j ← freshWord
    modify fun s => { s with inWord := s.inWord.insert a j, inputs := s.inputs.push (j, a) }
    return j

/-- Where a load of `w` bytes at `a` reads the frame: the word around it, or a word of its own. -/
def loadPlace (w : MemWidth) (a : Nat) : LowM (Nat × Nat) := do
  let i := a % 8
  if i + w.bytes.toNat ≤ 8 then return (← inputWord (a - i), i) else return (← inputWord a, 0)

def setReg (r : Nat) (h : Held) : LowM Unit := modify fun s => { s with regs := s.regs.setIfInBounds r h }

/-- Put the value in register `r` into the frame, if it is not there. -/
def save (v r : Nat) : LowM Nat := do
  match (← get).spill[v]? with
  | some j => return j
  | none =>
    let j ← freshWord
    emit (.stx .b8 10 r.toUInt8 (wordOff j 0)) .step
    modify fun s => { s with spill := s.spill.insert v j }
    return j

/-- A register for something new at operation `i`, none of those in `keep`. -/
def alloc (i : Nat) (keep : List Nat) : LowM Nat := do
  let regs := (← get).regs
  let far (r : Nat) : Nat := match regs.getD r .free with
    | .free => 4000000002
    | .lit _ => 4000000000
    | .val v => match E.nextUse v i with | some n => n | none => 4000000001
  let best := (List.range 10).foldl (init := none) fun (b : Option (Nat × Nat)) r =>
    if keep.contains r then b else match b with
      | some (_, f) => if f < far r then some (r, far r) else b
      | none => some (r, far r)
  let some (r, _) := best | throw "no register"
  if let .val v := regs.getD r .free then
    if (E.nextUse v i).isSome && !E.isLoad v then let _ ← save v r
  setReg r .free
  return r

def findReg (h : Held) : LowM (Option Nat) := do
  let regs := (← get).regs
  return (List.range 10).find? fun r => regs.getD r .free = h

/-- A register that holds the constant `c`. -/
def litReg (i : Nat) (keep : List Nat) (c : UInt64) : LowM Nat := do
  if let some r ← findReg (.lit c) then return r
  let r ← alloc E i keep
  match imm32 c with
  | some v => emit (.alu64Imm .mov r.toUInt8 v) .step
  | none => emit (.lddw r.toUInt8 c) .step
  setReg r (.lit c)
  return r

/-- A register that holds value `v` (an operation's, or a constant). -/
def valReg (i : Nat) (keep : List Nat) (v : Nat) : LowM Nat := do
  if let some c := E.const? v then return ← litReg E i keep c
  if let some r ← findReg (.val v) then return r
  let r ← alloc E i keep
  match (← get).spill[v]? with
  | some j => emit (.ldx .b8 r.toUInt8 10 (wordOff j 0)) .step
  | none =>
    match E.op? v with
    | some (.load w a) =>
      let (j, k) ← loadPlace w a
      emit (.ldx w r.toUInt8 10 (wordOff j k)) .step
      note (.bind r.toUInt8 (v - E.nc))
    | _ => throw s!"value {v} was lost"
  setReg r (.val v)
  return r

/-- A register with a copy of `v` that may be overwritten; `v`'s own when nobody reads it after operation `i`. -/
def copyReg (i : Nat) (keep : List Nat) (v : Nat) : LowM Nat := do
  match E.const? v with
  | some c =>
    let r ← alloc E i keep
    match imm32 c with
    | some x => emit (.alu64Imm .mov r.toUInt8 x) .step
    | none => emit (.lddw r.toUInt8 c) .step
    return r
  | none =>
    let r ← valReg E i keep v
    if (E.nextUse v (i + 1)).isNone && !keep.contains r then return r
    let d ← alloc E i (r :: keep)
    emit (.alu64Reg .mov d.toUInt8 r.toUInt8) .step
    return d

/-- Operation `i` of two operands that one instruction computes. -/
def lowBin (i : Nat) (op : BinOp) (a b : Nat) : LowM Unit := do
  let some (w32, o) := aluOf op | throw s!"operation {repr op}"
  let v := E.nc + i
  -- a constant, or the operand that lives on, goes on the right
  let (a, b) := if commutes op && ((E.const? a).isSome || ((E.const? b).isNone && (E.nextUse a (i + 1)).isSome && (E.nextUse b (i + 1)).isNone)) then (b, a) else (a, b)
  let small := if w32 then none else (E.const? b).bind fun c => if (o = .div ∨ o = .mod) ∧ c = 0 then none else imm32 c
  let d ← match small with
    | some x => do
      let d ← copyReg E i [] a
      emit (.alu64Imm o d.toUInt8 x) .step
      pure d
    | none => do
      let r ← valReg E i [] b
      let d ← copyReg E i [r] a
      emit (if w32 then .alu32Reg o d.toUInt8 r.toUInt8 else .alu64Reg o d.toUInt8 r.toUInt8) .step
      pure d
  note (.bind d.toUInt8 i)
  setReg d (.val v)

/-- An operand of several instructions: a small constant, or a register that keeps it. -/
inductive Arg where
  | small (v : Int32)
  | reg (r : Nat)

def Arg.keep : Arg → List Nat
  | .small _ => []
  | .reg r => [r]

def argOf (i : Nat) (keep : List Nat) (v : Nat) : LowM Arg := do
  match (E.const? v).bind imm32 with
  | some c => return .small c
  | none => return .reg (← valReg E i keep v)

def emitArg (op : AluOp) (d : Nat) : Arg → LowM Unit
  | .small v => emit (.alu64Imm op d.toUInt8 v) .step
  | .reg r => emit (.alu64Reg op d.toUInt8 r.toUInt8) .step

/-- `d` becomes 1 if it was not zero, else 0 (`neZero`). -/
def emitNeZero (i d : Nat) (keep : List Nat) : LowM Unit := do
  let e ← alloc E i (d :: keep)
  emit (.alu64Reg .mov e.toUInt8 d.toUInt8) .step
  emit (.alu64Imm .neg e.toUInt8 0) .step
  emit (.alu64Reg .or d.toUInt8 e.toUInt8) .step
  emit (.alu64Imm .rsh d.toUInt8 63) .step

/-- Operation `i`, a comparison, as a value (`boolOf`). -/
def lowBool (i : Nat) (op : BinOp) (a b : Nat) : LowM Unit := do
  let zero := E.const? b = some 0
  let x ← argOf E i [] a
  let y ← argOf E i x.keep b
  let keep := x.keep ++ y.keep
  let d ← alloc E i keep
  match op with
  | .ne | .eq | .set =>
    emitArg .mov d x
    if op = .set then emitArg .and d y else unless zero do emitArg .xor d y
    emitNeZero E i d keep
    if op = .eq then emit (.alu64Imm .xor d.toUInt8 1) .step
  | _ =>
    -- `below p q z`
    let (p, q, z, turned) := match op with | .ltu => (x, y, y, false) | .leu => (y, x, x, true) | .lts => (x, y, x, false) | _ => (y, x, y, true)
    emitArg .mov d p
    emitArg .sub d q
    let m ← alloc E i (d :: keep)
    emitArg .mov m p
    emitArg .xor m q
    let e ← alloc E i (d :: m :: keep)
    emit (.alu64Reg .mov e.toUInt8 d.toUInt8) .step
    emitArg .xor e z
    emit (.alu64Reg .and m.toUInt8 e.toUInt8) .step
    emit (.alu64Reg .xor d.toUInt8 m.toUInt8) .step
    emit (.alu64Imm .rsh d.toUInt8 63) .step
    if turned then emit (.alu64Imm .xor d.toUInt8 1) .step
  note (.bind d.toUInt8 i)
  setReg d (.val (E.nc + i))

def lowUn (i : Nat) (op : UnOp) (a : Nat) : LowM Unit := do
  let v := E.nc + i
  let d ← match op with
    | .zext32 => do
      let r ← valReg E i [] a
      let d ← if (E.nextUse a (i + 1)).isNone then pure r else alloc E i [r]
      emit (.alu32Reg .mov d.toUInt8 r.toUInt8) .step
      pure d
    | .neg => do
      let d ← copyReg E i [] a
      emit (.alu64Imm .neg d.toUInt8 0) .step
      pure d
    | _ => do
      let some k := endianOf op | throw s!"operation {repr op}"
      let d ← copyReg E i [] a
      emit (.endian k d.toUInt8) .step
      pure d
  note (.bind d.toUInt8 i)
  setReg d (.val v)

/-- Leave to `fail` (its place is filled in at the end) if `c x y`. -/
def lowJump (i : Nat) (c : JmpCond) (x y : Nat) : LowM Unit := do
  let r ← valReg E i [] x
  match (E.const? y).bind imm32 with
  | some v => emit (.jcc64Imm c r.toUInt8 0 v) (.test i)
  | none =>
    let q ← valReg E i [r] y
    emit (.jcc64Reg c r.toUInt8 q.toUInt8 0) (.test i)

def lowGuard (i a : Nat) (pol : Bool) : LowM Unit := do
  let whole : LowM Unit := do
    let r ← valReg E i [] a
    emit (.jcc64Imm (if pol then .eq else .ne) r.toUInt8 0 0) (.test i)
  if !E.fused.getD a false then whole else
    match E.op? a with
    | some (.bin op p q) =>
      let ways := leaves op pol
      -- the side that is a constant on the right
      match ways.find? (fun l => (E.const? (if l.2 then p else q)).isSome) <|> ways.head? with
      | some (c, sw) => if sw then lowJump E i c q p else lowJump E i c p q
      | none => throw s!"guard on {repr op}"
    | _ => whole

/-- A value as a result: a constant, or a word of the frame that has it. -/
def result (i a : Nat) : LowM Src := do
  if let some c := E.const? a then return .lit c
  if let some j := (← get).spill[a]? then return .word j
  if let some (.load .b8 b) := E.op? a then if b % 8 = 0 then return .word (← inputWord b)
  let r ← valReg E i [] a
  return .word (← save a r)

def lowOp (i : Nat) : FissionOp → LowM Unit
  | .nop | .load .. => pure ()
  | .bin op a b => if E.fused.getD (E.nc + i) false || (E.uses.getD (E.nc + i) #[]).isEmpty then pure () else
      if (aluOf op).isSome then lowBin E i op a b else if op matches .eq | .ne | .ltu | .leu | .lts | .les | .set then lowBool E i op a b else throw s!"operation {repr op}"
  | .un op a => if (E.uses.getD (E.nc + i) #[]).isEmpty then pure () else lowUn E i op a
  | .guard a pol => lowGuard E i a pol
  | .store w a at' => do
    let x ← result E i a
    modify fun s => { s with puts := s.puts.push { w, a := at', x, d := none } }
  | .out a slot => do
    let x ← result E i a
    modify fun s => if slot = 0 then { s with units := x } else { s with rets := s.rets.push (a, x) }
  | o => throw s!"operation {repr o}"

end

def isCompare : BinOp → Bool
  | .eq | .ne | .ltu | .leu | .lts | .les | .set => true
  | _ => false

def envOf (t : FissionTape) : LowEnv :=
  let n := t.consts.size + t.ops.size
  let nc := t.consts.size
  -- a comparison is folded into its guards when nothing else reads it
  let other := (Array.range t.ops.size).foldl (init := Array.replicate n false) fun m i => match t.ops[i]! with
    | .guard .. => m
    | o => o.refs.foldl (fun m a => m.setIfInBounds a true) m
  let fused := (Array.range n).map fun v => if v < nc then false else match t.ops[v - nc]! with
    | .bin op .. => isCompare op && !other.getD v true
    | _ => false
  let add (m : Array (Array Nat)) (v i : Nat) := m.modify v (·.push i)
  -- what code reads: a folded comparison's operands are read where its guard is
  let live := (Array.range t.ops.size).foldr (init := Array.replicate n false) fun i m =>
    let o := t.ops[i]!
    let keep := match o with | .guard .. | .store .. | .out .. => true | _ => m.getD (nc + i) false
    if keep then o.refs.foldl (fun m a => m.setIfInBounds a true) m else m
  let uses := (Array.range t.ops.size).foldl (init := Array.replicate n #[]) fun m i => match t.ops[i]! with
    | .guard a _ => if fused.getD a false then (match t.ops[a - nc]! with | .bin _ p q => add (add m p i) q i | _ => m) else add m a i
    | .store _ a _ | .out a _ => add m a i
    | o => if fused.getD (nc + i) false || !live.getD (nc + i) false then m else o.refs.foldl (fun m a => add m a i) m
  { t, uses, fused }

/-- **The code of a tape**, and the notes for `codeOk`. -/
def lower (t : FissionTape) : Except String (ByteArray × TapeCode) := do
  let E := envOf t
  let go : LowM Unit := do
    for i in List.range t.ops.size do lowOp E i t.ops[i]!
    emit (.alu64Imm .mov 0 1) .stop
    emit .exit .stop
  let ((), s) ← go.run {}
  let fail := s.pc
  -- the jumps out, now that their target is known
  let (text, _) ← s.code.foldlM (init := (ByteArray.empty, 0)) fun (b, pc) i => do
    let off := Int16.ofInt ((fail : Int) - pc - 1)
    let i ← match i with
      | .jcc64Imm c d _ v => if fail - pc > 32000 then throw "long" else pure (Insn.jcc64Imm c d off v)
      | .jcc64Reg c d r _ => if fail - pc > 32000 then throw "long" else pure (Insn.jcc64Reg c d r off)
      | i => pure i
    return (pushInsn b i, pc + i.slots)
  let text := pushInsn (pushInsn text (.alu64Imm .mov 0 0)) .exit
  return (text, { inputs := s.inputs, acts := s.acts.toList, fail, puts := s.puts.toList, units := s.units, rets := s.rets.toList })

/-- The program the verifier makes of the code, when the code is right. -/
def lowerChecked (t : FissionTape) : Except String (ByteArray × VerifiedProgram × TapeCode) := do
  let (text, C) ← lower t
  match verifyProgramWithConfig .v0 text 0 (.forVersion .v0) with
  | .error e => throw s!"verifier: {repr e}"
  | .ok prog => if codeOk prog t C then return (text, prog, C) else throw "code that is not the tape"

end Trjitt.Decompile.TapeCode
