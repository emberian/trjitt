-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.FissionTapeCheck
import Trjitt.Backend.X64PlanDefs

/-!
# The code of a tape, and its check

What runs when a kept path is compiled: the notes that come with the code (`TapeCode`), the walk that follows the code with
them, and `codeOk`, the check. `Tape{Values,Sym,Step,Walk,Compiled}.lean` prove what it is worth (`code_sound`). They are not
in the library, which only runs this.
-/

namespace Trjitt.Decompile.TapeCode
open Sbpf FissionCert
open Trjitt.Backend.FrameGuest (frameFits)

/-- An operation whose value depends on the accounts' memory and earlier values only. -/
def plainOp : FissionOp → Bool
  | .nop | .load .. | .bin .. | .un .. | .guard .. | .store .. | .out .. | .range .. | .loadx .. | .storex .. => true
  | _ => false

def plain (t : FissionTape) : Bool := t.ops.all plainOp

/-! ## What a place holds -/

/-- What a place holds. -/
inductive Sx where
  | v (k : Nat)
  | lit (c : UInt64)
  /-- `w` bytes of the accounts' memory. -/
  | mem (w : MemWidth) (a : Nat)
  | alu (w32 imm : Bool) (op : AluOp) (a b : Sx)
  | endian (e : EndianKind) (a : Sx)
  | cond (c : JmpCond) (a b : Sx)
  deriving DecidableEq, Repr, Inhabited

def aluVal (w32 imm : Bool) (op : AluOp) (a b : UInt64) : UInt64 :=
  ((if w32 then evalAlu32 .v0 op imm a b else evalAlu64 .v0 op imm a b)).getD 0

/-- Registers `r0 .. r9` and the frame's words, word `j` at offset `8 j` from its lowest byte. `none`: not known. -/
structure SSt where
  regs  : Array (Option Sx)
  frame : Array (Option Sx)
  deriving Inhabited

def SSt.reg (σ : SSt) (r : Reg) : Option Sx := if r.toNat < 10 then σ.regs.getD r.toNat none else none
def SSt.set (σ : SSt) (r : Reg) (x : Option Sx) : SSt := { σ with regs := σ.regs.setIfInBounds r.toNat x }
def SSt.word (σ : SSt) (j : Nat) : Option Sx := σ.frame.getD j none

/-- The place `[r10 + off, + w)` as a word of the frame and an offset in it. -/
def placeOf (w : MemWidth) (off : Int16) : Option (Nat × Nat) :=
  let o := off.toInt + 4096
  if frameFits 4096 w off ∧ o.toNat % 8 + w.bytes.toNat ≤ 8 then some (o.toNat / 8, o.toNat % 8) else none

/-- A read of `w` bytes, `i` bytes into a word that holds `x`. -/
def readOf (x : Sx) (w : MemWidth) (i : Nat) : Option Sx :=
  match w, i, x with
  | .b8, 0, x => some x
  | w, i, .mem .b8 a => some (.mem w (a + i))
  | _, _, _ => none

/-- One instruction, unless it is a jump or something the code of a tape does not have. -/
def sstep (σ : SSt) : Insn → Option SSt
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
  | .ldx w d r off => if d.toNat < 10 ∧ r = 10 then
      (placeOf w off).bind fun p => (σ.word p.1).bind fun x => (readOf x w p.2).map fun y => σ.set d (some y)
    else none
  | .stx .b8 d r off => if d = 10 then
      (placeOf .b8 off).bind fun p => (σ.reg r).map fun x => { σ with frame := σ.frame.setIfInBounds p.1 (some x) }
    else none
  | .stImm .b8 d off imm => if d = 10 then
      (placeOf .b8 off).map fun p => { σ with frame := σ.frame.setIfInBounds p.1 (some (.lit (sext32To64 imm))) }
    else none
  | _ => none

/-! ## The walk -/

inductive Act where
  | step
  | bind (r : Reg) (i : Nat)
  | test (i : Nat)
  | stop
  deriving Repr, Inhabited

/-- An operand as the code may hold it: the value itself, or the constant it is. -/
def isRef (t : FissionTape) (a : Nat) (x : Sx) : Bool :=
  decide (x = .v a) || (decide (a < t.consts.size) && decide (x = .lit (t.consts.getD a 0)))

/-- The instruction that computes an operation of two operands. -/
def aluOf : BinOp → Option (Bool × AluOp)
  | .add => some (false, .add) | .sub => some (false, .sub) | .mul => some (false, .mul) | .or => some (false, .or)
  | .and => some (false, .and) | .xor => some (false, .xor) | .shl => some (false, .lsh) | .shr => some (false, .rsh)
  | .sar => some (false, .arsh) | .div => some (false, .div) | .mod => some (false, .mod)
  | .div32 => some (true, .div) | .mod32 => some (true, .mod)
  | .shl32 => some (true, .lsh) | .shr32 => some (true, .rsh)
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
  | .cond c a b => .cond c a.strip b.strip
  | x => x

/-- 1 if `x` is not zero, else 0. -/
def neZero (x : Sx) : Sx := .alu false false .rsh (.alu false false .or x (.alu false false .neg x (.lit 0))) (.lit 63)

/-- The top bit of `a - b` with the borrow of the unsigned (`z = b`) or signed (`z = a`) comparison. -/
def below (a b z : Sx) : Sx :=
  let d := .alu false false .sub a b
  .alu false false .rsh (.alu false false .xor d (.alu false false .and (.alu false false .xor a b) (.alu false false .xor d z))) (.lit 63)

def flip (x : Sx) : Sx := .alu false false .xor x (.lit 1)

/-- Comparisons as values, without a jump. -/
def boolOf (op : BinOp) (a b : Sx) : Option Sx :=
  let d := if b = .lit 0 then a else .alu false false .xor a b
  match op with
  | .ne => some (neZero d)
  | .eq => some (flip (neZero d))
  | .set => some (neZero (.alu false false .and a b))
  | .ltu => some (below a b b)
  | .leu => some (flip (below b a a))
  | .lts => some (below a b a)
  | .les => some (flip (below b a b))
  | _ => none

/-- How the code may hold an operand. -/
def refsTo (t : FissionTape) (a : Nat) : List Sx := .v a :: if a < t.consts.size then [.lit (t.consts.getD a 0)] else []

/-- `x` is the value of the operation. -/
def isOp1 (t : FissionTape) : FissionOp → Sx → Bool
  | .load w a, .mem w' a' => decide (w = w') && decide (a = a')
  | .bin op a b, .alu w32 _ o x y => decide (aluOf op = some (w32, o)) && ((isRef t a x && isRef t b y) || (commutes op && isRef t a y && isRef t b x))
  | .un op a, .endian e x => decide (endianOf op = some e) && isRef t a x
  | .un .zext32 a, .alu true false .mov _ x => isRef t a x
  | .un .neg a, .alu false _ .neg x _ => isRef t a x
  | .range a _ _, x => isRef t a x
  | _, _ => false

def isBoolOp (t : FissionTape) (op : BinOp) (a b : Nat) (x : Sx) : Bool :=
  (refsTo t a).any fun p => (refsTo t b).any fun q => boolOf op p q == some x.strip

/-- `x` is the value of the operation, computed by one instruction or, a comparison, by some. -/
def isOp (t : FissionTape) (o : FissionOp) (x : Sx) : Bool :=
  isOp1 t o x || match o with
    | .bin op a b => isBoolOp t op a b x
    | _ => false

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

/-- Going on after `if c x y goto fail` shows that operation `i` passes. -/
def tests (t : FissionTape) (i : Nat) (c : JmpCond) (x y : Sx) : Bool :=
  match t.ops[i]! with
  | .guard a pol =>
    (isRef t a x && decide (y = .lit 0) && decide (c = if pol then .eq else .ne)) ||
      (decide (t.consts.size ≤ a ∧ a - t.consts.size < t.ops.size) && match t.ops[a - t.consts.size]! with
        | .bin op p q => (leaves op pol).any fun l => decide (l.1 = c) && if l.2 then isRef t p y && isRef t q x else isRef t p x && isRef t q y
        | _ => false)
  | .range a b z => decide (c = .gt) && isRef t z y && match x with
      | .alu false _ .sub p q => (isRef t a p && isRef t b q) || (isRef t a x && isRef t b (.lit 0))
      | _ => isRef t a x && isRef t b (.lit 0)
  | _ => false

/-- The jump at `pc`, if it is one: condition, the two sides, where it goes. -/
def jumpAt (σ : SSt) (pc : Nat) : Insn → Option (JmpCond × Sx × Sx × Nat)
  | .jcc64Imm c d off imm => (σ.reg d).map fun x => (c, x, .lit (sext32To64 imm), jumpTargetPc pc off)
  | .jcc64Reg c d r off => match σ.reg d, σ.reg r with
    | some x, some y => some (c, x, y, jumpTargetPc pc off)
    | _, _ => none
  | _ => none

/-- `mov64 r0, v; exit` lies at `pc`. -/
def endsWith (prog : VerifiedProgram) (pc : Nat) (v : Int32) : Bool :=
  decide (prog.insns[pc]! = some (.alu64Imm .mov 0 v)) && decide (prog.insns[pc + 1]! = some .exit)

/-- The state at the end and the guards tested, newest first. `fail`: where the code goes to give up. -/
def walk (prog : VerifiedProgram) (t : FissionTape) (fail : Nat) : List Act → Nat → SSt → List Nat → Option (SSt × List Nat)
  | [], _, _, _ => none
  | .stop :: _, pc, σ, l => if endsWith prog pc 1 then some (σ, l) else none
  | .bind r i :: as, pc, σ, l => match σ.reg r with
    | some x => if i < t.ops.size ∧ r.toNat < 10 ∧ isOp t t.ops[i]! x = true then walk prog t fail as pc (σ.set r (some (.v (t.consts.size + i)))) l else none
    | none => none
  | .step :: as, pc, σ, l => match prog.insns[pc]! with
    | some i => match sstep σ i with
      | some σ' => walk prog t fail as (pc + i.slots) σ' l
      | none => none
    | none => none
  | .test i :: as, pc, σ, l => match prog.insns[pc]! with
    | some q => match jumpAt σ pc q with
      | some (c, x, y, to) => if to = fail ∧ tests t i c x y = true then walk prog t fail as (pc + 1) σ (i :: l) else none
      | none => none
    | none => none

/-! ## The check -/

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

structure TapeCode where
  /-- Word `j` of the frame starts as the eight bytes at `a`. -/
  inputs : Array (Nat × Nat)
  acts   : List Act
  fail   : Nat
  puts   : List Put
  units  : Src
  /-- Values of the tape that are wanted beside the results, by number, and where they lie. -/
  rets   : List (Nat × Src) := []
  deriving Inhabited

def Src.read (d : ByteArray) : Src → UInt64
  | .word j => readU64LE d (8 * j)
  | .lit c => c

def Put.write (d : ByteArray) (p : Put) : Nat × MemWidth × UInt64 :=
  (match p.d with | none => p.a | some y => atx p.a (y.read d), p.w, p.x.read d)

/-- The symbolic state the code starts in. -/
def TapeCode.start (C : TapeCode) : SSt :=
  { regs := Array.replicate 10 none, frame := C.inputs.foldl (fun f p => f.setIfInBounds p.1 (some (.mem .b8 p.2))) (Array.replicate 512 none) }

/-- The place holds the value `a`. -/
def srcOk (t : FissionTape) (σ : SSt) (a : Nat) : Src → Bool
  | .lit c => isRef t a (.lit c)
  | .word j => match σ.word j with
    | some x => isRef t a x || (decide (t.consts.size ≤ a ∧ a - t.consts.size < t.ops.size) && isOp t t.ops[a - t.consts.size]! x)
    | none => false

def putsOk (t : FissionTape) (σ : SSt) : List FissionOp → List Put → Bool
  | [], [] => true
  | .store w a at' :: l, p :: ps => decide (p.w = w ∧ p.a = at' ∧ p.d = none) && srcOk t σ a p.x && putsOk t σ l ps
  | .storex w a b at' :: l, p :: ps => decide (p.w = w ∧ p.a = at') && srcOk t σ a p.x && (match p.d with | some y => srcOk t σ b y | none => false) && putsOk t σ l ps
  | .store .. :: _, [] | .storex .. :: _, [] | [], _ :: _ => false
  | _ :: l, ps => putsOk t σ l ps

def tested (t : FissionTape) (l : List Nat) (i : Nat) : Bool :=
  match t.ops[i]! with
  | .guard .. | .range .. => l.contains i
  | _ => true

/-- **The check.** -/
def codeOk (prog : VerifiedProgram) (t : FissionTape) (C : TapeCode) : Bool :=
  tapeOk t && plain t && decide (prog.version = .v0) && !prog.cfg.enableStackFrameGaps && endsWith prog C.fail 0 &&
    match walk prog t C.fail C.acts prog.entryPc C.start [] with
    | none => false
    | some (σ, l) => (List.range t.ops.size).all (tested t l) && putsOk t σ t.ops.toList C.puts &&
        match unitsAt t.ops.toList none with
        | some u => srcOk t σ u C.units && C.rets.all fun p => decide (p.1 < t.consts.size + t.ops.size) && srcOk t σ p.1 p.2
        | none => false

end Trjitt.Decompile.TapeCode
