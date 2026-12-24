-- SPDX-License-Identifier: Apache-2.0
import Trjitt.Decompile.Udiv128Term
import Trjitt.Decompile.Summary
import Trjitt.Decompile.FissionTape

/-!
# Symbolic execution of one callee

`explore` runs a function of a program on terms, along every way its branches can go, down to its
returns (`onExit`), to divisions by zero (`onTrap`) and to one marked place, the head of its loop (`onHead`). What a function it calls
computes is known from a specification (`Spec`), certified before.

A state has the registers and the 8-byte cells that were stored, in the callee's own frame
(`false, o`: the byte `r10 - 4096 + o`) and in the output buffer (`true, o`: the byte `r1 + o`, of the
`r1` at entry). A register or cell that is not there is unknown, and code that uses it is refused.
-/

namespace Trjitt.Decompile.Udiv128
open Sbpf

/-- What is left of `n` nodes after those of the term. -/
def T.room : T → Nat → Nat
  | _, 0 => 0
  | .k _, n + 1 | .var _, n + 1 => n
  | .app _ a b c d, n + 1 => d.room (c.room (b.room (a.room n)))
  | .add _ a t, n + 1 => t.room (a.room n)

/-- Terms are trees, and code that squares a register sixty times must not cost 2⁶⁰ steps to refuse. -/
def T.small (t : T) : Bool := t.room 2000 != 0

/-! ## What a run costs

Most branches of these functions only decide whether one more instruction runs, and then the ways join. So the count of
instructions is a constant, a sum of small terms that each depend on a condition (`Bits`), and what is left of real forks (`Way`). -/

/-- A sum of terms: `ka` and the sum `a` where the condition holds, `kb` and the sum `b` where not. -/
inductive Bits where
  | nil
  | ite (c : T) (ka : Nat) (a : Bits) (kb : Nat) (b : Bits) (rest : Bits)
  deriving DecidableEq, Repr, Inhabited

/-- What the loop's variables stand for on arrival: the dividend that is left, the quotient so far, the leading zeros. -/
structure Roles where
  u : T × T
  q : T × T
  lu : T
  deriving DecidableEq, Repr, Inhabited

/-- How a run goes on: it returns, it comes back to the loop's head, it forks, or it enters a loop. -/
inductive Way where
  | done
  | back (r : Roles)
  | fork (c : T) (ka : Nat) (wa : Bits) (a : Way) (kb : Nat) (wb : Bits) (b : Way)
  | loop (r : Roles) (k : Nat) (w : Bits) (body : Way)
  deriving DecidableEq, Repr, Inhabited

/-- `k` instructions, those of `w`, and those of `way`. -/
structure Cost where
  k : Nat := 0
  w : Bits := .nil
  way : Way := .done
  deriving DecidableEq, Repr, Inhabited

def Bits.append : Bits → Bits → Bits
  | .nil, v => v
  | .ite c ka a kb b r, v => .ite c ka a kb b (r.append v)

def Bits.len : Bits → Nat
  | .nil => 0
  | .ite _ _ _ _ _ r => r.len + 1

def Bits.drop : Nat → Bits → Bits
  | 0, w => w
  | _ + 1, .nil => .nil
  | n + 1, .ite _ _ _ _ _ r => r.drop n

def Bits.take : Nat → Bits → Bits
  | 0, _ => .nil
  | _ + 1, .nil => .nil
  | n + 1, .ite c ka a kb b r => .ite c ka a kb b (r.take n)

/-- The longest common end of two sums that has at most `n` terms: its length. -/
def common (a b : Bits) : Nat → Nat
  | 0 => 0
  | n + 1 => if n + 1 ≤ a.len ∧ n + 1 ≤ b.len ∧ a.drop (a.len - (n + 1)) = b.drop (b.len - (n + 1)) then n + 1 else common a b n

/-- The cost of a fork: where both ways end alike, a term of the sum. -/
def Cost.fork (c : T) (a b : Cost) : Cost :=
  if a.way = b.way then
    let n := common a.w b.w (min a.w.len b.w.len)
    let k := min a.k b.k
    let a' := a.w.take (a.w.len - n)
    let b' := b.w.take (b.w.len - n)
    let r := a.w.drop (a.w.len - n)
    if a.k = b.k ∧ a' = .nil ∧ b' = .nil then { k, w := r, way := a.way }
    else { k, w := .ite c (a.k - k) a' (b.k - k) b' r, way := a.way }
  else
    let k := min a.k b.k
    { k, way := .fork c (a.k - k) a.w a.way (b.k - k) b.w b.way }

/-- First `a`, then `b`: known where one of them has no forks left. -/
def Cost.seq (a b : Cost) : Option Cost :=
  if a.way = .done then some { k := a.k + b.k, w := a.w.append b.w, way := b.way }
  else if b.w = .nil ∧ b.way = .done then some { a with k := a.k + b.k }
  else none

/-- A term with terms for the operands (the variables from 2 on), in normal form. -/
def T.at (F : Facts) (x : List T) : T → T
  | .k c => .k c
  | .var i => (x[i - 2]?).getD (.k 0)
  | .add c a t => mkAdd (mkScale c (a.at F x)) (t.at F x)
  | .app f a b c d =>
    let a := a.at F x
    let b := b.at F x
    match f with
    | .low32 => mkLow32 F a
    | .mul => mkMul a b
    | .and => mkAnd F a b
    | .shr => mkShr F a b
    | .ltu => mkLtu F a b
    | .eqz => mkEqz F a
    | _ => .app f a b (c.at F x) (d.at F x)

/-- The sum with terms for the operands: `(k, w)` for a constant and a sum. -/
def Bits.at (F : Facts) (x : List T) : Bits → Nat × Bits
  | .nil => (0, .nil)
  | .ite c ka a kb b r =>
    let r := r.at F x
    let a := a.at F x
    let b := b.at F x
    match c.at F x with
    | .k v => if v != 0 then (ka + a.1 + r.1, a.2.append r.2) else (kb + b.1 + r.1, b.2.append r.2)
    | c => (r.1, .ite c (ka + a.1) a.2 (kb + b.1) b.2 r.2)

/-- No variables but those from `lo` to `hi - 1`. -/
def T.within (lo hi : Nat) : T → Bool
  | .k _ => true
  | .var i => decide (lo ≤ i ∧ i < hi)
  | .app _ a b c d => a.within lo hi && b.within lo hi && c.within lo hi && d.within lo hi
  | .add _ a t => a.within lo hi && t.within lo hi

def Bits.within (lo hi : Nat) : Bits → Bool
  | .nil => true
  | .ite c _ a _ b r => c.within lo hi && a.within lo hi && b.within lo hi && r.within lo hi

def Roles.within (lo hi : Nat) (r : Roles) : Bool :=
  r.u.1.within lo hi && r.u.2.within lo hi && r.q.1.within lo hi && r.q.2.within lo hi && r.lu.within lo hi

/-- In a loop there are the variables 6 to 10 besides. -/
def Way.within (lo hi : Nat) : Way → Bool
  | .done => true
  | .back r => r.within lo hi
  | .fork c _ wa a _ wb b => c.within lo hi && wa.within lo hi && a.within lo hi && wb.within lo hi && b.within lo hi
  | .loop r _ w b => r.within lo hi && w.within lo 11 && b.within lo 11

/-- No way comes back to a head outside its loop. -/
def Way.inside : Way → Bool
  | .done | .loop _ _ _ _ => true
  | .back _ => false
  | .fork _ _ _ a _ _ b => a.inside && b.inside

/-- There is no loop in it. -/
def Way.flat : Way → Bool
  | .done | .back _ => true
  | .loop _ _ _ _ => false
  | .fork _ _ _ a _ _ b => a.flat && b.flat

def Cost.within (lo hi : Nat) (c : Cost) : Bool := c.w.within lo hi && c.way.within lo hi

/-- What a certified function computes. -/
inductive Kind where
  | mul | shl | shr
  /-- Quotient and remainder, quotient, remainder. -/
  | divmod | div | rem
  deriving DecidableEq, Repr, Inhabited

/-- `regs`: arguments from r1 on and results in r0 and r1; else r1 is the address for the results and the
arguments start at r2. `depth`: how many frames below its own it uses. `bound`: the most instructions it
takes. `cost`: how many it takes, by its operands. -/
structure Spec where
  kind : Kind
  regs : Bool
  depth : Nat
  bound : Nat
  cost : Cost := {}
  deriving DecidableEq, Repr, Inhabited

abbrev Specs := List (Nat × Spec)

def Kind.divides : Kind → Bool
  | .divmod | .div | .rem => true
  | _ => false

abbrev SP : T := .var 0
abbrev RET : T := .var 1
abbrev A0 : T := .var 2
abbrev A1 : T := .var 3
abbrev B0 : T := .var 4
abbrev B1 : T := .var 5

/-- One past the last variable that a cost may depend on: a shift does not look at its fourth operand. -/
def Kind.vars : Kind → Nat
  | .shl | .shr => 5
  | _ => 6

/-- Bytes of output. -/
def Kind.outLen : Kind → Nat
  | .divmod => 32
  | _ => 16

/-! ## The state -/

structure Sy where
  pc : Nat
  regs : List (Option T)
  cells : List ((Bool × Nat) × T)
  deriving Repr, Inhabited

def Sy.reg (σ : Sy) (r : Nat) : Option T := (σ.regs[r]?).getD none
def Sy.set (σ : Sy) (r : Nat) (t : Option T) : Sy := { σ with regs := σ.regs.set r t }
def Sy.cell (σ : Sy) (c : Bool × Nat) : Option T := (σ.cells.find? fun x => decide (x.1 = c)).map (·.2)

/-- The cell at an address, `n` bytes long, where `len` bytes of output are to be written, in words. -/
def place (len n : Nat) (t : T) : Option (Bool × Nat) :=
  let go (r : Bool) (c : UInt64) : Option (Bool × Nat) :=
    if r then if c.toNat + n ≤ len ∧ c.toNat % 8 = 0 then some (true, c.toNat) else none
    else if (c + 4096).toNat + n ≤ 4096 then some (false, (c + 4096).toNat) else none
  match t with
  | .var 1 => go true 0
  | .add c (.var 0) (.k z) => if c = 1 then go false z else none
  | .add c (.var 1) (.k z) => if c = 1 then go true z else none
  | _ => none

/-- Forget what `n` bytes from `c` on held. -/
def Sy.drop (σ : Sy) (c : Bool × Nat) (n : Nat) : Sy :=
  { σ with cells := σ.cells.filter fun x => x.1.1 != c.1 || decide (x.1.2 + 8 ≤ c.2) || decide (c.2 + n ≤ x.1.2) }

def Sy.put (σ : Sy) (c : Bool × Nat) (t : T) : Sy :=
  let σ := σ.drop c 8
  { σ with cells := (c, t) :: σ.cells }

/-! ## One instruction -/

def off16 (off : Int16) : UInt64 := Int64.toUInt64 (Int64.ofInt off.toInt)

/-- Whether `a = 0`, also when it is known of `a ||| b`. -/
def isZero (F : Facts) (a : T) : Option Bool :=
  if a = .k 0 then some true else
  if F.any fun f => match f with
    | (.app .eqz (.app .or x y _ _) _ _ _, true) => x = a || y = a
    | _ => false
  then some true else look F (.app1 .eqz a)

/-- Facts that make a divisor other than zero, given that the 128-bit divisor is not zero.
`(lu, ld)`: the leading zeros of dividend and divisor. -/
def lzT (F : Facts) (lo hi : T) : Option T :=
  match isZero F hi with
  | some true => some (if isZero F lo = some true then .k 128 else mkAdd (.app1 .clz lo) (.k 64))
  | some false => some (.app1 .clz hi)
  | none => none

/-- The leading zeros differ by less than 32, and the dividend's are fewer (`Lu < Ld < Lu + 32`). -/
def close (F : Facts) (Lu Ld : T) : Bool :=
  mkLtu F Lu Ld = .k 1 && decide (UB F Lu ≤ 63) &&
    (decide (UB F (mkSub Ld Lu) < 32) || (mkLtu F (mkSub (.k 64) Lu) (mkSub (.k 96) Ld) = .k 1 && decide (UB F Ld ≤ 95)))

def nonzero (div : Bool) (F : Facts) (a : T) : Bool :=
  mkEqz F a = .k 0 ||
    div && (a = B0 && isZero F B1 = some true || a = comm .or B0 B1 ||
      match a, lzT F B0 B1 with
      | .app .shrLo x y s _, some Ld => x = B0 && y = B1 && close F (mkSub (.k 64) s) Ld
      | _, _ => false)

def aluT0 (div : Bool) (F : Facts) (op : AluOp) (a b : T) : Option T :=
  match op with
  | .add => some (mkAdd a b)
  | .sub => some (mkSub a b)
  | .mul => some (mkMul a b)
  | .div => if nonzero div F b then some (mkDiv a b) else none
  | .mod => if nonzero div F b then some (mkMod a b) else none
  | .or => some (mkOr F a b)
  | .and => some (mkAnd F a b)
  | .lsh => some (mkShl a b)
  | .rsh => some (mkShr F a b)
  | .neg => some (mkNeg a)
  | .xor => some (mkXor a b)
  | .mov => some b
  | .arsh => mkSar F a b
  | _ => none

def aluT (div : Bool) (F : Facts) (op : AluOp) (a b : T) : Option T := (aluT0 div F op a b).filter T.small

/-- A branch's condition as a term and the value that means it is taken. -/
def condT (div : Bool) (F : Facts) (c : JmpCond) (a b : T) : Option (T × Bool) :=
  let zero (x : T) : T := if nonzero div F x then .k 0 else mkEqz F x
  match c with
  | .eq => some (zero (mkSub a b), true)
  | .ne => some (zero (mkSub a b), false)
  | .lt => some (mkLtu F a b, true)
  | .ge => some (mkLtu F a b, false)
  | .gt => some (mkLtu F b a, true)
  | .le => some (mkLtu F b a, false)
  | .set => some (zero (mkAnd F a b), false)
  | _ => none

/-- What a call returns, from its arguments. -/
def results (F : Facts) (k : Kind) (x : List T) : Option (List T) :=
  match k, x with
  | .mul, [a0, a1, b0, b1] => some [mkMul a0 b0, mkAdd (mkMulhi a0 b0) (mkAdd (mkMul a0 b1) (mkMul a1 b0))]
  | .shl, [a0, a1, s, _] => some [if a0 = .k 0 then .k 0 else .app2 .shlLo a0 s, .app3 .shlHi a0 a1 s]
  | .shr, [a0, a1, s, _] => some [.app3 .shrLo a0 a1 s, if a1 = .k 0 then .k 0 else .app2 .shrHi a1 s]
  | .divmod, [a0, a1, b0, b1] => if [a0, a1, b0, b1] = [A0, A1, B0, B1] then
      some ([Fn.qLo, .qHi, .rLo, .rHi].map fun f => .app f a0 a1 b0 b1) else none
  | _, _ => none

def takeRegs (σ : Sy) (i : Nat) : Nat → Option (List T)
  | 0 => some []
  | n + 1 => match σ.reg i, takeRegs σ (i + 1) n with
    | some t, some l => some (t :: l)
    | _, _ => none

/-- Arguments of a call; those of a shift are three. -/
def Spec.args (s : Spec) (σ : Sy) : Option (List T) :=
  let i := if s.regs then 1 else 2
  match s.kind with
  | .shl | .shr => (takeRegs σ i 3).map (· ++ [.k 0])
  | _ => takeRegs σ i 4

def putAll (σ : Sy) (c : Bool × Nat) : List T → Sy
  | [] => σ
  | t :: l => putAll (σ.put c t) (c.1, c.2 + 8) l

/-- The state after a call of a specified function. -/
def callT (F : Facts) (σ : Sy) (s : Spec) : Option Sy :=
  match s.args σ with
  | none => none
  | some x => match results F s.kind x with
    | none => none
    | some out =>
      if σ.reg 10 = some SP ∧ out.all T.small then
        let regs := (σ.regs.zipIdx.map fun (t, i) => if i < 6 then none else t)
        let τ : Sy := { σ with pc := σ.pc + 1, regs }
        if s.regs then
          match out with
          | [a, b] => some ((τ.set 0 (some a)).set 1 (some b))
          | _ => none
        else match σ.reg 1 with
          | none => none
          | some r => match place 0 (8 * out.length) r with
            | none => none
            | some c => some (putAll (τ.drop c (8 * out.length)) c out)
      else none

/-- What the instruction at the state's PC does: refused, a fault, one state, or a branch on a condition. -/
inductive Out where
  | bad
  /-- A division by zero. -/
  | trap
  /-- At most `n` instructions, which cost `c`. -/
  | go (n : Nat) (c : Cost) (σ : Sy)
  | fork (c : T) (yes no : Sy)

structure Env where
  p : VerifiedProgram
  specs : Specs
  /-- How many frames below its own the function may use. -/
  depth : Nat
  /-- Bytes of output. -/
  len : Nat
  /-- The function divides: the arguments' second pair is not zero. -/
  div : Bool

/-- One instruction. -/
def Cost.one : Cost := { k := 1 }

/-- What a call of a specified function costs, itself included. A function that divides is called with the operands as they are. -/
def callCost (F : Facts) (σ : Sy) (s : Spec) : Option Cost :=
  if s.kind.divides then if s.cost.within 2 6 ∧ s.cost.way.inside then some { s.cost with k := s.cost.k + 1 } else none
  else if s.cost.way = .done ∧ s.cost.within 2 s.kind.vars then (s.args σ).map fun x => let r := s.cost.w.at F x; { k := s.cost.k + r.1 + 1, w := r.2 }
  else none

/-- Taken, the branch at `pc` leaves out a division by what it found to be zero. A re-run stops there (`rexec`). -/
def skips (p : VerifiedProgram) (pc : Nat) : Bool := match p.insns[pc]! with
  | some (.jcc64Imm k d off imm) => FissionCert.skipsDivision p pc k d off imm
  | _ => false

def branch (σ : Sy) (off : Int16) : Option (T × Bool) → Out
  | none => .bad
  | some (c, pol) =>
    let t := { σ with pc := jumpTargetPc σ.pc off }
    let f := { σ with pc := σ.pc + 1 }
    match c with
    | .k v => .go 1 .one (if (v != 0) = pol then t else f)
    | c => if pol then .fork c t f else .fork c f t

/-- The instruction divides by zero. -/
def traps (F : Facts) (op : AluOp) (b : T) : Bool := (op = .div || op = .mod) && mkEqz F b = .k 1

def execT (e : Env) (F : Facts) (σ : Sy) : Insn → Out
  | .alu64Imm op d imm =>
    if op = .sub ∧ e.p.version.swapSubImm ∨ (op = .div ∨ op = .mod) ∧ e.p.version.enablePqr then .bad else
    match (if op = .mov then some (.k 0) else σ.reg d.toNat) with
    | some a => match aluT e.div F op a (.k (sext32To64 imm)) with
      | some v => .go 1 .one { σ.set d.toNat (some v) with pc := σ.pc + 1 }
      | none => .bad
    | none => .bad
  | .alu64Reg op d r =>
    if op = .mov then .go 1 .one { σ.set d.toNat (σ.reg r.toNat) with pc := σ.pc + 1 } else
    match σ.reg d.toNat, σ.reg r.toNat with
    | some a, some b => if traps F op b then .trap else match aluT e.div F op a b with
      | some v => .go 1 .one { σ.set d.toNat (some v) with pc := σ.pc + 1 }
      | none => .bad
    | _, _ => .bad
  | .lddw d v => .go 1 .one { σ.set d.toNat (some (.k v)) with pc := σ.pc + 2 }
  | .ldx w d r off =>
    let c := (σ.reg r.toNat).bind fun a => place e.len 8 (mkAdd a (.k (off16 off)))
    match c.bind σ.cell with
    | some v => match w with
      | .b8 => .go 1 .one { σ.set d.toNat (some v) with pc := σ.pc + 1 }
      | .b4 => if c.any (!·.1) then .go 1 .one { σ.set d.toNat (some (mkLow32 F v)) with pc := σ.pc + 1 } else .bad
      | _ => .bad
    | none => .bad
  | .stx w d r off =>
    match w, (σ.reg d.toNat).bind fun a => place e.len 8 (mkAdd a (.k (off16 off))) with
    | .b8, some c => match σ.reg r.toNat with
      | some v => .go 1 .one { σ.put c v with pc := σ.pc + 1 }
      | none => .go 1 .one { σ.drop c 8 with pc := σ.pc + 1 }
    | _, _ => .bad
  | .ja off => .go 1 .one { σ with pc := jumpTargetPc σ.pc off }
  | .jcc64Imm c d off imm => match σ.reg d.toNat with
    | some a =>
      let q := condT e.div F c a (.k (sext32To64 imm))
      if skips e.p σ.pc then match q with
        | some (.k v, pol) => if (v != 0) = pol then .bad else .go 1 .one { σ with pc := σ.pc + 1 }
        | _ => .bad
      else branch σ off q
    | none => .bad
  | .jcc64Reg c d r off => match σ.reg d.toNat, σ.reg r.toNat with
    | some a, some b => branch σ off (condT e.div F c a b)
    | _, _ => .bad
  | .callImm f => match e.specs.lookup f with
    | some s => if e.depth ≤ s.depth ∨ (s.kind.divides && !e.div) = true ∨ f ≥ e.p.numSlots ∨ e.p.insns[f]!.isNone then .bad else
      match callT F σ s, callCost F σ s with
      | some τ, some c => .go (s.bound + 1) c τ
      | _, _ => .bad
    | none => .bad
  | _ => .bad

/-! ## Every way through -/

/-- The cost of every way from `σ` on, where each ends as it should. `n`: instructions that may still be taken. `onHead`: what
follows an arrival at the marked place costs. -/
def explore (e : Env) (head : Option Nat) (onExit : Facts → Sy → Bool) (onHead : Facts → Sy → Option Cost) (onTrap : Facts → Sy → Bool) :
    Nat → Bool → Nat → Facts → Sy → Option Cost
  | 0, _, _, _, _ => none
  | fuel + 1, start, n, F, σ =>
    if !start && head = some σ.pc then onHead F σ else
    if σ.pc < e.p.numSlots then
      match e.p.insns[σ.pc]! with
      | some .exit => if 1 ≤ n ∧ onExit F σ then some .one else none
      | some i => match execT e F σ i with
        | .bad => none
        | .trap => if 1 ≤ n ∧ onTrap F σ then some .one else none
        | .go m c τ => if m ≤ n then (explore e head onExit onHead onTrap fuel false (n - m) F τ).bind c.seq else none
        | .fork c t f =>
          if 1 ≤ n then
            match explore e head onExit onHead onTrap fuel false (n - 1) ((c, true) :: F) t with
            | none => none
            | some a => match explore e head onExit onHead onTrap fuel false (n - 1) ((c, false) :: F) f with
              | none => none
              | some b => let r := Cost.fork c a b; some { r with k := r.k + 1 }
          else none
      | none => none
    else none

/-- The state at entry. -/
def entry (s : Spec) (pc : Nat) : Sy :=
  { pc, cells := []
    regs := if s.regs then [none, some A0, some A1, some B0, some B1, none, none, none, none, none, some SP]
      else [none, some RET, some A0, some A1, some B0, some B1, none, none, none, none, some SP] }

/-- What the function returns: the words of its output, or r0 and r1. -/
def outWords (s : Spec) (σ : Sy) : Option (List T) :=
  if s.regs then takeRegs σ 0 2
  else if s.kind = .divmod then do return [← σ.cell (true, 0), ← σ.cell (true, 8), ← σ.cell (true, 16), ← σ.cell (true, 24)]
  else do return [← σ.cell (true, 0), ← σ.cell (true, 8)]

/-! ## Helpers: shifts, multiplication and the functions that call the division -/

def isTrue (F : Facts) (c : T) : Option Bool := look F c

/-- The words of a shift, as far as the facts decide its cases. -/
def shiftWords (F : Facts) (k : Kind) (x y s : T) : Option (List T) :=
  match k, look F (.app1 .eqz (.app2 .and s (.k 64))), look F (.app1 .eqz s) with
  | .shl, some false, _ => some [.k 0, mkShl x s]
  | .shl, some true, some true => some [x, y]
  | .shl, some true, some false => some [mkShl x s, mkOr F (mkShl y s) (mkShr F x (mkNeg s))]
  | .shr, some false, _ => some [mkShr F y s, .k 0]
  | .shr, some true, some true => some [x, y]
  | .shr, some true, some false => some [mkOr F (mkShr F x s) (mkShl y (mkNeg s)), mkShr F y s]
  | _, _, _ => none

/-- The words of the product as the sum of the four products of half words, with its two carries. -/
def mulWords (F : Facts) (a0 a1 b0 b1 : T) : List T :=
  let al := mkLow32 F a0
  let ah := mkShr F a0 (.k 32)
  let bl := mkLow32 F b0
  let bh := mkShr F b0 (.k 32)
  let ll := mkMul al bl
  let hl := mkMul bh al
  let cr := mkAdd hl (mkMul bl ah)
  let lo := mkAdd ll (mkShl cr (.k 32))
  [lo, mkAdd (mkAdd (mkAdd (mkMul bh ah) (mkAdd (mkMul b1 a0) (mkMul b0 a1)))
    (mkAdd (mkShl (mkLtu F cr hl) (.k 32)) (mkShr F cr (.k 32)))) (mkLtu F lo ll)]

def helperExit (s : Spec) (F : Facts) (σ : Sy) : Bool :=
  match outWords s σ with
  | none => false
  | some out => match s.kind with
    | .mul => out = mulWords F A0 A1 B0 B1
    | .shl | .shr => some out = shiftWords F s.kind A0 A1 B0
    | .div => out = [Fn.qLo, .qHi].map fun f => .app f A0 A1 B0 B1
    | .rem => out = [Fn.rLo, .rHi].map fun f => .app f A0 A1 B0 B1
    | .divmod => false

/-! ## The division -/

abbrev P2 := T × T
def P2.nil : P2 := (.k 0, .k 0)

def add2 (F : Facts) (a b : P2) : P2 :=
  let lo := mkAdd a.1 b.1
  (lo, mkAdd (mkAdd a.2 b.2) (mkLtu F lo a.1))

def sub2 (F : Facts) (a b : P2) : P2 := (mkSub a.1 b.1, mkSub (mkSub a.2 b.2) (mkLtu F a.1 b.1))

/-- `a < b`, where the facts decide it. -/
def lt2 (F : Facts) (a b : P2) : Option Bool :=
  match mkLtu F a.2 b.2 with
  | .k c => if c ≠ 0 then some true else
    match mkEqz F (mkSub a.2 b.2) with
    | .k c => if c = 0 then some false else match mkLtu F a.1 b.1 with
      | .k c => some (c != 0)
      | _ => none
    | _ => none
  | _ => none

/-- Dividend left, quotient so far, and the dividend's leading zeros. -/
structure View where
  u : P2
  q : P2
  lu : T
  /-- The view is the arguments themselves. -/
  first : Bool

def shl2 (x : P2) (s : T) : P2 := (if x.1 = .k 0 then .k 0 else .app2 .shlLo x.1 s, .app3 .shlHi x.1 x.2 s)

/-- One step of the undersubtracting long division, where the facts allow it. -/
def stepA (F : Facts) (d : P2) (Ld : T) (v : View) : Option (P2 × P2) :=
  let E := mkSub (.k 64) v.lu
  let D := mkSub (.k 96) Ld
  if mkLtu F E D = .k 0 && mkLtu F v.lu Ld = .k 1 && decide (UB F v.lu ≤ 63) && decide (UB F Ld ≤ 95) then
    let part := mkDiv (.app3 .shrLo v.u.1 v.u.2 E) (mkAdd (mkLow32 F (.app3 .shrLo d.1 d.2 D)) (.k 1))
    let s := mkSub E D
    let p : P2 := (mkMul d.1 part, mkAdd (mkMulhi d.1 part) (mkMul d.2 part))
    some (sub2 F v.u (shl2 p s), add2 F v.q (shl2 (part, .k 0) s))
  else none

/-- `q * d`, and what of it lies beyond 128 bits. -/
def mul2 (q : T) (d : P2) : P2 := (mkMul q d.1, mkAdd (mkMulhi q d.1) (mkMul q d.2))
def beyond (F : Facts) (q : T) (d : P2) : T := mkAdd (mkMulhi q d.2) (mkLtu F (mul2 q d).2 (mkMulhi q d.1))

/-- The quotient is `q` or one less: `t` is `q * d`, `fits` whether that is less than 2¹²⁸. -/
def pick (F : Facts) (d : P2) (v : View) (q : T) (t : P2) (fits : T) : List (P2 × P2) :=
  let less := (add2 F v.q (mkAdd q (.k 0xFFFFFFFFFFFFFFFF), .k 0), sub2 F (add2 F v.u d) t)
  if v.first && fits = .k 0 then [less]
  else if !v.first || fits = .k 1 then
    match lt2 F v.u t with
    | some true => [less]
    | some false => [(add2 F v.q (q, .k 0), sub2 F v.u t)]
    | none => []
  else []

/-- The outputs, for each way the algorithm ends. -/
def endings (F : Facts) (d : P2) (Ld : T) (v : View) : List (P2 × P2) :=
  -- the quotient is 0 or 1
  (match lt2 F v.u d with
    | some true => [(v.q, v.u)]
    | some false => if mkLtu F v.lu Ld = .k 0 then [(add2 F v.q (.k 1, .k 0), sub2 F v.u d)] else []
    | none => []) ++
  -- both fit in 64 bits
  (if isZero F d.2 = some true && decide (64 ≤ LB F v.lu) then
    [(add2 F v.q (mkDiv v.u.1 d.1, .k 0), (mkMod v.u.1 d.1, .k 0))] else []) ++
  -- the divisor fits in 32 bits
  (if v.first && isZero F d.2 = some true && decide (UB F d.1 < 2 ^ 32) then
    let q3 := mkDiv v.u.2 d.1
    let mid := mkOr F (mkShl (mkMod v.u.2 d.1) (.k 32)) (mkShr F v.u.1 (.k 32))
    let q1 := mkDiv mid d.1
    let low := mkOr F (mkShl (mkMod mid d.1) (.k 32)) (mkLow32 F v.u.1)
    let q0 := mkDiv low d.1
    [((mkOr F (mkShl q1 (.k 32)) q0, mkOr F (mkShr F q1 (.k 32)) q3), (mkMod low d.1, .k 0))] else []) ++
  -- one of two quotients
  (if close F v.lu Ld then
    let s := mkSub (.k 64) v.lu
    let q := mkDiv (.app3 .shrLo v.u.1 v.u.2 s) (.app3 .shrLo d.1 d.2 s)
    pick F d v q (mul2 q d) (mkEqz F (beyond F q d)) else [])

/-- The views at a place of the code: as it was, and after a step. -/
def views (F : Facts) (d : P2) (Ld : T) (v : View) : List View :=
  v :: match stepA F d Ld v with
    | some (u, q) => match lzT F u.1 u.2 with
      | some lu => [{ u, q, lu, first := false }]
      | none => []
    | none => []

def D : P2 := (B0, B1)
def N : P2 := (A0, A1)

def divExit (s : Spec) (v : Facts → Option View) (F : Facts) (σ : Sy) : Bool :=
  match outWords s σ, v F, lzT F B0 B1 with
  | some [q0, q1, r0, r1], some v, some Ld =>
    (views F D Ld v).any fun v => (endings F D Ld v).any fun e => decide (e = ((q0, q1), (r0, r1)))
  | _, _, _ => false

/-- At entry the dividend is the argument. -/
def firstView (F : Facts) : Option View := (lzT F A0 A1).map fun lu => { u := N, q := P2.nil, lu, first := true }

/-! ### The loop

At its head some registers and cells hold the dividend that is left, the quotient so far and the leading
zeros: the variables 6 to 10. The others keep the terms they had on arrival. -/

abbrev U0 : T := .var 6
abbrev U1 : T := .var 7
abbrev Q0 : T := .var 8
abbrev Q1 : T := .var 9
abbrev LU : T := .var 10
def loopView (_ : Facts) : Option View := some { u := (U0, U1), q := (Q0, Q1), lu := LU, first := false }

def Roles.of (r : Roles) : T → T
  | .var 6 => r.u.1
  | .var 7 => r.u.2
  | .var 8 => r.q.1
  | .var 9 => r.q.2
  | .var 10 => r.lu
  | t => t

/-- No variable from `n` on. -/
def T.under (n : Nat) : T → Bool
  | .k _ => true
  | .var i => decide (i < n)
  | .app _ a b c d => a.under n && b.under n && c.under n && d.under n
  | .add _ a t => a.under n && t.under n

def isRole : T → Bool
  | .var i => decide (6 ≤ i ∧ i ≤ 10)
  | _ => false

/-- The arriving term fits the loop's: it is what the role stands for, or the same term. -/
def fits (r : Roles) (loop here : Option T) : Bool :=
  match loop with
  | none => true
  | some l => (l.under 6 || isRole l) && here = some (r.of l)

/-- The state at the head covers the arriving one. -/
def covers (r : Roles) (H : Sy) (σ : Sy) : Bool :=
  H.pc = σ.pc && H.regs.length = 11 && ((List.range 11).all fun i => fits r (H.reg i) (σ.reg i)) &&
    H.cells.all fun c => fits r (some c.2) (σ.cell c.1)

/-- The facts of the loop: those on the divisor, and that the dividend's leading zeros are fewer than the
divisor's and than 64. -/
def loopFacts (F : Facts) (Ld : T) : Facts :=
  (.app2 .ltu LU Ld, true) :: (.app2 .ltu (.k 63) LU, false) :: F.filter fun f => f.1.under 6

/-- What has to hold of the leading zeros at every arrival. -/
def arrives (F : Facts) (Ld : T) (r : Roles) : Bool :=
  lzT F r.u.1 r.u.2 = some r.lu && mkLtu F r.lu Ld = .k 1 && decide (UB F r.lu ≤ 63)

/-- The arrival after a step inside the loop, whose head has the state `H`. -/
def divBack (H : Sy) (Ld : T) (F : Facts) (σ : Sy) : Option Cost :=
  match loopView F with
  | none => none
  | some v => match stepA F D Ld v with
    | none => none
    | some (u, q) => match lzT F u.1 u.2 with
      | none => none
      | some lu => if arrives F Ld { u, q, lu } && covers { u, q, lu } H σ then some { way := .back { u, q, lu } } else none

/-- The first arrival at the loop's head: one of the candidates `cands` covers it, and with that one the loop's
body holds, for every arrival. `n`: instructions of one pass. -/
def divEnter (e : Env) (s : Spec) (head n : Nat) (cands : Facts → T → T → Sy → List Sy) (F : Facts) (σ : Sy) : Option Cost :=
  match lzT F A0 A1, lzT F B0 B1 with
  | some lu, some Ld =>
    let r : Roles := { u := N, q := P2.nil, lu }
    if arrives F Ld r && Ld.under 6 && decide (32 ≤ LB F (mkSub Ld lu)) then (cands F lu Ld σ).findSome? fun H =>
      if covers r H σ then
        (explore e (some head) (divExit s loopView) (divBack H Ld) (fun _ _ => false) (n + 1) true n (loopFacts F Ld) H).bind fun c =>
          if c.way.flat then some { way := .loop r c.k c.w c.way } else none
      else none
    else none
  | _, _ => none

/-- Candidates for the state at the head: a term that is the dividend's word or its leading zeros becomes the
role, a zero may be a word of the quotient. -/
def template (F : Facts) (lu : T) (σ : Sy) (zeros : Nat → T) : Sy :=
  let one (t : T) (i : Nat) : T :=
    if t = A0 then U0 else if t = A1 then U1 else if t = lu then LU else if t = .k 0 then zeros i else t
  { σ with regs := σ.regs.zipIdx.map fun (t, i) => t.map (one · i), cells := (σ.cells.zipIdx.map fun (c, i) => (c.1, one c.2 (11 + i))) }

end Trjitt.Decompile.Udiv128
