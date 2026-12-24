import Trjitt.Lcnf.LinearCheck
import Trjitt.Lcnf.ParallelMoves
import Trjitt.Lcnf.LowerToSbpf.Frame
import Std.Data.TreeSet

/-!
# The LCNF to sBPF v3 compiler

`compileLcnfToSbpf` checks a function with `checkQttLinearFun`, plans where its variables live
(`compileAlloc`), compiles the body with `compileCode` and packs the instructions into a
`VerifiedProgram` with `buildVerifiedProgram`.

A `.many` variable lives in one *location*: a register `r0..r7`, or an eight-byte word of the stack
frame at `r10 - 8 * (i + 1)`. `r8` and `r9` are scratch, for frame words and wide constants on their
way through an instruction. `r10` is only read. Binders of quantity `.zero` and the linear memory token
(`.one`) produce no instructions and use no location.

* A location is free again after the last use of its variable (`liveManyVars`).
* A copy `x := y` produces no instruction: `x` is another name for the location of `y`.
* A variable that is passed to a join point or returned prefers the location of that parameter or `r0`
  (`affinity`), and the result of an operation prefers the location of its left operand.
* When more than eight variables are alive, those that cost least are kept in the frame
  (`chooseSpills`). The frame has 512 words. A function that needs none gets none (`frameWords`), and
  only then can the source program use the whole stack itself.

The plan is a heuristic: `compileCode` takes any plan, and gives a variable a preferred location only
when that location is valid and free. The proofs hold for every plan.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf
open Trjitt.Lcnf.ParallelMoves

/-! ### 1. Compile errors, locations, join points -/

/-- Why `compileLcnfToSbpf` returned no program. `outOfRegisters`: more variables are alive than
    eight registers and 512 frame words hold. `layoutMismatch`: the two compiles of a join point's
    body (`compileCode`, `.jpDecl`) gave different lengths. -/
inductive CompileError where
  | failedQttLinearCheck
  | tooManyParams
  | outOfRegisters
  | unboundVar       (id : Nat)
  | unknownJoinPoint (jpId : Nat)
  | arityMismatch
  | illTyped
  | programTooLarge
  | layoutMismatch
  deriving Repr, DecidableEq, Inhabited

/-- `l` can hold a variable when the frame has `k` words. Locations are numbers: `0..7` are the
    registers `r0..r7`, `10 + i` is word `i` of the frame. `8` stands for `r8`, the temporary of
    parallel moves. -/
def locOk (k : Nat) (l : Nat) : Bool := decide (l < 8) || (decide (10 ≤ l) && decide (l < 10 + k))

/-- The register of a location below `10`. -/
def locReg (l : Nat) : Reg := UInt8.ofNat l

/-- The locations of the live `.many` variables. -/
abbrev RegMap := List (Nat × Nat)

/-- The location of variable `id`. -/
def regMapLookup (m : RegMap) (id : Nat) : Option Nat :=
  (m.find? (fun p => p.1 == id)).map Prod.snd

/-- Compiled lexical join-point / loop descriptor. -/
structure CompiledJp where
  jpId        : Nat
  targetPc    : Nat
  params      : List LcnfParam
  paramRegs   : List Nat
  capturedMap : RegMap
  deriving Repr, DecidableEq, Inhabited

abbrev JpMap := List CompiledJp

/-- The locations of variables captured by the join points in scope. -/
def jpMapProtectedRegs (jpMap : JpMap) : List Nat :=
  jpMap.foldr (fun jp acc => jp.capturedMap.map Prod.snd ++ acc) []

/-! ### 1.1 Allocation -/

/-- For a variable, the join-point parameters where its value ends up; `none` is the return value. -/
abbrev Affine := Std.TreeMap Nat (List (Option Nat))

/-- How variables are placed. `frame`: words of the stack frame that may be used. `spills`:
    variables that go to the frame first. `affine`: where values end up. -/
structure AllocPlan where
  frame  : Nat
  spills : Std.TreeSet Nat := ∅
  affine : Affine := ∅
  deriving Inhabited

/-- The registers that hold variables, in the order in which they are tried. `r0` is last: the
    returned value wants it. -/
def allocRegs : List Nat := [1, 2, 3, 4, 5, 6, 7, 0]

/-- The location of the join-point parameter `p`. -/
def paramHome (jpMap : JpMap) (p : Nat) : Option Nat :=
  jpMap.findSome? fun j =>
    (((manyParamIds j.params).zip j.paramRegs).find? fun q => q.1 == p).map Prod.snd

/-- The locations where the value of `x` ends up. -/
def wanted (pl : AllocPlan) (jpMap : JpMap) (x : Nat) : List Nat :=
  (pl.affine.getD x []).filterMap fun
    | none => some 0
    | some p => paramHome jpMap p

/-- The first of `n` locations from `l` on whose bit in `mask` is clear. -/
def firstFree (mask : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, l => if mask.testBit l then firstFree mask n (l + 1) else some l

/-- The locations to try for `x`, best first. `near` are good ones, `avoid` bad ones; the
    parameters of enclosing join points are left to the values that end up there. -/
def candidates (pl : AllocPlan) (jpMap : JpMap) (used : List Nat) (x : Nat) (near avoid : List Nat) :
    List Nat :=
  let word (_ : Unit) : List Nat :=
    (firstFree (used.foldl (fun m l => m ||| 1 <<< l) 0) pl.frame 10).toList
  let liked := wanted pl jpMap x ++ near
  if pl.spills.contains x then liked.filter (fun l => decide (10 ≤ l)) ++ word () ++ allocRegs
  else
    let taken := avoid ++ jpMap.flatMap (·.paramRegs)
    let regs := liked.filter (fun l => decide (l < 8)) ++
      allocRegs.filter (fun r => !taken.contains r) ++ allocRegs
    if regs.all used.contains then word () else regs

/-- A valid location for `x` that is not in `used`. -/
def allocLoc (pl : AllocPlan) (jpMap : JpMap) (used : List Nat) (x : Nat)
    (near avoid : List Nat) : Option Nat :=
  (candidates pl jpMap used x near avoid).find? fun l => locOk pl.frame l && !used.contains l

/-- Distinct valid locations outside `used` for the variables of the list, each with the locations
    it would like. -/
def allocLocs (pl : AllocPlan) (jpMap : JpMap) : List (Nat × List Nat) → List Nat →
    Option (List Nat)
  | [], _ => some []
  | (x, near) :: rest, used => do
    let l ← allocLoc pl jpMap used x near []
    let ls ← allocLocs pl jpMap rest (l :: used)
    return l :: ls

/-- The entry map: the `.many` parameters of a function arrive in `r1, r2, ...` (`r1` is the address
    of the serialized input). -/
def initParamRegMapAux (nextReg : Nat) : List Nat → RegMap
  | []         => []
  | id :: rest => (id, nextReg) :: initParamRegMapAux (nextReg + 1) rest

/-! ### 2. Instruction Slot Flattening & `VerifiedProgram` Builder -/

/-- Expand one `Sbpf.Insn` into its 1 or 2 raw `Option Insn` slots (`lddw` uses 2 slots). -/
def insnSlotsArr (i : Insn) : Array (Option Insn) :=
  match i with
  | .lddw _ _ => #[some i, none]
  | _         => #[some i]

/-- Flatten a list of `Sbpf.Insn` into the exact `VerifiedProgram.insns` slot array. -/
def flattenInsns : List Insn → Array (Option Insn)
  | []      => #[]
  | i :: is => insnSlotsArr i ++ flattenInsns is

/-- Exact number of 8-byte sBPF slots occupied by `code`. -/
def slotsLen : List Insn → Nat
  | []      => 0
  | i :: is => i.slots + slotsLen is

@[simp] theorem slotsLen_nil : slotsLen [] = 0 := rfl

@[simp] theorem slotsLen_cons (i : Insn) (is : List Insn) :
    slotsLen (i :: is) = i.slots + slotsLen is := rfl

theorem slotsLen_append (a b : List Insn) :
    slotsLen (a ++ b) = slotsLen a + slotsLen b := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem insnSlotsArr_size (i : Insn) : (insnSlotsArr i).size = i.slots := by
  cases i <;> rfl

theorem flattenInsns_size (code : List Insn) : (flattenInsns code).size = slotsLen code := by
  induction code with
  | nil => rfl
  | cons x xs ih => simp [flattenInsns, Array.size_append, insnSlotsArr_size, ih]

theorem flattenInsns_append (a b : List Insn) :
    flattenInsns (a ++ b) = flattenInsns a ++ flattenInsns b := by
  induction a with
  | nil => simp [flattenInsns]
  | cons x xs ih => simp [flattenInsns, ih, Array.append_assoc]

/-- Compute basic-block leader flags over `insns` (marking `0`, every branch target,
    and every instruction immediately following a terminator). Total recursion. -/
def computeLeaders (insns : Array (Option Insn)) : Array Bool :=
  let numSlots := insns.size
  let init := if numSlots > 0 then (Array.replicate numSlots false).set! 0 true else #[]
  let rec go (i : Nat) (acc : Array Bool) : Array Bool :=
    match i with
    | 0 => acc
    | k + 1 =>
      let acc := go k acc
      if hk : k < numSlots then
        match insns[k] with
        | none => acc
        | some insn =>
          let mark (a : Array Bool) (p : Nat) : Array Bool :=
            if p < numSlots then a.set! p true else a
          match insn with
          | .ja off =>
            mark (mark acc (jumpTargetPc k off)) (k + 1)
          | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
          | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
            mark (mark acc (jumpTargetPc k off)) (k + 1)
          | .callImm tgt =>
            mark (mark acc tgt) (k + 1)
          | .callSyscall _ | .callReg _ | .exit =>
            mark acc (k + 1)
          | _ => acc
      else acc
  go numSlots init

/-- Partition `insns` into contiguous `BasicBlock`s + `pcToBlock` map. Structurally recursive. -/
def buildBlocks (insns : Array (Option Insn)) (isLeader : Array Bool) :
    Array BasicBlock × Array (Option Nat) :=
  let numSlots := insns.size
  let rec scanBlock (fuel cur count : Nat) : Nat × Nat :=
    match fuel with
    | 0 => (cur, count)
    | f + 1 =>
      if h : cur < numSlots then
        match insns[cur] with
        | none => scanBlock f (cur + 1) count
        | some insn =>
          let nextPc := cur + insn.slots
          let count' := count + 1
          if insn.isBlockTerminator then (nextPc, count')
          else if nextPc < numSlots && isLeader[nextPc]! then (nextPc, count')
          else scanBlock f nextPc count'
      else (cur, count)
  let rec go (fuel cur : Nat) (blks : Array BasicBlock) (p2b : Array (Option Nat)) :
      Array BasicBlock × Array (Option Nat) :=
    match fuel with
    | 0 => (blks, p2b)
    | f + 1 =>
      if h : cur < numSlots then
        match insns[cur] with
        | none => go f (cur + 1) blks p2b
        | some _ =>
          let (endPc, count) := scanBlock (numSlots - cur) cur 0
          let blkIdx := blks.size
          let p2b' := p2b.set! cur (some blkIdx)
          let blks' := blks.push { startPc := cur, endPc, insnCount := count }
          go f (if endPc > cur then endPc else cur + 1) blks' p2b'
      else (blks, p2b)
  go numSlots 0 #[] (Array.replicate numSlots none)

/-- Package a compiled `List Insn` into a canonical sBPF v3 `VerifiedProgram`. -/
def buildVerifiedProgram (code : List Insn) : VerifiedProgram :=
  let insns := flattenInsns code
  let isLeader := computeLeaders insns
  let (blocks, pcToBlock) := buildBlocks insns isLeader
  { version   := .v3
    entryPc   := 0
    numSlots  := insns.size
    insns
    isLeader
    blocks
    pcToBlock }

/-! ### 3. Emitters -/

/-- The 32-bit immediate that sign-extends to `v`, when there is one. -/
def imm32? (v : UInt64) : Option Int32 :=
  let i := Int32.ofUInt32 v.toUInt32
  if sext32To64 i == v then some i else none

/-- Load a 64-bit constant into `dst` in 1 instruction (1-slot `alu64Imm .mov` if it fits in
    signed `Int32`, otherwise 2-slot `lddw`). -/
def emitLoadU64 (dst : Reg) (v : UInt64) : List Insn :=
  let imm32 := Int32.ofUInt32 v.toUInt32
  if sext32To64 imm32 == v then
    [.alu64Imm .mov dst imm32]
  else
    [.lddw dst v]

/-- Load the frame word `l` into `r`. -/
def frameLoad (r : Reg) (l : Nat) : Insn := .ldx .b8 r 10 (slotOff (l - 10))

/-- Store `r` into the frame word `l`. -/
def frameStore (l : Nat) (r : Reg) : Insn := .stx .b8 10 r (slotOff (l - 10))

/-- Bring the content of `l` into the register `d`. -/
def loadLoc (d : Reg) (l : Nat) : List Insn :=
  if l < 10 then (if locReg l == d then [] else [.alu64Reg .mov d (locReg l)])
  else [frameLoad d l]

/-- The register in which an instruction computes a value for `l`. -/
def dstReg (l : Nat) : Reg := if l < 10 then locReg l else 8

/-- Move a value computed in `dstReg l` to `l`. -/
def writeBack (l : Nat) : List Insn := if l < 10 then [] else [frameStore l 8]

/-- Put a constant into `l`. -/
def emitConst (l : Nat) (v : UInt64) : List Insn :=
  if l < 10 then emitLoadU64 (locReg l) v
  else
    match imm32? v with
    | some i => [.stImm .b8 10 (slotOff (l - 10)) i]
    | none => [.lddw 9 v, frameStore l 9]

/-- Load an atomic `.many` `LcnfArg` into the register `d` (no instruction when it is there). -/
def emitLoadArg (d : Reg) (regMap : RegMap) : LcnfArg → Except CompileError (List Insn)
  | .var id =>
    match regMapLookup regMap id with
    | none   => throw (.unboundVar id)
    | some l => return loadLoc d l
  | .litU64 v => return emitLoadU64 d v
  | .erased   => throw .illTyped

/-- The register holding an atomic `.many` argument and the instructions that put it there: a
    variable in a register is read there; a frame word or a literal is loaded into `scratch`. -/
def argReg (scratch : Reg) (regMap : RegMap) : LcnfArg → Except CompileError (List Insn × Reg)
  | .var id =>
    match regMapLookup regMap id with
    | none   => throw (.unboundVar id)
    | some l => return if l < 10 then ([], locReg l) else ([frameLoad scratch l], scratch)
  | .litU64 v => return (emitLoadU64 scratch v, scratch)
  | .erased   => throw .illTyped

/-- One move of a parallel move. Between two frame words it goes through `r9`. -/
def moveInsns : MoveOp → List Insn
  | .mov d s =>
    if d < 10 then loadLoc (locReg d) s
    else if s < 10 then [frameStore d (locReg s)]
    else [frameLoad 9 s, frameStore d 9]

/-- Split assignments into moves between locations and constants. -/
def splitArgs (regMap : RegMap) : List (Nat × LcnfArg) →
    Except CompileError (List (Slot × Slot) × List (Nat × UInt64))
  | [] => .ok ([], [])
  | (d, arg) :: rest => do
    let (ps, cs) ← splitArgs regMap rest
    match arg with
    | .var id =>
      match regMapLookup regMap id with
      | none => throw (.unboundVar id)
      | some s => return ((d, s) :: ps, cs)
    | .litU64 v => return (ps, (d, v) :: cs)
    | .erased => throw .illTyped

/-- The simultaneous assignment `dsts := args`: the moves between locations in an order that needs
    only the temporary `r8` (`schedule`, which always finds one: `schedule_isSome`), then the
    constants. -/
def emitArgMoves (regMap : RegMap) (dsts : List Nat) (args : List LcnfArg) :
    Except CompileError (List Insn) := do
  if dsts.length != args.length then throw .arityMismatch
  let (ps, cs) ← splitArgs regMap (dsts.zip args)
  let some ops := schedule 8 ps | throw .layoutMismatch
  return ops.flatMap moveInsns ++ cs.flatMap fun c => emitConst c.1 c.2

/-- Width of an ALU instruction. -/
inductive AluWidth where
  | w64
  | w32
  deriving Repr, DecidableEq, Inhabited

/-- The instruction `d := d op s` of width `w`. -/
def AluWidth.insn : AluWidth → AluOp → Reg → Reg → Insn
  | .w64, op, d, s => .alu64Reg op d s
  | .w32, op, d, s => .alu32Reg op d s

/-- The instruction `d := d op imm` of width `w`. -/
def AluWidth.immInsn : AluWidth → AluOp → Reg → Int32 → Insn
  | .w64, op, d, i => .alu64Imm op d i
  | .w32, op, d, i => .alu32Imm op d i

/-- What `AluWidth.insn w op` computes from its two operands in sBPF v3 (`none`: the
    instruction faults). -/
def AluWidth.eval : AluWidth → AluOp → UInt64 → UInt64 → Option UInt64
  | .w64, op, a, b => evalAlu64 .v3 op false a b
  | .w32, op, a, b => evalAlu32 .v3 op false a b

/-- What `AluWidth.immInsn w op` computes in sBPF v3. -/
def AluWidth.evalImm : AluWidth → AluOp → UInt64 → Int32 → Option UInt64
  | .w64, op, a, i => evalAlu64 .v3 op true a (sext32To64 i)
  | .w32, op, a, i => evalAlu32 .v3 op true a (sext32To64 i)

/-- The one-slot instruction that computes `lhs op v` from `lhs` in place. A 64-bit operation needs
    `v` to be a sign-extended 32-bit immediate; a 32-bit operation reads only the low half of `v`.
    Shifts by the width or more and unsigned divisions by zero, which the verifier refuses as
    immediates, stay with the register form, as do signed divisions, which have no v3 encoding. -/
def aluImm? (op : LcnfPrimOp) (v : UInt64) : Option (AluWidth × AluOp × Int32) :=
  let i := Int32.ofUInt32 v.toUInt32
  let wide (aop : AluOp) (c : Bool) := if sext32To64 i == v && c then some (.w64, aop, i) else none
  let half (aop : AluOp) (c : Bool) := if c then some (AluWidth.w32, aop, i) else none
  match op with
  | .add64         => wide .add true
  | .sub64         => wide .sub true
  | .mul64         => wide .mul true
  | .udiv64Checked => wide .div (v != 0)
  | .umod64Checked => wide .mod (v != 0)
  | .and64         => wide .and true
  | .or64          => wide .or true
  | .xor64         => wide .xor true
  | .shl64         => wide .lsh (v < 64)
  | .shr64         => wide .rsh (v < 64)
  | .arsh64        => wide .arsh (v < 64)
  | .add32         => half .add true
  | .sub32         => half .sub true
  | .mul32         => half .mul true
  | .udiv32Checked => half .div (v.toUInt32 != 0)
  | .umod32Checked => half .mod (v.toUInt32 != 0)
  | .and32         => half .and true
  | .or32          => half .or true
  | .xor32         => half .xor true
  | .shl32         => half .lsh (v.toUInt32 < 32)
  | .shr32         => half .rsh (v.toUInt32 < 32)
  | .arsh32        => half .arsh (v.toUInt32 < 32)
  | _              => none

/-- The ALU instruction of a 64-bit or 32-bit arithmetic primitive. -/
def primOpAlu? (op : LcnfPrimOp) : Option (AluWidth × AluOp) :=
  match primOpToAlu64? op with
  | some aop => some (.w64, aop)
  | none => (primOpToAlu32? op).map fun aop => (.w32, aop)

/-- ALU operations whose result does not depend on the order of the operands. -/
def aluCommutes : AluOp → Bool
  | .add | .mul | .and | .or | .xor => true
  | _ => false

/-- The primitive with its operands exchanged, when there is one. -/
def flipOp? : LcnfPrimOp → Option LcnfPrimOp
  | .add64 => some .add64 | .mul64 => some .mul64 | .and64 => some .and64
  | .or64 => some .or64 | .xor64 => some .xor64
  | .add32 => some .add32 | .mul32 => some .mul32 | .and32 => some .and32
  | .or32 => some .or32 | .xor32 => some .xor32
  | .cmpEq => some .cmpEq | .cmpNe => some .cmpNe
  | .cmpLt => some .cmpGt | .cmpGt => some .cmpLt | .cmpLe => some .cmpGe | .cmpGe => some .cmpLe
  | .cmpUlt => some .cmpUgt | .cmpUgt => some .cmpUlt
  | .cmpUle => some .cmpUge | .cmpUge => some .cmpUle
  | _ => none

/-- The condition with its operands exchanged. -/
def flipCond : JmpCond → JmpCond
  | .eq => .eq | .ne => .ne | .set => .set
  | .gt => .lt | .lt => .gt | .ge => .le | .le => .ge
  | .sgt => .slt | .slt => .sgt | .sge => .sle | .sle => .sge

/-- Whether the left operand is a literal and the right one is not. -/
def litFirst : LcnfArg → LcnfArg → Bool
  | .litU64 _, .var _ => true
  | _, _ => false

/-- `d := lhs op rhs` with register operands. `rhs` is read in its register (a literal or a frame
    word is loaded into `r9`). When that register is not `d`, `lhs` is moved into `d` (no
    instruction when it is there) and `op d rhs` follows. When `rhs` lives in `d` and `op`
    commutes, the code is `op d lhs`; otherwise `lhs` is loaded into `r8`, `op r8 d` and
    `mov d r8`. -/
def emitAluOp (regMap : RegMap) (d : Reg) (w : AluWidth) (aop : AluOp) (lhs rhs : LcnfArg) :
    Except CompileError (List Insn) := do
  let (rPre, rS) ← argReg 9 regMap rhs
  if rS != d then
    let lInsns ← emitLoadArg d regMap lhs
    return rPre ++ lInsns ++ [w.insn aop d rS]
  else if aluCommutes aop then
    let (lPre, rL) ← argReg 8 regMap lhs
    return lPre ++ [w.insn aop d rL]
  else
    let lInsns ← emitLoadArg 8 regMap lhs
    return lInsns ++ [w.insn aop 8 d, .alu64Reg .mov d 8]

/-- The right operand of a 64-bit compare: a register, or a 32-bit immediate that the
    instruction sign-extends. -/
inductive CmpSrc where
  | reg (r : Reg)
  | imm (i : Int32)
  deriving Repr, DecidableEq, Inhabited

/-- The conditional jump `if rL cond src goto +off`. -/
def jccInsn (cond : JmpCond) (rL : Reg) (off : Int16) : CmpSrc → Insn
  | .reg r => .jcc64Reg cond rL r off
  | .imm i => .jcc64Imm cond rL off i

/-- A literal that an instruction can take as its sign-extended immediate. -/
def argImm? : LcnfArg → Option Int32
  | .litU64 v => imm32? v
  | _ => none

/-- Operands of a 64-bit compare: the left operand in a register (a literal or a frame word is
    loaded into `r8`); the right operand as an immediate (`argImm?`) or in a register (loaded into
    `r9`). Variables in registers are compared there. -/
def emitCmpOperands (regMap : RegMap) (lhs rhs : LcnfArg) :
    Except CompileError (List Insn × Reg × CmpSrc) := do
  let (lPre, rL) ← argReg 8 regMap lhs
  match argImm? rhs with
  | some i => return (lPre, rL, .imm i)
  | none =>
    let (rPre, rR) ← argReg 9 regMap rhs
    return (lPre ++ rPre, rL, .reg rR)

/-- Operands and condition of a branch. A literal on the left changes sides, where it can be an
    immediate. -/
def emitCond (regMap : RegMap) (cond : JmpCond) (lhs rhs : LcnfArg) :
    Except CompileError (List Insn × JmpCond × Reg × CmpSrc) := do
  if litFirst lhs rhs then
    let (pre, rL, src) ← emitCmpOperands regMap rhs lhs
    return (pre, flipCond cond, rL, src)
  else
    let (pre, rL, src) ← emitCmpOperands regMap lhs rhs
    return (pre, cond, rL, src)

theorem slotsLen_jccInsn (cond : JmpCond) (rL : Reg) (off : Int16) (src : CmpSrc) :
    slotsLen [jccInsn cond rL off src] = 1 := by
  cases src <;> rfl

/-- `d := lhs op rhs` for a binary primitive: the immediate form when there is one (`aluImm?`),
    `emitAluOp` for other arithmetic; for a comparison, the conditional jump on the operands
    followed by `mov d, 0; ja +1; mov d, 1`. The jump reads the operands before `d` is written, so
    `d` may be the register of either operand. -/
def emitPrimOp (regMap : RegMap) (d : Reg) (op : LcnfPrimOp) (lhs rhs : LcnfArg) :
    Except CompileError (List Insn) := do
  match (match rhs with | .litU64 v => aluImm? op v | _ => none) with
  | some (w, aop, i) =>
    let lInsns ← emitLoadArg d regMap lhs
    return lInsns ++ [w.immInsn aop d i]
  | none =>
    match primOpAlu? op with
    | some (w, aop) => emitAluOp regMap d w aop lhs rhs
    | none =>
      match primOpToCmp? op with
      | some cond =>
        let (pre, rL, src) ← emitCmpOperands regMap lhs rhs
        return pre ++ [jccInsn cond rL 2 src, .alu64Imm .mov d 0, .ja 1, .alu64Imm .mov d 1]
      | none => throw .illTyped

/-- The operands in the order in which they are compiled: a literal goes to the right when the
    operation can be turned around. -/
def normOp (op : LcnfPrimOp) (lhs rhs : LcnfArg) : LcnfPrimOp × LcnfArg × LcnfArg :=
  if litFirst lhs rhs then
    match flipOp? op with
    | some op' => (op', rhs, lhs)
    | none => (op, lhs, rhs)
  else (op, lhs, rhs)

/-- Compute a `.many`-quantity `LcnfLetRhs` in the register `d`. -/
def emitManyRhs (regMap : RegMap) (d : Reg) : LcnfLetRhs → Except CompileError (List Insn)
  | .arg a => emitLoadArg d regMap a
  | .primOp op lhs rhs =>
    let (op, lhs, rhs) := normOp op lhs rhs
    emitPrimOp regMap d op lhs rhs
  | .endian k a => do
    let aInsns ← emitLoadArg d regMap a
    return aInsns ++ [.endian k d]
  | .erasedProof => throw .illTyped

/-- The location of a variable argument, as a list. -/
def argLoc (regMap : RegMap) : LcnfArg → List Nat
  | .var id => (regMapLookup regMap id).toList
  | _ => []

/-- Where the result of `rhs` is best computed, and where not: in place of the left operand, or of
    the right one when the operation commutes. -/
def rhsPlaces (regMap : RegMap) : LcnfLetRhs → List Nat × List Nat
  | .primOp op lhs rhs =>
    match flipOp? op with
    | some _ => (argLoc regMap lhs ++ argLoc regMap rhs, [])
    | none => (argLoc regMap lhs, argLoc regMap rhs)
  | .endian _ a => (argLoc regMap a, [])
  | _ => ([], [])

/-- The location of `x := rhs` and the code that computes it. A copy of a variable shares its
    location; any other value gets a location outside `used`. -/
def placeLet (pl : AllocPlan) (jpMap : JpMap) (regMap : RegMap) (used : List Nat) (x : Nat)
    (rhs : LcnfLetRhs) : Except CompileError (Nat × List Insn) :=
  match rhs with
  | .arg (.var y) =>
    match regMapLookup regMap y with
    | none => throw (.unboundVar y)
    | some l => return (l, [])
  | rhs =>
    match allocLoc pl jpMap used x (rhsPlaces regMap rhs).1 (rhsPlaces regMap rhs).2 with
    | none => throw .outOfRegisters
    | some l =>
      match rhs with
      | .arg (.litU64 v) => return (l, emitConst l v)
      | rhs => do
        let insns ← emitManyRhs regMap (dstReg l) rhs
        return (l, insns ++ writeBack l)

/-- The location of a loaded value and the code of the load. -/
def placeLoad (pl : AllocPlan) (jpMap : JpMap) (regMap : RegMap) (used : List Nat) (x : Nat)
    (w : MemWidth) (addr : LcnfArg) (off : Int16) : Except CompileError (Nat × List Insn) := do
  let some l := allocLoc pl jpMap used x (argLoc regMap addr) [] | throw .outOfRegisters
  let (pre, rA) ← argReg 8 regMap addr
  return (l, pre ++ [.ldx w (dstReg l) rA off] ++ writeBack l)

/-- A store. A literal that fits is an immediate of the instruction. -/
def emitStore (regMap : RegMap) (w : MemWidth) (addr : LcnfArg) (off : Int16) (val : LcnfArg) :
    Except CompileError (List Insn) := do
  let (aPre, rA) ← argReg 8 regMap addr
  match argImm? val with
  | some i => return aPre ++ [.stImm w rA off i]
  | none =>
    let (vPre, rV) ← argReg 9 regMap val
    return aPre ++ vPre ++ [.stx w rA rV off]

/-! ### 4. Erasure-Invariant `.many` Liveness & Single-Pass `compileCode` -/

/-- Number of 8-byte slots occupied by one `casesTag` arm header (`1` for signed `Int32`
    immediate `jcc64Imm`, `3` for 64-bit `lddw r9, tag` + `jcc64Reg`). -/
def casesArmHeaderSlots (tagVal : UInt64) : Nat :=
  let imm32 := Int32.ofUInt32 tagVal.toUInt32
  if sext32To64 imm32 == tagVal then 1 else 3

/-- Emit a `casesTag` arm equality branch `if rS == tagVal goto +off`:
    1-slot `jcc64Imm .eq rS off imm32` when `tagVal` fits signed `Int32`,
    otherwise `lddw r9, tagVal` + `jcc64Reg .eq rS r9 off`. -/
def emitCasesArmBranch (rS : Reg) (tagVal : UInt64) (off : Int16) : List Insn :=
  let imm32 := Int32.ofUInt32 tagVal.toUInt32
  if sext32To64 imm32 == tagVal then
    [.jcc64Imm .eq rS off imm32]
  else
    [.lddw 9 tagVal, .jcc64Reg .eq rS 9 off]

theorem slotsLen_emitCasesArmBranch (rS : Reg) (tagVal : UInt64) (off : Int16) :
    slotsLen (emitCasesArmBranch rS tagVal off) = casesArmHeaderSlots tagVal := by
  unfold emitCasesArmBranch casesArmHeaderSlots
  dsimp only
  split <;> rfl

/-- Number of instruction slots occupied by the tag-dispatch headers of `casesTag` arms
    before reaching `defaultArm`. Depends only on arm tags, enabling 100% structural recursion. -/
def casesHeaderSlots : List (UInt64 × LcnfCode) → Nat
  | [] => 0
  | (tagVal, _) :: rest => casesArmHeaderSlots tagVal + casesHeaderSlots rest

mutual
/-- Collect live `.many` variable IDs referenced in `c` (ignoring `.zero` and `.one` positions
    completely, so liveness is 100% invariant under QTT `.zero` erasure!). -/
def liveManyVars (jpParams : List (Nat × List LcnfParam)) : LcnfCode → List Nat
  | .letVal p rhs body =>
    match p.qty with
    | .zero | .one => liveManyVars jpParams body
    | .many        => rhsVars rhs ++ removeVars [p.id] (liveManyVars jpParams body)
  | .letMemLoad vp _ _ addr _ _ body =>
    argVars addr ++ removeVars [vp.id] (liveManyVars jpParams body)
  | .letMemStore _ _ addr _ val _ body =>
    argVars addr ++ argVars val ++ liveManyVars jpParams body
  | .assertGuard _ l r _ _ body =>
    argVars l ++ argVars r ++ liveManyVars jpParams body
  | .jpDecl jpId params jpBody body =>
    removeVars (manyParamIds params) (liveManyVars jpParams jpBody) ++
      liveManyVars ((jpId, params) :: jpParams) body
  | .jpLoop jpId params initArgs loopBody =>
    argsVars (selectManyArgs params initArgs) ++
      removeVars (manyParamIds params) (liveManyVars ((jpId, params) :: jpParams) loopBody)
  | .jmp jpId args =>
    match jpParams.find? (fun p => p.1 == jpId) with
    | some (_, ps) => argsVars (selectManyArgs ps args)
    | none         => []
  | .ifCond _ l r t f =>
    argVars l ++ argVars r ++ liveManyVars jpParams t ++ liveManyVars jpParams f
  | .casesTag scrut arms defArm =>
    argVars scrut ++ liveManyVarsArms jpParams arms ++ liveManyVars jpParams defArm
  | .abortWith _ _ => []
  | .ret rv _ => argVars rv
termination_by structural c => c

def liveManyVarsArms (jpParams : List (Nat × List LcnfParam)) :
    List (UInt64 × LcnfCode) → List Nat
  | [] => []
  | (_, arm) :: rest => liveManyVars jpParams arm ++ liveManyVarsArms jpParams rest
termination_by structural arms => arms
end

def jpMapToParams (jpMap : JpMap) : List (Nat × List LcnfParam) :=
  jpMap.map fun jp => (jp.jpId, jp.params)

/-- Encode a signed `Int16` branch offset, rejecting offsets outside `[-32768, 32767]`. -/
def checkedInt16Off (delta : Int) : Except CompileError Int16 :=
  if -32768 ≤ delta ∧ delta ≤ 32767 then
    .ok (Int16.ofInt delta)
  else
    .error .programTooLarge

mutual
/-- Whether `c` declares a join point or a loop. -/
def hasJoin : LcnfCode → Bool
  | .letVal _ _ body => hasJoin body
  | .letMemLoad _ _ _ _ _ _ body => hasJoin body
  | .letMemStore _ _ _ _ _ _ body => hasJoin body
  | .assertGuard _ _ _ _ _ body => hasJoin body
  | .jpDecl .. => true
  | .jpLoop .. => true
  | .jmp .. => false
  | .ifCond _ _ _ t e => hasJoin t || hasJoin e
  | .casesTag _ arms d => hasJoinArms arms || hasJoin d
  | .abortWith .. => false
  | .ret .. => false
termination_by structural c => c

def hasJoinArms : List (UInt64 × LcnfCode) → Bool
  | [] => false
  | (_, a) :: rest => hasJoin a || hasJoinArms rest
termination_by structural arms => arms
end

/-- The join point that directly follows code compiled in the scope of a new join point or loop
    `jpId`: unchanged, except that a following `jpId` of an outer scope is no longer reachable
    by that name. -/
def fallUnder (jpId : Nat) (fall : Option Nat) : Option Nat :=
  if fall == some jpId then none else fall

/-- The variables of `regMap` that `live` holds, without `x`. -/
def pruneMap (regMap : RegMap) (live : List Nat) (x : Nat) : RegMap :=
  regMap.filter fun p => p.1 != x && live.contains p.1

mutual
/-- The compiler from LCNF code to sBPF instructions, placed at slot `pc`.

    `.zero` binders and the `.one` memory token produce no instruction and use no location;
    `regMap` holds the locations of the `.many` variables. `fall = some j` says that the code is
    directly followed by the code of the join point `j`: a `jmp j` in that position is only
    its parameter moves.

    A join point `jpDecl j params jpBody body` whose `body` declares no join point is laid out
    as `body` followed by `jpBody`, with `body` compiled under `fall = some j`; its length,
    which the join point's address depends on, comes from a first compile of `body` with any
    address (the two compiles differ only in jump offsets, and `layoutMismatch` is returned if
    their lengths differ). Other join points are laid out as `ja` over `jpBody`, `jpBody`,
    `body`. A loop `jpLoop` is its parameter moves followed by the loop body, which a `jmp`
    reaches by a backward jump. -/
def compileCode (pl : AllocPlan) (regMap : RegMap) (jpMap : JpMap) (fall : Option Nat) (pc : Nat) :
    LcnfCode → Except CompileError (List Insn)
  | .letVal param rhs body =>
    match param.qty with
    | .zero | .one =>
      compileCode pl regMap jpMap fall pc body
    | .many => do
      let pruned := pruneMap regMap (liveManyVars (jpMapToParams jpMap) body) param.id
      let (l, rhsInsns) ← placeLet pl jpMap regMap (pruned.map Prod.snd ++ jpMapProtectedRegs jpMap)
        param.id rhs
      let bodyInsns ← compileCode pl ((param.id, l) :: pruned) jpMap fall (pc + slotsLen rhsInsns) body
      return rhsInsns ++ bodyInsns
  | .letMemLoad valParam tokOut w addr off _ body => do
    if valParam.qty != .many || tokOut.qty != .one then throw .illTyped
    let pruned := pruneMap regMap (liveManyVars (jpMapToParams jpMap) body) valParam.id
    let (l, loadInsns) ← placeLoad pl jpMap regMap (pruned.map Prod.snd ++ jpMapProtectedRegs jpMap)
      valParam.id w addr off
    let bodyInsns ← compileCode pl ((valParam.id, l) :: pruned) jpMap fall (pc + slotsLen loadInsns) body
    return loadInsns ++ bodyInsns
  | .letMemStore tokOut w addr off val _ body => do
    if tokOut.qty != .one then throw .illTyped
    let storeInsns ← emitStore regMap w addr off val
    let bodyInsns ← compileCode pl regMap jpMap fall (pc + slotsLen storeInsns) body
    return storeInsns ++ bodyInsns
  | .assertGuard cond lhs rhs errCode _ body => do
    let (pre, cond, rL, src) ← emitCond regMap cond lhs rhs
    let abortSeq := emitLoadU64 0 errCode ++ [.exit]
    let off ← checkedInt16Off (slotsLen abortSeq : Int)
    let prefixInsns := pre ++ [jccInsn cond rL off src] ++ abortSeq
    let bodyInsns ← compileCode pl regMap jpMap fall (pc + slotsLen prefixInsns) body
    return prefixInsns ++ bodyInsns
  | .jpDecl jpId params jpBody body => do
    let jpLive := removeVars (manyParamIds params) (liveManyVars (jpMapToParams jpMap) jpBody)
    let capturedMap := regMap.filter (fun p => jpLive.contains p.1)
    let used := capturedMap.map Prod.snd ++ jpMapProtectedRegs jpMap
    let mIds := manyParamIds params
    let some paramRegs := allocLocs pl jpMap (mIds.map (·, [])) used | throw .outOfRegisters
    let jpRegMap := mIds.zip paramRegs ++ capturedMap
    if hasJoin body then
      let pcJp := pc + 1
      let jpInsns ← compileCode pl jpRegMap jpMap none pcJp jpBody
      let offOver ← checkedInt16Off (slotsLen jpInsns : Int)
      let cjp : CompiledJp :=
        { jpId, targetPc := pcJp, params, paramRegs, capturedMap }
      let pcBody := pcJp + slotsLen jpInsns
      let bodyInsns ← compileCode pl regMap (cjp :: jpMap) (fallUnder jpId fall) pcBody body
      return [.ja offOver] ++ jpInsns ++ bodyInsns
    else
      let probe ← compileCode pl regMap
        ({ jpId, targetPc := pc, params, paramRegs, capturedMap } :: jpMap) (some jpId) pc body
      let pcJp := pc + slotsLen probe
      let cjp : CompiledJp :=
        { jpId, targetPc := pcJp, params, paramRegs, capturedMap }
      let bodyInsns ← compileCode pl regMap (cjp :: jpMap) (some jpId) pc body
      if slotsLen bodyInsns != slotsLen probe then throw .layoutMismatch
      let jpInsns ← compileCode pl jpRegMap jpMap fall pcJp jpBody
      return bodyInsns ++ jpInsns
  | .jpLoop jpId params initArgs loopBody => do
    let loopLive := removeVars (manyParamIds params)
      (liveManyVars ((jpId, params) :: jpMapToParams jpMap) loopBody)
    let capturedMap := regMap.filter (fun p => loopLive.contains p.1)
    let used := capturedMap.map Prod.snd ++ jpMapProtectedRegs jpMap
    let mIds := manyParamIds params
    let inits := selectManyArgs params initArgs
    let some paramRegs := allocLocs pl jpMap (mIds.zip (inits.map (argLoc regMap))) used
      | throw .outOfRegisters
    if paramRegs.length != mIds.length then throw .arityMismatch
    let initInsns ← emitArgMoves regMap paramRegs inits
    let pcHeader := pc + slotsLen initInsns
    let cjp : CompiledJp :=
      { jpId, targetPc := pcHeader, params, paramRegs, capturedMap }
    let loopRegMap := mIds.zip paramRegs ++ capturedMap
    let bodyInsns ← compileCode pl loopRegMap (cjp :: jpMap) (fallUnder jpId fall) pcHeader loopBody
    return initInsns ++ bodyInsns
  | .jmp jpId args => do
    let some cjp := jpMap.find? (fun j => j.jpId == jpId) | throw (.unknownJoinPoint jpId)
    if args.length != cjp.params.length then throw .arityMismatch
    let moveInsns ← emitArgMoves regMap cjp.paramRegs (selectManyArgs cjp.params args)
    if fall == some jpId then return moveInsns
    let pcJa := pc + slotsLen moveInsns
    let off ← checkedInt16Off ((cjp.targetPc : Int) - ((pcJa : Int) + 1))
    return moveInsns ++ [.ja off]
  | .ifCond cond lhs rhs thenBranch elseBranch => do
    let (pre, cond, rL, src) ← emitCond regMap cond lhs rhs
    let pcElse := pc + slotsLen pre + 1
    let elseInsns ← compileCode pl regMap jpMap none pcElse elseBranch
    let off ← checkedInt16Off (slotsLen elseInsns : Int)
    let pcThen := pcElse + slotsLen elseInsns
    let thenInsns ← compileCode pl regMap jpMap fall pcThen thenBranch
    return pre ++ [jccInsn cond rL off src] ++ elseInsns ++ thenInsns
  | .casesTag scrut arms defaultArm => do
    let (sInsns, rS) ← argReg 8 regMap scrut
    let pc0 := pc + slotsLen sInsns
    let defInsns ← compileCode pl regMap jpMap none (pc0 + casesHeaderSlots arms) defaultArm
    let armsInsns ← compileCasesArms pl regMap jpMap rS pc0 defInsns arms
    return sInsns ++ armsInsns
  | .abortWith errCode _ =>
    return emitLoadU64 0 errCode ++ [.exit]
  | .ret retVal _ => do
    let rInsns ← emitLoadArg 0 regMap retVal
    return rInsns ++ [.exit]
termination_by structural c => c

def compileCasesArms (pl : AllocPlan) (regMap : RegMap) (jpMap : JpMap) (rS : Reg) (pc : Nat)
    (defInsns : List Insn) : List (UInt64 × LcnfCode) → Except CompileError (List Insn)
  | [] => pure defInsns
  | (tagVal, armCode) :: rest => do
    let pcAfterJcc := pc + casesArmHeaderSlots tagVal
    let restInsns ← compileCasesArms pl regMap jpMap rS pcAfterJcc defInsns rest
    let off ← checkedInt16Off (slotsLen restInsns : Int)
    let pcArm := pcAfterJcc + slotsLen restInsns
    let armInsns ← compileCode pl regMap jpMap none pcArm armCode
    return emitCasesArmBranch rS tagVal off ++ restInsns ++ armInsns
termination_by structural arms => arms
end

/-! ### 5. The allocation plan -/

/-- The value of `x` ends up at `t`. A few destinations are enough. -/
def Affine.add (A : Affine) (x : Nat) (t : List (Option Nat)) : Affine :=
  if t.isEmpty then A else A.insert x ((t ++ A.getD x []).take 4)

/-- The variables passed as `.many` parameters end up there. -/
def argFlows (params : List LcnfParam) (args : List LcnfArg) (A : Affine) : Affine :=
  ((manyParamIds params).zip (selectManyArgs params args)).foldl (init := A) fun A q =>
    match q with
    | (p, .var x) => A.add x [some p]
    | _ => A

/-- `a`, the left operand of `y`, ends up where `y` does. -/
def Affine.inherit (A : Affine) (y : Nat) : LcnfArg → Affine
  | .var x => A.add x (A.getD y [])
  | _ => A

mutual
/-- Where values end up: as join-point parameters or as the return value, directly or through
    operations that can be done in place. -/
def affinity (jps : List (Nat × List LcnfParam)) : LcnfCode → Affine → Affine
  | .letVal p rhs body, A =>
    let A := affinity jps body A
    match p.qty, rhs with
    | .many, .primOp _ a _ => A.inherit p.id a
    | .many, .endian _ a => A.inherit p.id a
    | .many, .arg a => A.inherit p.id a
    | _, _ => A
  | .letMemLoad _ _ _ _ _ _ body, A => affinity jps body A
  | .letMemStore _ _ _ _ _ _ body, A => affinity jps body A
  | .assertGuard _ _ _ _ _ body, A => affinity jps body A
  | .jpDecl j ps jpBody body, A => affinity ((j, ps) :: jps) body (affinity jps jpBody A)
  | .jpLoop j ps args body, A => argFlows ps args (affinity ((j, ps) :: jps) body A)
  | .jmp j args, A =>
    match jps.find? (fun p => p.1 == j) with
    | some (_, ps) => argFlows ps args A
    | none => A
  | .ifCond _ _ _ t e, A => affinity jps t (affinity jps e A)
  | .casesTag _ arms d, A => affinityArms jps arms (affinity jps d A)
  | .abortWith .., A => A
  | .ret (.var x) _, A => A.add x [none]
  | .ret .., A => A
termination_by structural c => c

def affinityArms (jps : List (Nat × List LcnfParam)) :
    List (UInt64 × LcnfCode) → Affine → Affine
  | [], A => A
  | (_, a) :: rest, A => affinity jps a (affinityArms jps rest A)
termination_by structural arms => arms
end

/-- Costs of keeping variables in the frame, in instructions. -/
abbrev Weights := Std.TreeMap Nat Nat

def Weights.add (w : Nat) (ids : List Nat) (W : Weights) : Weights :=
  ids.foldl (fun W i => W.insert i (W.getD i 0 + w)) W

mutual
/-- One unit for every definition and use, eight times as much for every loop around it. -/
def weigh (jps : List (Nat × List LcnfParam)) (w : Nat) : LcnfCode → Weights → Weights
  | .letVal p rhs body, W =>
    weigh jps w body (if p.qty == .many then W.add w (p.id :: rhsVars rhs) else W)
  | .letMemLoad v _ _ a _ _ body, W => weigh jps w body (W.add w (v.id :: argVars a))
  | .letMemStore _ _ a _ v _ body, W => weigh jps w body (W.add w (argVars a ++ argVars v))
  | .assertGuard _ l r _ _ body, W => weigh jps w body (W.add w (argVars l ++ argVars r))
  | .jpDecl j ps jpBody body, W => weigh ((j, ps) :: jps) w body (weigh jps w jpBody W)
  | .jpLoop j ps args body, W =>
    weigh ((j, ps) :: jps) (8 * w) body
      (W.add w (manyParamIds ps ++ argsVars (selectManyArgs ps args)))
  | .jmp j args, W =>
    match jps.find? (fun p => p.1 == j) with
    | some (_, ps) => W.add w (manyParamIds ps ++ argsVars (selectManyArgs ps args))
    | none => W
  | .ifCond _ l r t e, W => weigh jps w e (weigh jps w t (W.add w (argVars l ++ argVars r)))
  | .casesTag s arms d, W => weigh jps w d (weighArms jps w arms (W.add w (argVars s)))
  | .abortWith .., W => W
  | .ret v _, W => W.add w (argVars v)
termination_by structural c => c

def weighArms (jps : List (Nat × List LcnfParam)) (w : Nat) :
    List (UInt64 × LcnfCode) → Weights → Weights
  | [], W => W
  | (_, a) :: rest, W => weighArms jps w rest (weigh jps w a W)
termination_by structural arms => arms
end

/-- Variables looked for, and those found so far, the last one first. -/
abbrev Search := List Nat × List Nat

def Search.see (q : Search) (ids : List Nat) : Search :=
  ids.foldl (fun q i => if q.1.contains i then (q.1.erase i, i :: q.2) else q) q

mutual
/-- Search code for uses, in the order of execution, until every variable is found. -/
def findUses (jps : List (Nat × List LcnfParam)) : LcnfCode → Search → Search
  | .letVal p rhs body, q =>
    if q.1.isEmpty then q else findUses jps body (if p.qty == .many then q.see (rhsVars rhs) else q)
  | .letMemLoad _ _ _ a _ _ body, q =>
    if q.1.isEmpty then q else findUses jps body (q.see (argVars a))
  | .letMemStore _ _ a _ v _ body, q =>
    if q.1.isEmpty then q else findUses jps body (q.see (argVars a ++ argVars v))
  | .assertGuard _ l r _ _ body, q =>
    if q.1.isEmpty then q else findUses jps body (q.see (argVars l ++ argVars r))
  | .jpDecl j ps jpBody body, q => findUses jps jpBody (findUses ((j, ps) :: jps) body q)
  | .jpLoop j ps args body, q =>
    findUses ((j, ps) :: jps) body (q.see (argsVars (selectManyArgs ps args)))
  | .jmp j args, q =>
    match jps.find? (fun p => p.1 == j) with
    | some (_, ps) => q.see (argsVars (selectManyArgs ps args))
    | none => q
  | .ifCond _ l r t e, q => findUses jps t (findUses jps e (q.see (argVars l ++ argVars r)))
  | .casesTag s arms d, q => findUsesArms jps arms (findUses jps d (q.see (argVars s)))
  | .abortWith .., q => q
  | .ret v _, q => q.see (argVars v)
termination_by structural c => c

def findUsesArms (jps : List (Nat × List LcnfParam)) : List (UInt64 × LcnfCode) → Search → Search
  | [], q => q
  | (_, a) :: rest, q => findUsesArms jps rest (findUses jps a q)
termination_by structural arms => arms
end

/-- The variables of `alive` that `c` uses, the next one first. -/
def nextUses (jps : List (Nat × List LcnfParam)) (alive : List Nat) (c : LcnfCode) : List Nat :=
  (findUses jps c (alive, [])).2.reverse

/-- The variables of `alive` that stay in registers, and the spilled ones: while more than eight are
    left the cheapest goes, and among equals the one whose next use (its place in `uses`) is
    farthest. -/
def relieve (W : Weights) (uses : List Nat) : Nat → List Nat → Std.TreeSet Nat →
    List Nat × Std.TreeSet Nat
  | 0, alive, S => (alive, S)
  | fuel + 1, alive, S =>
    if alive.length ≤ allocRegs.length then (alive, S)
    else
      let cost (x : Nat) : Nat × Nat := (W.getD x 0, uses.length - uses.idxOf x)
      let less (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
      match alive with
      | [] => (alive, S)
      | x :: xs =>
        let v := xs.foldl (fun m y => if less (cost y) (cost m) then y else m) x
        relieve W uses fuel (alive.erase v) (S.insert v)

/-- The variables in registers after `x` is bound. The dead ones are only looked for when there are
    more than eight. -/
def bindAlive (W : Weights) (live : List Nat → List Nat) (held alive : List Nat) (x : Nat)
    (S : Std.TreeSet Nat) : List Nat × Std.TreeSet Nat :=
  let alive := x :: alive.erase x
  if alive.length ≤ allocRegs.length then (alive, S)
  else
    let live := live alive
    let alive := alive.filter fun y => y == x || held.contains y || live.contains y
    relieve W live alive.length alive S

mutual
/-- The variables to keep in the frame. The walk follows `compileCode`: `alive` are the variables
    in registers, `held` those captured by the join points in scope. -/
def chooseSpills (W : Weights) (jps : List (Nat × List LcnfParam)) (held alive : List Nat) :
    LcnfCode → Std.TreeSet Nat → Std.TreeSet Nat
  | .letVal p _ body, S =>
    if p.qty == .many then
      let (alive, S) := bindAlive W (nextUses jps · body) held alive p.id S
      chooseSpills W jps held alive body S
    else chooseSpills W jps held alive body S
  | .letMemLoad p _ _ _ _ _ body, S =>
    let (alive, S) := bindAlive W (nextUses jps · body) held alive p.id S
    chooseSpills W jps held alive body S
  | .letMemStore _ _ _ _ _ _ body, S => chooseSpills W jps held alive body S
  | .assertGuard _ _ _ _ _ body, S => chooseSpills W jps held alive body S
  | .jpDecl j ps jpBody body, S =>
    let live := nextUses jps alive jpBody
    let ids := manyParamIds ps
    let captured := alive.filter fun x => !ids.contains x && live.contains x
    let inJp := ids ++ alive.filter fun x => !ids.contains x && (live.contains x || held.contains x)
    let (inJp, S) := relieve W live inJp.length inJp S
    let S := chooseSpills W jps held inJp jpBody S
    let alive := alive.filter fun x => !S.contains x
    chooseSpills W ((j, ps) :: jps) (captured ++ held) alive body S
  | .jpLoop j ps _ body, S =>
    let live := nextUses ((j, ps) :: jps) (manyParamIds ps ++ alive) body
    let ids := manyParamIds ps
    let captured := alive.filter fun x => !ids.contains x && live.contains x
    let inJp := ids ++ alive.filter fun x => !ids.contains x && (live.contains x || held.contains x)
    let (inJp, S) := relieve W live inJp.length inJp S
    chooseSpills W ((j, ps) :: jps) (captured ++ held) inJp body S
  | .jmp .., S => S
  | .ifCond _ _ _ t e, S => chooseSpills W jps held alive e (chooseSpills W jps held alive t S)
  | .casesTag _ arms d, S =>
    chooseSpills W jps held alive d (chooseSpillsArms W jps held alive arms S)
  | .abortWith .., S => S
  | .ret .., S => S
termination_by structural c => c

def chooseSpillsArms (W : Weights) (jps : List (Nat × List LcnfParam)) (held alive : List Nat) :
    List (UInt64 × LcnfCode) → Std.TreeSet Nat → Std.TreeSet Nat
  | [], S => S
  | (_, a) :: rest, S => chooseSpillsArms W jps held alive rest (chooseSpills W jps held alive a S)
termination_by structural arms => arms
end

/-! ### 6. Functions -/

/-- The parameters at entry: those that live in the frame are stored there first. -/
def placeParams (pl : AllocPlan) (ids : List Nat) : Except CompileError (RegMap × List Insn) := do
  let entry := initParamRegMapAux 1 ids
  let moved := ids.filter pl.spills.contains
  let some locs := allocLocs pl [] (moved.map (·, [])) (entry.map Prod.snd) | throw .outOfRegisters
  let insns ← emitArgMoves entry locs (moved.map .var)
  return (moved.zip locs ++ entry.filter (fun p => !moved.contains p.1), insns)

/-- Compile `f` with the plan `pl`. The function has at most six `.many` parameters (the calling
    convention passes them in `r1..r6`), and the code at most 32767 slots. -/
def compileWith (pl : AllocPlan) (f : LcnfFun) : Except CompileError (List Insn) := do
  if !checkQttLinearFun f then throw .failedQttLinearCheck
  let mIds := manyParamIds f.params
  if mIds.length > 6 then throw .tooManyParams
  let (regMap, entryInsns) ← placeParams pl mIds
  let insns ← compileCode pl regMap [] none (slotsLen entryInsns) f.body
  if slotsLen (entryInsns ++ insns) > 32767 then throw .programTooLarge
  return entryInsns ++ insns

/-- The number of frame words that instructions reach. -/
def frameUse (code : List Insn) : Nat :=
  let words (r : Reg) (off : Int16) : Nat := if r == 10 then (-off.toInt).toNat / 8 else 0
  code.foldl (fun n i => max n (match i with
    | .ldx _ _ r off => words r off
    | .stx _ r _ off => words r off
    | .stImm _ r off _ => words r off
    | _ => 0)) 0

/-- Plan and compile. The first attempt keeps every variable in a register. When that fails, the
    cheapest variables go to the frame, and the frame is made as small as the result allows. The plan is
    computed from the function without its `.zero` parts, which therefore cannot change the code. -/
def compileAlloc (f : LcnfFun) : Except CompileError (AllocPlan × List Insn) :=
  let g := eraseZeroQtyFun f
  let inRegs : AllocPlan := { frame := 0, affine := affinity [] g.body ∅ }
  match compileWith inRegs f with
  | .ok code => .ok (inRegs, code)
  | .error .outOfRegisters =>
    let ids := manyParamIds g.params
    let W := weigh [] 1 g.body (Weights.add 1 ids ∅)
    let full : AllocPlan :=
      { inRegs with frame := 512, spills := chooseSpills W [] [] ids g.body ∅ }
    match compileWith full f with
    | .error e => .error e
    | .ok code =>
      let tight := { full with frame := min 512 (frameUse code) }
      match compileWith tight f with
      | .ok code' => .ok (tight, code')
      | .error _ => .ok (full, code)
  | .error e => .error e

/-- The compiler from an LCNF function to an sBPF v3 program. -/
def compileLcnfToSbpf (f : LcnfFun) : Except CompileError VerifiedProgram :=
  (compileAlloc f).map fun r => buildVerifiedProgram r.2

/-- The number of words at the top of the first stack frame that the compiled `f` keeps for itself:
    `0` when its variables fit in registers. -/
def frameWords (f : LcnfFun) : Nat :=
  match compileAlloc f with
  | .ok r => r.1.frame
  | .error _ => 0

end Trjitt.Lcnf
