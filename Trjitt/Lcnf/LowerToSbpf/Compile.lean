import Trjitt.Lcnf.LinearCheck
import Trjitt.Lcnf.ParallelMoves

/-!
# The LCNF to sBPF v3 compiler

`compileLcnfToSbpf` checks a function with `checkQttLinearFun`, places its `.many` parameters
in `r1..r6`, compiles the body with `compileCode` and packs the instructions into a
`VerifiedProgram` with `buildVerifiedProgram`. Variables of quantity `.many` live in `r0..r6`;
`r7..r9` are scratch for parallel moves and literals; `r10` is not written. Binders of quantity
`.zero` and the linear memory token (`.one`) produce no instructions and use no register.
-/

namespace Trjitt.Lcnf

open Trjitt.Sbpf
open Trjitt.Lcnf.ParallelMoves

/-! ### 1. Compile Errors, Register Maps & Join-Point Descriptors -/

/-- Why `compileLcnfToSbpf` returned no program. `layoutMismatch`: the two compiles of a join
    point's body (`compileCode`, `.jpDecl`) gave different lengths. -/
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

/-- Association list mapping live `.many` LCNF variable IDs to physical sBPF registers `0..6`. -/
abbrev RegMap := List (Nat × Reg)

/-- Look up the physical register holding variable `id`. -/
def regMapLookup (m : RegMap) (id : Nat) : Option Reg :=
  (m.find? (fun p => p.1 == id)).map Prod.snd

/-- Compiled lexical join-point / loop descriptor. -/
structure CompiledJp where
  jpId        : Nat
  targetPc    : Nat
  params      : List LcnfParam
  paramRegs   : List Reg
  capturedMap : RegMap
  deriving Repr, DecidableEq, Inhabited

abbrev JpMap := List CompiledJp

/-- Registers currently holding lexically captured variables of enclosing join points. -/
def jpMapProtectedRegs (jpMap : JpMap) : List Reg :=
  jpMap.foldr (fun jp acc => jp.capturedMap.map Prod.snd ++ acc) []

/-- Candidate user-allocatable sBPF registers (`r0..r6`). -/
def userRegs : List Reg := [0, 1, 2, 3, 4, 5, 6]

/-- Allocate the first register in `r0..r6` not present in `used`. -/
def allocFreeReg (used : List Reg) : Option Reg :=
  userRegs.find? (fun r => !(used.contains r))

/-- Allocate `k` pairwise distinct registers in `r0..r6` disjoint from `used`. -/
def allocFreeRegs : Nat → List Reg → Option (List Reg)
  | 0, _ => some []
  | k + 1, used => do
    let r ← allocFreeReg used
    let rs ← allocFreeRegs k (r :: used)
    return r :: rs

/-- Initial register map for top-level `.many` function parameters, placed in `r1, r2, ...`
    matching the Solana sBPF calling convention (`r1` = first argument / input pointer). -/
def initParamRegMapAux (nextReg : Nat) : List Nat → RegMap
  | []         => []
  | id :: rest => (id, UInt8.ofNat nextReg) :: initParamRegMapAux (nextReg + 1) rest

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

/-! ### 3. Pure Instruction Emitters & Parallel Move Scheduler Bridge -/

/-- Load a 64-bit constant into `dst` in 1 instruction (1-slot `alu64Imm .mov` if it fits in
    signed `Int32`, otherwise 2-slot `lddw`). -/
def emitLoadU64 (dst : Reg) (v : UInt64) : List Insn :=
  let imm32 := Int32.ofUInt32 v.toUInt32
  if sext32To64 imm32 == v then
    [.alu64Imm .mov dst imm32]
  else
    [.lddw dst v]

/-- Load an atomic `.many` `LcnfArg` into `dst` (emitting `[]` when already in `dst`). -/
def emitLoadArg (dst : Reg) (regMap : RegMap) : LcnfArg → Except CompileError (List Insn)
  | .var id =>
    match regMapLookup regMap id with
    | none   => throw (.unboundVar id)
    | some r =>
      if r == dst then return []
      else return [.alu64Reg .mov dst r]
  | .litU64 v => return emitLoadU64 dst v
  | .erased   => throw .illTyped

/-- Translate one `ParallelMoves.MoveOp` into an sBPF `alu64Reg .mov` instruction. -/
def moveOpToSbpf : MoveOp → Insn
  | .mov d s => .alu64Reg .mov (UInt8.ofNat d) (UInt8.ofNat s)

/-- Post-fix operations run after cycle-breaking `emitParallelMoves` to materialize
    duplicated register arguments and 64-bit literals. -/
inductive PostFixOp where
  | copyFrom (primaryDst : Reg)
  | loadImm  (v : UInt64)
  deriving Repr, DecidableEq, Inhabited

/-- Partition `(dstReg, arg)` pairs into:
    - `prim`: first-occurrence register-to-register moves `(dst, srcNat)` (pairwise distinct sources!),
    - `pf`: duplicate-source copies and immediate loads executed after `emitParallelMoves`. -/
def planArgMoves (regMap : RegMap) :
    List (Reg × LcnfArg) → List (Nat × Reg) →
    Except CompileError (List (Reg × Nat) × List (Reg × PostFixOp))
  | [], _ => .ok ([], [])
  | (dst, arg) :: rest, seenSrc => do
    match arg with
    | .var id =>
      match regMapLookup regMap id with
      | none => throw (.unboundVar id)
      | some srcReg =>
        match seenSrc.find? (fun p => p.1 == srcReg.toNat) with
        | some (_, primaryDst) =>
          let (prim, pf) ← planArgMoves regMap rest seenSrc
          return (prim, (dst, .copyFrom primaryDst) :: pf)
        | none =>
          let (prim, pf) ← planArgMoves regMap rest ((srcReg.toNat, dst) :: seenSrc)
          return ((dst, srcReg.toNat) :: prim, pf)
    | .litU64 v =>
      let (prim, pf) ← planArgMoves regMap rest seenSrc
      return (prim, (dst, .loadImm v) :: pf)
    | .erased => throw .illTyped

/-- Build the fixed-point-padded length-7 source array for `emitParallelMoves 0 7`.
    Registers not targeted by `prim` map to themselves (`fullSrc[i] = i`), keeping all
    lexically captured outer registers 100% preserved! -/
def buildFullSrc (prim : List (Reg × Nat)) : Array Nat :=
  let f (j : Nat) : Nat :=
    match prim.find? (fun p => p.1.toNat == j) with
    | some (_, s) => s
    | none        => j
  #[f 0, f 1, f 2, f 3, f 4, f 5, f 6]

/-- Emit post-fix duplicate copies and 64-bit immediates. -/
def emitPostFix : List (Reg × PostFixOp) → List Insn
  | [] => []
  | (dst, .copyFrom src) :: rest => .alu64Reg .mov dst src :: emitPostFix rest
  | (dst, .loadImm v)    :: rest => emitLoadU64 dst v ++ emitPostFix rest

/-- Emit verified cycle-breaking parallel register assignments `manyArgs ↦ dstRegs`
    using `Trjitt.Lcnf.ParallelMoves.emitParallelMoves 0 7` (temp slots `r7..r9`, never `r10`). -/
def emitArgParallelMoves (regMap : RegMap) (dstRegs : List Reg) (manyArgs : List LcnfArg) :
    Except CompileError (List Insn) := do
  if dstRegs.length != manyArgs.length then throw .arityMismatch
  let (prim, pf) ← planArgMoves regMap (dstRegs.zip manyArgs) []
  let fullSrc := buildFullSrc prim
  let (pmOps, _) := emitParallelMoves 0 7 fullSrc
  return pmOps.toList.map moveOpToSbpf ++ emitPostFix pf

/-- Check whether `primOp op lhs (.litU64 rv)` lowers directly to a 1-slot sBPF v3
    `alu64Imm` instruction (`add`/`sub`/`mul`/`and`/`or`/`xor`/`lsh`/`rsh`/`arsh`),
    avoiding `r8`/`r9` scratch materialization and trailing register copies.
    Division/modulo ops stay on the register path so runtime divide-by-zero traps cleanly
    without tripping static `divByZeroImm`, and shifts require `rv < 64` for static
    `shiftOverflowImm` validity. -/
def alu64Imm? (op : LcnfPrimOp) (rv : UInt64) : Option (AluOp × Int32) :=
  let imm32 := Int32.ofUInt32 rv.toUInt32
  if sext32To64 imm32 == rv then
    match op with
    | .add64  => some (.add, imm32)
    | .sub64  => some (.sub, imm32)
    | .mul64  => some (.mul, imm32)
    | .and64  => some (.and, imm32)
    | .or64   => some (.or, imm32)
    | .xor64  => some (.xor, imm32)
    | .shl64  => if rv < 64 then some (.lsh, imm32) else none
    | .shr64  => if rv < 64 then some (.rsh, imm32) else none
    | .arsh64 => if rv < 64 then some (.arsh, imm32) else none
    | _       => none
  else
    none

/-- The register holding an atomic `.many` argument and the instructions that put it there:
    a variable is read in its register (no instruction); a literal is loaded into `scratch`. -/
def argReg (scratch : Reg) (regMap : RegMap) : LcnfArg → Except CompileError (List Insn × Reg)
  | .var id =>
    match regMapLookup regMap id with
    | none   => throw (.unboundVar id)
    | some r => return ([], r)
  | .litU64 v => return (emitLoadU64 scratch v, scratch)
  | .erased   => throw .illTyped

/-- Width of a register-register ALU instruction. -/
inductive AluWidth where
  | w64
  | w32
  deriving Repr, DecidableEq, Inhabited

/-- The instruction `d := d op s` of width `w`. -/
def AluWidth.insn : AluWidth → AluOp → Reg → Reg → Insn
  | .w64, op, d, s => .alu64Reg op d s
  | .w32, op, d, s => .alu32Reg op d s

/-- What `AluWidth.insn w op` computes from its two operands in sBPF v3 (`none`: the
    instruction faults). -/
def AluWidth.eval : AluWidth → AluOp → UInt64 → UInt64 → Option UInt64
  | .w64, op, a, b => evalAlu64 .v3 op false a b
  | .w32, op, a, b => evalAlu32 .v3 op false a b

/-- The ALU instruction of a 64-bit or 32-bit arithmetic primitive. -/
def primOpAlu? (op : LcnfPrimOp) : Option (AluWidth × AluOp) :=
  match primOpToAlu64? op with
  | some aop => some (.w64, aop)
  | none => (primOpToAlu32? op).map fun aop => (.w32, aop)

/-- ALU operations whose result does not depend on the order of the operands. -/
def aluCommutes : AluOp → Bool
  | .add | .mul | .and | .or | .xor => true
  | _ => false

/-- `dst := lhs op rhs` with register operands. `rhs` is read in its register (a literal is
    loaded into `r9`). When that register is not `dst`, `lhs` is moved into `dst` (no instruction
    when it is there) and `op dst rhs` follows. When `rhs` lives in `dst` and `op` commutes, the
    code is `op dst lhs` (a literal `lhs` is loaded into `r8`); otherwise `lhs` is loaded into
    `r8`, `op r8 dst` and `mov dst r8`. -/
def emitAluOp (regMap : RegMap) (dst : Reg) (w : AluWidth) (aop : AluOp) (lhs rhs : LcnfArg) :
    Except CompileError (List Insn) := do
  let (rPre, rS) ← argReg 9 regMap rhs
  if rS != dst then
    let lInsns ← emitLoadArg dst regMap lhs
    return rPre ++ lInsns ++ [w.insn aop dst rS]
  else if aluCommutes aop then
    let (lPre, rL) ← argReg 8 regMap lhs
    return lPre ++ [w.insn aop dst rL]
  else
    let lInsns ← emitLoadArg 8 regMap lhs
    return lInsns ++ [w.insn aop 8 dst, .alu64Reg .mov dst 8]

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

/-- A literal that a compare can take as its immediate: one whose low 32 bits sign-extend to
    the whole value. -/
def cmpImm? : LcnfArg → Option Int32
  | .litU64 v =>
    let imm32 := Int32.ofUInt32 v.toUInt32
    if sext32To64 imm32 == v then some imm32 else none
  | _ => none

/-- Operands of a 64-bit compare: the left operand in a register (a literal is loaded into
    `r8`); the right operand as an immediate (`cmpImm?`) or in a register (another literal is
    loaded into `r9`). Variables are compared in the registers that hold them. -/
def emitCmpOperands (regMap : RegMap) (lhs rhs : LcnfArg) :
    Except CompileError (List Insn × Reg × CmpSrc) := do
  let (lPre, rL) ← argReg 8 regMap lhs
  match cmpImm? rhs with
  | some i => return (lPre, rL, .imm i)
  | none =>
    let (rPre, rR) ← argReg 9 regMap rhs
    return (lPre ++ rPre, rL, .reg rR)

theorem slotsLen_jccInsn (cond : JmpCond) (rL : Reg) (off : Int16) (src : CmpSrc) :
    slotsLen [jccInsn cond rL off src] = 1 := by
  cases src <;> rfl

/-- `dst := lhs op rhs` for a binary primitive with register operands: `emitAluOp` for
    arithmetic; for a comparison, the conditional jump on the operands followed by
    `mov dst, 0; ja +1; mov dst, 1`. The jump reads the operands before `dst` is written, so
    `dst` may be the register of either operand. -/
def emitPrimOpReg (regMap : RegMap) (dst : Reg) (op : LcnfPrimOp) (lhs rhs : LcnfArg) :
    Except CompileError (List Insn) := do
  match primOpAlu? op with
  | some (w, aop) => emitAluOp regMap dst w aop lhs rhs
  | none =>
    match primOpToCmp? op with
    | some cond =>
      let (pre, rL, src) ← emitCmpOperands regMap lhs rhs
      return pre ++ [jccInsn cond rL 2 src, .alu64Imm .mov dst 0, .ja 1, .alu64Imm .mov dst 1]
    | none => throw .illTyped

/-- Emit a `.many`-quantity `LcnfLetRhs` into destination register `dst < 7`.
    Emits direct `alu64Imm` when `rhs` is a signed `Int32`-fitting immediate for supported
    64-bit ALU ops, and direct in-place `.endian k dst`, avoiding `r8`/`r9` scratch dances. -/
def emitManyRhs (regMap : RegMap) (dst : Reg) : LcnfLetRhs → Except CompileError (List Insn)
  | .arg a => emitLoadArg dst regMap a
  | .primOp op lhs rhs =>
    match rhs with
    | .litU64 rv =>
      match alu64Imm? op rv with
      | some (aop, imm32) => do
        let lInsns ← emitLoadArg dst regMap lhs
        return lInsns ++ [.alu64Imm aop dst imm32]
      | none => emitPrimOpReg regMap dst op lhs rhs
    | _ => emitPrimOpReg regMap dst op lhs rhs
  | .endian k a => do
    let aInsns ← emitLoadArg dst regMap a
    return aInsns ++ [.endian k dst]
  | .erasedProof => throw .illTyped

/-! ### 4. Erasure-Invariant `.many` Liveness & Single-Pass `compileCode` -/

/-- Number of 8-byte slots occupied by one `casesTag` arm header (`1` for signed `Int32`
    immediate `jcc64Imm`, `3` for 64-bit `lddw r9, tag` + `jcc64Reg`). -/
def casesArmHeaderSlots (tagVal : UInt64) : Nat :=
  let imm32 := Int32.ofUInt32 tagVal.toUInt32
  if sext32To64 imm32 == tagVal then 1 else 3

/-- Emit a `casesTag` arm equality branch `if r8 == tagVal goto +off`:
    1-slot `jcc64Imm .eq 8 off imm32` when `tagVal` fits signed `Int32`,
    otherwise `lddw r9, tagVal` + `jcc64Reg .eq 8 9 off`. -/
def emitCasesArmBranch (tagVal : UInt64) (off : Int16) : List Insn :=
  let imm32 := Int32.ofUInt32 tagVal.toUInt32
  if sext32To64 imm32 == tagVal then
    [.jcc64Imm .eq 8 off imm32]
  else
    [.lddw 9 tagVal, .jcc64Reg .eq 8 9 off]

theorem slotsLen_emitCasesArmBranch (tagVal : UInt64) (off : Int16) :
    slotsLen (emitCasesArmBranch tagVal off) = casesArmHeaderSlots tagVal := by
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

mutual
/-- The compiler from LCNF code to sBPF instructions, placed at slot `pc`.

    `.zero` binders and the `.one` memory token produce no instruction and use no register;
    `.many` variables live in `r0..r6` (`regMap`). `fall = some j` says that the code is
    directly followed by the code of the join point `j`: a `jmp j` in that position is only
    its parameter moves.

    A join point `jpDecl j params jpBody body` whose `body` declares no join point is laid out
    as `body` followed by `jpBody`, with `body` compiled under `fall = some j`; its length,
    which the join point's address depends on, comes from a first compile of `body` with any
    address (the two compiles differ only in jump offsets, and `layoutMismatch` is returned if
    their lengths differ). Other join points are laid out as `ja` over `jpBody`, `jpBody`,
    `body`. A loop `jpLoop` is its parameter moves followed by the loop body, which a `jmp`
    reaches by a backward jump. -/
def compileCode (regMap : RegMap) (jpMap : JpMap) (fall : Option Nat) (pc : Nat) :
    LcnfCode → Except CompileError (List Insn)
  | .letVal param rhs body =>
    match param.qty with
    | .zero | .one =>
      compileCode regMap jpMap fall pc body
    | .many => do
      let live := liveManyVars (jpMapToParams jpMap) body
      let pruned := regMap.filter (fun p => p.1 != param.id && live.contains p.1)
      let used := pruned.map Prod.snd ++ jpMapProtectedRegs jpMap
      let some dst := allocFreeReg used | throw .outOfRegisters
      let rhsInsns ← emitManyRhs regMap dst rhs
      let bodyInsns ← compileCode ((param.id, dst) :: pruned) jpMap fall (pc + slotsLen rhsInsns) body
      return rhsInsns ++ bodyInsns
  | .letMemLoad valParam tokOut w addr off _ body => do
    if valParam.qty != .many || tokOut.qty != .one then throw .illTyped
    let live := liveManyVars (jpMapToParams jpMap) body
    let pruned := regMap.filter (fun p => p.1 != valParam.id && live.contains p.1)
    let used := pruned.map Prod.snd ++ jpMapProtectedRegs jpMap
    let some dst := allocFreeReg used | throw .outOfRegisters
    let loadInsns ←
      match addr with
      | .var aId =>
        match regMapLookup regMap aId with
        | none      => throw (.unboundVar aId)
        | some rAdd => pure [.ldx w dst rAdd off]
      | .litU64 v => pure (emitLoadU64 8 v ++ [.ldx w dst 8 off])
      | .erased   => throw .illTyped
    let bodyInsns ← compileCode ((valParam.id, dst) :: pruned) jpMap fall (pc + slotsLen loadInsns) body
    return loadInsns ++ bodyInsns
  | .letMemStore tokOut w addr off val _ body => do
    if tokOut.qty != .one then throw .illTyped
    let (addrPre, rAddr) ←
      match addr with
      | .var aId =>
        match regMapLookup regMap aId with
        | none    => throw (.unboundVar aId)
        | some rA => pure ([], rA)
      | .litU64 v => pure (emitLoadU64 8 v, (8 : Reg))
      | .erased   => throw .illTyped
    let (valPre, rVal) ←
      match val with
      | .var vId =>
        match regMapLookup regMap vId with
        | none    => throw (.unboundVar vId)
        | some rV => pure ([], rV)
      | .litU64 v => pure (emitLoadU64 9 v, (9 : Reg))
      | .erased   => throw .illTyped
    let storeInsns := addrPre ++ valPre ++ [.stx w rAddr rVal off]
    let bodyInsns ← compileCode regMap jpMap fall (pc + slotsLen storeInsns) body
    return storeInsns ++ bodyInsns
  | .assertGuard cond lhs rhs errCode _ body => do
    let (pre, rL, src) ← emitCmpOperands regMap lhs rhs
    let abortSeq := emitLoadU64 0 errCode ++ [.exit]
    let off ← checkedInt16Off (slotsLen abortSeq : Int)
    let prefixInsns := pre ++ [jccInsn cond rL off src] ++ abortSeq
    let bodyInsns ← compileCode regMap jpMap fall (pc + slotsLen prefixInsns) body
    return prefixInsns ++ bodyInsns
  | .jpDecl jpId params jpBody body => do
    let jpLive := removeVars (manyParamIds params) (liveManyVars (jpMapToParams jpMap) jpBody)
    let capturedMap := regMap.filter (fun p => jpLive.contains p.1)
    let used := capturedMap.map Prod.snd ++ jpMapProtectedRegs jpMap
    let mIds := manyParamIds params
    let some paramRegs := allocFreeRegs mIds.length used | throw .outOfRegisters
    let jpRegMap := mIds.zip paramRegs ++ capturedMap
    if hasJoin body then
      let pcJp := pc + 1
      let jpInsns ← compileCode jpRegMap jpMap none pcJp jpBody
      let offOver ← checkedInt16Off (slotsLen jpInsns : Int)
      let cjp : CompiledJp :=
        { jpId, targetPc := pcJp, params, paramRegs, capturedMap }
      let pcBody := pcJp + slotsLen jpInsns
      let bodyInsns ← compileCode regMap (cjp :: jpMap) (fallUnder jpId fall) pcBody body
      return [.ja offOver] ++ jpInsns ++ bodyInsns
    else
      let probe ← compileCode regMap
        ({ jpId, targetPc := pc, params, paramRegs, capturedMap } :: jpMap) (some jpId) pc body
      let pcJp := pc + slotsLen probe
      let cjp : CompiledJp :=
        { jpId, targetPc := pcJp, params, paramRegs, capturedMap }
      let bodyInsns ← compileCode regMap (cjp :: jpMap) (some jpId) pc body
      if slotsLen bodyInsns != slotsLen probe then throw .layoutMismatch
      let jpInsns ← compileCode jpRegMap jpMap fall pcJp jpBody
      return bodyInsns ++ jpInsns
  | .jpLoop jpId params initArgs loopBody => do
    let loopLive := removeVars (manyParamIds params)
      (liveManyVars ((jpId, params) :: jpMapToParams jpMap) loopBody)
    let capturedMap := regMap.filter (fun p => loopLive.contains p.1)
    let used := capturedMap.map Prod.snd ++ jpMapProtectedRegs jpMap
    let mIds := manyParamIds params
    let some paramRegs := allocFreeRegs mIds.length used | throw .outOfRegisters
    let initInsns ← emitArgParallelMoves regMap paramRegs (selectManyArgs params initArgs)
    let pcHeader := pc + slotsLen initInsns
    let cjp : CompiledJp :=
      { jpId, targetPc := pcHeader, params, paramRegs, capturedMap }
    let loopRegMap := mIds.zip paramRegs ++ capturedMap
    let bodyInsns ← compileCode loopRegMap (cjp :: jpMap) (fallUnder jpId fall) pcHeader loopBody
    return initInsns ++ bodyInsns
  | .jmp jpId args => do
    let some cjp := jpMap.find? (fun j => j.jpId == jpId) | throw (.unknownJoinPoint jpId)
    if args.length != cjp.params.length then throw .arityMismatch
    let moveInsns ← emitArgParallelMoves regMap cjp.paramRegs (selectManyArgs cjp.params args)
    if fall == some jpId then return moveInsns
    let pcJa := pc + slotsLen moveInsns
    let off ← checkedInt16Off ((cjp.targetPc : Int) - ((pcJa : Int) + 1))
    return moveInsns ++ [.ja off]
  | .ifCond cond lhs rhs thenBranch elseBranch => do
    let (pre, rL, src) ← emitCmpOperands regMap lhs rhs
    let pcElse := pc + slotsLen pre + 1
    let elseInsns ← compileCode regMap jpMap none pcElse elseBranch
    let off ← checkedInt16Off (slotsLen elseInsns : Int)
    let pcThen := pcElse + slotsLen elseInsns
    let thenInsns ← compileCode regMap jpMap fall pcThen thenBranch
    return pre ++ [jccInsn cond rL off src] ++ elseInsns ++ thenInsns
  | .casesTag scrut arms defaultArm => do
    let sInsns ← emitLoadArg 8 regMap scrut
    let pc0 := pc + slotsLen sInsns
    let defInsns ← compileCode regMap jpMap none (pc0 + casesHeaderSlots arms) defaultArm
    let armsInsns ← compileCasesArms regMap jpMap pc0 defInsns arms
    return sInsns ++ armsInsns
  | .abortWith errCode _ =>
    return emitLoadU64 0 errCode ++ [.exit]
  | .ret retVal _ => do
    let rInsns ← emitLoadArg 0 regMap retVal
    return rInsns ++ [.exit]
termination_by structural c => c

def compileCasesArms (regMap : RegMap) (jpMap : JpMap) (pc : Nat) (defInsns : List Insn) :
    List (UInt64 × LcnfCode) → Except CompileError (List Insn)
  | [] => pure defInsns
  | (tagVal, armCode) :: rest => do
    let pcAfterJcc := pc + casesArmHeaderSlots tagVal
    let restInsns ← compileCasesArms regMap jpMap pcAfterJcc defInsns rest
    let off ← checkedInt16Off (slotsLen restInsns : Int)
    let pcArm := pcAfterJcc + slotsLen restInsns
    let armInsns ← compileCode regMap jpMap none pcArm armCode
    return emitCasesArmBranch tagVal off ++ restInsns ++ armInsns
termination_by structural arms => arms
end

/-- The compiler from an LCNF function to an sBPF v3 program: it checks the function with
    `checkQttLinearFun`, places its `.many` parameters in `r1..r6` (at most six, the Solana
    calling convention), compiles the body with `compileCode`, and rejects programs of more
    than 32767 slots. -/
def compileLcnfToSbpf (f : LcnfFun) : Except CompileError VerifiedProgram := do
  if !checkQttLinearFun f then throw .failedQttLinearCheck
  let mIds := manyParamIds f.params
  if mIds.length > 6 then throw .tooManyParams
  let regMap := initParamRegMapAux 1 mIds
  let insns ← compileCode regMap [] none 0 f.body
  if slotsLen insns > 32767 then throw .programTooLarge
  return buildVerifiedProgram insns


end Trjitt.Lcnf
