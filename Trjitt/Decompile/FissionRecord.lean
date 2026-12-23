-- SPDX-License-Identifier: AGPL-3.0-or-later
import Trjitt.Decompile.FissionRetCheck

/-!
# Recording a path with the checker's own machine

`certifyFissionTape` (`FissionTapeCheck.lean`) follows a program on a tape's values and stops where a
branch, an address or a length is not decided by what the tape guards. The recorder here runs the same
`step` on a transaction whose accounts are at hand. Before each instruction it works out which
decisions the step will ask for (`wants`), looks up in the concrete accounts how they come out, and
notes each one as a guard. So the step finds it known, and the guards, with the values they and the
results are made of, are the tape.

Nothing here is trusted or proved: `record` gives a certificate like any other, and it counts for what
the checker says of it. But it is written in the checker's words, so what can be recorded passes.
-/

namespace Trjitt.Decompile.FissionCert.Record
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (Rgn)

/-! ## The accounts at hand -/

/-- Memory in pieces: a slot's bytes from some offset on. -/
structure Store where
  slots : Array ByteArray

def Store.get (S : Store) : Mem := fun a =>
  let b := S.slots.getD (a / 2 ^ 24) .empty
  let o := a % 2 ^ 24
  if h : o < b.size then b[o] else 0

/-- What a node is worth, given the ones before it. -/
def nodeVal (Ps : Array Prog) (M : Mem) (vals : Array UInt64) (n : Node) : UInt64 :=
  let at' : Atom → UInt64 := fun | .k v => v | .v i => vals.getD i 0
  match n with
  | .raw _ => 0
  | .load w a => readM M a w
  | .loadx w a d => readM M (atx a (at' d)) w
  | .un op a => op.eval (at' a)
  | .bin op a b => op.eval (at' a) (at' b)
  | .ro p w a =>
    match Ps[p]? with
    | none => 0
    | some P => readInput P.ro w (at' a - (if P.p.version = .v3 then 0 else P.roVaddr)).toNat

/-! ## The state of a recording -/

structure RecSt where
  tab : Tab := {}
  /-- The worth of the table's nodes, as far as it was asked for. -/
  vals : Array UInt64 := #[]
  facts : Facts := {}
  /-- What was noted, in order. -/
  guards : Array (Atom × Bool) := #[]

abbrev RecM := StateT RecSt (Except String)

/-- Run a computation of the checker on the recording's table. -/
def lift {α : Type} (x : TM α) : RecM α := fun s =>
  let t := s.tab
  let s := { s with tab := {} }
  match x.run t with
  | .ok (a, t) => .ok (a, { s with tab := t })
  | .error e => .error e

section
variable (Ps : Array Prog) (M : Mem)

def fill (tab : Tab) : Nat → Array UInt64 → Array UInt64
  | 0, vals => vals
  | n + 1, vals =>
    match tab.nodes[vals.size]? with
    | some x => fill tab n (vals.push (nodeVal Ps M vals x))
    | none => vals

def worth (x : Atom) : RecM UInt64 := do
  match x with
  | .k v => pure v
  | .v n =>
    let s ← get
    if n < s.vals.size then return s.vals[n]!
    let vals := fill Ps M s.tab (s.tab.nodes.size - s.vals.size) s.vals
    set { s with vals := vals }
    return vals.getD n 0

/-- Whether `x` is zero shall be known. -/
def settle (x : Atom) : RecM Bool := do
  let s ← get
  match s.facts.decide s.tab x with
  | some p => return p
  | none =>
    let p := (← worth Ps M x) != 0
    modify fun s => { s with facts := s.facts.learn s.tab x p, guards := s.guards.push (x, p) }
    return p

/-- The value of `x` shall be known. -/
def pinned (x : Atom) : RecM UInt64 := do
  let s ← get
  match s.facts.value s.tab x with
  | some v => return v
  | none =>
    let v ← worth Ps M x
    let _ ← settle Ps M (← lift (bin .eq x (.k v)))
    return v

variable (F : FEnv) (τ : XSt)

def pinReg (r : Nat) : RecM UInt64 := do
  match τ.regs.getD r none with
  | some x => pinned Ps M x
  | none => throw s!"register {r} not known at {τ.pc}"

def pinRegs (l : List Nat) : RecM Unit := l.forM fun r => do let _ ← pinReg Ps M τ r

/-- The cells of `n` bytes at a known address. -/
def cellsAt (p n : UInt64) : RecM (List Cell) := do
  if n = 0 then return []
  match Sym.readRegion F.cx p n with
  | some (r, o) =>
    match readCells F τ (.flat r o) 0 n.toNat with
    | .ok cs => return cs
    | .error e => throw e
  | none => throw s!"fault at {τ.pc}: {p}"

/-- Eight cells at a time, their values shall be known. -/
def pinCells : Nat → List Cell → RecM Unit
  | 0, _ | _, [] => pure ()
  | n + 1, cs => do
    let _ ← pinned Ps M (← lift (word F (cs.take 8)))
    pinCells n (cs.drop 8)

/-- ... of `n` bytes, which are given back. -/
def pinBytes (p n : UInt64) : RecM ByteArray := do
  let cs ← cellsAt F τ p n
  pinCells Ps M F (cs.length + 1) cs
  let rec go : Nat → List Cell → ByteArray → RecM ByteArray
    | 0, _, b | _, [], b => pure b
    | k + 1, cs, b => do
      let h := cs.take 8
      let v ← pinned Ps M (← lift (word F h))
      go k (cs.drop 8) ((List.range h.length).foldl (fun b i => b.push (byteOf v i)) b)
  go (cs.length + 1) cs .empty

/-- No byte of the cells has its high bit. -/
def asciiCells : Nat → List Cell → RecM Unit
  | 0, _ | _, [] => pure ()
  | n + 1, cs => do
    let x ← lift (word F (cs.take 8))
    if ← settle Ps M (← lift (bin .and x (.k 0x8080808080808080))) then throw "log of bytes that are no plain text"
    asciiCells n (cs.drop 8)

/-- The seeds of an address: the descriptors, what they describe, and the program. -/
def pinSeeds (sp n pp : UInt64) : RecM Unit := do
  if n > 16 then throw "seeds"
  let D ← pinBytes Ps M F τ sp (n * 16)
  for i in List.range n.toNat do
    let len := Sbpf.readU64LE D (i * 16 + 8)
    if len > 32 then throw "seed"
    let _ ← pinBytes Ps M F τ (Sbpf.readU64LE D (i * 16)) len
  let _ ← pinBytes Ps M F τ pp 32

def reg (r : Nat) : RecM Atom :=
  match τ.regs.getD r none with
  | some x => pure x
  | none => throw s!"register {r} not known at {τ.pc}"

/-- Word by word, whether the cells `a` and `b` are the same, up to the first that are not. -/
def sameCells : Nat → List Cell → List Cell → RecM Unit
  | 0, _, _ | _, [], _ => pure ()
  | n + 1, a, b => do
    let same ← if a.take 8 = b.take 8 ∧ .unk ∉ a.take 8 then pure true else do
      let x ← lift (word F (a.take 8))
      settle Ps M (← lift (bin .eq x (← lift (word F (b.take 8)))))
    if same then sameCells n (a.drop 8) (b.drop 8)

/-- What a system call asks to know. -/
def wantsSys (h : UInt32) : RecM Unit := do
  if h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE then pinRegs Ps M τ [3, 2, 1]
  else if h = SYS_SOL_MEMSET then pinRegs Ps M τ [3, 1]
  else if h = SYS_SOL_MEMCMP then
    pinRegs Ps M τ [3, 1, 2, 4]
    let n ← pinReg Ps M τ 3
    let a ← cellsAt F τ (← pinReg Ps M τ 1) n
    let b ← cellsAt F τ (← pinReg Ps M τ 2) n
    if n ≤ 64 then sameCells Ps M F 9 a b
    else if a ≠ b then
        pinCells Ps M F (a.length + 1) a
        pinCells Ps M F (b.length + 1) b
  else if h = SYS_SOL_LOG then
    pinRegs Ps M τ [1, 2]
    let cs ← cellsAt F τ (← pinReg Ps M τ 1) (← pinReg Ps M τ 2)
    if (constBytes cs).isNone then asciiCells Ps M F (cs.length + 1) cs
  else if h = SYS_SOL_LOG_PUBKEY ∨ h = SYS_SOL_GET_CLOCK_SYSVAR ∨ h = SYS_SOL_GET_RENT_SYSVAR then pinRegs Ps M τ [1]
  else if h = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS ∨ h = SYS_SOL_CREATE_PROGRAM_ADDRESS then
    pinRegs Ps M τ (if h = SYS_SOL_CREATE_PROGRAM_ADDRESS then [1, 2, 3, 4] else [1, 2, 3, 4, 5])
    pinSeeds Ps M F τ (← pinReg Ps M τ 1) (← pinReg Ps M τ 2) (← pinReg Ps M τ 3)
  else if h = SYS_SOL_GET_SYSVAR then
    pinRegs Ps M τ [1, 2, 3, 4]
    let _ ← pinBytes Ps M F τ (← pinReg Ps M τ 1) 32
  else if h = SYS_SOL_SET_RETURN_DATA then pinRegs Ps M τ [1, 2]
  else if h = SYS_SOL_GET_RETURN_DATA then pinRegs Ps M τ [1, 2, 3]
  else pure ()

/-- An address register: known. (The checker would let one point into a table of read-only data; the code of a tape
has no such data, so a path is for one entry of the table.) -/
def wantsAddr (r : Reg) : RecM Unit := do
  let x ← reg τ r.toNat
  if x.isConst then return
  let _ ← pinned Ps M x

def wantsDiv (w32 imm : Bool) (op : AluOp) (d : Reg) (b : Atom) : RecM Unit := do
  if !isDiv op then return
  let a ← reg τ d.toNat
  if a.isConst && b.isConst then return
  let b ← if !w32 && imm && F.P.p.version.enablePqr && !isSigned op then lift (divImm true b) else pure b
  let a ← if w32 then lift (mkUn .zext32 a) else pure a
  let b ← if w32 then lift (mkUn .zext32 b) else pure b
  let _ ← settle Ps M b
  if isSigned op then
    let x ← lift (bin .eq a (.k (if w32 then 0x80000000 else 0x8000000000000000)))
    let y ← lift (bin .eq b (.k (if w32 then 0xFFFFFFFF else 0xFFFFFFFFFFFFFFFF)))
    let _ ← settle Ps M (← lift (bin .and x y))

def wantsBranch (w32 : Bool) (c : JmpCond) (a b : Atom) (off : Int16) : RecM Unit := do
  if a.isConst && b.isConst then return
  if (hopOf F.P.p τ.pc off).isEmpty then
    let _ ← settle Ps M (← lift (cond w32 c a b))

/-- What the next step will ask to know. -/
def wants (i : Insn) : RecM Unit := do
  let imm (v : Int32) : Atom := .k (sext32To64 v)
  match i with
  | .alu64Imm op d v => if isDiv op then wantsDiv Ps M F τ false true op d (imm v)
  | .alu64Reg op d s => if isDiv op then wantsDiv Ps M F τ false false op d (← reg τ s.toNat)
  | .alu32Imm op d v => if isDiv op then wantsDiv Ps M F τ true true op d (imm v)
  | .alu32Reg op d s => if isDiv op then wantsDiv Ps M F τ true false op d (← reg τ s.toNat)
  | .ldx _ _ r _ | .stx _ r _ _ | .stImm _ r _ _ => wantsAddr Ps M τ r
  | .jcc64Imm c d off v => wantsBranch Ps M F τ false c (← reg τ d.toNat) (imm v) off
  | .jcc64Reg c d s off => wantsBranch Ps M F τ false c (← reg τ d.toNat) (← reg τ s.toNat) off
  | .jcc32Imm c d off v => wantsBranch Ps M F τ true c (← reg τ d.toNat) (imm v) off
  | .jcc32Reg c d s off => wantsBranch Ps M F τ true c (← reg τ d.toNat) (← reg τ s.toNat) off
  | .callReg r => pinRegs Ps M τ [r.toNat]
  | .callSyscall h => wantsSys Ps M F τ h
  | .exit => if τ.frames.size = 0 then pinRegs Ps M τ [0]
  | _ => pure ()

end

/-- To the program's exit, noting what it needs. -/
def recRun (Ps : Array Prog) (M : Mem) (F : FEnv) : Nat → XSt → RecM XSt
  | 0, _ => throw "step limit"
  | n + 1, τ => do
    if τ.pc < F.P.p.numSlots then
      if let some i := F.P.p.insns[τ.pc]! then wants Ps M F τ i
    let facts := (← get).facts
    match ← lift (step { F with X := { F.X with facts } } τ) with
    | .done τ => return τ
    | .go τ => recRun Ps M F n τ

/-- One program without inner calls, the only instruction of the shape `T`; as `program` runs it. -/
def recProgram (Ps : Array Prog) (T : Shape) (M : Mem) (fuel : Nat) : RecM (UInt64 × XSt) := do
  let some x := T.ixs[0]? | throw "no instruction"
  let some i := (T.acct x.pid).prog | throw "a builtin"
  let some P := Ps[i]? | throw "program"
  let X : XEnv := { Ps, facts := {}, wins := #[], calls := #[], T }
  let τ : XSt := { pc := 0, regs := #[], stk0 := 0 }
  let uses := x.accts.toList.map T.useOf
  let lim : Nat → Nat := fun _ => 2 ^ 24 - 8
  let ls ← lift (lensOf X τ (uses.map (·.t)) [])
  let L := layOut T (lenIn ls) lim uses x.pid i P.p.version x.data.size
  let f := T.top 0 L
  let F : FEnv := { X, P, pi := i, f, cx := ctxOf P f, cpi := fun _ _ => fail "an inner call", self := (T.acct x.pid).key.getD .empty }
  let t ← recRun Ps M F fuel { τ with pc := P.p.entryPc, regs := f.regs.map (some ∘ .k), stk0 := f.stack, ret := some [] }
  let r ← pinReg Ps M t 0
  if r ≠ 0 then return (r, t)
  return (0, ← lift (settleX { X with facts := (← get).facts } lim uses L t))

/-! ## The tape -/

/-- A tape in the making: the value number of each node that is on it. -/
structure Out where
  consts : Array UInt64 := #[]
  cidx : Std.HashMap UInt64 Nat := {}
  num : Std.HashMap Nat Nat := {}
  ops : Array FissionOp := #[]

/-- Operands as value numbers: constants by where they are among the constants, operations behind them
(`fixNums` adds the number of constants once it is known). -/
abbrev OutM := StateT Out (Except String)

def constNum (v : UInt64) : OutM Nat := do
  let o ← get
  match o.cidx[v]? with
  | some i => return 2 * i
  | none =>
    set { o with consts := o.consts.push v, cidx := o.cidx.insert v o.consts.size }
    return 2 * o.consts.size

def put (op : FissionOp) : OutM Nat := do
  let o ← get
  set { o with ops := o.ops.push op }
  return 2 * o.ops.size + 1

def number (tab : Tab) : Nat → Atom → OutM Nat
  | _, .k v => constNum v
  | 0, _ => throw "deep"
  | d + 1, .v n => do
    if let some i := (← get).num[n]? then return i
    let some x := tab.nodes[n]? | throw "node"
    let i ← match x with
      | .raw _ => throw "a call's value"
      | .load w a => put (.load w a)
      | .loadx w a y => do put (.loadx w a (← number tab d y))
      | .un op a => do put (.un op (← number tab d a))
      | .bin op a b => do
        let a ← number tab d a
        let b ← number tab d b
        put (.bin op a b)
      | .ro p w a => do put (.roload w (← number tab d a) p)
    modify fun o => { o with num := o.num.insert n i }
    return i

def fixNum (nc : Nat) (i : Nat) : Nat := if i % 2 = 0 then i / 2 else nc + i / 2

def fixNums (nc : Nat) : FissionOp → FissionOp
  | .bin op a b => .bin op (fixNum nc a) (fixNum nc b)
  | .un op a => .un op (fixNum nc a)
  | .guard a p => .guard (fixNum nc a) p
  | .store w a at' => .store w (fixNum nc a) at'
  | .out a s => .out (fixNum nc a) s
  | .roload w a p => .roload w (fixNum nc a) p
  | .loadx w at' b => .loadx w at' (fixNum nc b)
  | o => o

/-- The bytes a program left other than they were, in order. -/
def changed (X : XEnv) (τ : XSt) : Array (Nat × Cell) :=
  (τ.fixed.toArray.filter fun (a, c) => (slotOf a < X.T.accts.size || slotOf a = 192) && decide (c ≠ X.org a)).qsort fun p q => p.1 < q.1

/-- Words of changed bytes: as wide as they are together, on their own boundaries. -/
def storeWords (l : Array (Nat × Cell)) : Nat → Nat → Array (MemWidth × Nat × List Cell) → Array (MemWidth × Nat × List Cell)
  | 0, _, acc => acc
  | n + 1, i, acc =>
    match l[i]? with
    | none => acc
    | some (a, _) =>
      let fits (w : Nat) : Bool := a % w = 0 && (List.range w).all fun j => (l[i + j]?).any fun p => p.1 = a + j
      let w := if fits 8 then 8 else if fits 4 then 4 else if fits 2 then 2 else 1
      storeWords l n (i + w) (acc.push (pow2Below w, a, (List.range w).map fun j => (l[i + j]!).2))

/-- Charged units as a value (`chargeLin`). -/
def unitsAtom (τ : XSt) : TM Atom :=
  τ.hops.foldlM (fun u (x, h) => do bin .sub u (← bin .mul x (.k h.toUInt64))) (.k (τ.used + (τ.hops.map (·.2)).sum).toUInt64)

/-- The most a path can charge, whatever its values are. -/
def mostUnits (τ : XSt) : Nat := τ.used + (τ.hops.map (·.2)).sum

/-- **Record the path** that the transaction `T` of one instruction takes on the accounts `S`, with `limit` units. The certificate names
the most the path can take, which is all it needs (`certifyFissionTree_from`). Beside it, where the tape has what the program returns:
the values that its `out` operations with a slot other than 0 name. -/
def recordRet (Ps : Array Prog) (T : Shape) (S : Store) (limit : Nat) : Except String (Cert × RetHint) := do
  let M := T.start S.get
  let X : XEnv := { Ps, facts := {}, wins := #[], calls := #[], T }
  let go : RecM (UInt64 × Array (MemWidth × Nat × Atom) × Atom × Nat × Nat × Array Atom) := do
    let (r, τ) ← recProgram Ps T M stepLimit
    let u ← lift (unitsAtom τ)
    if (← worth Ps M u).toNat > limit then throw "out of units"
    let most := mostUnits τ
    if !u.isConst then
      -- `unitsOk` wants the comparison itself among the guards
      let g ← lift (bin .leu u (.k most.toUInt64))
      let _ ← settle Ps M g
    let ws := if r = 0 then storeWords (changed X τ) (τ.fixed.size + 1) 0 #[] else #[]
    let ss ← ws.mapM fun (w, a, cs) => do return (w, a, ← lift (word (noFrame X) cs))
    if r ≠ 0 then return (r, ss, u, most, 0, #[])
    let some rs := τ.ret | throw "return data not known"
    let ret ← (Array.range ((rs.length + 7) / 8)).mapM fun j => lift (word (noFrame X) ((rs.drop (8 * j)).take 8))
    return (r, ss, u, most, rs.length, ret)
  let ((r, ss, u, most, len, ret), s) ← go.run {}
  let depth := s.tab.nodes.size + 1
  let emit : OutM (Array Nat) := do
    for (x, p) in s.guards do
      let i ← number s.tab depth x
      let _ ← put (.guard i p)
    for (w, a, x) in ss do
      let i ← number s.tab depth x
      let _ ← put (.store w i a)
    let i ← number s.tab depth u
    let _ ← put (.out i 0)
    ret.mapIdxM fun j x => do
      let i ← number s.tab depth x
      let _ ← put (.out i (j + 1))
      return i
  let (rets, o) ← emit.run {}
  return ({ tape := { consts := o.consts, ops := o.ops.map (fixNums o.consts.size), calls := #[], ros := Array.range Ps.size }, shape := T, wins := #[], limit := most, code := r },
    { len, words := rets.map (fixNum o.consts.size) })

def record (Ps : Array Prog) (T : Shape) (S : Store) (limit : Nat) : Except String Cert := (·.1) <$> recordRet Ps T S limit

/-! ## Reading what is to be recorded -/

/-- The units it may take, the shape, and the accounts: `(slot, length, bytes)` for every piece of memory. -/
def rdJob : RM (Nat × Shape × Store) := do
  unless (← rd) = 1 do throw "version"
  let limit ← rdN
  let heap ← rdN
  let rentVar ← rdBytes 17
  let na ← rdN
  let ni ← rdN
  let accts ← many na rdAcct
  let ixs ← many ni rdIx
  let np ← rdN
  let mut slots : Array ByteArray := Array.replicate 256 .empty
  for _ in List.range np do
    let s ← rdN
    let n ← rdN
    let b ← rdBytes n
    slots := slots.setIfInBounds s b
  return (limit, { accts, ixs, heap, rentVar }, { slots })

end Trjitt.Decompile.FissionCert.Record
