import Trjitt.Decompile.Rules
import Trjitt.SvmSyscalls

/-!
# A reflective symbolic executor for sBPF paths

Registers and memory contents are expressions over the serialized input
bytes and free parameters. Program counters and call frames stay concrete. An
address that does not fold to a constant takes the next value of `St.guesses` (or the
oracle's) and the path assumes it, recording `address == value` as a branch records its
direction (`addrOf`); the guesses a run took are logged in `St.guessed`. A load or store's base
register then holds that value as a constant, so a pointer the program steps from it stays a
constant instead of growing an expression every later address repeats. A syscall's address and
length arguments are taken the same way (`pinArgs`), so its rule sees constant slices. A branch
whose condition does not fold to a constant follows a hint and records the condition it assumed; an unsigned
division or remainder by a register that is not a constant records that the
divisor is not zero (`aluC`), the condition under which the runtime does not fault.

The executor is an ordinary total function. `SymSound` proves once, for
every program, that a successful run commutes with `Sbpf.stepInsn` under
the recorded conditions. A particular run is then checked by kernel
reduction, so no per-instruction proof term is generated.

The input may be several regions, as current mainnet maps it (each account's data
in its own region, trjitt's `GuestMem.extRegions`): `Ctx.ext` lists the further
regions' shapes and `Rgn.ext i` names one. Every input region's bytes are bytes of
one input space (`Env.input`), a further region starting at `vaddr - input.vaddr`, so
`E.byte` and `E.rd` read any of them. Loads and stores reach a further region the
way `GuestMem.loadWithCfg` and `storeWithCfg` do, after the flat regions, and so do
the slices a syscall reads (`readRegion`, as `resolveReadSlice`) and writes
(`writeRegion`, as `locateWrite`).

The slot's sysvars are values of the run, not of the path: a sysvar the context lists
(`Ctx.sysvars`) is words of `Env.vars` (`SvShape`), and the getters write those words'
bytes (`sysTyped`, `sysGet`). `SvRel` says the words are the slot's table the handler serves.
-/

namespace Trjitt.Decompile.Sym
open Sbpf SvmSyscalls

/-- Symbolic 64-bit values. `byte j` and `rd w o` read the initial input. -/
inductive E where
  | k (v : UInt64)
  | var (i : Nat)
  | byte (j : Nat)
  | bsel (i : Nat) (v : E)
  | cat (w : MemWidth) (b0 b1 b2 b3 b4 b5 b6 b7 : E)
  | alu (w32 imm : Bool) (op : AluOp) (a b : E)
  | endian (kind : EndianKind) (a : E)
  | rd (w : MemWidth) (o : Nat)
  deriving Repr, DecidableEq, Inhabited

structure Env where
  ver : Version
  input : ByteArray
  vars : List UInt64 := []
  /-- The hash and curve decision the run's derivations compute (`Cond.call`). -/
  crypto : Crypto := {}

def window (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : ByteArray :=
  ⟨#[b0, b1, b2, b3, b4, b5, b6, b7]⟩

def evalAlu (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : UInt64) : Option UInt64 :=
  if w32 then evalAlu32 ver op imm a b else evalAlu64 ver op imm a b

def E.eval (ρ : Env) : E → UInt64
  | .k v => v
  | .var i => ρ.vars.getD i 0
  | .byte j => (ρ.input.get! j).toUInt64
  | .bsel i v => (v.eval ρ >>> (8 * i).toUInt64) &&& 255
  | .cat w b0 b1 b2 b3 b4 b5 b6 b7 =>
    readInput (window (b0.eval ρ).toUInt8 (b1.eval ρ).toUInt8 (b2.eval ρ).toUInt8
      (b3.eval ρ).toUInt8 (b4.eval ρ).toUInt8 (b5.eval ρ).toUInt8 (b6.eval ρ).toUInt8
      (b7.eval ρ).toUInt8) w 0
  | .alu w32 imm op a b => (evalAlu ρ.ver w32 imm op (a.eval ρ) (b.eval ρ)).getD 0
  | .endian kind a => evalEndian kind (a.eval ρ)
  | .rd w o => readInput ρ.input w o

/-! ## Simplifying constructors (each preserves `eval`, see `SymSound`) -/

def mkBsel (i : Nat) (v : E) : E :=
  match v with
  | .k c => .k ((c >>> (8 * i).toUInt64) &&& 255)
  | .rd w o => if i < w.bytes.toNat then .byte (o + i) else .bsel i v
  | .byte _ => if i = 0 then v else .bsel i v
  | .bsel _ _ => if i = 0 then v else .bsel i v
  | _ => .bsel i v

def widthMask : MemWidth → UInt64
  | .b1 => 0xFF
  | .b2 => 0xFFFF
  | .b4 => 0xFFFFFFFF
  | .b8 => 0xFFFFFFFFFFFFFFFF

def pad (w : MemWidth) (i : Nat) (e : E) : E := if i < w.bytes.toNat then e else .k 0

def catConst (w : MemWidth) : E → E → E → E → E → E → E → E → Option UInt64
  | .k x0, .k x1, .k x2, .k x3, .k x4, .k x5, .k x6, .k x7 =>
    some (readInput (window x0.toUInt8 x1.toUInt8 x2.toUInt8 x3.toUInt8 x4.toUInt8 x5.toUInt8
      x6.toUInt8 x7.toUInt8) w 0)
  | _, _, _, _, _, _, _, _ => none

def catBytes (w : MemWidth) (b0 b1 b2 b3 b4 b5 b6 b7 : E) : Option Nat :=
  match b0 with
  | .byte o =>
    if pad w 1 b1 = pad w 1 (.byte (o + 1)) ∧ pad w 2 b2 = pad w 2 (.byte (o + 2)) ∧
       pad w 3 b3 = pad w 3 (.byte (o + 3)) ∧ pad w 4 b4 = pad w 4 (.byte (o + 4)) ∧
       pad w 5 b5 = pad w 5 (.byte (o + 5)) ∧ pad w 6 b6 = pad w 6 (.byte (o + 6)) ∧
       pad w 7 b7 = pad w 7 (.byte (o + 7)) then some o else none
  | _ => none

/-- `a = b`, answered at once when `a` and `b` are one object (`withPtrEq`). A load reassembles
the bytes of one stored expression, each byte selecting from that same object, so comparing
them structurally would walk the whole expression (a path's values share subexpressions, and
their trees can be exponentially larger than their graphs). -/
def E.same (a b : E) : Bool := withPtrEq a b (fun _ => decide (a = b)) (fun h => by simp [h])

theorem E.same_eq {a b : E} (h : E.same a b = true) : a = b := by
  simpa [E.same, withPtrEq] using h

/-- Byte `i` of a `w`-byte window is byte `i` of `v` (or past the width). -/
def selOf (w : MemWidth) (i : Nat) (b v : E) : Bool :=
  if i < w.bytes.toNat then
    match b with
    | .bsel j u => j == i && E.same u v
    | _ => false
  else true

theorem selOf_eq {w : MemWidth} {i : Nat} {b v : E} (h : selOf w i b v = true)
    (hi : i < w.bytes.toNat) : b = .bsel i v := by
  unfold selOf at h
  simp only [hi, ↓reduceIte] at h
  split at h
  · rw [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, E.same_eq h.2]
  · cases h

def catSel (w : MemWidth) (b0 b1 b2 b3 b4 b5 b6 b7 : E) : Option E :=
  match b0 with
  | .bsel 0 v =>
    if selOf w 1 b1 v && selOf w 2 b2 v && selOf w 3 b3 v && selOf w 4 b4 v &&
       selOf w 5 b5 v && selOf w 6 b6 v && selOf w 7 b7 v then some v else none
  | _ => none

/-- Little-endian reassembly. Constant windows fold, consecutive input
bytes become one input read, and the bytes of one value become that value.
Bytes beyond the width are dropped. -/
def mkCat (w : MemWidth) (b0 b1 b2 b3 b4 b5 b6 b7 : E) : E :=
  let c1 := pad w 1 b1
  let c2 := pad w 2 b2
  let c3 := pad w 3 b3
  let c4 := pad w 4 b4
  let c5 := pad w 5 b5
  let c6 := pad w 6 b6
  let c7 := pad w 7 b7
  match catConst w b0 c1 c2 c3 c4 c5 c6 c7 with
  | some x => .k x
  | none =>
    match catBytes w b0 b1 b2 b3 b4 b5 b6 b7 with
    | some o => .rd w o
    | none =>
      match catSel w b0 b1 b2 b3 b4 b5 b6 b7 with
      | some v => if w = .b8 then v else .alu false false .and v (.k (widthMask w))
      | none => .cat w b0 c1 c2 c3 c4 c5 c6 c7

/-- Operations that return `some` for every pair of arguments. -/
def totalOp (w32 : Bool) (op : AluOp) : Bool :=
  match op with
  | .add | .sub | .mul | .or | .and | .lsh | .rsh | .neg | .xor | .mov | .arsh => true
  | .uhmul | .shmul | .hor64 => !w32
  | _ => false

/-- Unsigned division or remainder by a constant the operation does not fault on. -/
def divisorOk (ver : Version) (w32 imm : Bool) (op : AluOp) (y : UInt64) : Bool :=
  (op == .div || op == .mod) &&
    (if w32 then y.toUInt32 != 0 else (if imm && ver.enablePqr then zext32 y else y) != 0)

def mkAlu (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : E) : Except String E :=
  match a, b with
  | .k x, .k y =>
    match evalAlu ver w32 imm op x y with
    | some v => .ok (.k v)
    | none => .error "division fault on constants"
  | _, _ =>
    if !w32 && op == .mov then .ok b
    else if totalOp w32 op then .ok (.alu w32 imm op a b)
    else
      match b with
      | .k y =>
        if divisorOk ver w32 imm op y then .ok (.alu w32 imm op a b)
        else .error "partial operation"
      | _ => .error "partial operation on symbolic divisor"

def mkEndian (kind : EndianKind) (a : E) : E :=
  match a with
  | .k x => .k (evalEndian kind x)
  | _ => .endian kind a

/-! ## Memory -/

/-- Writes, newest first: offset, width and value. -/
abbrev Log := List (Nat × MemWidth × E)

def Log.byteAt : Log → Nat → Option E
  | [], _ => none
  | (o, w, v) :: l, j => if o ≤ j ∧ j < o + w.bytes.toNat then some (mkBsel (j - o) v) else Log.byteAt l j

def apply (ρ : Env) : Log → ByteArray → ByteArray
  | [], d => d
  | (o, w, v) :: l, d => writeBytesLE (apply ρ l d) o w (v.eval ρ)

def lookup (l : List (Nat × UInt8)) (j : Nat) : Option UInt8 :=
  match l with
  | [] => none
  | (i, v) :: rest => if i = j then some v else lookup rest j

inductive Rgn where
  | stack | input | heap | rodata
  /-- The further input region `i` of `Ctx.ext`. -/
  | ext (i : Nat)
  deriving Repr, DecidableEq

/-- Instruction slots in contiguous runs: start PC and the `insns` entries. -/
abbrev Code := List (Nat × Array (Option Insn))

def Code.fetch : Code → Nat → Option Insn
  | [], _ => none
  | (s, a) :: rest, pc => if s ≤ pc ∧ pc < s + a.size then a[pc - s]!.join else Code.fetch rest pc

structure Shape where
  vaddr : UInt64
  size : Nat
  deriving Repr, DecidableEq

def Shape.offsetOf (r : Shape) (vaddr len : UInt64) : Option Nat :=
  if vaddr ≥ r.vaddr then
    let off := vaddr - r.vaddr
    if off.toNat + len.toNat ≤ r.size then some off.toNat else none
  else none

/-- A further input region: current mainnet maps each account's data as its own region
(`direct_mapping`), which trjitt's machine holds in `GuestMem.extRegions`. Its byte `j` is
byte `vaddr - input.vaddr + j` of the input space, the bytes `E.byte` and `E.rd` read. -/
structure ExtShape where
  vaddr : UInt64
  size : Nat
  writable : Bool
  deriving Repr, DecidableEq, Inhabited

def ExtShape.toShape (e : ExtShape) : Shape := ⟨e.vaddr, e.size⟩

/-- `findExtRegionIdxGo` on the shapes: the first region from `idx` holding `[a, a + len)`. -/
def extFindGo (exts : Array ExtShape) (a len : UInt64) (idx : Nat) : Option (Nat × Nat) :=
  if h : idx < exts.size then
    match exts[idx].toShape.offsetOf a len with
    | some off => some (idx, off)
    | none => extFindGo exts a len (idx + 1)
  else none
termination_by exts.size - idx

/-- `MemRegion.sliceOffset` on a region shape: the runtime's translation of a syscall slice
on the stack. -/
def Shape.sliceOffset (r : Shape) (cfg : AgaveConfig) (vaddr len : UInt64) : Option Nat :=
  if cfg.enableStackFrameGaps && cfg.stackFrameSize != 0 then
    if vaddr ≥ r.vaddr then
      let off := (vaddr - r.vaddr).toNat
      let frameIdx := off / cfg.stackFrameSize
      if frameIdx % 2 == 1 then none
      else
        let physOff := (frameIdx / 2) * cfg.stackFrameSize + off % cfg.stackFrameSize
        if physOff + len.toNat ≤ r.size then some physOff else none
    else none
  else r.offsetOf vaddr len

/-- A sysvar a path may read: its 32-byte id, the first of the variables (`E.var`) holding its
data as little-endian words, and its size. Byte `j` is byte `j % 8` of variable `base + j / 8`
(`SvShape.byte`). The bytes are the slot's (`SvRel`), never constants of the path. -/
structure SvShape where
  id : ByteArray
  base : Nat
  size : Nat
  deriving DecidableEq, Inhabited

/-- Byte `j` of a sysvar, as an expression over its words. -/
def SvShape.byte (sh : SvShape) (j : Nat) : E := .bsel (j % 8) (.var (sh.base + j / 8))

/-- The syscalls the executor has rules for. -/
def allKeys : List UInt32 :=
  [SYS_SOL_MEMCPY, SYS_SOL_MEMMOVE, SYS_SOL_MEMSET, SYS_SOL_MEMCMP, SYS_SOL_LOG,
    SYS_SOL_GET_CLOCK_SYSVAR, SYS_SOL_GET_RENT_SYSVAR, SYS_SOL_GET_SYSVAR, SYS_SOL_GET_STACK_HEIGHT,
    SYS_SOL_CREATE_PROGRAM_ADDRESS, SYS_SOL_TRY_FIND_PROGRAM_ADDRESS, SYS_SOL_LOG_PUBKEY,
    SYS_SOL_LOG_DATA]

/-- Everything fixed for a run: the program fragment, region shapes, the
known input bytes the precondition fixes, known read-only bytes, and the
syscalls whose rules the run may use (`keys`; `SysOkOn keys` is what the
handler must meet on them). -/
structure Ctx where
  ver : Version
  cfg : AgaveConfig
  code : Code
  stack : Shape
  heap : Shape
  input : Shape
  rodata : Shape
  known : List (Nat × UInt8)
  ro : List (Nat × UInt8)
  /-- The further input regions, in `GuestMem.extRegions` order. -/
  ext : Array ExtShape := #[]
  keys : List UInt32 := allKeys
  /-- The sysvars a path may read, each as words of `Env.vars` (`SvShape`). -/
  sysvars : List SvShape := []
  /-- The invocation depth `sol_get_stack_height` returns: 1 for a transaction's own instruction,
  the caller's depth plus one for a cross-program invocation. A run's place in the call tree, as
  its region shapes are. -/
  height : Nat := 1
  /-- The hash and curve decision the derivation syscalls compute. The executor never computes
  them for a path (a derivation is a call record, `Call`); it uses them only to take the values a
  run with an oracle takes, and `Call.Holds` states the records' meaning with them. -/
  crypto : Crypto := {}

/-- The context's sysvar whose id is `id`. -/
def Ctx.sysvar (cx : Ctx) (id : ByteArray) : Option SvShape := cx.sysvars.find? (·.id = id)

structure Frame where
  r6 : E
  r7 : E
  r8 : E
  r9 : E
  r10 : E
  ret : Nat
  deriving Repr, DecidableEq, Inhabited

/-- A call a path keeps instead of computing (`sol_create_program_address`,
`sol_try_find_program_address`): the SHA-256 of the message whose bytes are the low bytes of
`msg`'s values, and the Ed25519 curve decision on the digest. Its results are values of the run,
words of `Env.vars` from `out`: the digest's little-endian words `out .. out + 3`
(`Call.digestByte`) and the decision `out + 4`, 1 for a curve point and 0 otherwise (`Call.curve`).
What a receiver checks of a record is `Call.Holds`, the proofs of a hash and a curve coprocessor. -/
structure Call where
  msg : List E
  out : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Byte `j` of a call's digest. -/
def Call.digestByte (c : Call) (j : Nat) : E := .bsel (j % 8) (.var (c.out + j / 8))

/-- A call's curve decision. -/
def Call.curve (c : Call) : E := .var (c.out + 4)

/-- The message a call hashes, under `ρ`. -/
def Call.msgBytes (ρ : Env) (c : Call) : ByteArray := ⟨(c.msg.map fun e => (e.eval ρ).toUInt8).toArray⟩

/-- The digest a call returns, under `ρ`. -/
def Call.digest (ρ : Env) (c : Call) : ByteArray :=
  ⟨((List.range 32).map fun j => ((c.digestByte j).eval ρ).toUInt8).toArray⟩

/-- **What a call record means**: its digest is the hash of its message and its decision word says
whether the digest is a curve point. The proofs of the hash and curve coprocessors give this. -/
def Call.Holds (cr : Crypto) (ρ : Env) (c : Call) : Prop :=
  cr.sha256 (c.msgBytes ρ) = c.digest ρ ∧
    c.curve.eval ρ = (if cr.onCurve (c.digest ρ) then 1 else 0)

structure St where
  pc : Nat
  regs : Array E
  frames : Array Frame
  stack : Log
  heap : Log
  input : Log
  used : Nat
  steps : Nat
  /-- Writes to the further input regions, newest first: region, offset, width and value. -/
  ext : List (Nat × Nat × MemWidth × E) := []
  /-- Values to take, in order, for addresses that are not constants (`addrOf`). -/
  guesses : List UInt64 := []
  /-- The values taken for such addresses, newest first. -/
  guessed : List UInt64 := []
  /-- The first variable of `Env.vars` no call has taken (`Ctx.varFloor` bounds it below). -/
  nvar : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Conditions assumed by the run: a branch direction, or a call the path keeps (`Call`), which
holds when its record is the call's under the run's functions (`Env.crypto`). -/
inductive Cond where
  | jcc (w32 : Bool) (c : JmpCond) (a b : E) (taken : Bool)
  | call (c : Call)
  deriving Repr, DecidableEq

def evalJcc (w32 : Bool) (c : JmpCond) (a b : UInt64) : Bool :=
  if w32 then evalJcc32 c a b else evalJcc64 c a b

def Cond.holds (ρ : Env) : Cond → Prop
  | .jcc w32 c a b t => evalJcc w32 c (a.eval ρ) (b.eval ρ) = t
  | .call c => c.Holds ρ.crypto ρ

/-- Where further input region `i` starts in the input space. -/
def Ctx.extBase (cx : Ctx) (i : Nat) : Nat :=
  ((cx.ext[i]?.map (·.vaddr)).getD cx.input.vaddr - cx.input.vaddr).toNat

def Ctx.extFind (cx : Ctx) (a len : UInt64) : Option (Nat × Nat) := extFindGo cx.ext a len 0

/-- The newest write to byte `j` of further input region `i`. -/
def extByteAt : List (Nat × Nat × MemWidth × E) → Nat → Nat → Option E
  | [], _, _ => none
  | (i, o, w, v) :: l, i', j =>
    if i = i' ∧ o ≤ j ∧ j < o + w.bytes.toNat then some (mkBsel (j - o) v) else extByteAt l i' j

/-- An input-space byte nothing has written: known, or an input byte. -/
def inputByte (cx : Ctx) (k : Nat) : E :=
  match lookup cx.known k with
  | some v => .k v.toUInt64
  | none => .byte k

def St.byte (cx : Ctx) (σ : St) : Rgn → Nat → Except String E
  | .stack, j => .ok ((Log.byteAt σ.stack j).getD (.k 0))
  | .heap, j => .ok ((Log.byteAt σ.heap j).getD (.k 0))
  | .input, j =>
    match Log.byteAt σ.input j with
    | some e => .ok e
    | none =>
      match lookup cx.known j with
      | some v => .ok (.k v.toUInt64)
      | none => .ok (.byte j)
  | .rodata, j =>
    match lookup cx.ro j with
    | some v => .ok (.k v.toUInt64)
    | none => .error s!"unknown read-only byte {j}"
  | .ext i, j => .ok ((extByteAt σ.ext i j).getD (inputByte cx (cx.extBase i + j)))

def St.load (cx : Ctx) (σ : St) (r : Rgn) (o : Nat) (w : MemWidth) : Except String E := do
  let n := w.bytes.toNat
  let get := fun (i : Nat) => if i < n then σ.byte cx r (o + i) else .ok (.k 0)
  return mkCat w (← get 0) (← get 1) (← get 2) (← get 3) (← get 4) (← get 5) (← get 6) (← get 7)

/-- A further input region holding `[a, a + len)`, as `loadExtRegions` finds it. -/
def extLoad (cx : Ctx) (a len : UInt64) : Option (Rgn × Nat) :=
  (cx.extFind a len).map fun (i, o) => (.ext i, o)

/-- Region dispatch for syscall slice reads, as `resolveReadSlice`: the reference priority
order, the stack translated by `Shape.sliceOffset`, the further input regions last. -/
def readRegion (cx : Ctx) (a len : UInt64) : Option (Rgn × Nat) :=
  match cx.stack.sliceOffset cx.cfg a len with
  | some o => some (.stack, o)
  | none =>
    match cx.input.offsetOf a len with
    | some o => some (.input, o)
    | none =>
      match cx.heap.offsetOf a len with
      | some o => some (.heap, o)
      | none =>
        match cx.rodata.offsetOf a len with
        | some o => some (.rodata, o)
        | none => extLoad cx a len

/-- A writable further input region holding `[a, a + len)`, as `GuestMem.store` finds it
after the flat regions (never through the read-only image). -/
def extStore (cx : Ctx) (a len : UInt64) : Option (Rgn × Nat) :=
  match cx.rodata.offsetOf a len with
  | some _ => none
  | none =>
    match cx.extFind a len with
    | some (i, o) => if (cx.ext[i]?.map (·.writable)).getD false then some (.ext i, o) else none
    | none => none

/-- Region dispatch for syscall slice writes, as `locateWrite` and the writers' check that the
place is writable: the stack translated by `Shape.sliceOffset`, the input, the heap, then a
writable further input region. -/
def writeRegion (cx : Ctx) (a len : UInt64) : Option (Rgn × Nat) :=
  match cx.stack.sliceOffset cx.cfg a len with
  | some o => some (.stack, o)
  | none =>
    match cx.input.offsetOf a len with
    | some o => some (.input, o)
    | none =>
      match cx.heap.offsetOf a len with
      | some o => some (.heap, o)
      | none => extStore cx a len

/-- `MemRegion.offsetOfGapped` on a region shape. -/
def Shape.offsetOfGapped (r : Shape) (frameSz : Nat) (vaddr len : UInt64) : Option Nat :=
  if frameSz == 0 then r.offsetOf vaddr len
  else if vaddr ≥ r.vaddr then
    let off := (vaddr - r.vaddr).toNat
    let frameIdx := off / frameSz
    let inFrame := off % frameSz
    if frameIdx % 2 == 1 || inFrame + len.toNat > frameSz then
      none
    else
      let physOff := (frameIdx / 2) * frameSz + inFrame
      if physOff + len.toNat ≤ r.size then some physOff else none
  else none

/-- `MemRegion.isStackGapFault` on a region shape. -/
def Shape.isStackGapFault (r : Shape) (cfg : AgaveConfig) (vaddr len : UInt64) : Bool :=
  if !cfg.enableStackFrameGaps || cfg.stackFrameSize == 0 then false
  else if vaddr ≥ r.vaddr then
    let off := (vaddr - r.vaddr).toNat
    if off < 2 * r.size then
      let frameIdx := off / cfg.stackFrameSize
      let inFrame := off % cfg.stackFrameSize
      frameIdx % 2 == 1 || inFrame + len.toNat > cfg.stackFrameSize
    else false
  else false

/-- Region dispatch for instruction loads, as `GuestMem.loadWithCfg`. -/
def loadRegion (cx : Ctx) (a len : UInt64) : Option (Rgn × Nat) :=
  if !cx.cfg.enableStackFrameGaps then readRegion cx a len
  else
    match cx.stack.offsetOfGapped cx.cfg.stackFrameSize a len with
    | some o => some (.stack, o)
    | none =>
      if cx.stack.isStackGapFault cx.cfg a len then none
      else
        match cx.input.offsetOf a len with
        | some o => some (.input, o)
        | none =>
          match cx.heap.offsetOf a len with
          | some o => some (.heap, o)
          | none =>
            match cx.rodata.offsetOf a len with
            | some o => some (.rodata, o)
            | none => extLoad cx a len

/-- Region dispatch for instruction stores, as `GuestMem.storeWithCfg`. -/
def storeRegion (cx : Ctx) (a len : UInt64) : Option (Rgn × Nat) :=
  if !cx.cfg.enableStackFrameGaps then writeRegion cx a len
  else
    match cx.stack.offsetOfGapped cx.cfg.stackFrameSize a len with
    | some o => some (.stack, o)
    | none =>
      if cx.stack.isStackGapFault cx.cfg a len then none
      else
        match cx.input.offsetOf a len with
        | some o => some (.input, o)
        | none =>
          match cx.heap.offsetOf a len with
          | some o => some (.heap, o)
          | none => extStore cx a len

def St.write (σ : St) (r : Rgn) (o : Nat) (w : MemWidth) (v : E) : St :=
  match r with
  | .stack => { σ with stack := (o, w, v) :: σ.stack }
  | .heap => { σ with heap := (o, w, v) :: σ.heap }
  | .input => { σ with input := (o, w, v) :: σ.input }
  | .rodata => σ
  | .ext i => { σ with ext := (i, o, w, v) :: σ.ext }

def St.reg (σ : St) (r : Reg) : E := σ.regs[r.toNat]!

def St.put (σ : St) (r : Reg) (v : E) : St := { σ with regs := σ.regs.set! r.toNat v }

def offU (off : Int16) : UInt64 := Int64.toUInt64 (Int64.ofInt off.toInt)

/-- Read `n` bytes from the pre-state, then write them as single-byte stores. -/
def copyBytes (cx : Ctx) (src : St) (sr : Rgn) (so : Nat) (dr : Rgn) (dO : Nat) :
    Nat → St → Except String St
  | 0, σ => .ok σ
  | n + 1, σ => do
    let σ ← copyBytes cx src sr so dr dO n σ
    let e ← src.byte cx sr (so + n)
    return σ.write dr (dO + n) .b1 e

def logCost (len : UInt64) : UInt64 := if len ≥ 100 then len else 100

def knownBytes (cx : Ctx) (σ : St) (r : Rgn) (o : Nat) : Nat → Except String (List UInt8)
  | 0 => .ok []
  | n + 1 => do
    let rest ← knownBytes cx σ r o n
    match ← σ.byte cx r (o + n) with
    | .k v => return rest ++ [v.toUInt8]
    | _ => throw "symbolic log byte"

/-- Write `e`'s low byte at `n` bytes from `dO` on, as single-byte stores. -/
def setBytes (dr : Rgn) (dO : Nat) (e : E) : Nat → St → St
  | 0, σ => σ
  | n + 1, σ => (setBytes dr dO e n σ).write dr (dO + n) .b1 e

/-- The symbolic contents of `n` bytes of a region, from `o` on. -/
def symBytes (cx : Ctx) (σ : St) (r : Rgn) (o : Nat) : Nat → Except String (List E)
  | 0 => .ok []
  | n + 1 => do
    let rest ← symBytes cx σ r o n
    return rest ++ [← σ.byte cx r (o + n)]

/-- `sol_memcpy_` (`move = false`) and `sol_memmove_` (`move = true`) at constant addresses and
length: the destination bytes become the source bytes of the state before the call (`copyBytes`
reads `σ`), so an overlapping move is a copy too; `sol_memcpy_` refuses an overlap as the
runtime does. `σ1` is `σ` after the instruction's own unit. -/
def sysCopy (cx : Ctx) (σ σ1 : St) (move : Bool) : Except String St := do
  let .k dst := σ.reg 1 | throw "symbolic copy destination"
  let .k src := σ.reg 2 | throw "symbolic copy source"
  let .k len := σ.reg 3 | throw "symbolic copy length"
  let σ2 := { σ1 with used := σ1.used + (memOpCuCost len).toNat }
  if len = 0 then return σ2.put 0 (.k 0) else
  if !move && absDiffU64 dst src < len then throw "overlapping memcpy" else
  let some (sr, so) := readRegion cx src len | throw "copy source fault"
  let some (dr, dO) := writeRegion cx dst len | throw "copy destination fault"
  let σ3 ← copyBytes cx σ sr so dr dO len.toNat σ2
  return σ3.put 0 (.k 0)

/-- `sol_memset_` at a constant address and length: each destination byte becomes the low byte
of register 2, whatever its expression. -/
def sysSet (cx : Ctx) (σ σ1 : St) : Except String St := do
  let .k dst := σ.reg 1 | throw "symbolic memset destination"
  let .k len := σ.reg 3 | throw "symbolic memset length"
  let σ2 := { σ1 with used := σ1.used + (memOpCuCost len).toNat }
  if len = 0 then return σ2.put 0 (.k 0) else
  let some (dr, dO) := writeRegion cx dst len | throw "memset destination fault"
  return (setBytes dr dO (σ.reg 2) len.toNat σ2).put 0 (.k 0)

/-- A value the path takes for something the oracle computes: the next of `σ.guesses`, or, with
none left, the oracle's (`f ρ`). Returns the value and the new guess lists. -/
def guessOf (oracle : Option Env) (σ : St) (f : Env → UInt64) :
    Except String (UInt64 × List UInt64 × List UInt64) :=
  match σ.guesses with
  | g :: rest => .ok (g, rest, g :: σ.guessed)
  | [] =>
    match oracle with
    | some ρ => .ok (f ρ, [], f ρ :: σ.guessed)
    | none => .error s!"missing guess at {σ.pc}"

/-- The first `i < n` at which two byte lists differ under `ρ`, or `n`. -/
def firstDiff (ρ : Env) (a b : List E) (n : Nat) : Nat :=
  ((List.range n).find? fun i =>
    ((mkBsel 0 (a.getD i (.k 0))).eval ρ) != ((mkBsel 0 (b.getD i (.k 0))).eval ρ)).getD n

/-- The conditions of a comparison whose first difference is at `k` (`k = n`: none): the bytes
before `k` are equal and the bytes at `k` differ. They are the path the runtime's comparison
loop takes. -/
def cmpConds (a b : List E) (k n : Nat) : List Cond :=
  (List.range k).map (fun i =>
      Cond.jcc false .eq (mkBsel 0 (a.getD i (.k 0))) (mkBsel 0 (b.getD i (.k 0))) true) ++
    (if k < n then
      [Cond.jcc false .eq (mkBsel 0 (a.getD k (.k 0))) (mkBsel 0 (b.getD k (.k 0))) false]
    else [])

/-- The result of a comparison whose first difference is at `k`: the byte difference, whose low
32 bits the runtime writes, or zero. -/
def cmpDiff (a b : List E) (k n : Nat) : E :=
  if k < n then .alu false false .sub (mkBsel 0 (a.getD k (.k 0))) (mkBsel 0 (b.getD k (.k 0)))
  else .k 0

/-- `sol_memcmp_` at constant addresses and a nonzero constant length, its result written to the
stack or heap at a four-byte aligned offset. The index of the first difference is a value the
path takes (`guessOf`), and the path assumes the comparison it implies (`cmpConds`). -/
def sysCmp (cx : Ctx) (oracle : Option Env) (σ σ1 : St) :
    Except String (St × List Cond) := do
  let .k a := σ.reg 1 | throw "symbolic memcmp operand"
  let .k b := σ.reg 2 | throw "symbolic memcmp operand"
  let .k len := σ.reg 3 | throw "symbolic memcmp length"
  let .k out := σ.reg 4 | throw "symbolic memcmp result address"
  if len = 0 then throw "empty memcmp"
  let some (r1, o1) := readRegion cx a len | throw "memcmp operand fault"
  let some (r2, o2) := readRegion cx b len | throw "memcmp operand fault"
  let some (dr, dO) := writeRegion cx out 4 | throw "memcmp result fault"
  unless (dr == .stack || dr == .heap) && dO % 4 == 0 do throw "memcmp result placement"
  let la ← symBytes cx σ r1 o1 len.toNat
  let lb ← symBytes cx σ r2 o2 len.toNat
  let (k, gs, gd) ← guessOf oracle σ fun ρ => (firstDiff ρ la lb len.toNat).toUInt64
  unless k.toNat ≤ len.toNat do throw "memcmp index"
  let σ2 := { σ1 with used := σ1.used + (memOpCuCost len).toNat, guesses := gs, guessed := gd }
  return ((σ2.write dr dO .b4 (cmpDiff la lb k.toNat len.toNat)).put 0 (.k 0),
    cmpConds la lb k.toNat len.toNat)

/-- `sol_log_` of a constant slice whose bytes are known: valid UTF-8, nothing written. -/
def sysLog (cx : Ctx) (σ σ1 : St) : Except String St := do
  let .k ptr := σ.reg 1 | throw "symbolic log pointer"
  let .k len := σ.reg 2 | throw "symbolic log length"
  let some (r, o) := readRegion cx ptr len | throw "log fault"
  let bytes ← knownBytes cx σ r o len.toNat
  unless len ≠ 0 && isValidUtf8Slice ⟨bytes.toArray⟩ 0 len.toNat do throw "invalid log"
  return { σ1 with used := σ1.used + (logCost len).toNat }.put 0 (.k 0)

/-- Write `f 0, …, f (n - 1)` as single-byte stores from `dO` on. -/
def writeList (dr : Rgn) (dO : Nat) (f : Nat → E) : Nat → St → St
  | 0, σ => σ
  | n + 1, σ => (writeList dr dO f n σ).write dr (dO + n) .b1 (f n)

/-- `sol_get_clock_sysvar` (`size = n = 40`) and `sol_get_rent_sysvar` (`size = 17`, `n = 24`) at a
constant destination on the stack or heap, 8-aligned and below the input region: the context's
sysvar `id` of `size` bytes, then zeros to `n` bytes, and `r0 = 0`. -/
def sysTyped (cx : Ctx) (σ σ1 : St) (id : ByteArray) (size n : Nat) (cost : UInt64) :
    Except String St :=
  match σ.reg 1, cx.sysvar id with
  | .k out, some sh =>
    if sh.size = size ∧ size ≤ n ∧ 0 < n ∧ n < 2 ^ 64 ∧ out < 0x400000000 then
      match writeRegion cx out n.toUInt64 with
      | some (dr, dO) =>
        if (dr = .stack ∨ dr = .heap) ∧ dO % 8 = 0 then
          .ok ((writeList dr dO (fun j => if j < size then sh.byte j else .k 0) n
            { σ1 with used := σ1.used + cost.toNat }).put 0 (.k 0))
        else .error "sysvar destination placement"
      | none => .error "sysvar destination fault"
    else .error "sysvar size or destination"
  | .k _, none => .error "sysvar outside the context"
  | _, _ => .error "symbolic sysvar destination"

/-- `sol_get_sysvar` at constant arguments, of a sysvar whose id bytes are known and which the
context lists: `len` of its bytes from `offset` at the destination and `r0 = 0`, or `r0 = 1` and
nothing written when the range passes its end. -/
def sysGet (cx : Ctx) (σ σ1 : St) : Except String St :=
  match σ.reg 1, σ.reg 2, σ.reg 3, σ.reg 4 with
  | .k idp, .k out, .k off, .k len =>
    match readRegion cx idp 32 with
    | none => .error "sysvar id fault"
    | some (ir, io) =>
      match knownBytes cx σ ir io 32 with
      | .error e => .error e
      | .ok idl =>
        match cx.sysvar ⟨idl.toArray⟩ with
        | none => .error "sysvar outside the context"
        | some sh =>
          if out < 0x400000000 ∧ off.toNat + len.toNat < 2 ^ 64 then
            let σ2 := { σ1 with used := σ1.used + (100 + memOpCuCost len).toNat }
            if len = 0 then .ok (σ2.put 0 (.k (if sh.size < off.toNat then 1 else 0)))
            else
              match writeRegion cx out len with
              | none => .error "sysvar destination fault"
              | some (dr, dO) =>
                if sh.size < off.toNat + len.toNat then .ok (σ2.put 0 (.k 1))
                else .ok ((writeList dr dO (fun j => sh.byte (off.toNat + j)) len.toNat σ2).put 0 (.k 0))
          else .error "sysvar destination or range"
  | _, _, _, _ => .error "symbolic sysvar argument"

/-- `sol_get_stack_height`: the context's invocation depth in `r0`, for 100 units. -/
def sysHeight (cx : Ctx) (σ1 : St) : St :=
  { σ1 with used := σ1.used + 100 }.put 0 (.k cx.height.toUInt64)

/-- The value of an address register: its constant, or else the next of `σ.guesses` (or, with
no guess left, the oracle's value), which the path then assumes: the condition `e == value`
is recorded as a branch direction is, and the value is logged in `guessed`. The new guess
lists come back with the value. -/
def addrOf (oracle : Option Env) (σ : St) (e : E) :
    Except String (UInt64 × (List UInt64 × List UInt64) × List Cond) :=
  match e with
  | .k v => .ok (v, (σ.guesses, σ.guessed), [])
  | _ =>
    match σ.guesses with
    | g :: rest => .ok (g, (rest, g :: σ.guessed), [.jcc false .eq e (.k g) true])
    | [] =>
      match oracle with
      | some ρ => .ok (e.eval ρ, ([], e.eval ρ :: σ.guessed), [.jcc false .eq e (.k (e.eval ρ)) true])
      | none => .error s!"symbolic address at {σ.pc}"

/-- The first variable after every sysvar's words: a call's results are taken from here on, so they
never share a word with a sysvar. -/
def Ctx.varFloor (cx : Ctx) : Nat :=
  cx.sysvars.foldl (fun m sh => max m (sh.base + (sh.size + 7) / 8)) 0

/-- The marker every derivation hashes last, as constants. -/
def markerE : List E := pdaMarker.data.toList.map fun b => .k b.toUInt64

/-- The cells of a seed of `l` bytes at `p`, read where the runtime reads it. -/
def seedBytes (cx : Ctx) (σ : St) (p l : UInt64) : Except String (List E) :=
  if l = 0 then .ok []
  else
    match readRegion cx p l with
    | none => .error "seed fault"
    | some (sr, so) => symBytes cx σ sr so l.toNat

/-- The seeds of a derivation: `k` descriptors from descriptor `i` of the array at offset `o` of
region `r`, each `(vaddr, len)` word a constant or a value the path takes (`addrOf`), each seed at
most 32 bytes and read where the runtime reads it; their bytes are appended to `acc` and the
conditions the taken values assume to `cs`. -/
def pdaSeeds (cx : Ctx) (oracle : Option Env) (r : Rgn) (o : Nat) :
    Nat → Nat → St → List E → List Cond → Except String (St × List E × List Cond)
  | 0, _, σ, acc, cs => .ok (σ, acc, cs)
  | k + 1, i, σ, acc, cs => do
    let pe ← σ.load cx r (o + 16 * i) .b8
    let le ← σ.load cx r (o + 16 * i + 8) .b8
    let (p, gs1, c1) ← addrOf oracle σ pe
    let σa := { σ with guesses := gs1.1, guessed := gs1.2 }
    let (l, gs2, c2) ← addrOf oracle σa le
    let σb := { σa with guesses := gs2.1, guessed := gs2.2 }
    if 32 < l then throw "seed longer than 32 bytes"
    let bytes ← seedBytes cx σb p l
    pdaSeeds cx oracle r o k (i + 1) σb (acc ++ bytes) (cs ++ c1 ++ c2)

/-- The host offset (`fixedHostOffset`) of offset `o` of region `r`, where the slice at `a` lies:
its offset on the stack or the heap, the offset of `a` in its 4 GiB region in the read-only image;
`none` in an input region, whose host address the context does not know. -/
def fixedHost (a : UInt64) : Rgn → Nat → Option Nat
  | .stack, o => some o
  | .heap, o => some o
  | .rodata, _ => some (a &&& 0xffffffff).toNat
  | _, _ => none

/-- An array of `n` slice descriptors at `sp` (`sol_create_program_address`,
`sol_try_find_program_address`, `sol_log_data`), read where the runtime reads it: its region and
offset, on the stack, the heap or the read-only image at a host offset that is a multiple of 8. -/
def descArray (cx : Ctx) (sp n : UInt64) : Except String (Rgn × Nat) :=
  match readRegion cx sp (n * 16) with
  | some (r, o) =>
    match fixedHost sp r o with
    | some h => if h % 8 = 0 then .ok (r, o) else .error "descriptors alignment"
    | none => .error "descriptors in an input region"
  | none => .error "descriptors fault"

/-- The `n` seed descriptors at `sp` (`descArray`) and their seeds. -/
def pdaDescs (cx : Ctx) (oracle : Option Env) (σ : St) (sp n : UInt64) :
    Except String (St × List E × List Cond) :=
  if n = 0 then .ok (σ, [], [])
  else do
    let (r, o) ← descArray cx sp n
    pdaSeeds cx oracle r o n.toNat 0 σ [] []

/-- The message of a candidate: the seeds, the bump `255 - i` when there is one, the program id
and the marker (Svm `derivePda`). -/
def pdaMsg (seeds pid : List E) (bump : Option Nat) : List E :=
  seeds ++ (match bump with | some i => [.k (255 - i).toUInt64] | none => []) ++ pid ++ markerE

/-- The call of the search's candidate `i` (bump `255 - i`), its results from variable `b + 5 i`. -/
def pdaCall (seeds pid : List E) (b i : Nat) : Call := ⟨pdaMsg seeds pid (some i), b + 5 * i⟩

/-- The candidate a run with the environment `ρ` takes: the first of the 255 whose digest is not
a curve point, or 255. -/
def pdaFirst (cr : Crypto) (ρ : Env) (seeds pid : List E) : Nat :=
  ((List.range 255).find? fun i =>
    !cr.onCurve (cr.sha256 ((pdaCall seeds pid 0 i).msgBytes ρ))).getD 255

/-- `sol_create_program_address` (`find = false`) and `sol_try_find_program_address` at constant
addresses and seed count: the seed descriptors on the stack, the heap or the read-only image,
8-aligned on the host (`pdaDescs`). The derivation is
kept as call records (`Cond.call`; the search's candidates 255, 254, …, `255 - k`, one call each, `k`
the value the path takes), whose results are fresh variables from `max nvar varFloor`; the path assumes
the decisions the runtime's branch takes (each candidate before the last a curve point, the last
not), writes the last digest at `r4` (and the bump at `r5`), and sets `r0` to 0, or to 1 for a
created address that is a curve point. Units: `pdaUnits` a candidate. `pdaFront` reads the registers, the seeds and the program id;
`sysCreate` and `sysFind` are the two rules. -/
def pdaFront (cx : Ctx) (oracle : Option Env) (σ : St) (maxSeeds : UInt64) :
    Except String (St × List E × List E × List Cond) := do
  let .k sp := σ.reg 1 | throw "symbolic seeds address"
  let .k n := σ.reg 2 | throw "symbolic seed count"
  let .k pp := σ.reg 3 | throw "symbolic program id address"
  if maxSeeds < n then throw "too many seeds"
  let (σs, seeds, cs) ← pdaDescs cx oracle σ sp n
  let some (pr, po) := readRegion cx pp 32 | throw "program id fault"
  let pid ← symBytes cx σs pr po 32
  return (σs, seeds, pid, cs)

def sysCreate (cx : Ctx) (oracle : Option Env) (σ σ1 : St) : Except String (St × List Cond) := do
  let .k out := σ.reg 4 | throw "symbolic address destination"
  let (σs, seeds, pid, cs) ← pdaFront cx oracle σ 16
  let b := max σ.nvar cx.varFloor
  let c : Call := ⟨pdaMsg seeds pid none, b⟩
  let (v, gs, gd) ← guessOf oracle σs fun ρ =>
    if cx.crypto.onCurve (cx.crypto.sha256 (c.msgBytes ρ)) then 1 else 0
  let σ2 := { σ1 with
    used := σ1.used + pdaUnits.toNat, guesses := gs, guessed := gd, nvar := b + 5 }
  let cs' := cs ++ [.call c, .jcc false .eq c.curve (.k v) true]
  if v = 1 then return (σ2.put 0 (.k 1), cs')
  else if v = 0 then
    let some (dr, dO) := writeRegion cx out 32 | throw "address destination fault"
    return ((writeList dr dO c.digestByte 32 σ2).put 0 (.k 0), cs')
  else throw "curve decision"

def sysFind (cx : Ctx) (oracle : Option Env) (σ σ1 : St) : Except String (St × List Cond) := do
  let .k out := σ.reg 4 | throw "symbolic address destination"
  let .k bp := σ.reg 5 | throw "symbolic bump destination"
  let (σs, seeds, pid, cs) ← pdaFront cx oracle σ 15
  let b := max σ.nvar cx.varFloor
  let (kv, gs, gd) ← guessOf oracle σs fun ρ => (pdaFirst cx.crypto ρ seeds pid).toUInt64
  if 255 ≤ kv then throw "no bump"
  let k := kv.toNat
  let some (dr, dO) := writeRegion cx out 32 | throw "address destination fault"
  let some (br, bO) := writeRegion cx bp 1 | throw "bump destination fault"
  unless bO + 1 ≤ dO ∨ dO + 32 ≤ bO do throw "bump and address overlap"
  let σ2 := { σ1 with
    used := σ1.used + pdaUnits.toNat * (k + 1), guesses := gs, guessed := gd,
    nvar := b + 5 * (k + 1) }
  let cs' := cs ++ (List.range (k + 1)).map (fun i => .call (pdaCall seeds pid b i)) ++
    (List.range k).map (fun i => .jcc false .eq (pdaCall seeds pid b i).curve (.k 1) true) ++
    [.jcc false .eq (pdaCall seeds pid b k).curve (.k 0) true]
  return (((writeList dr dO (pdaCall seeds pid b k).digestByte 32 σ2).write br bO .b1
    (.k (255 - k).toUInt64)).put 0 (.k 0), cs')

/-- `sol_log_pubkey` at a constant address: the 32 bytes there readable, 100 units, `r0 = 0`. The
bytes are not read: a log changes nothing in the machine. -/
def sysLogPubkey (cx : Ctx) (σ σ1 : St) : Except String St := do
  let .k p := σ.reg 1 | throw "symbolic pubkey address"
  let some _ := readRegion cx p 32 | throw "pubkey fault"
  return { σ1 with used := σ1.used + 100 }.put 0 (.k 0)

/-- The slices of `sol_log_data` from descriptor `i` of the array at offset `o` of region `r`: each
descriptor's `(vaddr, len)` words a constant or a value the path takes (`addrOf`), each non-empty
slice readable; their lengths are added to `tot` and the conditions the taken values assume to
`cs`. The bytes are not read: a log changes nothing in the machine. -/
def logSlices (cx : Ctx) (oracle : Option Env) (r : Rgn) (o : Nat) :
    Nat → Nat → St → Nat → List Cond → Except String (St × Nat × List Cond)
  | 0, _, σ, tot, cs => .ok (σ, tot, cs)
  | k + 1, i, σ, tot, cs => do
    let pe ← σ.load cx r (o + 16 * i) .b8
    let le ← σ.load cx r (o + 16 * i + 8) .b8
    let (p, gs1, c1) ← addrOf oracle σ pe
    let σa := { σ with guesses := gs1.1, guessed := gs1.2 }
    let (l, gs2, c2) ← addrOf oracle σa le
    let σb := { σa with guesses := gs2.1, guessed := gs2.2 }
    if l ≠ 0 ∧ (readRegion cx p l).isNone then throw "log data slice fault"
    logSlices cx oracle r o k (i + 1) σb (tot + l.toNat) (cs ++ c1 ++ c2)

/-- The `n` slice descriptors at `sp` of `sol_log_data` (`descArray`) and their slices. -/
def logDescs (cx : Ctx) (oracle : Option Env) (σ : St) (sp n : UInt64) :
    Except String (St × Nat × List Cond) :=
  if n = 0 then .ok (σ, 0, [])
  else do
    let (r, o) ← descArray cx sp n
    logSlices cx oracle r o n.toNat 0 σ 0 []

/-- `sol_log_data` at a constant descriptor address and count (at most `MAX_LOG_DATA_SLICES`):
100 units, then 100 a slice and one a byte, and `r0 = 0`; the slices' lengths and addresses are
constants or values the path takes. -/
def sysLogData (cx : Ctx) (oracle : Option Env) (σ σ1 : St) : Except String (St × List Cond) := do
  let .k sp := σ.reg 1 | throw "symbolic log data address"
  let .k n := σ.reg 2 | throw "symbolic log data count"
  if MAX_LOG_DATA_SLICES < n then throw "too many log data slices"
  let (σs, tot, cs) ← logDescs cx oracle σ sp n
  if 2 ^ 64 ≤ 100 * n.toNat + tot then throw "log data length"
  let σ2 : St := { σ1 with
    used := σ1.used + 100 + (100 * n.toNat + tot), guesses := σs.guesses, guessed := σs.guessed }
  return (σ2.put 0 (.k 0), cs)

/-- One syscall: the rule of its key, when the context lists the key. -/
def sysStep (cx : Ctx) (oracle : Option Env) (σ σ1 : St) (h : UInt32) :
    Except String (St × List Cond) :=
  if h ∉ cx.keys then .error s!"syscall {h} outside the context's keys" else
  if h = SYS_SOL_MEMCPY then (sysCopy cx σ σ1 false).map (·, [])
  else if h = SYS_SOL_MEMMOVE then (sysCopy cx σ σ1 true).map (·, [])
  else if h = SYS_SOL_MEMSET then (sysSet cx σ σ1).map (·, [])
  else if h = SYS_SOL_MEMCMP then sysCmp cx oracle σ σ1
  else if h = SYS_SOL_LOG then (sysLog cx σ σ1).map (·, [])
  else if h = SYS_SOL_GET_CLOCK_SYSVAR then (sysTyped cx σ σ1 SYSVAR_CLOCK_ID 40 40 140).map (·, [])
  else if h = SYS_SOL_GET_RENT_SYSVAR then (sysTyped cx σ σ1 SYSVAR_RENT_ID 17 24 124).map (·, [])
  else if h = SYS_SOL_GET_SYSVAR then (sysGet cx σ σ1).map (·, [])
  else if h = SYS_SOL_GET_STACK_HEIGHT then .ok (sysHeight cx σ1, [])
  else if h = SYS_SOL_CREATE_PROGRAM_ADDRESS then sysCreate cx oracle σ σ1
  else if h = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then sysFind cx oracle σ σ1
  else if h = SYS_SOL_LOG_PUBKEY then (sysLogPubkey cx σ σ1).map (·, [])
  else if h = SYS_SOL_LOG_DATA then sysLogData cx oracle σ σ1
  else .error s!"unsupported syscall {h}"

inductive Out where
  | next (σ : St)
  | exit (σ : St)
  deriving Repr, DecidableEq

def regOk (r : Reg) : Bool := r.toNat < 11

/-- An operation on two register values and the conditions it assumes. As `mkAlu`, except that an
unsigned division or remainder by a divisor that is not a constant assumes the divisor is not
zero (the condition `divisor != 0`, in the operation's width), as a branch assumes its direction:
the runtime faults on a zero divisor, and a path that does not is one on which it is not zero. -/
def aluC (ver : Version) (w32 imm : Bool) (op : AluOp) (a b : E) : Except String (E × List Cond) :=
  match b with
  | .k _ => do return (← mkAlu ver w32 imm op a b, [])
  | _ =>
    if !imm && (op == .div || op == .mod) then .ok (.alu w32 imm op a b, [.jcc w32 .ne b (.k 0) true])
    else do return (← mkAlu ver w32 imm op a b, [])

/-- The registers a syscall reads as addresses or lengths: the slices it reads and writes. -/
def sysArgs (h : UInt32) : List Reg :=
  if h = SYS_SOL_MEMCPY ∨ h = SYS_SOL_MEMMOVE then [1, 2, 3]
  else if h = SYS_SOL_MEMSET then [1, 3]
  else if h = SYS_SOL_MEMCMP then [1, 2, 3, 4]
  else if h = SYS_SOL_LOG then [1, 2]
  else if h = SYS_SOL_GET_CLOCK_SYSVAR ∨ h = SYS_SOL_GET_RENT_SYSVAR then [1]
  else if h = SYS_SOL_GET_SYSVAR then [1, 2, 3, 4]
  else if h = SYS_SOL_CREATE_PROGRAM_ADDRESS then [1, 2, 3, 4]
  else if h = SYS_SOL_TRY_FIND_PROGRAM_ADDRESS then [1, 2, 3, 4, 5]
  else if h = SYS_SOL_LOG_PUBKEY then [1]
  else if h = SYS_SOL_LOG_DATA then [1, 2]
  else []

/-- Registers `rs` as constants: each that is not one takes a value the path assumes, as a load's
address does (`addrOf`), and then holds it. A syscall's rule sees its slices' addresses and lengths
as constants this way, whatever expressions computed them. -/
def pinArgs (oracle : Option Env) : List Reg → St → Except String (St × List Cond)
  | [], σ => .ok (σ, [])
  | r :: rs, σ =>
    match addrOf oracle σ (σ.reg r) with
    | .error e => .error e
    | .ok (v, gs, cs) =>
      match pinArgs oracle rs { σ.put r (.k v) with guesses := gs.1, guessed := gs.2 } with
      | .error e => .error e
      | .ok (σ', cs') => .ok (σ', cs ++ cs')

/-- A conditional branch: constant conditions fold, others follow the next
hint (or the oracle) and record the condition they assumed. -/
def branch (oracle : Option Env) (σ : St) (hints : List Bool) (w32 : Bool) (c : JmpCond)
    (a b : E) (off : Int16) : Except String (Out × List Bool × List Cond) :=
  let target (t : Bool) : St :=
    { σ with used := σ.used + 1, steps := σ.steps + 1,
             pc := if t then jumpTargetPc σ.pc off else σ.pc + 1 }
  match a, b with
  | .k x, .k y => .ok (.next (target (evalJcc w32 c x y)), hints, [])
  | _, _ =>
    match hints with
    | t :: rest => .ok (.next (target t), rest, [.jcc w32 c a b t])
    | [] =>
      match oracle with
      | some ρ =>
        let t := evalJcc w32 c (a.eval ρ) (b.eval ρ)
        .ok (.next (target t), [], [.jcc w32 c a b t])
      | none => .error s!"missing hint at {σ.pc}"

/-- One instruction. Fails when the run would leave the supported fragment. -/
def step (cx : Ctx) (oracle : Option Env) (σ : St) (hints : List Bool) :
    Except String (Out × List Bool × List Cond) := do
  let some i := cx.code.fetch σ.pc | throw s!"no certified instruction at {σ.pc}"
  let σ1 := { σ with used := σ.used + 1, steps := σ.steps + 1 }
  let next (t : St) : Except String (Out × List Bool × List Cond) :=
    .ok (.next { t with pc := σ.pc + i.slots }, hints, [])
  match i with
  | .alu64Imm op d imm =>
    unless regOk d do throw "register"
    next (σ1.put d (← mkAlu cx.ver false true op (σ.reg d) (.k (sext32To64 imm))))
  | .alu64Reg op d s =>
    unless regOk d && regOk s do throw "register"
    let (e, cs) ← aluC cx.ver false false op (σ.reg d) (σ.reg s)
    .ok (.next { σ1.put d e with pc := σ.pc + i.slots }, hints, cs)
  | .alu32Imm op d imm =>
    unless regOk d do throw "register"
    next (σ1.put d (← mkAlu cx.ver true true op (σ.reg d) (.k (sext32To64 imm))))
  | .alu32Reg op d s =>
    unless regOk d && regOk s do throw "register"
    let (e, cs) ← aluC cx.ver true false op (σ.reg d) (σ.reg s)
    .ok (.next { σ1.put d e with pc := σ.pc + i.slots }, hints, cs)
  | .endian kind d =>
    unless regOk d do throw "register"
    next (σ1.put d (mkEndian kind (σ.reg d)))
  | .lddw d imm =>
    unless regOk d do throw "register"
    next (σ1.put d (.k imm))
  | .ldx w d s off =>
    unless regOk d && regOk s do throw "register"
    let (base, gs, cs) ← addrOf oracle σ (σ.reg s)
    let some (r, o) := loadRegion cx (base + offU off) w.bytes | throw s!"load fault at {σ.pc}"
    let e ← σ.load cx r o w
    .ok (.next { (σ1.put s (.k base)).put d e with
      pc := σ.pc + i.slots, guesses := gs.1, guessed := gs.2 }, hints, cs)
  | .stx w d s off =>
    unless regOk d && regOk s do throw "register"
    let (base, gs, cs) ← addrOf oracle σ (σ.reg d)
    let some (r, o) := storeRegion cx (base + offU off) w.bytes | throw s!"store fault at {σ.pc}"
    .ok (.next { (σ1.write r o w (σ.reg s)).put d (.k base) with
      pc := σ.pc + i.slots, guesses := gs.1, guessed := gs.2 }, hints, cs)
  | .stImm w d off imm =>
    unless regOk d do throw "register"
    let (base, gs, cs) ← addrOf oracle σ (σ.reg d)
    let some (r, o) := storeRegion cx (base + offU off) w.bytes | throw s!"store fault at {σ.pc}"
    .ok (.next { (σ1.write r o w (.k (sext32To64 imm))).put d (.k base) with
      pc := σ.pc + i.slots, guesses := gs.1, guessed := gs.2 }, hints, cs)
  | .ja off => .ok (.next { σ1 with pc := jumpTargetPc σ.pc off }, hints, [])
  | .jcc64Imm c d off imm =>
    unless regOk d do throw "register"
    branch oracle σ hints false c (σ.reg d) (.k (sext32To64 imm)) off
  | .jcc64Reg c d s off =>
    unless regOk d && regOk s do throw "register"
    branch oracle σ hints false c (σ.reg d) (σ.reg s) off
  | .jcc32Imm c d off imm =>
    unless regOk d do throw "register"
    branch oracle σ hints true c (σ.reg d) (.k (sext32To64 imm)) off
  | .jcc32Reg c d s off =>
    unless regOk d && regOk s do throw "register"
    branch oracle σ hints true c (σ.reg d) (σ.reg s) off
  | .callImm tgt =>
    let some _ := cx.code.fetch tgt | throw s!"uncertified call target {tgt}"
    unless σ.frames.size + 1 < cx.cfg.maxCallDepth do throw "call depth"
    let fr : Frame := ⟨σ.reg 6, σ.reg 7, σ.reg 8, σ.reg 9, σ.reg 10, σ.pc + 1⟩
    let r10 ← mkAlu cx.ver false false .add (σ.reg 10) (.k (callFrameBump cx.ver cx.cfg))
    .ok (.next { σ1.put 10 r10 with frames := σ.frames.push fr, pc := tgt }, hints, [])
  | .callSyscall h =>
    let (σp, cp) ← pinArgs oracle (sysArgs h) σ
    let (σ2, cs) ← sysStep cx oracle σp { σp with used := σp.used + 1, steps := σp.steps + 1 } h
    .ok (.next { σ2 with pc := σ.pc + i.slots }, hints, cp ++ cs)
  | .callReg r =>
    unless regOk r do throw "register"
    let (v, gs, cs) ← addrOf oracle σ (σ.reg r)
    unless v ≥ cx.cfg.textVaddr do throw s!"indirect call below the text at {σ.pc}"
    let tgt := (v - cx.cfg.textVaddr).toNat / 8
    let some _ := cx.code.fetch tgt | throw s!"uncertified indirect call target {tgt}"
    unless σ.frames.size + 1 < cx.cfg.maxCallDepth do throw "call depth"
    let fr : Frame := ⟨σ.reg 6, σ.reg 7, σ.reg 8, σ.reg 9, σ.reg 10, σ.pc + 1⟩
    let r10 ← mkAlu cx.ver false false .add (σ.reg 10) (.k (callFrameBump cx.ver cx.cfg))
    .ok (.next { σ1.put 10 r10 with frames := σ.frames.push fr, pc := tgt, guesses := gs.1, guessed := gs.2 }, hints, cs)
  | .exit =>
    match σ.frames.back? with
    | none => .ok (.exit σ1, hints, [])
    | some fr =>
      let t := ((((σ1.put 6 fr.r6).put 7 fr.r7).put 8 fr.r8).put 9 fr.r9).put 10 fr.r10
      .ok (.next { t with frames := σ.frames.pop, pc := fr.ret }, hints, [])

/-- Run until `stop` holds at an instruction boundary, or the outermost exit. Every
state the run reaches has charged at most `budget` compute units. -/
def run (cx : Ctx) (oracle : Option Env) (stop : Nat → Bool) (budget : Nat) :
    Nat → St → List Bool → List Cond → Except String (Out × List Bool × List Cond)
  | 0, _, _, _ => .error "symbolic fuel exhausted"
  | n + 1, σ, hints, conds =>
    if stop σ.pc then .ok (.next σ, hints, conds) else
    match step cx oracle σ hints with
    | .error e => .error e
    | .ok (.exit t, h, c) =>
      if t.used ≤ budget then .ok (.exit t, h, c ++ conds) else .error "compute budget exceeded"
    | .ok (.next t, h, c) =>
      if t.used ≤ budget then run cx oracle stop budget n t h (c ++ conds)
      else .error "compute budget exceeded"

end Trjitt.Decompile.Sym
