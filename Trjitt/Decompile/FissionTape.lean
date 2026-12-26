import Trjitt.Decompile.SymExec
import Trjitt.ElfReloc
import Std.Data.HashMap
import Std.Data.HashMap.Lemmas

/-!
# The kept-path tape: its binary form and what it means

`sim/pool_fission.c` records the path a transaction takes as a tape of 16-byte operations
(`TrjittFissionOp`, `sim/pool_fission.h`) and later runs the tape in the programs' place. This
file is the tape's reference semantics, and the semantics of what it stands for:

* `decodeOp`, `parse`: the operations as they lie in memory, and the certificate
  (`sim/pool_fission_cert.c`) they come in;
* `evalTape`: a tape on the accounts' memory, as `fx_tape_run` runs it. `none` is a path that
  does not hold;
* `replay`: a callee the tape re-runs on its arguments, as `fx_call_replay` does;
* `Frame`: the input image of a program, made from the accounts' memory. What a tape stands for, a
  transaction on the reference machine, is in `FissionTx.lean`.

The accounts' memory is one flat space: address `slot * 2^24 + offset`, the `imm` of a LOAD.
`FissionTapeCheck.lean` has the checker, `FissionTapeSound.lean` the theorem that relates the two.
-/

namespace Trjitt.Decompile.FissionCert
open Sbpf SvmSyscalls
open Trjitt.Decompile.Sym (window)

/-! ## Bytes and words -/

abbrev Mem := Nat → UInt8

/-- `w` bytes at `a`, little-endian, zero-extended. -/
def readM (M : Mem) (a : Nat) (w : MemWidth) : UInt64 :=
  readInput (window (M a) (M (a + 1)) (M (a + 2)) (M (a + 3)) (M (a + 4)) (M (a + 5)) (M (a + 6))
    (M (a + 7))) w 0

/-- Byte `i` of a word. -/
def byteOf (v : UInt64) (i : Nat) : UInt8 := (v >>> (8 * i).toUInt64).toUInt8

def writeM (M : Mem) (a : Nat) (w : MemWidth) (v : UInt64) : Mem := fun j =>
  if a ≤ j ∧ j < a + w.bytes.toNat then byteOf v (j - a) else M j

/-- The slot of an address. -/
def slotOf (a : Nat) : Nat := a / 2 ^ 24

/-- Address `a` moved by `d` within its slot. -/
def atx (a : Nat) (d : UInt64) : Nat := a / 2 ^ 24 * 2 ^ 24 + ((a % 2 ^ 24).toUInt64 + d).toNat

/-! ## Operations -/

inductive BinOp where
  | add | sub | mul | div | mod | sdiv | smod | or | and | xor | shl | shr | sar | umulh | smulh
  | shl32 | shr32 | sar32 | div32 | mod32 | sdiv32 | smod32
  | eq | ne | ltu | leu | lts | les | set | cmp8
  deriving DecidableEq, Hashable, Repr, Inhabited

inductive UnOp where
  | neg | zext32 | sext32 | bswap16 | bswap32 | bswap64
  deriving DecidableEq, Hashable, Repr, Inhabited

def bit (b : Bool) : UInt64 := if b then 1 else 0

/-- Eight bytes each compared as `memcmp` does: the difference of the first two that differ. -/
def cmp8From (a b : UInt64) : Nat → Nat → UInt64
  | _, 0 => 0
  | i, n + 1 =>
    if byteOf a i = byteOf b i then cmp8From a b (i + 1) n
    else (byteOf a i).toUInt64 - (byteOf b i).toUInt64

def BinOp.eval (op : BinOp) (a b : UInt64) : UInt64 :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => (evalAlu64 .v0 .div false a b).getD 0
  | .mod => (evalAlu64 .v0 .mod false a b).getD 0
  | .sdiv => (evalAlu64 .v0 .sdiv false a b).getD 0
  | .smod => (evalAlu64 .v0 .smod false a b).getD 0
  | .or => a ||| b
  | .and => a &&& b
  | .xor => a ^^^ b
  | .shl => a <<< (b &&& 63)
  | .shr => a >>> (b &&& 63)
  | .sar => arsh64 a b
  | .umulh => (evalAlu64 .v0 .uhmul false a b).getD 0
  | .smulh => (evalAlu64 .v0 .shmul false a b).getD 0
  | .shl32 => (evalAlu32 .v0 .lsh false a b).getD 0
  | .shr32 => (evalAlu32 .v0 .rsh false a b).getD 0
  | .sar32 => arsh32 a b
  | .div32 => (evalAlu32 .v0 .div false a b).getD 0
  | .mod32 => (evalAlu32 .v0 .mod false a b).getD 0
  | .sdiv32 => (evalAlu32 .v0 .sdiv false a b).getD 0
  | .smod32 => (evalAlu32 .v0 .smod false a b).getD 0
  | .eq => bit (a == b)
  | .ne => bit (a != b)
  | .ltu => bit (a < b)
  | .leu => bit (a ≤ b)
  | .lts => bit (evalJcc64 .slt a b)
  | .les => bit (evalJcc64 .sle a b)
  | .set => bit ((a &&& b) != 0)
  | .cmp8 => cmp8From a b 0 8

def UnOp.eval (op : UnOp) (a : UInt64) : UInt64 :=
  match op with
  | .neg => 0 - a
  | .zext32 => a.toUInt32.toUInt64
  | .sext32 => sext32To64 (Int32.ofUInt32 a.toUInt32)
  | .bswap16 => evalEndian .be16 a
  | .bswap32 => evalEndian .be32 a
  | .bswap64 => evalEndian .be64 a

/-- One operation. Operands are value numbers: the constants, then one value per operation. -/
inductive FissionOp where
  | nop
  | load (w : MemWidth) (a : Nat)
  | bin (op : BinOp) (a b : Nat)
  | un (op : UnOp) (a : Nat)
  /-- Re-run callee `i`; defines its `r0`. -/
  | call (i : Nat)
  /-- Result `k` of the call before it (call `i`): its cells, then its registers; or, past the last, the instructions it took. -/
  | callout (k i : Nat)
  | accz
  | acca (a : Nat)
  | accb (a : Nat)
  | acceq
  | guard (a : Nat) (pol : Bool)
  | store (w : MemWidth) (a at' : Nat)
  | out (a slot : Nat)
  | roload (w : MemWidth) (a p : Nat)
  | range (a b c : Nat)
  | loadx (w : MemWidth) (at' b : Nat)
  | storex (w : MemWidth) (a b at' : Nat)
  deriving Repr, Inhabited, DecidableEq

def widthOf : Nat → Option MemWidth
  | 1 => some .b1 | 2 => some .b2 | 4 => some .b4 | 8 => some .b8 | _ => none

/-- `TRJITT_FX_ADD .. TRJITT_FX_SET`, and `TRJITT_FX_CMP8`. -/
def binOfTag : Nat → Option BinOp
  | 3 => some .add | 4 => some .sub | 5 => some .mul | 6 => some .div | 7 => some .mod
  | 8 => some .sdiv | 9 => some .smod | 10 => some .or | 11 => some .and | 12 => some .xor
  | 13 => some .shl | 14 => some .shr | 15 => some .sar | 16 => some .umulh | 17 => some .smulh
  | 18 => some .shl32 | 19 => some .shr32 | 20 => some .sar32
  | 21 => some .div32 | 22 => some .mod32 | 23 => some .sdiv32 | 24 => some .smod32
  | 25 => some .eq | 26 => some .ne | 27 => some .ltu | 28 => some .leu | 29 => some .lts
  | 30 => some .les | 31 => some .set | 50 => some .cmp8 | _ => none

def unOfTag : Nat → Option UnOp
  | 32 => some .neg | 33 => some .zext32 | 34 => some .sext32
  | 35 => some .bswap16 | 36 => some .bswap32 | 37 => some .bswap64 | _ => none

/-- A `TrjittFissionOp` as two little-endian words: `op`, `aux`, `a`, `b`, `c`; `d`, `pad`, `imm`. -/
def decodeOp (x y : UInt64) : Option FissionOp :=
  let x := x.toNat
  let y := y.toNat
  let op := x % 256
  let aux := x / 2 ^ 8 % 256
  let a := x / 2 ^ 16 % 65536
  let b := x / 2 ^ 32 % 65536
  let c := x / 2 ^ 48
  let imm := y / 2 ^ 32
  match binOfTag op, unOfTag op with
  | some o, _ => some (.bin o a b)
  | _, some o => some (.un o a)
  | _, _ =>
    match op with
    | 0 => some .nop
    | 2 => (widthOf aux).map (.load · imm)
    | 38 => some (.call imm)
    | 39 => some (.callout aux imm)
    | 42 => some .accz
    | 43 => some (.acca a)
    | 44 => some (.accb a)
    | 45 => some .acceq
    | 46 => some (.guard a (aux != 0))
    | 47 => (widthOf aux).map (.store · a imm)
    | 48 => some (.out a imm)
    | 49 => (widthOf aux).map (.roload · a imm)
    | 51 => some (.range a b c)
    | 52 => (widthOf aux).map (.loadx · imm b)
    | 53 => (widthOf aux).map (.storex · a b imm)
    | _ => none

/-! ## Programs and callees -/

/-- A deployed program: its verified code and its read-only data. -/
structure Prog where
  p : VerifiedProgram
  ro : ByteArray
  roVaddr : UInt64

/-- A callee a tape re-runs: where it starts, its frame pointer, the lowest address of its own
stack frames, and the cells of its caller's memory it reads and writes. -/
structure CallSpec where
  prog : Nat
  entry : Nat
  r10 : UInt64
  ownLo : UInt64
  regs : Array Nat
  ins : Array (UInt64 × MemWidth × Nat)
  outs : Array (UInt64 × MemWidth)
  /-- Not a callee, but a program address derived from values: whether its bump is searched for, and how many
  bytes of seeds the words `ins` hold before the program's address. -/
  derive : Option (Bool × Nat) := none
  /-- Registers of `r1 .. r5` that are results too, as the callee leaves them: a function gives 16 bytes in two registers. They come after `outs`. -/
  rets : List Reg := []
  /-- Arguments (0 to 4) that the callee does not use: what lies in their registers is nobody's business. -/
  unread : List Nat := []
  deriving Repr, Inhabited

/-- How many results a call has, but for its `r0`. -/
def CallSpec.nres (c : CallSpec) : Nat := c.outs.size + c.rets.length

/-- The state of a re-run callee (`fx_call_replay`). `own`: bytes it stored in its own frames, by
address; `out`: the caller's cells it has written. -/
structure RSt where
  pc : Nat
  regs : Array UInt64
  frames : Array CallFrame
  own : Std.HashMap Nat UInt8
  out : Array (Option UInt64)

def RSt.reg (s : RSt) (r : Reg) : UInt64 := s.regs[r.toNat]!
def RSt.set (s : RSt) (r : Reg) (v : UInt64) : RSt := { s with regs := s.regs.set! r.toNat v }

def offU (off : Int16) : UInt64 := Int64.toUInt64 (Int64.ofInt off.toInt)

/-- `[va, va + w)` lies in one of the callee's own frames. One that starts in a frame and leaves it is no place. -/
def ownPlace (P : Prog) (c : CallSpec) (va : UInt64) (w : MemWidth) : Option Bool :=
  if c.ownLo ≤ va ∧ va < 0x300000000 then
    if (va - c.ownLo).toNat + w.bytes.toNat ≤ 65536 ∧
        (P.p.cfg.enableStackFrameGaps = false ∨
          ((va.toNat - 0x200000000) / P.p.cfg.stackFrameSize % 2 = 0 ∧
            (va.toNat - 0x200000000) % P.p.cfg.stackFrameSize + w.bytes.toNat ≤ P.p.cfg.stackFrameSize)) then some true
    else none
  else some false

def ownRead (own : Std.HashMap Nat UInt8) (a : Nat) : Nat → Option (List UInt8)
  | 0 => some []
  | n + 1 =>
    match own[a]?, ownRead own (a + 1) n with
    | some b, some l => some (b :: l)
    | _, _ => none

def ownWrite (own : Std.HashMap Nat UInt8) (a : Nat) (v : UInt64) : Nat → Std.HashMap Nat UInt8
  | 0 => own
  | n + 1 => (ownWrite own a v n).insert (a + n) (byteOf v n)

def leWord (l : List UInt8) : UInt64 := readM (fun j => l.getD j 0) 0 .b8

/-- The index of the cell `[va, va + w)`. -/
def cellIdx (l : Array (UInt64 × MemWidth)) (va : UInt64) (w : MemWidth) : Option Nat :=
  (List.range l.size).find? fun i => decide (l[i]! = (va, w))

def rload (P : Prog) (c : CallSpec) (iv : Array UInt64) (s : RSt) (va : UInt64) (w : MemWidth) :
    Option UInt64 :=
  match ownPlace P c va w with
  | none => none
  | some true => (ownRead s.own va.toNat w.bytes.toNat).map leWord
  | some false =>
    if 0x200000000 ≤ va then
      let fromIn := (cellIdx (c.ins.map fun q => (q.1, q.2.1)) va w).map fun i => iv.getD i 0
      match cellIdx c.outs va w with
      | some i => match s.out.getD i none with
        | some v => some v
        | none => fromIn
      | none => fromIn
    else
      let base := if P.p.version = .v3 then 0 else P.roVaddr
      if base ≤ va ∧ (va - base).toNat + w.bytes.toNat ≤ P.ro.size then
        some (readInput P.ro w (va - base).toNat)
      else none

def rstore (P : Prog) (c : CallSpec) (s : RSt) (va : UInt64) (w : MemWidth) (v : UInt64) :
    Option RSt :=
  match ownPlace P c va w with
  | none => none
  | some true => some { s with own := ownWrite s.own va.toNat v w.bytes.toNat }
  | some false =>
    match cellIdx c.outs va w with
    | some i => some { s with out := s.out.set! i (some (readM (fun j => byteOf v j) 0 w)) }
    | none => none

/-- The registers a return restores. -/
def retRegs {α : Type} (rs : Array α) (a b c d e : α) : Array α := ((((rs.set! 6 a).set! 7 b).set! 8 c).set! 9 d).set! 10 e

def RSt.go (s : RSt) (pc : Nat) : RSt := { s with pc := pc }

/-- Taken, the branch `x == 0` at `pc` leaves out a division by `x`. A compiler takes such a divisor for impossible, and
what the division would have set may be used all the same: a re-run stops there (`fx_skips_division`). -/
def skipsDivision (p : VerifiedProgram) (pc : Nat) (k : JmpCond) (x : Reg) (off : Int16) (imm : Int32) : Bool :=
  k == .eq && imm == 0 && 0 < off.toInt && off.toInt ≤ 32 && (List.range off.toInt.toNat).any fun q =>
    match p.insns[pc + 1 + q]! with
    | some (.alu64Reg op _ y) => (op == .div || op == .mod) && y == x
    | _ => false

/-- One instruction of a re-run callee: `none` when it leaves what was recorded, `inr` its return. -/
def rexec (P : Prog) (c : CallSpec) (iv : Array UInt64) (s : RSt) : Insn → Option (RSt ⊕ RSt)
  | .alu64Imm op d imm =>
    (evalAlu64 P.p.version op true (s.reg d) (sext32To64 imm)).map fun v => .inl ((s.set d v).go (s.pc + 1))
  | .alu64Reg op d r => (evalAlu64 P.p.version op false (s.reg d) (s.reg r)).map fun v => .inl ((s.set d v).go (s.pc + 1))
  | .alu32Imm op d imm =>
    (evalAlu32 P.p.version op true (s.reg d) (sext32To64 imm)).map fun v => .inl ((s.set d v).go (s.pc + 1))
  | .alu32Reg op d r => (evalAlu32 P.p.version op false (s.reg d) (s.reg r)).map fun v => .inl ((s.set d v).go (s.pc + 1))
  | .endian k d => some (.inl ((s.set d (evalEndian k (s.reg d))).go (s.pc + 1)))
  | .lddw d imm => some (.inl ((s.set d imm).go (s.pc + 2)))
  | .ldx w d r off => (rload P c iv s (s.reg r + offU off) w).map fun v => .inl ((s.set d v).go (s.pc + 1))
  | .stx w d r off => (rstore P c s (s.reg d + offU off) w (s.reg r)).map fun t => .inl (t.go (s.pc + 1))
  | .stImm w d off imm => (rstore P c s (s.reg d + offU off) w (sext32To64 imm)).map fun t => .inl (t.go (s.pc + 1))
  | .ja off => some (.inl (s.go (jumpTargetPc s.pc off)))
  | .jcc64Imm k d off imm =>
    if evalJcc64 k (s.reg d) (sext32To64 imm) = true ∧ skipsDivision P.p s.pc k d off imm = true then none
    else some (.inl (s.go (if evalJcc64 k (s.reg d) (sext32To64 imm) then jumpTargetPc s.pc off else s.pc + 1)))
  | .jcc64Reg k d r off => some (.inl (s.go (if evalJcc64 k (s.reg d) (s.reg r) then jumpTargetPc s.pc off else s.pc + 1)))
  | .jcc32Imm k d off imm => some (.inl (s.go (if evalJcc32 k (s.reg d) (sext32To64 imm) then jumpTargetPc s.pc off else s.pc + 1)))
  | .jcc32Reg k d r off => some (.inl (s.go (if evalJcc32 k (s.reg d) (s.reg r) then jumpTargetPc s.pc off else s.pc + 1)))
  | .callImm tgt =>
    if tgt ≥ P.p.numSlots ∨ P.p.insns[tgt]!.isNone ∨ s.frames.size ≥ 23 then none
    else
      let f : CallFrame := ⟨s.reg 6, s.reg 7, s.reg 8, s.reg 9, s.reg 10, s.pc + 1⟩
      some (.inl { s with regs := s.regs.set! 10 (s.reg 10 + callFrameBump P.p.version P.p.cfg), frames := s.frames.push f, pc := tgt })
  | .exit =>
    if s.frames.size > 0 then
      let f := s.frames.back!
      some (.inl { s with
        regs := retRegs s.regs f.savedR6 f.savedR7 f.savedR8 f.savedR9 f.savedR10, frames := s.frames.pop, pc := f.returnPc })
    else if s.out.all Option.isSome then some (.inr s) else none
  | .callSyscall _ | .callReg _ => none

def rstep (P : Prog) (c : CallSpec) (iv : Array UInt64) (s : RSt) : Option (RSt ⊕ RSt) :=
  if s.pc ≥ P.p.numSlots then none else
  match P.p.insns[s.pc]! with
  | none => none
  | some i => rexec P c iv s i

/-- Instructions left, instructions executed. -/
def rrun (P : Prog) (c : CallSpec) (iv : Array UInt64) : Nat → Nat → RSt → Option (Nat × RSt)
  | 0, _, _ => none
  | n + 1, k, s =>
    match rstep P c iv s with
    | none => none
    | some (.inr t) => some (k + 1, t)
    | some (.inl t) => rrun P c iv n (k + 1) t

/-- As `4 * FX_CALL_STEPS`. -/
def replayLimit : Nat := 24000

def replay (P : Prog) (c : CallSpec) (rv iv : Array UInt64) : Option (Nat × UInt64 × Array UInt64) :=
  (rrun P c iv replayLimit 0
    { pc := c.entry
      regs := #[0, rv.getD 0 0, rv.getD 1 0, rv.getD 2 0, rv.getD 3 0, rv.getD 4 0, 0, 0, 0, 0, c.r10]
      frames := #[], own := {}, out := Array.replicate c.outs.size none }).map
    fun (k, s) => (k, s.regs[0]!, (s.out.map fun v => v.getD 0) ++ (c.rets.map s.reg).toArray)

/-- A result in a cell. -/
theorem results_cell (out : Array (Option UInt64)) (l : List UInt64) {i : Nat} (h : i < out.size) :
    ((out.map fun v => v.getD 0) ++ l.toArray).getD i 0 = (out[i]!).getD 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (by simpa using h)]
  simp [h]

/-- A result in a register. -/
theorem results_reg (out : Array (Option UInt64)) (l : List UInt64) (j : Nat) :
    ((out.map fun v => v.getD 0) ++ l.toArray).getD (out.size + j) 0 = l.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (by simp)]
  simp [List.getD_eq_getElem?_getD]

/-! ### Addresses -/

/-- The first bump, as its distance from 255, that gives an address, and the address. -/
def findAddress (seeds pid : ByteArray) : Option (Nat × ByteArray) := pdaFind {} seeds pid 0 255

/-- The hash that is the address when it is no point of the curve. -/
def addressHash (seeds pid : ByteArray) : ByteArray := sha256 (seeds ++ pid ++ pdaMarker)

/-- The bytes of words, the low byte of each first. -/
def wordsBytes (ws : Array UInt64) : ByteArray := ⟨Array.ofFn (n := 8 * ws.size) fun i => byteOf (ws.getD (i.val / 8) 0) (i.val % 8)⟩

/-- The four words of a hash. -/
def hashWords (h : ByteArray) : Array UInt64 := (Array.range 4).map fun i => readM (fun j => h.get! j) (8 * i) .b8

/-- The address of the program after the first `n` bytes of `ws`, which are the seeds (`fx_pda_site`): the compute
units, the bump, the address. `none` when there is none. -/
def deriveWords (find : Bool) (n : Nat) (ws : Array UInt64) : Option (Nat × UInt64 × Array UInt64) :=
  let b := wordsBytes ws
  if find then
    match findAddress (b.extract 0 n) (b.extract n (n + 32)) with
    | some (k, h) => if h.size = 32 ∧ k < 255 then some (pdaUnits.toNat * (k + 1), (255 - k).toUInt64, hashWords h) else none
    | none => none
  else
    let h := addressHash (b.extract 0 n) (b.extract n (n + 32))
    if h.size = 32 ∧ ed25519OnCurve h = false then some (pdaUnits.toNat, 0, hashWords h) else none

/-- What a CALLF computes: its units, its `r0` and its results. -/
def CallSpec.eval (Ps : Array Prog) (c : CallSpec) (rv iv : Array UInt64) : Option (Nat × UInt64 × Array UInt64) :=
  match c.derive with
  | some (find, n) => deriveWords find n iv
  | none => (Ps[c.prog]?).bind fun P => replay P c rv iv

/-! ## The tape -/

structure FissionTape where
  consts : Array UInt64
  ops : Array FissionOp
  calls : Array CallSpec
  /-- The program whose data ROLOAD `p` reads. -/
  ros : Array Nat
  deriving Inhabited

structure TSt where
  vals : Array UInt64
  acca : Nat := 0
  accb : Nat := 0
  outs : Array UInt64 := #[]
  steps : Nat := 0
  stores : List (Nat × MemWidth × UInt64) := []
  units : UInt64 := 0

def TSt.v (s : TSt) (a : Nat) : UInt64 := s.vals.getD a 0
def TSt.push (s : TSt) (x : UInt64) : TSt := { s with vals := s.vals.push x }

/-- One operation of `fx_tape_run`. `none`: the path does not hold. -/
def tstep (Ps : Array Prog) (t : FissionTape) (M : Mem) (s : TSt) : FissionOp → Option TSt
  | .nop => some (s.push 0)
  | .load w a => some (s.push (readM M a w))
  | .bin op a b => some (s.push (op.eval (s.v a) (s.v b)))
  | .un op a => some (s.push (op.eval (s.v a)))
  | .call i =>
    match t.calls[i]? with
    | none => none
    | some c =>
      match c.eval Ps (c.regs.map s.v) (c.ins.map fun q => s.v q.2.2) with
      | none => none
      | some (k, r0, outs) => some { s.push r0 with outs := outs, steps := k }
  | .callout k i =>
    some (s.push (if k < (t.calls.getD i default).nres then s.outs.getD k 0 else s.steps.toUInt64))
  | .accz => some { s.push 0 with acca := 0, accb := 0 }
  | .acca a => some { s.push 0 with acca := (s.acca + (s.v a).toNat) % 2 ^ 128 }
  | .accb a => some { s.push 0 with accb := (s.accb + (s.v a).toNat) % 2 ^ 128 }
  | .acceq => some (s.push (bit (s.acca == s.accb)))
  | .guard a pol => if (s.v a != 0) = pol then some (s.push 0) else none
  | .store w a at' => some { s.push 0 with stores := (at', w, s.v a) :: s.stores }
  | .out a slot => some { s.push 0 with units := if slot = 0 then s.v a else s.units }
  | .roload w a p =>
    match Ps[t.ros.getD p 0]? with
    | none => none
    | some P =>
      let base := if P.p.version = .v3 then 0 else P.roVaddr
      if base ≤ s.v a ∧ (s.v a - base).toNat + w.bytes.toNat ≤ P.ro.size then
        some (s.push (readInput P.ro w (s.v a - base).toNat))
      else none
  | .range a b c => if s.v a - s.v b ≤ s.v c then some (s.push (s.v a)) else none
  | .loadx w at' b => some (s.push (readM M (atx at' (s.v b)) w))
  | .storex w a b at' => some { s.push 0 with stores := (atx at' (s.v b), w, s.v a) :: s.stores }

def trun (Ps : Array Prog) (t : FissionTape) (M : Mem) : List FissionOp → TSt → Option TSt
  | [], s => some s
  | o :: l, s => (tstep Ps t M s o).bind (trun Ps t M l)

/-- Stores, the newest first in the list, applied oldest first. -/
def applyStores (M : Mem) : List (Nat × MemWidth × UInt64) → Mem
  | [] => M
  | (a, w, v) :: l => writeM (applyStores M l) a w v

/-- **The tape on the accounts' memory**: `none` when the path does not hold, else the memory it
leaves and the compute units of the transaction. -/
def evalTape (Ps : Array Prog) (t : FissionTape) (M : Mem) : Option (Mem × UInt64) :=
  (trun Ps t M t.ops.toList { vals := t.consts }).map fun s => (applyStores M s.stores, s.units)

/-! ## The instructions a tape stands for -/

/-- `len` input bytes from `off` on are the account bytes from `at'` on. -/
structure Span where
  off : Nat
  len : Nat
  at' : Nat
  deriving Repr, Inhabited, DecidableEq

/-- One program instruction: which program, how it is entered, and its input image: account bytes
where a span says so, and `base` everywhere else. -/
structure Frame where
  prog : Nat
  regs : Array UInt64
  stack : Nat
  heap : Nat
  base : ByteArray
  spans : Array Span
  deriving Inhabited

/-- The account byte input offset `j` holds. -/
def Frame.lay (f : Frame) (j : Nat) : Option Nat :=
  (f.spans.find? fun s => s.off ≤ j ∧ j < s.off + s.len).map fun s => s.at' + (j - s.off)

/-- The input offset that holds account byte `a`. -/
def Frame.pos (f : Frame) (a : Nat) : Option Nat :=
  (f.spans.find? fun s => s.at' ≤ a ∧ a < s.at' + s.len).map fun s => s.off + (a - s.at')

def Frame.image (f : Frame) (M : Mem) : ByteArray :=
  ⟨Array.ofFn (n := f.base.size) fun j => match f.lay j.val with
    | some a => M a
    | none => f.base.get! j.val⟩

/- Apply the last span first, so the first matching span still wins even
   for unordered, overlapping frames. Clip before iterating a span. -/
private def copySpan (M : Mem) (s : Span) : Nat → ByteArray → ByteArray
  | 0, b => b
  | k + 1, b => copySpan M s k (b.set! (s.off + k) (M (s.at' + k)))

private theorem copySpan_size (M : Mem) (s : Span) (k : Nat) (b : ByteArray) :
    (copySpan M s k b).size = b.size := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => rw [copySpan, ih, ByteArray.size_set!]

private theorem copySpan_get (M : Mem) (s : Span) (k : Nat) (b : ByteArray) (j : Nat)
    (hj : j < b.size) (hk : j < (copySpan M s k b).size) :
    (copySpan M s k b)[j] =
      if s.off ≤ j ∧ j < s.off + k then M (s.at' + (j - s.off)) else b[j] := by
  induction k generalizing b with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ k ih =>
    simp only [copySpan] at hk ⊢
    rw [ih _ (by rw [ByteArray.size_set!]; exact hj) hk]
    have e : ∀ (i : Nat) (v : UInt8) (hi : j < (b.set! i v).size),
        (b.set! i v)[j] = if i = j then v else b[j] := by
      intro i v hi
      exact Array.getElem_setIfInBounds (xs := b.data) (i := i) (a := v) hj
    rw [e]
    by_cases h : s.off + k = j
    · subst j
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right h]
      split <;> split <;> first | rfl | omega

private def paint (M : Mem) (s : Span) (b : ByteArray) : ByteArray :=
  copySpan M s (min s.len (b.size - s.off)) b

private theorem paint_size (M : Mem) (ss : List Span) (b : ByteArray) :
    (ss.foldr (paint M) b).size = b.size := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [List.foldr_cons, paint, copySpan_size, ih]

private theorem paint_get (M : Mem) (ss : List Span) (b : ByteArray) (j : Nat)
    (hj : j < b.size) (hk : j < (ss.foldr (paint M) b).size) :
    (ss.foldr (paint M) b)[j] =
      match ss.find? (fun s => s.off ≤ j ∧ j < s.off + s.len) with
      | some s => M (s.at' + (j - s.off))
      | none => b.get! j := by
  induction ss with
  | nil => exact (getElem!_pos b.data j hj).symm
  | cons s ss ih =>
    simp only [List.foldr_cons, paint] at hk ⊢
    have ht : j < (ss.foldr (paint M) b).size := by rw [paint_size]; exact hj
    rw [copySpan_get M s _ _ _ ht, ih ht, List.find?_cons]
    by_cases h : s.off ≤ j ∧ j < s.off + s.len
    · rw [ite_eq_left (by omega), decide_eq_true h]
    · rw [ite_eq_right (by omega), decide_eq_false h]

def Frame.imageFast (f : Frame) (M : Mem) : ByteArray :=
  f.spans.foldr (paint M) f.base

@[csimp] theorem Frame.image_eq_fast : Frame.image = Frame.imageFast := by
  funext f M
  unfold Frame.image Frame.imageFast
  rw [← Array.foldr_toList]
  apply ByteArray.ext_getElem
  · rw [paint_size]; exact Array.size_ofFn
  · intro j h1 h2
    have hj : j < f.base.size := by rw [paint_size] at h2; exact h2
    rw [paint_get M _ _ _ hj]
    change (Array.ofFn _)[j]'h1 = _
    rw [Array.getElem_ofFn]
    simp only [Frame.lay, Array.find?_toList]
    cases f.spans.find? (fun s => decide (s.off ≤ j ∧ j < s.off + s.len)) <;> rfl

def Frame.back (f : Frame) (M : Mem) (img : ByteArray) : Mem := fun a =>
  match f.pos a with
  | some j => img.get! j
  | none => M a

def Frame.entry (f : Frame) (P : Prog) (M : Mem) (cu : Int64) : VmState :=
  { regs := f.regs, pc := P.p.entryPc, cu := cu, frames := #[]
    mem := {
      rodata := { vaddr := if P.p.version = .v3 then 0 else P.roVaddr, data := P.ro, writable := false }
      stack := { vaddr := 0x200000000, data := zeroByteArray f.stack, writable := true }
      heap := { vaddr := 0x300000000, data := zeroByteArray f.heap, writable := true }
      input := { vaddr := 0x400000000, data := f.image M, writable := true } } }

/-- How the instructions end. `failed`: the last one that ran returned `r0`, not zero, and the
accounts are as they were before the first. -/
inductive Result where
  | done (M : Mem) (cu : Int)
  | failed (i : Nat) (r0 : UInt64) (cu : Int)

end Trjitt.Decompile.FissionCert
