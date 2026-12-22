import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Emit.X64Avx512Encoder
import Trjitt.Backend.Simd8Select
import Trjitt.Backend.X64CodeBuf

/-!
# Native 8-lane lockstep sBPF → x86-64 AVX-512 compiler (`Trjitt.Backend.X64Simd8Emit`)

Compiles a `VerifiedProgram` to machine code that runs eight independent sBPF machines at once.

## Machine state

* `r0..r10` live in `zmm0..zmm10`, one 64-bit lane per machine; the compute meter is `zmm11`.
* `k7` is the set of lanes still running, `k6` its complement. `k1` is the set of lanes executing
  the current block in split mode.
* `rbx` is the runtime structure (`TrjittSimd8Rt` in `ffi/trjitt_simd8.c`; the `Rt.*` offsets
  below are checked against it by `_Static_assert`), `r12` the transposed arena, `r14` the
  per-tile lane masks, `r15` the constant pool, `rbp` / `r13` the hoisted frame base.

## Two versions of every block

* **Unified** (`U`): every running lane is in this block. Register writes are unmasked, branches
  that all lanes agree on are direct jumps, and nothing touches the pending-lane table.
* **Split** (`S`): the lanes in `k1` are here and others wait elsewhere. Register writes are
  merge-masked with `{k1}`; a terminator records each successor's lanes in the pending table and
  goes to the dispatcher, which runs the lowest-numbered pending block. A split head whose lanes
  are all the running lanes jumps to the unified version.

A unified conditional branch that the lanes disagree on is where execution splits.

## Memory

Guest stack, heap and input bytes are served from a transposed arena: the eight lanes' copies of
guest word `w` are the eight quadwords of one 64-byte line `arena + 64 * w`. A 64-byte guest
span is a *tile* (eight lines); `meta[2 * tile]` holds the lanes whose copy is present and
`meta[2 * tile + 1]` the lanes allowed to store there. An access whose base pointer is the same
in every lane, lands in a tile with the needed bits and does not cross a word is one line
load or store. Anything else calls the runtime, which executes that instruction per lane with the
scalar semantics and fills the tile for next time.

## What is not native

Division and remainder, the `v2` high multiplies, calls, `exit`, syscalls and accesses that fail
the checks above run in the runtime's scalar step. Compute units are charged per block on entry;
lanes without enough for the whole block are finished by the runtime instruction by instruction.
-/

namespace Trjitt.Backend.X64Simd8Emit

open Trjitt Trjitt.Sbpf
open Trjitt.Emit.X64Avx512Encoder
open Trjitt.Backend.Simd8Select
open Trjitt.Emit.X64Encoder (X64Reg X64AluOp X64ShiftOp X64Cond)
open Trjitt.Backend.X64CodeBuf
open Trjitt.Tactics.FrameSpec (CodeBuf)

/-! ## Runtime structure offsets (`TrjittSimd8Rt`) -/

namespace Rt
def reg (i : Nat) : Int := 64 * i
def cu : Int := 64 * 11
def shufBe16 : Int := 0x400
def shufBe32 : Int := 0x440
def shufBe64 : Int := 0x480
def pend    : Int := 0x4C0
def sum     : Int := 0x4C8
def arena   : Int := 0x4D0
def tileMeta : Int := 0x4D8
def pool    : Int := 0x4E0
def blkTab  : Int := 0x4E8
def fnStep  : Int := 0x4F0
def fnTerm  : Int := 0x4F8
def fnCu    : Int := 0x500
def live    : Int := 0x508
def cur     : Int := 0x510
def nSumW   : Int := 0x518
def span    : Int := 0x520
def aoff    : Int := 0x538
def cM32    : Int := 0x550
def c63     : Int := 0x558
def cM8     : Int := 0x560
def cM16    : Int := 0x568
def argMask : Int := 0x570
def fnFill  : Int := 0x578
def uDepth  : Int := 0x580
def maxDepth : Int := 0x588
def frames  : Int := 0x590
def pcUTab  : Int := 0x598
def nDispatch : Int := 0x5A0
end Rt

/-! ## Registers -/

def gp (n : Nat) : X64Reg := ⟨n % 16, Nat.mod_lt _ (by decide)⟩

def RAX : Nat := 0
def RCX : Nat := 1
def RDX : Nat := 2
def RBX : Nat := 3
def RSP : Nat := 4
def RBP : Nat := 5
def RSI : Nat := 6
def RDI : Nat := 7
def R8  : Nat := 8
def R9  : Nat := 9
def R12 : Nat := 12
def R13 : Nat := 13
def R14 : Nat := 14
def R15 : Nat := 15

/-- `zmm` holding the compute meter. -/
def zCu : Nat := 11
/-- Scratch vectors beyond the two the lane-operation selection uses (`zT0`, `zT1`). -/
def zT2 : Nat := 18
def zT3 : Nat := 19
def zT4 : Nat := 20
def zT5 : Nat := 21

/-! ## Emission state -/

/-- Out-of-line call into the runtime's scalar step for `count` instructions starting at `pc`. -/
structure Stub where
  label  : UInt32
  pc     : Nat
  cuFix  : Nat
  count  : Nat
  resume : UInt32
  uni    : Bool
  deriving Inhabited

/-- Out-of-line code that splits a unified conditional branch into pending lane sets. -/
structure SplitStub where
  label : UInt32
  blk   : Nat
  tgt   : Nat
  fall  : Nat
  deriving Inhabited

/-- Out-of-line call that finishes lanes without the compute units for a whole block. -/
structure CuStub where
  label  : UInt32
  pc     : Nat
  resume : UInt32
  uni    : Bool
  deriving Inhabited

/-- Out-of-line tile fill: copy the lanes' columns of one tile into the arena without leaving
    vector state, then retry the access; on failure fall to the scalar step at `slow`. -/
structure FillStub where
  label    : UInt32
  retry    : UInt32
  slow     : UInt32
  /-- `some off`: the tile is at `rbp + off`; `none`: its arena offset is in `rcx`. -/
  frameOff : Option Int
  store    : Bool
  uni      : Bool
  deriving Inhabited

structure St where
  cb     : CodeBuf := {}
  labels : Array UInt32 := #[]
  pool   : Array UInt64 := #[]
  poolIx : Std.HashMap UInt64 Nat := {}
  stubs  : Array Stub := #[]
  splits : Array SplitStub := #[]
  cus    : Array CuStub := #[]
  fills  : Array FillStub := #[]
  deriving Inhabited

abbrev M := StateM St

/-- Append bytes, taking the buffer out of the state first so the push is in place. -/
@[inline] def raw (f : ByteArray → ByteArray) : M Unit :=
  modify fun s =>
    match s with
    | ⟨cb, labels, pool, poolIx, stubs, splits, cus, fills⟩ =>
      ⟨cb.withBytes f, labels, pool, poolIx, stubs, splits, cus, fills⟩

@[inline] def cbm (f : CodeBuf → CodeBuf) : M Unit :=
  modify fun s =>
    match s with
    | ⟨cb, labels, pool, poolIx, stubs, splits, cus, fills⟩ =>
      ⟨f cb, labels, pool, poolIx, stubs, splits, cus, fills⟩

def unbound : UInt32 := 0xFFFFFFFF

def newLabel : M UInt32 :=
  modifyGet fun s => (s.labels.size.toUInt32, { s with labels := s.labels.push unbound })

def bindLabel (l : UInt32) : M Unit :=
  modify fun s => { s with labels := s.labels.set! l.toNat s.cb.bytes.size.toUInt32 }

/-- Constant-pool operand `[r15 + 8 * index]` for `v`. -/
def poolMem (v : UInt64) : M Mem :=
  modifyGet fun s =>
    match s.poolIx.get? v with
    | some i => ({ base := R15, disp := Int.ofNat (8 * i) }, s)
    | none =>
      let i : Nat := s.pool.size
      ({ base := R15, disp := Int.ofNat (8 * i) },
        { s with pool := s.pool.push v, poolIx := s.poolIx.insert v i })

def rtMem (off : Int) : Mem := { base := RBX, disp := off }

/-! ## Scalar glue -/

def jmpL (l : UInt32) : M Unit := cbm (emitJmpFixup · l)
def jccL (cc : X64Cond) (l : UInt32) : M Unit := cbm (emitJccFixup · cc l)
def callL (l : UInt32) : M Unit := cbm (emitCallFixup · l)
def movRI32 (r : Nat) (v : Nat) : M Unit := cbm (emitMov32ri · (gp r) v.toUInt32)
def movRR (d s : Nat) : M Unit := cbm (emitMov64rr · (gp d) (gp s))
def movRR32 (d s : Nat) : M Unit := cbm (emitMov32rr · (gp d) (gp s))
def movRM (r : Nat) (m : Mem) : M Unit := raw (movRegMem64 · r m)
def shrI (r : Nat) (n : Nat) : M Unit := cbm (emitShift64imm · .shr (gp r) n.toUInt8)
def shlI32 (r : Nat) (n : Nat) : M Unit := cbm (emitShift32imm · .shl (gp r) n.toUInt8)
def aluRI (op : X64AluOp) (r : Nat) (v : Int) : M Unit := cbm (emitAlu64ri32 · op (gp r) (Int32.ofInt v))
def aluRI32 (op : X64AluOp) (r : Nat) (v : Int) : M Unit := cbm (emitAlu32ri32 · op (gp r) (Int32.ofInt v))

/-! ## Vector helpers -/

/-- How a block version predicates: `k` on guest-register writes, `kc` on lane checks. -/
structure Mode where
  uni : Bool
  deriving Inhabited

def Mode.k (m : Mode) : Nat := if m.uni then 0 else 1
def Mode.kc (m : Mode) : Nat := if m.uni then 7 else 1

/-- `op dst {k}, v, rhs`, with a constant read from the pool by embedded broadcast. -/
def vop (op : EvexOp) (dst v : Nat) (rhs : LSrc) (k : Nat := 0) : M Unit :=
  match rhs with
  | .reg z => raw (evexRR op · dst v z k)
  | .const c => do
    let m ← poolMem c
    raw (evexRM op · dst v m k false true)

def vrr (op : EvexOp) (dst v src : Nat) (k : Nat := 0) : M Unit := raw (evexRR op · dst v src k)

/-- `vpsllq / vpsrlq / vpsraq dst {k}, src, imm`. -/
def vshiftI (op : EvexOp) (ext : Nat) (dst src imm : Nat) (k : Nat := 0) : M Unit :=
  raw (evexRRI op · ext dst src imm k)

def vmov (dst src : Nat) (k : Nat := 0) : M Unit := raw (evexRR Op.vmovdqa64Ld · dst 0 src k)

def vbroadcastImm (dst : Nat) (c : UInt64) (k : Nat := 0) : M Unit := do
  let m ← poolMem c
  raw (evexRM Op.vpbroadcastq · dst 0 m k)

def sext32 (imm : Int32) : UInt64 := sext32To64 imm

def binEvex : LBin → EvexOp
  | .add => Op.vpaddq | .sub => Op.vpsubq | .mullq => Op.vpmullq | .muludq => Op.vpmuludq
  | .and => Op.vpandq | .or => Op.vporq | .xor => Op.vpxorq
  | .sllv => Op.vpsllvq | .srlv => Op.vpsrlvq | .srav => Op.vpsravq

/-- Encode one lane operation of `Simd8Select`. A masked operation is merge-masked with the
    current-lane opmask in split mode and unmasked in unified mode, where every running lane is
    current. `bswap` goes through `zT2`, which the selection never names. -/
def emitLOp (m : Mode) : LOp → M Unit
  | .bin op dst a b masked => vop (binEvex op) dst a b (if masked then m.k else 0)
  | .sh op dst a n masked =>
    let k := if masked then m.k else 0
    match op with
    | .sll => vshiftI Op.vpshiftqImm Op.extSll dst a n k
    | .srl => vshiftI Op.vpshiftqImm Op.extSrl dst a n k
    | .sra => vshiftI Op.vpsraqImm Op.extSra dst a n k
  | .mov dst (.reg z) masked => vmov dst z (if masked then m.k else 0)
  | .mov dst (.const c) masked => vbroadcastImm dst c (if masked then m.k else 0)
  | .bswap bits dst a masked => do
    let tbl := if bits == 16 then Rt.shufBe16 else if bits == 32 then Rt.shufBe32 else Rt.shufBe64
    raw (evexRM Op.vpshufb · zT2 a (rtMem tbl))
    vmov dst zT2 (if masked then m.k else 0)

def emitLOps (m : Mode) (ops : List LOp) : M Unit := ops.forM (emitLOp m)

/-- ALU instruction. Returns `false` when the operation is left to the runtime. -/
def alu (ver : Version) (m : Mode) (is64 : Bool) (op : AluOp) (d : Nat) (rhs : LSrc)
    (isImm : Bool) : M Bool :=
  match (if is64 then alu64Sel ver op d rhs isImm else alu32Sel ver op d rhs isImm) with
  | some ops => do emitLOps m ops; return true
  | none => return false

def cmpEvex : LCmp → Option (EvexOp × CmpPred)
  | .eq => some (Op.vpcmpq, .eq) | .ne => some (Op.vpcmpq, .ne)
  | .ult => some (Op.vpcmpuq, .lt) | .ule => some (Op.vpcmpuq, .le)
  | .ugt => some (Op.vpcmpuq, .nle) | .uge => some (Op.vpcmpuq, .nlt)
  | .slt => some (Op.vpcmpq, .lt) | .sle => some (Op.vpcmpq, .le)
  | .sgt => some (Op.vpcmpq, .nle) | .sge => some (Op.vpcmpq, .nlt)
  | .test => none

/-- Branch predicate into `k2`, restricted to the lanes of `m.kc`. -/
def jccMask (m : Mode) (is64 : Bool) (c : JmpCond) (d : Nat) (rhs : LSrc) : M Unit := do
  let sel := jccSel is64 c d rhs
  emitLOps m sel.prep
  match cmpEvex sel.cmp with
  | none => vop Op.vptestmq 2 sel.a sel.b m.kc
  | some (op, p) =>
    match sel.b with
    | .reg z => raw (evexRRI op · 2 sel.a z p.imm m.kc)
    | .const v => do
      let mem ← poolMem v
      raw (evexRMI op · 2 sel.a mem p.imm m.kc false true)

/-! ## Memory -/

def stub (m : Mode) (pc cuFix count : Nat) (resume : UInt32) : M UInt32 := do
  let l ← newLabel
  modify fun s => { s with stubs := s.stubs.push { label := l, pc, cuFix, count, resume, uni := m.uni } }
  return l

/-- Label of a fill stub for the access being emitted (see `FillStub`). -/
def fillStub (m : Mode) (retry slow : UInt32) (frameOff : Option Int) (store : Bool) : M UInt32 := do
  let l ← newLabel
  modify fun s => { s with fills := s.fills.push { label := l, retry, slow, frameOff, store, uni := m.uni } }
  return l

/-- Jump to `l` unless every lane of `m.kc` has its bit in the tile byte at `mem`. -/
def tileCheck (m : Mode) (mem : Mem) (l : UInt32) : M Unit := do
  raw (vexRM Op.kmovbLd · 2 mem)
  raw (vexRR Op.kandnb · 2 2 m.kc)
  raw (vexRR Op.kortestb · 2 0 2)
  jccL .ne l

/-- Constant vector with the low `w` bytes set in every lane (`w < 8`). -/
def widthMask (w : Nat) : Nat := if w == 1 then zM8 else if w == 2 then zM16 else zM32

/-- Load `w` bytes from the line at `line`, starting `byteOff` bytes into each lane, into guest
    register `d`. `byteOff + w ≤ 8`. -/
def loadLine (m : Mode) (w : Nat) (d : Nat) (line : Mem) (byteOff : Nat) : M Unit := do
  if w == 8 then
    raw (evexRM Op.vmovdqa64Ld · d 0 line m.k)
  else if byteOff == 0 then
    raw (evexRM Op.vpandq · d (widthMask w) line m.k)
  else if byteOff + w == 8 then
    raw (evexRMI Op.vpshiftqImm · Op.extSrl d line (8 * byteOff) m.k)
  else
    raw (evexRMI Op.vpshiftqImm · Op.extSrl zT2 line (8 * byteOff))
    vrr Op.vpandq d zT2 (widthMask w) m.k

/-- Store the low `w` bytes of `src` into the line at `line`, `byteOff` bytes into each lane. -/
def storeLine (m : Mode) (w : Nat) (src : Nat) (line : Mem) (byteOff : Nat) : M Unit := do
  if w == 8 then
    raw (evexRM Op.vmovdqa64St · src 0 line m.k)
  else
    let (v, msk) ← (do
      if byteOff == 0 then pure (src, widthMask w)
      else
        vshiftI Op.vpshiftqImm Op.extSll zT3 src (8 * byteOff)
        vshiftI Op.vpshiftqImm Op.extSll zT4 (widthMask w) (8 * byteOff)
        pure (zT3, zT4) : M (Nat × Nat))
    raw (evexRM Op.vmovdqa64Ld · zT2 0 line)
    -- zT2 := msk ? v : zT2
    raw (evexRRI Op.vpternlogq · zT2 v msk 0xD8 m.k)
    raw (evexRM Op.vmovdqa64St · zT2 0 line)

/-- Value stored by a store instruction. -/
inductive StoreSrc where
  | reg (z : Nat)
  | imm (v : UInt64)

def storeSrcReg (s : StoreSrc) : M Nat :=
  match s with
  | .reg z => pure z
  | .imm v => do vbroadcastImm zT5 v; pure zT5

/-- `(vpcompressq, vpbroadcastq, vpcmpq ne)`: leaves the base pointer of the lowest lane of
    `m.kc` in `rax` and jumps to `l` when another lane of `m.kc` holds a different one. -/
def uniformBase (m : Mode) (base : Nat) (l : UInt32) : M Unit := do
  raw (evexRR Op.vpcompressq · base 0 zT0 m.kc true)
  raw (evexRR Op.vpbroadcastq · zT1 0 zT0)
  raw (evexRRI Op.vpcmpq · 2 base zT1 CmpPred.ne.imm m.kc)
  raw (vexRR Op.kortestb · 2 0 2)
  jccL .ne l
  raw (evexRR Op.vmovqToGpr · zT0 0 RAX)

/-- Access through an arbitrary base register. -/
def memDynamic (m : Mode) (w : Nat) (base : Nat) (off : Int) (isStore : Bool)
    (d : Nat) (src : StoreSrc) (slow : UInt32) : M Unit := do
  let retry ← newLabel
  bindLabel retry
  let fill ← fillStub m retry slow none isStore
  uniformBase m base slow
  if off != 0 then aluRI .add RAX off
  -- rdx := region slot (stack 0, heap 1, input 2); rcx := offset in the region
  movRR RDX RAX
  shrI RDX 32
  aluRI32 .sub RDX 2
  aluRI32 .cmp RDX 2
  jccL .a slow
  movRR32 RCX RAX
  raw (cmpRegMem64 · RCX { base := RBX, index := some RDX, scale := 3, disp := Rt.span })
  jccL .ae slow
  raw (addRegMem64 · RCX { base := RBX, index := some RDX, scale := 3, disp := Rt.aoff })
  movRR RDX RCX
  shrI RDX 6
  tileCheck m { base := R14, index := some RDX, scale := 1, disp := if isStore then 1 else 0 } fill
  movRR32 RDX RCX
  aluRI32 .and RDX 7
  if w == 8 then
    jccL .ne slow
  else
    aluRI32 .cmp RDX (8 - (w : Int))
    jccL .a slow
  aluRI .and RCX (-8)
  let line : Mem := { base := R12, index := some RCX, scale := 3 }
  if w == 8 then
    if isStore then
      let s ← storeSrcReg src
      storeLine m 8 s line 0
    else loadLine m 8 d line 0
  else
    -- shift count := 8 * (address mod 8), in the low quadword of an xmm
    shlI32 RDX 3
    raw (evexRR Op.vmovqFromGpr · zT3 0 RDX)
    if isStore then
      let s ← storeSrcReg src
      raw (evexRR Op.vpsllqX · zT4 s zT3)
      raw (evexRR Op.vpsllqX · zT1 (widthMask w) zT3)
      raw (evexRM Op.vmovdqa64Ld · zT2 0 line)
      raw (evexRRI Op.vpternlogq · zT2 zT4 zT1 0xD8 m.k)
      raw (evexRM Op.vmovdqa64St · zT2 0 line)
    else
      raw (evexRM Op.vmovdqa64Ld · zT2 0 line)
      raw (evexRR Op.vpsrlqX · zT2 zT2 zT3)
      vrr Op.vpandq d zT2 (widthMask w) m.k

/-- Establish `rbp` (arena offset of `r10`) and `r13` (its tile) for this block, or jump to
    `deopt`, when the lanes' frame pointers differ or are not a 64-byte-aligned stack address. -/
def hoistFrame (m : Mode) (deopt : UInt32) : M Unit := do
  uniformBase m 10 deopt
  movRR RDX RAX
  shrI RDX 32
  aluRI32 .cmp RDX 2
  jccL .ne deopt
  cbm (emitTest32ri32 · (gp RAX) 63)
  jccL .ne deopt
  movRR32 RBP RAX
  raw (cmpRegMem64 · RBP (rtMem Rt.span))
  jccL .a deopt
  raw (addRegMem64 · RBP (rtMem Rt.aoff))
  movRR R13 RBP
  shrI R13 6

/-- Access at a constant offset from the hoisted frame pointer. `off` is the guest offset. -/
def memFrame (m : Mode) (w : Nat) (off : Int) (isStore : Bool) (d : Nat) (src : StoreSrc)
    (slow : UInt32) : M Unit := do
  let byteOff := (off % 8).toNat
  if byteOff + w > 8 then
    jmpL slow
  else
    let retry ← newLabel
    bindLabel retry
    let fill ← fillStub m retry slow (some off) isStore
    tileCheck m { base := R14, index := some R13, scale := 1,
                  disp := 2 * (off / 64) + (if isStore then 1 else 0) } fill
    let line : Mem := { base := R12, index := some RBP, scale := 3, disp := 64 * (off / 8) }
    if isStore then
      let s ← storeSrcReg src
      storeLine m w s line byteOff
    else loadLine m w d line byteOff

/-! ## Block emission -/

/-- Label numbering: four fixed labels per block (the pseudo-block `nb` handles running off the
    end of the program), then the shared routines. -/
structure Labels where
  nb       : Nat
  dispatch : UInt32
  epilogue : UInt32
  stepU    : UInt32
  stepS    : UInt32
  cuU      : UInt32
  cuS      : UInt32
  termU    : UInt32
  termS    : UInt32

def Labels.headS (_L : Labels) (b : Nat) : UInt32 := b.toUInt32
def Labels.headU (L : Labels) (b : Nat) : UInt32 := (L.nb + 1 + b).toUInt32
def Labels.termOfU (L : Labels) (b : Nat) : UInt32 := (2 * (L.nb + 1) + b).toUInt32
def Labels.termOfS (L : Labels) (b : Nat) : UInt32 := (3 * (L.nb + 1) + b).toUInt32
def Labels.head (L : Labels) (m : Mode) (b : Nat) : UInt32 := if m.uni then L.headU b else L.headS b
def Labels.termOf (L : Labels) (m : Mode) (b : Nat) : UInt32 :=
  if m.uni then L.termOfU b else L.termOfS b

/-- Record the lanes of opmask `k` as pending at block `b` (split mode). `rax` holds the pending
    table and `rdx` the summary bitmap. -/
def addPending (k b : Nat) : M Unit := do
  raw (vexRR Op.kmovbToGpr · RCX 0 k)
  raw (gprRM · false 0x08 RCX { base := RAX, disp := b })
  raw (orMem8Imm · { base := RDX, disp := b / 8 } (2 ^ (b % 8)))

/-- Leave the current block in split mode: resume at the lowest pending block from `start`. -/
def toDispatch (L : Labels) (start : Nat) : M Unit := do
  movRI32 RAX start
  jmpL L.dispatch

/-- Control transfer to one successor block. -/
def gotoBlock (L : Labels) (m : Mode) (b tgt : Nat) : M Unit := do
  if m.uni then
    jmpL (L.headU tgt)
  else
    movRM RAX (rtMem Rt.pend)
    movRM RDX (rtMem Rt.sum)
    addPending 1 tgt
    toDispatch L (min tgt (b + 1))

/-- Conditional transfer on the mask in `k2`. -/
def branchBlocks (L : Labels) (m : Mode) (b tgt fall : Nat) : M Unit := do
  if m.uni then
    -- all running lanes taken: `k2 ∨ k6` is all ones
    raw (vexRR Op.kortestb · 2 0 6)
    jccL .b (L.headU tgt)
    raw (vexRR Op.kortestb · 2 0 2)
    let l ← newLabel
    modify fun s => { s with splits := s.splits.push { label := l, blk := b, tgt, fall } }
    jccL .ne l
    jmpL (L.headU fall)
  else
    raw (vexRR Op.kandnb · 3 2 1)
    movRM RAX (rtMem Rt.pend)
    movRM RDX (rtMem Rt.sum)
    addPending 2 tgt
    addPending 3 fall
    toDispatch L (min (min tgt fall) (b + 1))

/-- Arena address of call-frame record `depth` (in `dReg`) into `rdx`. A record is six lines:
    `r6..r9`, `r10` and the return pc. -/
def frameAddr (dReg : Nat) : M Unit := do
  cbm (emitLea64Sib · (gp RDX) (gp dReg) (gp dReg) ⟨1, by decide⟩)
  cbm (emitShift64imm · .shl (gp RDX) 7)
  raw (addRegMem64 · RDX (rtMem Rt.frames))

/-- Unified-mode call to the block at `tgt`: when every running lane is at the same call depth
    and one more frame fits, push `r6..r10` and the return pc as six lines and jump. Anything
    else goes to `helper`. -/
def callNative (retPc : Nat) (bump : UInt64) (tgt : UInt32) (helper : UInt32) : M Unit := do
  movRM RAX (rtMem Rt.uDepth)
  cbm (emitTest64rr · (gp RAX) (gp RAX))
  jccL .s helper
  cbm (emitLea64Disp · (gp RCX) (gp RAX) 1)
  raw (cmpRegMem64 · RCX (rtMem Rt.maxDepth))
  jccL .ae helper
  frameAddr RAX
  for i in [0:5] do
    raw (evexRM Op.vmovdqa64St · (6 + i) 0 { base := RDX, disp := 64 * (i : Int) })
  vbroadcastImm zT0 retPc.toUInt64
  raw (evexRM Op.vmovdqa64St · zT0 0 { base := RDX, disp := 320 })
  cbm (emitMov64mr · (gp RBX) (Int32.ofInt Rt.uDepth) (gp RCX))
  if bump != 0 then vop Op.vpaddq 10 10 (.const bump)
  jmpL tgt

/-- Unified-mode return: when every running lane is at the same non-zero depth and has the same
    return pc, pop the frame and jump to the unified head of the return block. -/
def exitNative (helper : UInt32) : M Unit := do
  movRM R9 (rtMem Rt.uDepth)
  cbm (emitTest64rr · (gp R9) (gp R9))
  jccL .le helper
  aluRI .sub R9 1
  frameAddr R9
  raw (evexRM Op.vmovdqa64Ld · zT2 0 { base := RDX, disp := 320 })
  uniformBase { uni := true } zT2 helper
  for i in [0:5] do
    raw (evexRM Op.vmovdqa64Ld · (6 + i) 0 { base := RDX, disp := 64 * (i : Int) })
  cbm (emitMov64mr · (gp RBX) (Int32.ofInt Rt.uDepth) (gp R9))
  movRM R8 (rtMem Rt.pcUTab)
  raw (jmpMem · { base := R8, index := some RAX, scale := 3 })

/-- Hand a control instruction to the runtime. -/
def termHelper (L : Labels) (m : Mode) (pc : Nat) : M Unit := do
  movRI32 RSI pc
  jmpL (if m.uni then L.termU else L.termS)

def blockOf (p : VerifiedProgram) (nb pc : Nat) : Option Nat :=
  if pc ≥ p.numSlots then some nb
  else match p.pcToBlock[pc]? with
    | some (some b) => some b
    | _ => none

def writesReg : Insn → Option Reg
  | .alu64Imm _ d _ | .alu64Reg _ d _ | .alu32Imm _ d _ | .alu32Reg _ d _ => some d
  | .endian _ d | .lddw d _ | .ldx _ d _ _ => some d
  | _ => none

/-- One version of one basic block. -/
def emitBlock (p : VerifiedProgram) (L : Labels) (m : Mode) (b : Nat) : M Unit := do
  let blk := p.blocks[b]!
  let n := blk.insnCount
  if m.uni then
    bindLabel (L.headU b)
  else
    bindLabel (L.headS b)
    let go ← newLabel
    movRM RAX (rtMem Rt.pend)
    raw (vexRM Op.kmovbLd · 1 { base := RAX, disp := b })
    raw (movMem8Imm · { base := RAX, disp := b } 0)
    movRM RAX (rtMem Rt.sum)
    raw (andMem8Imm · { base := RAX, disp := b / 8 } (255 - 2 ^ (b % 8)))
    -- No lane here (the summary bit can be stale): move on. This comes first: with no lane
    -- running at all, `k1 = k7 = 0` must not enter the unified version.
    raw (vexRR Op.kortestb · 1 0 1)
    jccL .ne go
    toDispatch L (b + 1)
    bindLabel go
    raw (vexRR Op.kxorb · 2 1 7)
    raw (vexRR Op.kortestb · 2 0 2)
    jccL .e (L.headU b)
  -- compute units for the whole block
  let cuMem ← poolMem n.toUInt64
  let cuStub ← newLabel
  let cuResume ← newLabel
  raw (evexRMI Op.vpcmpq · 2 zCu cuMem CmpPred.lt.imm m.kc false true)
  raw (vexRR Op.kortestb · 2 0 2)
  jccL .ne cuStub
  bindLabel cuResume
  modify fun s => { s with cus := s.cus.push { label := cuStub, pc := blk.startPc, resume := cuResume, uni := m.uni } }
  raw (evexRM Op.vpsubq · zCu zCu cuMem m.k false true)
  -- body
  let termL := L.termOf m b
  let hasTerm := ((p.insns[blk.endPc - 1]?.join).map Insn.isBlockTerminator).getD false
  let bodyCount := if hasTerm then n - 1 else n
  let mut fpValid := false
  let mut idx := 0
  let mut pc := blk.startPc
  let mut terminated := false
  while pc < blk.endPc && !terminated do
    match p.insns[pc]! with
    | none => pc := pc + 1
    | some insn =>
      let cuFix := n - 1 - idx
      -- run this instruction in the runtime, inline
      let viaRuntime : M Unit := do
        movRI32 RSI pc
        movRI32 RDX cuFix
        movRI32 R8 1
        callL (if m.uni then L.stepU else L.stepS)
      let mem (w : MemWidth) (base : Reg) (off : Int16) (isStore : Bool) (d : Nat)
          (src : StoreSrc) (fp : Bool) : M Bool := do
        let wb := w.bytes.toNat
        let resume ← newLabel
        let slow ← stub m pc cuFix 1 resume
        let mut fp := fp
        if base == 10 then
          if !fp then
            -- on failure the rest of the body, this instruction included, runs in the runtime
            let rest ← stub m pc cuFix (bodyCount - idx) termL
            hoistFrame m rest
            fp := true
          memFrame m wb off.toInt isStore d src slow
        else
          memDynamic m wb base.toNat off.toInt isStore d src slow
        bindLabel resume
        return fp
      match insn with
      | .alu64Imm op d imm =>
        if !(← alu p.version m true op d.toNat (.const (sext32 imm)) true) then viaRuntime
      | .alu64Reg op d s =>
        if !(← alu p.version m true op d.toNat (.reg s.toNat) false) then viaRuntime
      | .alu32Imm op d imm =>
        if !(← alu p.version m false op d.toNat (.const (sext32 imm)) true) then viaRuntime
      | .alu32Reg op d s =>
        if !(← alu p.version m false op d.toNat (.reg s.toNat) false) then viaRuntime
      | .endian kind d => emitLOps m (endianSel kind d.toNat)
      | .lddw d imm => vbroadcastImm d.toNat imm m.k
      | .ldx w d s off => fpValid ← mem w s off false d.toNat (.imm 0) fpValid
      | .stx w d s off => fpValid ← mem w d off true 0 (.reg s.toNat) fpValid
      | .stImm w d off imm => fpValid ← mem w d off true 0 (.imm (sext32 imm)) fpValid
      | .ja off =>
        bindLabel termL
        terminated := true
        match blockOf p L.nb (jumpTargetPc pc off) with
        | some t => gotoBlock L m b t
        | none => termHelper L m pc
      | .jcc64Imm c d off imm | .jcc32Imm c d off imm =>
        bindLabel termL
        terminated := true
        let is64 := match insn with | .jcc64Imm .. => true | _ => false
        match blockOf p L.nb (jumpTargetPc pc off), blockOf p L.nb (pc + 1) with
        | some t, some f =>
          if t == f then gotoBlock L m b t
          else
            jccMask m is64 c d.toNat (.const (sext32 imm))
            branchBlocks L m b t f
        | _, _ => termHelper L m pc
      | .jcc64Reg c d s off | .jcc32Reg c d s off =>
        bindLabel termL
        terminated := true
        let is64 := match insn with | .jcc64Reg .. => true | _ => false
        match blockOf p L.nb (jumpTargetPc pc off), blockOf p L.nb (pc + 1) with
        | some t, some f =>
          if t == f then gotoBlock L m b t
          else
            jccMask m is64 c d.toNat (.reg s.toNat)
            branchBlocks L m b t f
        | _, _ => termHelper L m pc
      | .callImm tgt =>
        bindLabel termL
        terminated := true
        let valid := tgt < p.numSlots && (p.insns[tgt]?.join).isSome
        match (if m.uni && valid then blockOf p L.nb tgt else none) with
        | some t =>
          let helper ← newLabel
          let bump : UInt64 :=
            if p.version.manualStackFrameBump then 0
            else if p.cfg.enableStackFrameGaps then (2 * p.cfg.stackFrameSize).toUInt64
            else p.cfg.stackFrameSize.toUInt64
          callNative (pc + 1) bump (L.headU t) helper
          bindLabel helper
          termHelper L m pc
        | none => termHelper L m pc
      | .exit =>
        bindLabel termL
        terminated := true
        if m.uni then
          let helper ← newLabel
          exitNative helper
          bindLabel helper
        termHelper L m pc
      | .callSyscall _ | .callReg _ =>
        bindLabel termL
        terminated := true
        termHelper L m pc
      if (writesReg insn) == some 10 then fpValid := false
      idx := idx + 1
      pc := pc + insn.slots
  if !terminated then
    bindLabel termL
    match blockOf p L.nb blk.endPc with
    | some t => gotoBlock L m b t
    | none => termHelper L m blk.endPc

/-! ## Shared routines -/

def spillAll : M Unit := do
  for i in [0:12] do
    raw (evexRM Op.vmovdqa64St · i 0 (rtMem (Rt.reg i)))

def reloadAll : M Unit := do
  for i in [0:12] do
    raw (evexRM Op.vmovdqa64Ld · i 0 (rtMem (Rt.reg i)))
  raw (evexRM Op.vpbroadcastq · z63 0 (rtMem Rt.c63))
  raw (evexRM Op.vpbroadcastq · zM8 0 (rtMem Rt.cM8))
  raw (evexRM Op.vpbroadcastq · zM16 0 (rtMem Rt.cM16))
  raw (evexRM Op.vpbroadcastq · zM32 0 (rtMem Rt.cM32))

def reloadLive : M Unit := do
  raw (vexRM Op.kmovbLd · 7 (rtMem Rt.live))
  raw (vexRR Op.knotb · 6 0 7)

def reloadGprs : M Unit := do
  movRM R12 (rtMem Rt.arena)
  movRM R14 (rtMem Rt.tileMeta)
  movRM R15 (rtMem Rt.pool)

/-- Routine reached by `call` from a stub: run a runtime function on the current lanes and
    return, or leave the block when none of them is still running. -/
def callRoutine (L : Labels) (label : UInt32) (uni : Bool) (fn : Int) : M Unit := do
  bindLabel label
  if !uni then raw (vexRM Op.kmovbSt · 1 (rtMem Rt.cur))
  aluRI .sub RSP 8
  spillAll
  movRR RDI RBX
  movRI32 RCX (if uni then 1 else 0)
  raw (callMem · (rtMem fn))
  reloadAll
  reloadLive
  reloadGprs
  aluRI .add RSP 8
  let gone ← newLabel
  if uni then
    raw (vexRR Op.kortestb · 7 0 7)
    jccL .e gone
    cbm emitRet
    bindLabel gone
    aluRI .add RSP 8
    jmpL L.epilogue
  else
    raw (vexRM Op.kmovbLd · 1 (rtMem Rt.cur))
    raw (vexRR Op.kortestb · 1 0 1)
    jccL .e gone
    cbm emitRet
    bindLabel gone
    aluRI .add RSP 8
    toDispatch L 0

/-- Routine reached by `jmp` from a control instruction: the runtime executes it for the current
    lanes, records where each goes, and returns the block to resume the dispatch scan from. -/
def termRoutine (L : Labels) (label : UInt32) (uni : Bool) : M Unit := do
  bindLabel label
  if !uni then raw (vexRM Op.kmovbSt · 1 (rtMem Rt.cur))
  spillAll
  movRR RDI RBX
  movRI32 RCX (if uni then 1 else 0)
  raw (callMem · (rtMem Rt.fnTerm))
  reloadAll
  reloadLive
  reloadGprs
  jmpL L.dispatch

/-- Find the lowest pending block at or after `eax` and jump to its split head. -/
def dispatchRoutine (L : Labels) : M Unit := do
  bindLabel L.dispatch
  -- `add qword ptr [rbx + nDispatch], 1`
  raw (fun b => push (gprRM b true 0x83 0 (rtMem Rt.nDispatch)) 1)
  let loop ← newLabel
  let found ← newLabel
  movRM R8 (rtMem Rt.sum)
  movRR32 RCX RAX
  shrI RCX 6
  raw (movRegMem64 · RDX { base := R8, index := some RCX, scale := 3 })
  movRR32 R9 RCX
  movRR32 RCX RAX
  cbm (emitShift64cl · .shr (gp RDX))
  cbm (emitShift64cl · .shl (gp RDX))
  movRR32 RCX R9
  bindLabel loop
  cbm (emitTest64rr · (gp RDX) (gp RDX))
  jccL .ne found
  aluRI32 .add RCX 1
  raw (cmpRegMem64 · RCX (rtMem Rt.nSumW))
  jccL .ae L.epilogue
  raw (movRegMem64 · RDX { base := R8, index := some RCX, scale := 3 })
  jmpL loop
  bindLabel found
  raw (tzcnt64 · RDX RDX)
  shlI32 RCX 6
  cbm (emitAlu64rr · .add (gp RCX) (gp RDX))
  movRM R8 (rtMem Rt.blkTab)
  raw (jmpMem · { base := R8, index := some RCX, scale := 3 })

def prologue (L : Labels) : M Unit := do
  for r in [RBX, RBP, R12, R13, R14, R15] do
    cbm (emitPush64 · (gp r))
  aluRI .sub RSP 8
  movRR RBX RDI
  reloadGprs
  reloadAll
  reloadLive
  movRR32 RAX RSI
  jmpL L.dispatch

def epilogue (L : Labels) : M Unit := do
  bindLabel L.epilogue
  raw vzeroupper
  aluRI .add RSP 8
  for r in [R15, R14, R13, R12, RBP, RBX] do
    cbm (emitPop64 · (gp r))
  cbm emitRet

def emitStubs (L : Labels) : M Unit := do
  let s ← get
  for st in s.stubs do
    bindLabel st.label
    movRI32 RSI st.pc
    movRI32 RDX st.cuFix
    movRI32 R8 st.count
    callL (if st.uni then L.stepU else L.stepS)
    jmpL st.resume
  for c in s.cus do
    bindLabel c.label
    raw (vexRM Op.kmovbSt · 2 (rtMem Rt.argMask))
    movRI32 RSI c.pc
    callL (if c.uni then L.cuU else L.cuS)
    jmpL c.resume
  for f in s.fills do
    bindLabel f.label
    match f.frameOff with
    | some off => cbm (emitLea64Disp · (gp RSI) (gp RBP) (Int32.ofInt off))
    | none => movRR RSI RCX
    movRR RDI RBX
    movRI32 RDX (if f.store then 1 else 0)
    raw (vexRR Op.kmovbToGpr · RCX 0 (if f.uni then 7 else 1))
    raw (callMem · (rtMem Rt.fnFill))
    cbm (emitTest32rr · (gp RAX) (gp RAX))
    jccL .ne f.retry
    jmpL f.slow
  for sp in s.splits do
    bindLabel sp.label
    -- k2 = taken lanes, k3 = the other running lanes; nothing else is pending
    raw (vexRR Op.kandnb · 3 2 7)
    movRM RAX (rtMem Rt.pend)
    raw (vexRM Op.kmovbSt · 2 { base := RAX, disp := sp.tgt })
    raw (vexRM Op.kmovbSt · 3 { base := RAX, disp := sp.fall })
    movRM RDX (rtMem Rt.sum)
    raw (orMem8Imm · { base := RDX, disp := sp.tgt / 8 } (2 ^ (sp.tgt % 8)))
    raw (orMem8Imm · { base := RDX, disp := sp.fall / 8 } (2 ^ (sp.fall % 8)))
    toDispatch L (min sp.tgt sp.fall)

/-- The pseudo-block after the last instruction: the runtime halts lanes that run off the end. -/
def emitOverrun (p : VerifiedProgram) (L : Labels) : M Unit := do
  bindLabel (L.headS L.nb)
  movRM RAX (rtMem Rt.pend)
  raw (vexRM Op.kmovbLd · 1 { base := RAX, disp := L.nb })
  raw (movMem8Imm · { base := RAX, disp := L.nb } 0)
  movRM RAX (rtMem Rt.sum)
  raw (andMem8Imm · { base := RAX, disp := L.nb / 8 } (255 - 2 ^ (L.nb % 8)))
  bindLabel (L.termOfS L.nb)
  termHelper L { uni := false } p.numSlots
  bindLabel (L.headU L.nb)
  bindLabel (L.termOfU L.nb)
  termHelper L { uni := true } p.numSlots

/-! ## Image -/

def pushU32 (b : ByteArray) (v : Nat) : ByteArray := pushLe32 b v
def pushU64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushLe32 (pushLe32 b (v.toNat % 4294967296)) (v.toNat / 4294967296)

def patchRel32 (bytes : ByteArray) (labels : Array UInt32) (cb : CodeBuf) : ByteArray :=
  cb.foldFixups (fun buf (patchOff, tgtId, _) =>
    let tgt : Int := (labels[tgtId.toNat]!).toNat
    let disp := Int32.ofInt (tgt - (patchOff.toNat + 4))
    CodeBuf.patchU32LE buf patchOff.toNat disp.toUInt32) bytes

/-- Instruction descriptor for the runtime's scalar step (24 bytes, `S8Insn` in
    `ffi/trjitt_simd8.c`): `kind, subop, dst, src, off:i16, flags:u16, imm32:i32, aux:u32,
    imm64:u64`. -/
def descOf (insn : Option Insn) (pc : Nat) (leader : Bool) : ByteArray → ByteArray := fun b =>
  let aluIx : AluOp → Nat
    | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .or => 4 | .and => 5 | .lsh => 6
    | .rsh => 7 | .neg => 8 | .mod => 9 | .xor => 10 | .mov => 11 | .arsh => 12 | .sdiv => 13
    | .smod => 14 | .uhmul => 15 | .shmul => 16 | .hor64 => 17
  let condIx : JmpCond → Nat
    | .eq => 0 | .gt => 1 | .ge => 2 | .set => 3 | .ne => 4 | .sgt => 5 | .sge => 6 | .lt => 7
    | .le => 8 | .slt => 9 | .sle => 10
  let endIx : EndianKind → Nat
    | .le16 => 0 | .le32 => 1 | .le64 => 2 | .be16 => 3 | .be32 => 4 | .be64 => 5
  let mk (kind subop dst src : Nat) (off : Int16) (imm32 : Int32) (aux : Nat) (imm64 : UInt64) :=
    let b := push (push (push (push b kind) subop) dst) src
    let b := push (push b off.toUInt16.toNat) (off.toUInt16.toNat / 256)
    let b := push (push b (if leader then 1 else 0)) 0
    pushU64 (pushU32 (pushU32 b imm32.toUInt32.toNat) aux) imm64
  let tgt (off : Int16) := jumpTargetPc pc off
  match insn with
  | none => mk 1 0 0 0 0 0 0 0
  | some (.alu64Imm op d imm) => mk 2 (aluIx op) d.toNat 0 0 imm 0 (sext32 imm)
  | some (.alu64Reg op d s) => mk 3 (aluIx op) d.toNat s.toNat 0 0 0 0
  | some (.alu32Imm op d imm) => mk 4 (aluIx op) d.toNat 0 0 imm 0 (sext32 imm)
  | some (.alu32Reg op d s) => mk 5 (aluIx op) d.toNat s.toNat 0 0 0 0
  | some (.endian k d) => mk 6 (endIx k) d.toNat 0 0 0 0 0
  | some (.lddw d imm) => mk 7 0 d.toNat 0 0 0 0 imm
  | some (.ldx w d s off) => mk 8 w.bytes.toNat d.toNat s.toNat off 0 0 0
  | some (.stx w d s off) => mk 9 w.bytes.toNat d.toNat s.toNat off 0 0 0
  | some (.stImm w d off imm) => mk 10 w.bytes.toNat d.toNat 0 off imm 0 (sext32 imm)
  | some (.ja off) => mk 11 0 0 0 off 0 (tgt off) 0
  | some (.jcc64Imm c d off imm) => mk 12 (condIx c) d.toNat 0 off imm (tgt off) (sext32 imm)
  | some (.jcc64Reg c d s off) => mk 13 (condIx c) d.toNat s.toNat off 0 (tgt off) 0
  | some (.jcc32Imm c d off imm) => mk 14 (condIx c) d.toNat 0 off imm (tgt off) (sext32 imm)
  | some (.jcc32Reg c d s off) => mk 15 (condIx c) d.toNat s.toNat off 0 (tgt off) 0
  | some (.callImm t) => mk 16 0 0 0 0 0 (min t 0xFFFFFFFF) 0
  | some (.callSyscall h) => mk 17 0 0 0 0 0 h.toNat 0
  | some (.callReg r) => mk 18 0 0 r.toNat 0 0 0 0
  | some .exit => mk 19 0 0 0 0 0 0 0

def imageMagic : UInt64 := 0x3144384d49535254  -- "TRSIM8D1"

/-- Compile `p`. The image is a header of little-endian `u32` fields followed by the sections:

    magic:u64, codeOff, codeLen, poolOff, poolCount, nBlocks, blkOffOff, pcBlkOff, descOff,
    numSlots, entryPc, version, maxCallDepth, stackFrameSize, stackGaps, blkUOff, reserved,
    textVaddr:u64, frameBump:u64

    * `blkOff[nBlocks + 1]`: code offset of each block's split head (the last entry is the
      run-off-the-end pseudo-block);
    * `pcBlk[numSlots]`: block starting at each pc, or `0xFFFFFFFF`;
    * `desc[numSlots]`: 24-byte instruction descriptors;
    * `blkU[nBlocks + 1]`: code offset of each block's unified head. -/
def compile (p : VerifiedProgram) : ByteArray :=
  let nb := p.blocks.size
  let fixed := 4 * (nb + 1)
  let L : Labels :=
    { nb, dispatch := fixed.toUInt32, epilogue := (fixed + 1).toUInt32,
      stepU := (fixed + 2).toUInt32, stepS := (fixed + 3).toUInt32, cuU := (fixed + 4).toUInt32,
      cuS := (fixed + 5).toUInt32, termU := (fixed + 6).toUInt32, termS := (fixed + 7).toUInt32 }
  let init : St :=
    { cb := CodeBuf.emptyWithCapacity (p.numSlots * 64 + 4096) 0 (p.numSlots * 2 + 64),
      labels := Array.replicate (fixed + 8) unbound }
  let build : M Unit := do
    prologue L
    epilogue L
    dispatchRoutine L
    callRoutine L L.stepU true Rt.fnStep
    callRoutine L L.stepS false Rt.fnStep
    callRoutine L L.cuU true Rt.fnCu
    callRoutine L L.cuS false Rt.fnCu
    termRoutine L L.termU true
    termRoutine L L.termS false
    for b in [0:nb] do
      emitBlock p L { uni := true } b
    emitOverrun p L
    for b in [0:nb] do
      emitBlock p L { uni := false } b
    emitStubs L
  let ((), s) := build.run init
  let code := patchRel32 s.cb.bytes s.labels s.cb
  let hdrLen := 8 + 16 * 4 + 16
  let codeOff := hdrLen
  let poolOff := (codeOff + code.size + 63) / 64 * 64
  let blkOffOff := poolOff + 8 * s.pool.size
  let pcBlkOff := blkOffOff + 4 * (nb + 1)
  let descOff := pcBlkOff + 4 * p.numSlots
  let blkUOff := descOff + 24 * p.numSlots
  let frameBump : UInt64 :=
    if p.version.manualStackFrameBump then 0
    else if p.cfg.enableStackFrameGaps then (2 * p.cfg.stackFrameSize).toUInt64
    else p.cfg.stackFrameSize.toUInt64
  let verIx : Nat := match p.version with | .v0 => 0 | .v1 => 1 | .v2 => 2 | .v3 => 3
  let out := ByteArray.emptyWithCapacity (blkUOff + 4 * (nb + 1))
  let out := pushU64 out imageMagic
  let out := [codeOff, code.size, poolOff, s.pool.size, nb, blkOffOff, pcBlkOff, descOff,
    p.numSlots, p.entryPc, verIx, p.cfg.maxCallDepth, p.cfg.stackFrameSize,
    (if p.cfg.enableStackFrameGaps then 1 else 0), blkUOff, 0].foldl pushU32 out
  let out := pushU64 (pushU64 out p.cfg.textVaddr) frameBump
  let out := out ++ code
  let out := Nat.fold (poolOff - (codeOff + code.size)) (fun _ _ o => o.push 0xCC) out
  let out := s.pool.foldl pushU64 out
  let out := Nat.fold (nb + 1) (fun b _ o => pushU32 o (s.labels[(L.headS b).toNat]!).toNat) out
  let out := Nat.fold p.numSlots (fun pc _ o =>
    pushU32 o (match p.pcToBlock[pc]! with | some b => b | none => 0xFFFFFFFF)) out
  let out := Nat.fold p.numSlots (fun pc _ o => descOf p.insns[pc]! pc p.isLeader[pc]! o) out
  Nat.fold (nb + 1) (fun b _ o => pushU32 o (s.labels[(L.headU b).toNat]!).toNat) out

end Trjitt.Backend.X64Simd8Emit
