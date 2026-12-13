import Arm.Exec
import ZellicX86.Spec.Step
import ZellicX86.Spec.MemoryEval
import Trjitt.AxiomGate
import Trjitt.SbpfSem
import Trjitt.Emit.Arm64Encoder
import Trjitt.Backend.Arm64EmitCore
import Trjitt.Backend.Arm64ExtStepper
import Trjitt.Emit.X64Encoder
import Trjitt.Emit.ConstDiv
import Trjitt.NativeExec

/-!
# Host ISA Formal Semantics vs Real Silicon Co-Simulation Suite (`Trjitt.TestIsaSemantics`)

Tests the bottom boundary of the verified compiler sandwich — our trusted host ISA formal
specifications (`LNSym` `Arm.Exec.run` + `Arm64Encoder.run_arm64` for ARMv8-A, and
`ZellicX86.step` for x86-64) — empirically against BOTH independent mathematical oracles AND
live hardware silicon via `Trjitt.NativeExec`:

- **ARM64 suite (100+ deterministic edge-case & PRNG-fuzzed micro-programs):**
  * 32-bit vs 64-bit destination zero-extension (`Wd` clears upper 32 bits of `Xd`),
  * Signed vs unsigned flags & carry/borrow (`ADDS`/`ADC`, `SUBS`/`SBC`, `CMP` + all 10
    `JmpCond`s via `B.cond` and `CSEL`, `TST` around `0, 1, -1, INT64_MIN, INT64_MAX, UINT64_MAX`),
  * Shift & rotate masking (`shAmt & 63` vs `shAmt & 31`, 1-cycle `ROR` imm & `RORV`, `ASR`
    sign-bit propagation, `UBFX` bitfield extraction, `SXTW`/`UXTH`),
  * `UMULH` high-64-bit product (`ConstDiv` magic constants!), `UDIV`/`SDIV` (incl. div-by-0
    and `INT_MIN / -1` non-trapping ARMv8 semantics), `MADD`/`MSUB`,
  * Endian byte-swaps (`REV16`, `REV32`, `REV64`),
  * Little-endian 1/2/4/8-byte loads/stores + unscaled `LDUR`/`STUR` + 128-bit `LDP`/`STP`
    signed-offset / pre-indexed / post-indexed pairs + nested `BL`/`RET`.
- **x86-64 suite (100+ deterministic edge-case & PRNG-fuzzed micro-programs):**
  * 32-bit destination zero-extension (including false-condition `CMOVcc r32, r32`!) vs
    8/16-bit upper-bit preservation (`SETcc r8`, `ROL r16, 8`),
  * Signed vs unsigned flags & carry/borrow (`ADD`/`ADC`, `SUB`/`SBB`, `CMP` + all 10
    `JmpCond`s via `Jcc`, `CMOVcc`, `SETcc`, `TEST` around boundary values),
  * Shift & rotate masking (`CL & 63` vs `CL & 31`, `CL = 0` 32-bit zero-ext, `ROL`/`ROR`,
    `SAR` sign propagation, `MOVSXD`/`MOVZX`/`MOVSX`),
  * `MUL r64` high-64-bit product (`ConstDiv` magic constants!), `IMUL r64` wide signed
    128-bit product, `DIV`/`IDIV` 64 & 32 (`CQO`/`CDQ`),
  * Endian byte-swaps (`BSWAP r64`, `BSWAP r32`, `ROL r16, 8`, `ROR r16, 8`),
  * Little-endian 1/2/4/8-byte loads/stores + `LEA` SIB + `PUSH`/`POP` + nested `CALL`/`RET`.
  * Runs every x86-64 test through `ZellicX86.step` under BOTH `undefined = 0` and
    `undefined = allOnes` oracles (verifying zero dependence on undefined Intel/AMD flag bits).

On ARM64 hosts (Apple Silicon macOS / Linux ARM64), executes every ARM64 test natively on real
silicon via `NativeExec.execNativeFull` AND runs the full x86-64 suite through `ZellicX86.step`.
On x86-64 hosts (Linux x86-64), executes every x86-64 test natively on real silicon via
`NativeExec.execNativeFull` AND runs the full ARM64 suite through `Arm.Exec.run`/`run_arm64`.
Any 1-bit register or memory divergence fails loudly and returns `false` from `runIsaSemanticsSuite`.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO `bv_decide`,
ZERO `native_decide`.
-/

namespace Trjitt.TestIsaSemantics

open Trjitt.Emit.Arm64Encoder
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ExtStepper
open Trjitt.Emit.X64Encoder
open Trjitt.NativeExec

/-! ## 1. Common Constants, Little-Endian Helpers & Deterministic SplitMix64 PRNG -/

private abbrev scratchMemLen : Nat := 128

private def u64Hex (v : UInt64) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 v.toNat)

private def splitMix64 (state : UInt64) : UInt64 × UInt64 :=
  let s := state + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (z ^^^ (z >>> 31), s)

private def mkZeroBytes (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    b := b.push 0
  return b

private def mkPatternMem (seed : UInt64) (len : Nat := scratchMemLen) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity len
  let mut st := seed
  for _ in [0:len] do
    let (v, st') := splitMix64 st
    st := st'
    b := b.push (v &&& 0xFF).toUInt8
  return b

private def writeU64LEArr (b : ByteArray) (off : Nat) (v : UInt64) : ByteArray :=
  if off + 8 ≤ b.size then
    let b := b.set! off       (v &&& 0xFF).toUInt8
    let b := b.set! (off + 1) ((v >>> 8) &&& 0xFF).toUInt8
    let b := b.set! (off + 2) ((v >>> 16) &&& 0xFF).toUInt8
    let b := b.set! (off + 3) ((v >>> 24) &&& 0xFF).toUInt8
    let b := b.set! (off + 4) ((v >>> 32) &&& 0xFF).toUInt8
    let b := b.set! (off + 5) ((v >>> 40) &&& 0xFF).toUInt8
    let b := b.set! (off + 6) ((v >>> 48) &&& 0xFF).toUInt8
    b.set! (off + 7) ((v >>> 56) &&& 0xFF).toUInt8
  else b

private def readU64LEArr (b : ByteArray) (off : Nat) : UInt64 :=
  if off + 8 ≤ b.size then
    (b.get! off).toUInt64 |||
    ((b.get! (off + 1)).toUInt64 <<< 8) |||
    ((b.get! (off + 2)).toUInt64 <<< 16) |||
    ((b.get! (off + 3)).toUInt64 <<< 24) |||
    ((b.get! (off + 4)).toUInt64 <<< 32) |||
    ((b.get! (off + 5)).toUInt64 <<< 40) |||
    ((b.get! (off + 6)).toUInt64 <<< 48) |||
    ((b.get! (off + 7)).toUInt64 <<< 56)
  else 0

/-- Build a 280-byte (`0x118`) `TrjittNativeCtx` image with `regs[0..10]` at `+0x00` and
    `input_ptr = memBase` at `+0x98`, `input_len = memLen` at `+0xA0`. -/
private def buildCtxBytes (initRegs : Array UInt64) (memBase : UInt64) (memLen : Nat) : ByteArray := Id.run do
  let mut ctx := mkZeroBytes 0x118
  for i in [0:11] do
    ctx := writeU64LEArr ctx (i * 8) (initRegs.getD i 0)
  ctx := writeU64LEArr ctx 0x98 memBase
  ctx := writeU64LEArr ctx 0xA0 memLen.toUInt64
  ctx := writeU64LEArr ctx 0xE8 memBase
  ctx := writeU64LEArr ctx 0xF0 memLen.toUInt64
  return ctx

/-- Check register & memory equality, returning `none` on match or a detailed diagnostic. -/
private def diffRegsAndMem (label : String) (lhsName rhsName : String)
    (nRegs : Nat) (rL rR : Array UInt64) (mL mR : ByteArray) : Option String := Id.run do
  for i in [0:nRegs] do
    let a := rL.getD i 0
    let b := rR.getD i 0
    if a != b then
      return some s!"[{label}] reg[{i}] divergence: {lhsName}={u64Hex a} vs {rhsName}={u64Hex b}"
  if mL.size != mR.size then
    return some s!"[{label}] memory size divergence: {lhsName}={mL.size} vs {rhsName}={mR.size}"
  for i in [0:mL.size] do
    let a := mL.get! i
    let b := mR.get! i
    if a != b then
      return some s!"[{label}] mem[{i}] divergence: {lhsName}=0x{String.ofList (Nat.toDigits 16 a.toNat)} vs {rhsName}=0x{String.ofList (Nat.toDigits 16 b.toNat)}"
  return none

/-- Boundary 64-bit values designed to expose signed/unsigned/carry/overflow/zero-ext bugs. -/
private def boundaryU64s : Array UInt64 := #[
  0x0000000000000000,
  0x0000000000000001,
  0xFFFFFFFFFFFFFFFF,
  0x8000000000000000,
  0x7FFFFFFFFFFFFFFF,
  0x000000007FFFFFFF,
  0x0000000080000000,
  0x00000000FFFFFFFF,
  0xFFFFFFFF80000000,
  0xFFFFFFFF7FFFFFFF,
  0x0123456789ABCDEF,
  0xFEDCBA9876543210
]

/-! ## 2. ARMv8-A Extra Encoders (`ADC`/`SBC`) & `LNSym` Concrete Executor -/

/-- `ADC Xd, Xn, Xm` (`sf=1, op=0, S=0`). -/
private def encodeAdc64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9a000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ADCS Xd, Xn, Xm` (`sf=1, op=0, S=1`). -/
private def encodeAdcs64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0xba000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SBC Xd, Xn, Xm` (`sf=1, op=1, S=0`). -/
private def encodeSbc64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0xda000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ADC Wd, Wn, Wm` (`sf=0, op=0, S=0`, zero-extends to 64 bits). -/
private def encodeAdc32 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x1a000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `ADDS Wd, Wn, Wm` (`sf=0, op=0, S=1`). -/
private def encodeAddsReg32 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x2b000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `SBCS Xd, Xn, Xm` (`sf=1, op=1, S=1`). -/
private def encodeSbcs64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0xfa000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `MOVZ` / `MOVK` sequence loading an arbitrary 64-bit constant into `rd`. -/
private def emitArm64Imm64 (rd : BitVec 5) (v : UInt64) : Array (BitVec 32) :=
  let h0 : BitVec 16 := BitVec.ofNat 16 (v &&& 0xFFFF).toNat
  let h1 : BitVec 16 := BitVec.ofNat 16 ((v >>> 16) &&& 0xFFFF).toNat
  let h2 : BitVec 16 := BitVec.ofNat 16 ((v >>> 32) &&& 0xFFFF).toNat
  let h3 : BitVec 16 := BitVec.ofNat 16 ((v >>> 48) &&& 0xFFFF).toNat
  #[encodeMovz64 rd h0 0#2, encodeMovk64 rd h1 1#2, encodeMovk64 rd h2 2#2, encodeMovk64 rd h3 3#2]

/-- Wrap an ARM64 micro-program body in the uniform `TrjittNativeCtx` AAPCS64 harness:
    - Saves `x29, x30` on `sp` (so body may freely execute `BL`/`RET`)
    - Loads `x1..x6` from `ctx->regs[0..5]` and `x7` from `ctx->input_ptr` (`[x0, #0x98]`)
    - Loads `x8..x11` from `ctx->regs[6..9]` (allowing upper-32 poison values!)
    - Runs `body`
    - Stores `x1..x6` to `ctx->regs[0..5]` and `x8..x11` to `ctx->regs[6..9]`
    - Restores `x29, x30` and returns via `RET`! -/
private def wrapArm64Body (body : Array (BitVec 32)) : Array (BitVec 32) :=
  let prologue : Array (BitVec 32) := #[
    encodeStp64Pre 29#5 30#5 31#5 (BitVec.ofInt 7 (-2)),  -- stp x29, x30, [sp, #-16]!
    encodeLdr64 1#5 0#5 0#12,   -- x1 = ctx.regs[0]
    encodeLdr64 2#5 0#5 1#12,   -- x2 = ctx.regs[1]
    encodeLdr64 3#5 0#5 2#12,   -- x3 = ctx.regs[2]
    encodeLdr64 4#5 0#5 3#12,   -- x4 = ctx.regs[3]
    encodeLdr64 5#5 0#5 4#12,   -- x5 = ctx.regs[4]
    encodeLdr64 6#5 0#5 5#12,   -- x6 = ctx.regs[5]
    encodeLdr64 8#5 0#5 6#12,   -- x8 = ctx.regs[6]
    encodeLdr64 9#5 0#5 7#12,   -- x9 = ctx.regs[7]
    encodeLdr64 10#5 0#5 8#12,  -- x10 = ctx.regs[8]
    encodeLdr64 11#5 0#5 9#12,  -- x11 = ctx.regs[9]
    encodeLdr64 7#5 0#5 19#12,  -- x7 = ctx.input_ptr (0x98 / 8 = 19)
    encodeAddsReg64 31#5 31#5 31#5  -- deterministically initialize NZCV = 0100 (Z=1, N=C=V=0)
  ]
  let epilogue : Array (BitVec 32) := #[
    encodeStr64 1#5 0#5 0#12,
    encodeStr64 2#5 0#5 1#12,
    encodeStr64 3#5 0#5 2#12,
    encodeStr64 4#5 0#5 3#12,
    encodeStr64 5#5 0#5 4#12,
    encodeStr64 6#5 0#5 5#12,
    encodeStr64 8#5 0#5 6#12,
    encodeStr64 9#5 0#5 7#12,
    encodeStr64 10#5 0#5 8#12,
    encodeStr64 11#5 0#5 9#12,
    encodeLdp64Post 29#5 30#5 31#5 (BitVec.ofInt 7 2),   -- ldp x29, x30, [sp], #16
    encodeRet 30#5
  ]
  prologue ++ body ++ epilogue

private def arm64CodeBase   : BitVec 64 := 0x100000#64
private def arm64CtxBase    : BitVec 64 := 0x200000#64
private def arm64StackBase  : BitVec 64 := 0x300800#64
private def arm64MemBase    : BitVec 64 := 0x400000#64
private def arm64RetAddr    : BitVec 64 := 0x00DEAD00#64

private def mkArm64Program (words : Array (BitVec 32)) : Program := Id.run do
  let mut entries : List (BitVec 64 × BitVec 32) := []
  for i in [0:words.size] do
    let idx := words.size - 1 - i
    entries := (arm64CodeBase + BitVec.ofNat 64 (idx * 4), words[idx]!) :: entries
  return entries

private def readArm64MemBytes (s : ArmState) (base : BitVec 64) (len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    let b := s.mem (base + BitVec.ofNat 64 i)
    out := out.push b.toNat.toUInt8
  return out

private def readArm64MemU64LE (s : ArmState) (addr : BitVec 64) : UInt64 :=
  let b0 := (s.mem addr).toNat.toUInt64
  let b1 := (s.mem (addr + 1#64)).toNat.toUInt64 <<< 8
  let b2 := (s.mem (addr + 2#64)).toNat.toUInt64 <<< 16
  let b3 := (s.mem (addr + 3#64)).toNat.toUInt64 <<< 24
  let b4 := (s.mem (addr + 4#64)).toNat.toUInt64 <<< 32
  let b5 := (s.mem (addr + 5#64)).toNat.toUInt64 <<< 40
  let b6 := (s.mem (addr + 6#64)).toNat.toUInt64 <<< 48
  let b7 := (s.mem (addr + 7#64)).toNat.toUInt64 <<< 56
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7

/-- ARM64 formal stepper selection:
    - `.lnsym`: 100% unmodified upstream `LNSym` (`Arm.Exec.run`)
    - `.arm64Ext`: `trjitt`'s full verified ARMv8-A stepper (`Arm64ExtStepper.stepi_arm64_ext`:
      `LNSym` + `UDIV`/`SDIV`/`MSUB`/`UMULH` + `LDRH`/`STRH` + `CSINC`/`CSET` + `SMULH` +
      GPR `LDUR`/`STUR`). -/
private inductive Arm64EvalMode where
  | lnsym
  | arm64Ext
  deriving DecidableEq

/-- Execute an ARM64 word array through unmodified `LNSym` (`Arm.Exec.run`) or
    `Arm64ExtStepper.stepi_arm64_ext`, stopping at `arm64RetAddr`. -/
private def evalArm64Formal (words : Array (BitVec 32)) (initRegs : Array UInt64)
    (initMem : ByteArray) (mode : Arm64EvalMode) (maxSteps : Nat := 256) :
    Except String (Array UInt64 × ByteArray) := Id.run do
  let ctxBuf := buildCtxBytes initRegs arm64MemBase.toNat.toUInt64 initMem.size
  let initMemFn : Memory := fun a =>
    if a ≥ arm64CtxBase && a < arm64CtxBase + BitVec.ofNat 64 ctxBuf.size then
      BitVec.ofNat 8 (ctxBuf.get! (a - arm64CtxBase).toNat).toNat
    else if a ≥ arm64MemBase && a < arm64MemBase + BitVec.ofNat 64 initMem.size then
      BitVec.ofNat 8 (initMem.get! (a - arm64MemBase).toNat).toNat
    else 0#8
  let s0 : ArmState := { ArmState.default with mem := initMemFn }
  let s0 := set_program s0 (mkArm64Program words)
  let s0 := w .PC arm64CodeBase s0
  let s0 := w (.GPR 0#5) arm64CtxBase s0
  let s0 := w (.GPR 30#5) arm64RetAddr s0
  let s0 := w (.GPR 31#5) arm64StackBase s0
  let mut s := s0
  for _ in [0:maxSteps] do
    if r .ERR s != .None then
      return .error s!"ARM64 formal error at pc={u64Hex (r .PC s).toNat.toUInt64}: {repr (r .ERR s)}"
    if r .PC s == arm64RetAddr then
      let mut outRegs := Array.mkEmpty 10
      for i in [0:10] do
        outRegs := outRegs.push (readArm64MemU64LE s (arm64CtxBase + BitVec.ofNat 64 (i * 8)))
      let outMem := readArm64MemBytes s arm64MemBase initMem.size
      return .ok (outRegs, outMem)
    s := match mode with
      | .lnsym => run 1 s
      | .arm64Ext => stepi_arm64_ext s
  return .error s!"ARM64 formal evaluator exceeded {maxSteps} steps (stuck at pc={u64Hex (r .PC s).toNat.toUInt64})"

private structure Arm64Case where
  name      : String
  body      : Array (BitVec 32)
  initRegs  : Array UInt64
  initMem   : ByteArray := mkZeroBytes scratchMemLen
  mode      : Arm64EvalMode := .lnsym
  /-- Optional independent mathematical checks `(regIdx, expectedValue)` (indices `0..9`). -/
  expect    : List (Nat × UInt64) := []

private def padRegs11 (rs : Array UInt64) : Array UInt64 :=
  Array.ofFn (fun i : Fin 11 => rs.getD i.val 0)

/-! ## 3. ARM64 Comprehensive Edge-Case + PRNG-Fuzzed Corpus (110+ Cases) -/

private def arm64EdgeCases : Array Arm64Case := Id.run do
  let mut cs : Array Arm64Case := #[]
  let poison : UInt64 := 0xDEADBEEF_CAFEBABE
  let i64Min : UInt64 := 0x8000000000000000
  let i64Max : UInt64 := 0x7FFFFFFFFFFFFFFF
  let u64Max : UInt64 := 0xFFFFFFFFFFFFFFFF

  -- (A) 32-bit vs 64-bit destination zero-extension (13 cases)
  cs := cs.push {
    name := "arm64_zext32_add_sub_wrap"
    body := #[
      encodeAddReg32 1#5 2#5 3#5,   -- w1 = 0xFFFFFFFF + 2 = 1 (clears upper 32 of x1!)
      encodeSubReg32 8#5 3#5 4#5,   -- w8 = 2 - 5 = 0xFFFFFFFD (clears upper 32 of x8!)
      encodeAddImm32 9#5 2#5 1#12,  -- w9 = 0xFFFFFFFF + 1 = 0 (clears upper 32 of x9!)
      encodeSubImm32 10#5 5#5 1#12  -- w10 = 0 - 1 = 0xFFFFFFFF (clears upper 32 of x10!)
    ]
    initRegs := padRegs11 #[poison, 0xAAAA_BBBB_FFFF_FFFF, 0xCCCC_DDDD_0000_0002, 5, 0, 0, poison, poison, poison]
    expect := [(0, 1), (6, 0xFFFFFFFD), (7, 0), (8, 0xFFFFFFFF)]
  }
  cs := cs.push {
    name := "arm64_zext32_logical_and_or_eor_mov"
    body := #[
      encodeAndReg32 1#5 2#5 3#5,
      encodeOrrReg32 8#5 2#5 3#5,
      encodeEorReg32 9#5 2#5 3#5,
      encodeMovReg32 10#5 2#5,
      encodeMovz32 11#5 0xBEEF#16 0#2
    ]
    initRegs := padRegs11 #[poison, 0xFFFF_FFFF_F0F0_0F0F, 0xFFFF_FFFF_0FF0_F00F, 0, 0, 0, poison, poison, poison, poison]
    expect := [(0, 0x00F0_000F), (6, 0xFFF0_FF0F), (7, 0xFF00_FF00), (8, 0xF0F0_0F0F), (9, 0xBEEF)]
  }
  cs := cs.push {
    name := "arm64_zext32_movn_neg_madd"
    body := #[
      encodeMovn32 1#5 0#16 0#2,        -- w1 = ~0 = 0xFFFFFFFF (NOT 0xFFFFFFFF_FFFFFFFF!)
      encodeNegReg32 8#5 2#5,           -- w8 = -0x80000000 = 0x80000000 zero-ext
      encodeMadd32 9#5 3#5 4#5 5#5,     -- w9 = (0x80000001 * 3 + 7) mod 2^32
      encodeMadd64 10#5 3#5 4#5 5#5     -- x10 = 64-bit madd for contrast
    ]
    initRegs := padRegs11 #[poison, 0xDEAD_BEEF_8000_0000, 0x0000_0001_8000_0001, 3, 7, 0, poison, poison, poison]
    expect := [(0, 0xFFFFFFFF), (6, 0x80000000), (7, 0x8000000A), (8, 0x0000_0004_8000_000A)]
  }
  cs := cs.push {
    name := "arm64_zext32_csel_taken_and_nottaken"
    body := #[
      encodeCmpReg64 2#5 2#5,                 -- Z=1 (eq true, ne false)
      encodeCsel32 1#5 3#5 4#5 Cond.eq,       -- taken: w1 = w3 zero-extended
      encodeCsel32 8#5 3#5 4#5 Cond.ne,       -- not taken: w8 = w4 zero-extended
      encodeCsel64 9#5 3#5 4#5 Cond.eq,       -- 64-bit preserves upper 32
      encodeCsel64 10#5 3#5 4#5 Cond.ne
    ]
    initRegs := padRegs11 #[poison, 42, 0x1111_2222_3333_4444, 0x5555_6666_7777_8888, 0, 0, poison, poison, poison]
    expect := [(0, 0x3333_4444), (6, 0x7777_8888), (7, 0x1111_2222_3333_4444), (8, 0x5555_6666_7777_8888)]
  }

  -- (B) 128-bit carry/borrow chains (`ADDS`/`ADC`, `SUBS`/`SBC`, `ADCS`/`SBCS`) (8 cases)
  let carryPairs : Array (String × UInt64 × UInt64 × UInt64 × UInt64) := #[
    ("zero_zero",     0, 0, 0, 0),
    ("u64max_plus_1", u64Max, 0, 1, 0),
    ("u64max_u64max", u64Max, u64Max, u64Max, u64Max),
    ("i64max_plus_1", i64Max, 0, 1, 0),
    ("i64min_i64min", i64Min, 5, i64Min, 7),
    ("zero_minus_1",  0, 1, 1, 0),
    ("borrow_chain",  0, 0, 1, 0),
    ("mixed_hi_lo",   0x8000000000000001, 0x123456789ABCDEF0, 0x8000000000000000, 0x0FEDCBA987654321)
  ]
  for (tag, aLo, aHi, bLo, bHi) in carryPairs do
    let sumLo := aLo + bLo
    let addCarry : UInt64 := if sumLo < aLo then 1 else 0
    let sumHi := aHi + bHi + addCarry
    let diffLo := aLo - bLo
    let subBorrow : UInt64 := if aLo < bLo then 1 else 0
    let diffHi := aHi - bHi - subBorrow
    cs := cs.push {
      name := s!"arm64_u128_adds_adc_subs_sbc_{tag}"
      body := #[
        encodeAddsReg64 8#5 1#5 3#5,   -- x8 = aLo + bLo, sets C
        encodeAdc64     9#5 2#5 4#5,   -- x9 = aHi + bHi + C
        encodeSubsReg64 10#5 1#5 3#5,  -- x10 = aLo - bLo, sets C (= !borrow)
        encodeSbc64     11#5 2#5 4#5   -- x11 = aHi - bHi - borrow
      ]
      initRegs := padRegs11 #[aLo, aHi, bLo, bHi]
      expect := [(6, sumLo), (7, sumHi), (8, diffLo), (9, diffHi)]
    }

  -- (C) All 10 `JmpCond`s via BOTH `B.cond` AND `CSEL` across boundary matrix (20 cases)
  let condTable : Array (String × BitVec 4 × (UInt64 → UInt64 → Bool)) := #[
    ("eq",  Cond.eq, fun a b => a == b),
    ("ne",  Cond.ne, fun a b => a != b),
    ("hs",  Cond.hs, fun a b => a ≥ b),
    ("lo",  Cond.lo, fun a b => a < b),
    ("hi",  Cond.hi, fun a b => a > b),
    ("ls",  Cond.ls, fun a b => a ≤ b),
    ("ge",  Cond.ge, fun a b => decide (Int64.ofUInt64 a ≥ Int64.ofUInt64 b)),
    ("lt",  Cond.lt, fun a b => decide (Int64.ofUInt64 a < Int64.ofUInt64 b)),
    ("gt",  Cond.gt, fun a b => decide (Int64.ofUInt64 a > Int64.ofUInt64 b)),
    ("le",  Cond.le, fun a b => decide (Int64.ofUInt64 a ≤ Int64.ofUInt64 b))
  ]
  let cmpPairs : Array (String × UInt64 × UInt64) := #[
    ("0_vs_0",       0, 0),
    ("0_vs_1",       0, 1),
    ("1_vs_0",       1, 0),
    ("0_vs_m1",      0, u64Max),
    ("m1_vs_0",      u64Max, 0),
    ("min_vs_max",   i64Min, i64Max),
    ("max_vs_min",   i64Max, i64Min),
    ("min_vs_m1",    i64Min, u64Max),
    ("m1_vs_max",    u64Max, i64Max),
    ("min_vs_0",     i64Min, 0),
    ("max_vs_0",     i64Max, 0),
    ("u64max_vs_m1", u64Max, u64Max)
  ]
  for (ptag, a, b) in cmpPairs do
    -- Pack all 10 condition results into a 10-bit mask via BOTH `CSEL` (x8) AND `B.cond` (x9)!
    let mut body : Array (BitVec 32) := #[
      encodeMovz64 8#5 0#16 0#2,
      encodeMovz64 9#5 0#16 0#2,
      encodeMovz64 10#5 1#16 0#2,
      encodeMovz64 11#5 0#16 0#2
    ]
    let mut expMask : UInt64 := 0
    for idx in [0:condTable.size] do
      let (_, cc, fn) := condTable[idx]!
      if fn a b then expMask := expMask ||| (1 <<< idx.toUInt64)
      let bit : BitVec 6 := BitVec.ofNat 6 idx
      body := body ++ #[
        encodeCmpReg64 1#5 2#5,
        encodeCsel64 12#5 10#5 11#5 cc,
        encodeOrrReg64 8#5 8#5 12#5 0#2 bit,
        encodeCmpReg64 1#5 2#5,
        encodeBcond cc (BitVec.ofInt 19 2),           -- if taken: skip next insn
        encodeB (BitVec.ofInt 26 2),                  -- not taken: skip set-bit
        encodeOrrReg64 9#5 9#5 10#5 0#2 bit
      ]
    cs := cs.push {
      name := s!"arm64_cmp64_all10_bcond_csel_{ptag}"
      body := body
      initRegs := padRegs11 #[a, b]
      expect := [(6, expMask), (7, expMask)]
    }

  -- 32-bit CMP with differing upper 32 bits (must ignore upper 32 bits!)
  let cmp32Pairs : Array (String × UInt64 × UInt64) := #[
    ("hi_diff_eq",   0xDEAD_0000_8000_0000, 0xBEEF_FFFF_8000_0000),
    ("i32min_vs_m1", 0x0000_0000_8000_0000, 0x0000_0000_FFFF_FFFF),
    ("i32max_vs_min",0xFFFF_FFFF_7FFF_FFFF, 0x0000_0000_8000_0000),
    ("0_vs_m1_32",   0xFFFF_FFFF_0000_0000, 0x0000_0000_FFFF_FFFF)
  ]
  for (ptag, a, b) in cmp32Pairs do
    let a32 := a.toUInt32
    let b32 := b.toUInt32
    let cond32 : Array (BitVec 4 × Bool) := #[
      (Cond.eq, a32 == b32),
      (Cond.ne, a32 != b32),
      (Cond.hs, a32 ≥ b32),
      (Cond.lo, a32 < b32),
      (Cond.hi, a32 > b32),
      (Cond.ls, a32 ≤ b32),
      (Cond.ge, decide (Int32.ofUInt32 a32 ≥ Int32.ofUInt32 b32)),
      (Cond.lt, decide (Int32.ofUInt32 a32 < Int32.ofUInt32 b32)),
      (Cond.gt, decide (Int32.ofUInt32 a32 > Int32.ofUInt32 b32)),
      (Cond.le, decide (Int32.ofUInt32 a32 ≤ Int32.ofUInt32 b32))
    ]
    let mut body : Array (BitVec 32) := #[
      encodeMovz64 8#5 0#16 0#2,
      encodeMovz64 10#5 1#16 0#2,
      encodeMovz64 11#5 0#16 0#2
    ]
    let mut expMask : UInt64 := 0
    for idx in [0:cond32.size] do
      let (cc, ok) := cond32[idx]!
      if ok then expMask := expMask ||| (1 <<< idx.toUInt64)
      body := body ++ #[
        encodeCmpReg32 1#5 2#5,
        encodeCsel64 12#5 10#5 11#5 cc,
        encodeOrrReg64 8#5 8#5 12#5 0#2 (BitVec.ofNat 6 idx)
      ]
    cs := cs.push {
      name := s!"arm64_cmp32_all10_hi_ignored_{ptag}"
      body := body
      initRegs := padRegs11 #[a, b]
      expect := [(6, expMask)]
    }

  -- TST 64 & 32 + CBZ / CBNZ 64 & 32
  cs := cs.push {
    name := "arm64_tst_cbz_cbnz_32_64"
    body := #[
      encodeMovz64 8#5 0#16 0#2,
      encodeTstReg64 1#5 2#5,                   -- non-zero overlap in bit 63
      encodeBcond Cond.eq (BitVec.ofInt 19 2),
      encodeAddImm64 8#5 8#5 1#12,              -- +1
      encodeTstReg32 1#5 2#5,                   -- low 32 bits disjoint -> Z=1!
      encodeBcond Cond.ne (BitVec.ofInt 19 2),
      encodeAddImm64 8#5 8#5 2#12,              -- +2
      encodeCbz32 3#5 (BitVec.ofInt 19 2),      -- x3 = 0x1_0000_0000 -> w3 == 0 -> taken!
      encodeAddImm64 8#5 8#5 100#12,
      encodeCbnz64 3#5 (BitVec.ofInt 19 2),     -- x3 != 0 -> taken!
      encodeAddImm64 8#5 8#5 200#12,
      encodeAddImm64 8#5 8#5 4#12               -- +4 -> total 7
    ]
    initRegs := padRegs11 #[0x80000000_000000F0, 0x80000000_0000000F, 0x00000001_00000000]
    expect := [(6, 7)]
  }

  -- (D) Shift & rotate masking (`shAmt & 63` vs `shAmt & 31`), ROR imm/reg, ASR, UBFX, SXTW (14 cases)
  let shiftAmts : Array (String × UInt64) := #[
    ("sh0",   0),
    ("sh1",   1),
    ("sh31",  31),
    ("sh32",  32),
    ("sh33",  33),
    ("sh63",  63),
    ("sh64",  64),
    ("sh65",  65),
    ("shMax", u64Max)
  ]
  for (stag, sh) in shiftAmts do
    let x : UInt64 := 0x81234567_89ABCDEF
    let s64 := sh &&& 63
    let s32 := (sh &&& 31).toUInt32
    let x32 := x.toUInt32
    let expLsl64 := x <<< s64
    let expLsr64 := x >>> s64
    let expAsr64 := Trjitt.Sbpf.arsh64 x sh
    let expRor64 := if s64 == 0 then x else (x >>> s64) ||| (x <<< (64 - s64))
    let expLsl32 := (x32 <<< s32).toUInt64
    let expLsr32 := (x32 >>> s32).toUInt64
    let expAsr32 := Trjitt.Sbpf.arsh32 x sh
    let expRor32 := (if s32 == 0 then x32 else (x32 >>> s32) ||| (x32 <<< (32 - s32))).toUInt64
    cs := cs.push {
      name := s!"arm64_shifts_rotates_64_32_{stag}"
      body := #[
        encodeLslv64 3#5 1#5 2#5,
        encodeLsrv64 4#5 1#5 2#5,
        encodeAsrv64 5#5 1#5 2#5,
        encodeRorv64 6#5 1#5 2#5,
        encodeLslv32 8#5 1#5 2#5,
        encodeLsrv32 9#5 1#5 2#5,
        encodeAsrv32 10#5 1#5 2#5,
        encodeRorv32 11#5 1#5 2#5
      ]
      initRegs := padRegs11 #[x, sh, poison, poison, poison, poison, poison, poison, poison, poison]
      expect := [
        (2, expLsl64), (3, expLsr64), (4, expAsr64), (5, expRor64),
        (6, expLsl32), (7, expLsr32), (8, expAsr32), (9, expRor32)
      ]
    }

  cs := cs.push {
    name := "arm64_ror_imm_and_ubfx_sxtw_uxth"
    body := #[
      encodeRorImm64 3#5 1#5 13#6,
      encodeRorImm32 4#5 1#5 7#5,
      encodeUbfx64   5#5 1#5 13 27,     -- extract bits [39:13]
      encodeSxtw     6#5 1#5,           -- sign-extend low 32 (0x89ABCDEF -> 0xFFFFFFFF89ABCDEF)
      encodeUxth64   8#5 1#5,           -- low 16 bits (0xCDEF)
      encodeAsrImm64 9#5 1#5 63#6,      -- sign bit -> all 1s
      encodeAsrImm32 10#5 1#5 31#5,     -- 32-bit sign bit -> 0x00000000FFFFFFFF
      encodeLslImm64 11#5 2#5 17        -- immediate shift left
    ]
    initRegs := padRegs11 #[0x81234567_89ABCDEF, 0x00000000_12345678, poison, poison, poison, poison, poison, poison, poison, poison]
    expect := [
      (2, ((0x81234567_89ABCDEF : UInt64) >>> 13) ||| ((0x81234567_89ABCDEF : UInt64) <<< 51)),
      (3, (((0x89ABCDEF : UInt32) >>> 7) ||| ((0x89ABCDEF : UInt32) <<< 25)).toUInt64),
      (4, ((0x81234567_89ABCDEF : UInt64) >>> 13) &&& (((1 : UInt64) <<< 27) - 1)),
      (5, 0xFFFFFFFF_89ABCDEF),
      (6, 0xCDEF),
      (7, 0xFFFFFFFF_FFFFFFFF),
      (8, 0x00000000_FFFFFFFF),
      (9, (0x00000000_12345678 : UInt64) <<< 17)
    ]
  }
  cs := cs.push {
    name := "arm64_ubfx_sxtw_positive_and_edge_bits"
    body := #[
      encodeUbfx64 3#5 1#5 63 1,        -- MSB only
      encodeUbfx64 4#5 1#5 0 8,         -- LSB byte
      encodeUbfx64 5#5 1#5 32 32,       -- upper 32 bits
      encodeSxtw   6#5 2#5,             -- positive 0x7FFFFFFF -> 0x000000007FFFFFFF
      encodeAndLowBits64 8#5 1#5 12     -- logical immediate mask low 12 bits
    ]
    initRegs := padRegs11 #[0x81234567_89ABCDEF, 0xFFFF_FFFF_7FFF_FFFF, poison, poison, poison, poison, poison]
    expect := [(2, 1), (3, 0xEF), (4, 0x81234567), (5, 0x7FFFFFFF), (6, 0xDEF)]
  }

  -- (E) `UMULH`, `SMULH`, `ConstDiv` magic constants, `UDIV`/`SDIV`, `MSUB`, `CSINC`/`CSET` (14 cases, `mode = .arm64Ext`)
  cs := cs.push {
    name := "arm64_umulh_extreme_products"
    mode := .arm64Ext
    body := #[
      encodeUmulh64 8#5 1#5 1#5,    -- u64Max * u64Max >> 64 = u64Max - 1
      encodeUmulh64 9#5 2#5 2#5,    -- (2^63 + 1)^2 >> 64 = 2^62 + 1
      encodeUmulh64 10#5 1#5 3#5,   -- u64Max * 0 = 0
      encodeUmulh64 11#5 4#5 5#5    -- 0x0123456789ABCDEF * 0xFEDCBA9876543210 >> 64
    ]
    initRegs := padRegs11 #[u64Max, 0x8000000000000001, 0, 0x0123456789ABCDEF, 0xFEDCBA9876543210]
    expect := [
      (6, u64Max - 1),
      (7, 0x4000000000000001),
      (8, 0),
      (9, UInt64.ofNat ((0x0123456789ABCDEF * 0xFEDCBA9876543210) / (2 ^ 64)))
    ]
  }
  -- Test `ConstDiv` magic-constant division on divisors 3, 7, 10, 250, 1000!
  let constDivDivisors : Array UInt64 := #[3, 7, 10, 250, 1000]
  for d in constDivDivisors do
    let n : UInt64 := 0xF1234567_89ABCDE7
    let mut body : Array (BitVec 32) := #[]
    match Trjitt.Emit.ConstDiv.chooseUdiv64Magic d with
    | some (.mulShift m sh) =>
      body := emitArm64Imm64 12#5 m
      body := body.push (encodeUmulh64 8#5 1#5 12#5)
      if sh > 0 then
        body := body.push (encodeLsrImm64 8#5 8#5 (BitVec.ofNat 6 sh))
    | some (.mulAddShift mLow sh) =>
      body := emitArm64Imm64 12#5 mLow
      body := body ++ #[
        encodeUmulh64  8#5 1#5 12#5,
        encodeSubReg64 9#5 1#5 8#5,
        encodeLsrImm64 9#5 9#5 1#6,
        encodeAddReg64 8#5 8#5 9#5
      ]
      if sh > 1 then
        body := body.push (encodeLsrImm64 8#5 8#5 (BitVec.ofNat 6 (sh - 1)))
    | _ =>
      body := body.push (encodeUdiv64 8#5 1#5 2#5)
    body := body ++ #[
      encodeUdiv64 9#5 1#5 2#5,
      encodeMsub64 10#5 8#5 2#5 1#5  -- remainder = n - q * d
    ]
    cs := cs.push {
      name := s!"arm64_constdiv_umulh_div_{d}"
      mode := .arm64Ext
      body := body
      initRegs := padRegs11 #[n, d]
      expect := [(6, n / d), (7, n / d), (8, n % d)]
    }

  cs := cs.push {
    name := "arm64_udiv_sdiv_64_32_edge_traps"
    mode := .arm64Ext
    body := #[
      encodeUdiv64 8#5 1#5 2#5,      -- u64Max / 0 = 0 (ARMv8 non-trapping!)
      encodeSdiv64 9#5 3#5 1#5,      -- INT64_MIN / -1 = INT64_MIN (ARMv8 non-trapping!)
      encodeSdiv32 10#5 4#5 1#5,     -- INT32_MIN / -1 = 0x0000000080000000 (zero-ext!)
      encodeUdiv32 11#5 5#5 6#5      -- 0xFFFFFFFE / 3 zero-ext
    ]
    initRegs := padRegs11 #[u64Max, 0, i64Min, 0xDEAD_BEEF_8000_0000, 0xFFFF_FFFF_FFFF_FFFE, 3, poison, poison, poison, poison]
    expect := [(6, 0), (7, i64Min), (8, 0x80000000), (9, (0xFFFFFFFE : UInt32).toNat.toUInt64 / 3)]
  }
  cs := cs.push {
    name := "arm64_sdiv_msub_signed_trunc_zero"
    mode := .arm64Ext
    body := #[
      encodeSdiv64 8#5 1#5 2#5,       -- (-17) / 5 = -3
      encodeMsub64 9#5 8#5 2#5 1#5,   -- (-17) - (-3)*5 = -2
      encodeSdiv32 10#5 3#5 4#5,      -- (-17) / (-5) = 3 (zero-ext)
      encodeMsub32 11#5 10#5 4#5 3#5  -- (-17) - 3*(-5) = -2 as u32 (0xFFFFFFFE)
    ]
    initRegs := padRegs11 #[Int64.toUInt64 (-17), 5, 0xAAAA_BBBB_FFFF_FFEF, 0xCCCC_DDDD_FFFF_FFFB, 0, 0, poison, poison, poison, poison]
    expect := [(6, Int64.toUInt64 (-3)), (7, Int64.toUInt64 (-2)), (8, 3), (9, 0xFFFFFFFE)]
  }
  cs := cs.push {
    name := "arm64_smulh_signed_boundary_hi64"
    mode := .arm64Ext
    body := #[
      encodeSmulh64 8#5 1#5 2#5,     -- 1 * (-1) = -1 -> hi64 = 0xFFFFFFFF_FFFFFFFF (fdiv, NOT 0!)
      encodeSmulh64 9#5 3#5 3#5,     -- INT64_MIN * INT64_MIN = 2^126 -> hi64 = 0x40000000_00000000
      encodeSmulh64 10#5 3#5 2#5,    -- INT64_MIN * (-1) = +2^63 -> hi64 = 0
      encodeSmulh64 11#5 4#5 4#5,    -- INT64_MAX * INT64_MAX = (2^63-1)^2 -> hi64 = 0x3FFFFFFF_FFFFFFFF
      encodeSmulh64 5#5 4#5 3#5,     -- INT64_MAX * INT64_MIN = -(2^126 - 2^63) -> hi64 = 0xC0000000_00000000
      encodeSmulh64 6#5 5#5 1#5      -- (-2^62) * 1 -> hi64 = 0xFFFFFFFF_FFFFFFFF
    ]
    initRegs := padRegs11 #[1, u64Max, i64Min, i64Max, 0, 0, poison, poison, poison, poison]
    expect := [
      (6, u64Max),
      (7, 0x40000000_00000000),
      (8, 0),
      (9, 0x3FFFFFFF_FFFFFFFF),
      (4, 0xC0000000_00000000),
      (5, u64Max)
    ]
  }
  cs := cs.push {
    name := "arm64_csinc_cset_cond_wrap"
    mode := .arm64Ext
    body := #[
      encodeCmpReg64 1#5 2#5,        -- 10 vs 10 -> EQ=true, NE=false
      encodeCset64   8#5 0#4,        -- CSET EQ -> 1
      encodeCset64   9#5 1#4,        -- CSET NE -> 0
      encodeCsinc64  10#5 3#5 4#5 0#4, -- EQ true -> x3 (0x1234)
      encodeCsinc64  11#5 3#5 4#5 1#4, -- NE false -> x4 + 1 = 0xFFFFFFFF_FFFFFFFF + 1 = 0!
      encodeCmpReg64 5#5 6#5,        -- -1 vs 1 -> LT=true (signed), HI=true (unsigned)
      encodeCset64   1#5 11#4,       -- CSET LT -> 1
      encodeCset64   2#5 8#4         -- CSET HI -> 1
    ]
    initRegs := padRegs11 #[10, 10, 0x1234, u64Max, u64Max, 1, poison, poison, poison, poison]
    expect := [(6, 1), (7, 0), (8, 0x1234), (9, 0), (0, 1), (1, 1)]
  }

  -- (F) Endian byte-swaps (`REV16`, `REV32`, `REV64`) (4 cases)
  cs := cs.push {
    name := "arm64_rev16_rev32_rev64"
    body := #[
      encodeRev16_32 8#5 1#5,   -- swaps each 16-bit half in low 32 bits, clears upper 32!
      encodeRev32    9#5 1#5,   -- reverses low 32 bits, clears upper 32!
      encodeRev64    10#5 1#5,  -- reverses all 64 bits
      encodeRev64    11#5 10#5  -- round-trip back to original x1
    ]
    initRegs := padRegs11 #[0x01234567_89ABCDEF, 0, 0, 0, 0, 0, poison, poison, poison, poison]
    expect := [
      (6, 0x00000000_AB89EFCD),
      (7, 0x00000000_EFCDAB89),
      (8, 0xEFCDAB89_67452301),
      (9, 0x01234567_89ABCDEF)
    ]
  }
  cs := cs.push {
    name := "arm64_rev_boundary_patterns"
    body := #[
      encodeRev16_32 8#5 1#5,
      encodeRev32    9#5 2#5,
      encodeRev64    10#5 3#5
    ]
    initRegs := padRegs11 #[0xFFFF_FFFF_00FF_8001, 0xDEAD_BEEF_1122_3344, 0x8000_0000_0000_0001, 0, 0, 0, poison, poison, poison]
    expect := [(6, 0xFF00_0180), (7, 0x4433_2211), (8, 0x0100_0000_0000_0080)]
  }

  -- (G) Little-endian 1/2/4/8B memory loads/stores + LDUR/STUR + 128-bit LDP/STP + BL/RET (6 cases)
  cs := cs.push {
    name := "arm64_mem_le_lnsym_native_1_4_8"
    body := #[
      encodeStr64 1#5 7#5 0#12,     -- [x7+0..7] = 0x0123456789ABCDEF
      encodeLdrb  8#5 7#5 0#12,     -- byte 0 = 0xEF (zero-ext)
      encodeLdrb  9#5 7#5 7#12,     -- byte 7 = 0x01 (zero-ext)
      encodeLdr32 10#5 7#5 1#12,    -- word at +4 = 0x01234567 (zero-ext)
      encodeStrb  2#5 7#5 1#12,     -- overwrite byte +1 with 0xAA
      encodeStr32 3#5 7#5 1#12,     -- overwrite word +4 with 0x55667788
      encodeLdr64 11#5 7#5 0#12     -- reload full 64-bit word = 0x55667788_89ABAAEF
    ]
    initRegs := padRegs11 #[0x01234567_89ABCDEF, 0xFFFF_AA, 0xFFFF_FFFF_55667788, 0, 0, 0, poison, poison, poison, poison]
    initMem := mkPatternMem 0x1010
    expect := [(6, 0xEF), (7, 0x01), (8, 0x01234567), (9, 0x55667788_89ABAAEF)]
  }
  cs := cs.push {
    name := "arm64_mem_le_1_2_4_8_aliasing"
    mode := .arm64Ext
    body := #[
      encodeStr64 1#5 7#5 0#12,     -- [x7+0..7] = 0x0123456789ABCDEF (LE: EF CD AB 89 67 45 23 01)
      encodeLdrb  8#5 7#5 0#12,     -- byte 0 = 0xEF (zero-ext)
      encodeLdrh  9#5 7#5 1#12,     -- halfword at +2 (scaled by 2!) = 0x89AB
      encodeLdr32 10#5 7#5 1#12,    -- word at +4 (scaled by 4!) = 0x01234567
      encodeStrb  2#5 7#5 1#12,     -- overwrite byte +1 with 0xAA -> EF AA AB 89 ...
      encodeStrh  3#5 7#5 2#12,     -- overwrite halfword +4 with 0xBBCC -> ... CC BB 23 01
      encodeLdr64 11#5 7#5 0#12     -- reload full 64-bit word = 0x0123BBCC_89ABAAEF
    ]
    initRegs := padRegs11 #[0x01234567_89ABCDEF, 0xFFFF_AA, 0xFFFF_BBCC, 0, 0, 0, poison, poison, poison, poison]
    initMem := mkPatternMem 0x1111
    expect := [(6, 0xEF), (7, 0x89AB), (8, 0x01234567), (9, 0x0123BBCC_89ABAAEF)]
  }
  cs := cs.push {
    name := "arm64_mem_unscaled_unaligned_ldur_stur"
    mode := .arm64Ext
    body := #[
      encodeAddImm64 12#5 7#5 16#12,
      encodeStur64   1#5 12#5 (BitVec.ofInt 9 (-5)),   -- store at [x7 + 11]
      encodeLdur64   8#5 12#5 (BitVec.ofInt 9 (-5)),   -- reload at [x7 + 11]
      encodeStur64   2#5 7#5 (BitVec.ofInt 9 3),       -- store at [x7 + 3] (unaligned!)
      encodeLdur64   9#5 7#5 (BitVec.ofInt 9 3)
    ]
    initRegs := padRegs11 #[0x11223344_55667788, 0x99AABBCC_DDEEFF00]
    initMem := mkPatternMem 0x2222
    expect := [(6, 0x11223344_55667788), (7, 0x99AABBCC_DDEEFF00)]
  }
  cs := cs.push {
    name := "arm64_ldur_stur_all_4_widths"
    mode := .arm64Ext
    body := #[
      encodeAddImm64 12#5 7#5 32#12,
      encodeStur64   1#5 12#5 (BitVec.ofInt 9 (-8)),   -- [x7+24..31] = 0x0102030405060708
      encodeSturb    2#5 12#5 (BitVec.ofInt 9 (-7)),   -- byte at [x7+25] = 0xAA
      encodeSturh    3#5 12#5 (BitVec.ofInt 9 (-5)),   -- halfword at [x7+27..28] = 0xBBCC
      encodeStur32   4#5 12#5 (BitVec.ofInt 9 (-3)),   -- word at [x7+29..32] = 0x11223344
      encodeLdurb    8#5 12#5 (BitVec.ofInt 9 (-7)),   -- = 0xAA (zero-ext!)
      encodeLdurh    9#5 12#5 (BitVec.ofInt 9 (-5)),   -- = 0xBBCC (zero-ext!)
      encodeLdur32   10#5 12#5 (BitVec.ofInt 9 (-3)),  -- = 0x11223344 (zero-ext!)
      encodeLdur64   11#5 12#5 (BitVec.ofInt 9 (-8))   -- reload modified 8 bytes at [x7+24..31]
    ]
    initRegs := padRegs11 #[0x01020304_05060708, 0xFFFF_AA, 0xFFFF_BBCC, 0xFFFF_FFFF_11223344, 0, 0, poison, poison, poison, poison]
    initMem := mkPatternMem 0x2424
    expect := [
      (6, 0xAA),
      (7, 0xBBCC),
      (8, 0x11223344),
      (9, 0x223344BB_CC06AA08)
    ]
  }
  cs := cs.push {
    name := "arm64_ldp_stp_signed_pre_post_128bit"
    body := #[
      encodeStp64Signed 1#5 2#5 7#5 (BitVec.ofInt 7 2),   -- [x7+16] = x1, [x7+24] = x2
      encodeLdp64Signed 8#5 9#5 7#5 (BitVec.ofInt 7 2),   -- x8 = x1, x9 = x2
      encodeAddImm64    12#5 7#5 64#12,                   -- x12 = x7 + 64
      encodeStp64Pre    3#5 4#5 12#5 (BitVec.ofInt 7 (-2)), -- x12 -= 16 ([x7+48]=x3, [x7+56]=x4)
      encodeLdp64Post   10#5 11#5 12#5 (BitVec.ofInt 7 2),  -- x10=x3, x11=x4, x12 += 16
      encodeSubReg64    5#5 12#5 7#5                      -- x5 = x12 - x7 = 64
    ]
    initRegs := padRegs11 #[0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738]
    initMem := mkPatternMem 0x3333
    expect := [
      (6, 0x0102030405060708), (7, 0x1112131415161718),
      (8, 0x2122232425262728), (9, 0x3132333435363738),
      (4, 64)
    ]
  }
  cs := cs.push {
    name := "arm64_nested_bl_ret_call_chain"
    -- Layout of body words:
    -- 0: bl +2 -> word 2 (subA)
    -- 1: b +8  -> word 9 (end of body)
    -- 2 (subA): stp x29, x30, [sp, #-16]!
    -- 3: add x1, x1, #10
    -- 4: bl +3 -> word 7 (subB)
    -- 5: ldp x29, x30, [sp], #16
    -- 6: ret
    -- 7 (subB): add x1, x1, x2
    -- 8: ret
    -- 9 (done): mov x8, x1
    body := #[
      encodeBl (BitVec.ofInt 26 2),
      encodeB  (BitVec.ofInt 26 8),
      encodeStp64Pre 29#5 30#5 31#5 (BitVec.ofInt 7 (-2)),
      encodeAddImm64 1#5 1#5 10#12,
      encodeBl (BitVec.ofInt 26 3),
      encodeLdp64Post 29#5 30#5 31#5 (BitVec.ofInt 7 2),
      encodeRet 30#5,
      encodeAddReg64 1#5 1#5 2#5,
      encodeRet 30#5,
      encodeMovReg64 8#5 1#5
    ]
    initRegs := padRegs11 #[100, 37]
    expect := [(0, 147), (6, 147)]
  }

  -- (H) PRNG-fuzzed ARM64 sequences: 40 pure LNSym (`Arm.run`) + 16 extended (`stepi_arm64_ext`)!
  let mut rng : UInt64 := 0xA464_5EED_C051_0001
  let workRegs : Array (BitVec 5) := #[1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 8#5, 9#5, 10#5, 11#5]
  for caseIdx in [0:56] do
    let useExt := caseIdx ≥ 40
    let mut initRs := Array.mkEmpty 11
    for j in [0:11] do
      let (v, rng') := splitMix64 rng
      rng := rng'
      let chosen := if (v &&& 3) == 0 then boundaryU64s[(v >>> 4).toNat % boundaryU64s.size]! else v
      initRs := initRs.push (if j < 10 then chosen else 0)
    let (memSeed, rng') := splitMix64 rng
    rng := rng'
    let mut body : Array (BitVec 32) := #[]
    let nInsns := 14 + (caseIdx % 7)
    for _ in [0:nInsns] do
      let (k, r1) := splitMix64 rng
      let (p, r2) := splitMix64 r1
      rng := r2
      let rd := workRegs[p.toNat % workRegs.size]!
      let rn := workRegs[(p >>> 8).toNat % workRegs.size]!
      let rm := workRegs[(p >>> 16).toNat % workRegs.size]!
      let ra := workRegs[(p >>> 24).toNat % workRegs.size]!
      let opSel := k.toNat % (if useExt then 36 else 25)
      let w : BitVec 32 := match opSel with
        | 0  => encodeAddReg64 rd rn rm
        | 1  => encodeSubReg64 rd rn rm
        | 2  => encodeAddReg32 rd rn rm
        | 3  => encodeSubReg32 rd rn rm
        | 4  => encodeAndReg64 rd rn rm
        | 5  => encodeOrrReg64 rd rn rm
        | 6  => encodeEorReg64 rd rn rm
        | 7  => encodeAndReg32 rd rn rm
        | 8  => encodeOrrReg32 rd rn rm
        | 9  => encodeEorReg32 rd rn rm
        | 10 => encodeAddsReg64 rd rn rm
        | 11 => encodeAdc64 rd rn rm
        | 12 => encodeSubsReg64 rd rn rm
        | 13 => encodeSbc64 rd rn rm
        | 14 => encodeLslv64 rd rn rm
        | 15 => encodeLsrv64 rd rn rm
        | 16 => encodeAsrv64 rd rn rm
        | 17 => encodeRorv64 rd rn rm
        | 18 => encodeLslv32 rd rn rm
        | 19 => encodeAsrv32 rd rn rm
        | 20 => encodeRorv32 rd rn rm
        | 21 => encodeRev16_32 rd rn
        | 22 => encodeRev32 rd rn
        | 23 => encodeRev64 rd rn
        | 24 =>
          let sub := (p >>> 32).toNat % 6
          let off8 := BitVec.ofNat 12 ((p >>> 40).toNat % 12)
          match sub with
          | 0 => encodeStr64 rn 7#5 off8
          | 1 => encodeLdr64 rd 7#5 off8
          | 2 => encodeStrb rn 7#5 (BitVec.ofNat 12 ((p >>> 40).toNat % 96))
          | 3 => encodeLdr32 rd 7#5 (BitVec.ofNat 12 ((p >>> 40).toNat % 24))
          | 4 => encodeCsel64 rd rn rm (BitVec.ofNat 4 ((p >>> 40).toNat % 14))
          | _ => encodeMadd64 rd rn rm ra
        | 25 => encodeUmulh64 rd rn rm
        | 26 => encodeSmulh64 rd rn rm
        | 27 => encodeUdiv64 rd rn rm
        | 28 => encodeSdiv64 rd rn rm
        | 29 => encodeUdiv32 rd rn rm
        | 30 => encodeMsub64 rd rn rm ra
        | 31 => encodeLdrh rd 7#5 (BitVec.ofNat 12 ((p >>> 40).toNat % 48))
        | 32 => encodeStrh rn 7#5 (BitVec.ofNat 12 ((p >>> 40).toNat % 48))
        | 33 => encodeLdur64 rd 7#5 (BitVec.ofNat 9 ((p >>> 40).toNat % 88))
        | 34 => encodeStur64 rn 7#5 (BitVec.ofNat 9 ((p >>> 40).toNat % 88))
        | _  => encodeCsinc64 rd rn rm (BitVec.ofNat 4 ((p >>> 40).toNat % 14))
      body := body.push w
    cs := cs.push {
      name := s!"arm64_fuzz_{if useExt then "ext_" else "lnsym_"}{caseIdx}"
      body := body
      initRegs := initRs
      initMem := mkPatternMem memSeed
      mode := if useExt then .arm64Ext else .lnsym
    }
  return cs

/-! ## 4. x86-64 Extra Encoders (`CMOVcc`, `ADC`/`SBB` rr, `ROL`) & `ZellicX86` Concrete Executor -/

/-- `CMOVcc r64, r64` (`REX.W 0F 40+cc /r`). -/
private def cmov64rr (cc : X64Cond) (dst src : X64Reg) : List ZellicX86.Byte :=
  [rexByte true (dst.val ≥ 8) false (src.val ≥ 8), 0x0F#8, BitVec.ofNat 8 (0x40 + cc.code),
   modrmByte 3 dst.val src.val]

/-- `CMOVcc r32, r32` (`[REX] 0F 40+cc /r`; zero-extends upper 32 bits even when cond is false!). -/
private def cmov32rr (cc : X64Cond) (dst src : X64Reg) : List ZellicX86.Byte :=
  rexOpt (dst.val ≥ 8) false (src.val ≥ 8) ++
    [0x0F#8, BitVec.ofNat 8 (0x40 + cc.code), modrmByte 3 dst.val src.val]

/-- `ADC r64, r64` (`REX.W 11 /r`). -/
private def adc64rr (dst src : X64Reg) : List ZellicX86.Byte :=
  [rexByte true (src.val ≥ 8) false (dst.val ≥ 8), 0x11#8, modrmByte 3 src.val dst.val]

/-- `SBB r64, r64` (`REX.W 19 /r`). -/
private def sbb64rr (dst src : X64Reg) : List ZellicX86.Byte :=
  [rexByte true (src.val ≥ 8) false (dst.val ≥ 8), 0x19#8, modrmByte 3 src.val dst.val]

/-- `ROL r64, imm8` (`REX.W C1 /0 ib`). -/
private def rol64ri8 (dst : X64Reg) (imm : UInt8) : List ZellicX86.Byte :=
  [rexByte true false false (dst.val ≥ 8), 0xC1#8, modrmByte 3 0 dst.val, BitVec.ofNat 8 imm.toNat]

/-- `ROL r16, imm8` (`66 [REX] C1 /0 ib`; preserves upper 48 bits!). -/
private def rol16imm (dst : X64Reg) (imm : UInt8) : List ZellicX86.Byte :=
  [0x66#8] ++ rexOpt false false (dst.val ≥ 8) ++
    [0xC1#8, modrmByte 3 0 dst.val, BitVec.ofNat 8 imm.toNat]

/-- `ROL r64, cl` (`REX.W D3 /0`). -/
private def rol64cl (dst : X64Reg) : List ZellicX86.Byte :=
  [rexByte true false false (dst.val ≥ 8), 0xD3#8, modrmByte 3 0 dst.val]

/-- `ROR r64, cl` (`REX.W D3 /1`). -/
private def ror64cl (dst : X64Reg) : List ZellicX86.Byte :=
  [rexByte true false false (dst.val ≥ 8), 0xD3#8, modrmByte 3 1 dst.val]

/-- Wrap an x86-64 micro-program body in the uniform SysV AMD64 `TrjittNativeCtx` harness:
    - Keeps `rdi = ctx` untouched and never clobbers callee-saved regs (`rbx, rbp, r12..r15`)
    - Loads `rax, rcx, rdx, r8, r9, r10, r11` from `ctx->regs[0..6]` and `rsi = ctx->input_ptr`
    - Runs `body`
    - Stores `rax, rcx, rdx, r8, r9, r10, r11` back to `ctx->regs[0..6]` and executes `RET`. -/
private def wrapX64Body (body : List ZellicX86.Byte) : List ZellicX86.Byte :=
  let prologue : List ZellicX86.Byte :=
    mov64rm rax rdi 0 ++
    mov64rm rcx rdi 8 ++
    mov64rm rdx rdi 16 ++
    mov64rm r8  rdi 24 ++
    mov64rm r9  rdi 32 ++
    mov64rm r10 rdi 40 ++
    mov64rm r11 rdi 48 ++
    mov64rm rsi rdi 0x98 ++
    alu64rr .cmp rax rax  -- deterministically initialize RFLAGS (CF=0, ZF=1, SF=0, OF=0, PF=1, AF=0)
  let epilogue : List ZellicX86.Byte :=
    mov64mr rdi 0  rax ++
    mov64mr rdi 8  rcx ++
    mov64mr rdi 16 rdx ++
    mov64mr rdi 24 r8  ++
    mov64mr rdi 32 r9  ++
    mov64mr rdi 40 r10 ++
    mov64mr rdi 48 r11 ++
    ret
  prologue ++ body ++ epilogue

private def x64CodePage    : Nat := 0x100
private def x64CtxPage     : Nat := 0x200
private def x64StackPage   : Nat := 0x300
private def x64MemPage     : Nat := 0x400
private def x64CodeBase    : ZellicX86.Addr := BitVec.ofNat 64 (x64CodePage * 4096)
private def x64CtxBase     : ZellicX86.Addr := BitVec.ofNat 64 (x64CtxPage * 4096)
private def x64StackInitSp : ZellicX86.Addr := BitVec.ofNat 64 (x64StackPage * 4096 + 0xFF8)
private def x64MemBase     : ZellicX86.Addr := BitVec.ofNat 64 (x64MemPage * 4096)
private def x64RetAddr     : ZellicX86.Addr := 0x000000000010F000#64

private def zellicBaseProfile : ZellicX86.Profile :=
  let feat : ZellicX86.Features := {
    ssse3 := false, sse41 := false, sha := false, bmi1 := false, lzcnt := false,
    avx := false, avx512f := false, apx := false, pku := false, nx := true,
    la57 := false, sse42 := false, bmi2 := false, avx2 := false, avx512bw := false,
    avx512dq := false, avx512vl := false, movbe := false, rdtscp := false, sse3 := false,
    fma := false, cetSs := false, rtm := false, hle := false, xsavec := false
  }
  {
    vendor := .intel
    feat := feat
    aux := { hwcap := 0, hwcap2 := 0, minSigStkSz := 2048 }
    cpus := 1
    cpuid := fun _ _ _ => { eax := 0, ebx := 0, ecx := 0, edx := 0 }
    xcr0 := none
    mxcsrMask := 0xFFFF
    tscAux := fun _ => 0
    fdpExcptnOnly := false
    fcsDeprecated := false
    amdErrPtrs := false
    linux := {
      vdsoData := fun _ => false
      vdsoText := []
      compatBrk := false
    }
  }

/-- Quiet deterministic `ZellicX86.Oracle`: zero environment events between instructions,
    and answers `Request.undefined w` with either `0` (`fillOnes = false`) or `allOnes`
    (`fillOnes = true`) so we verify our tests never depend on Intel/AMD undefined status flags. -/
private def mkQuietOracle (fillOnes : Bool) : ZellicX86.Oracle := fun _ r =>
  match r with
  | .undefined w => if fillOnes then BitVec.allOnes w else BitVec.zero w
  | .pick _ => ⟨0, Nat.zero_lt_succ _⟩
  | .between _ => ⟨[], fun _ h => nomatch h⟩
  | .read _ _ => .data [] (Nat.zero_le _)
  | .readFail _ _ => none
  | .write _ _ => .wrote 0 (Nat.zero_le _)
  | .writeRefused _ => none
  | .writeFault _ _ _ => .wrote 0 (Nat.zero_le _)
  | .fileAttrs _ => { noexec := false, append := false, swap := false, writeSealed := false }
  | .place _ => 0#64
  | .memFail _ => none
  | .growFail _ => false
  | .hugeFail _ => false
  | .dataLimitIgnored => false
  | .tsc => 0#64
  | .xinuse req => ⟨req, by simp⟩
  | .randomCount _ => .ok ⟨0, Nat.zero_lt_succ _⟩
  | .randomBytes k => ⟨List.replicate k 0, List.length_replicate⟩
  | .readlink .. => .target []
  | .stat _ => .error ⟨1, by omega⟩
  | .openAt .. => .error ⟨1, by omega⟩
  | .seekPast .. => false
  | .seek .. => .ok ⟨0, by decide⟩
  | .ioctlGet _ _ _ => .error ⟨1, by omega⟩
  | .close _ => none
  | .fdGrow _ => .error ⟨1, by omega⟩
  | .fcntl .. => none
  | .positional .. => false
  | .resumeIds _ => ⟨(0#32, 0#32, 0#32), ⟨by simp; omega, by simp; omega⟩⟩
  | .setRlimit .. => none
  | .queued _ => false
  | .initPkru => ⟨0#32, by decide⟩
  | .clock _ => { sec := 0#64, nsec := ⟨0, by decide⟩ }
  | .rtcAlarm => false
  | .timezone => 0#64
  | .cpuNode _ => ⟨(0#32, 0#32), by simp; omega⟩

private def mkZellicFrame (b : ByteArray) : ZellicX86.Frame := fun off =>
  let idx := off.toNat
  if idx < b.size then BitVec.ofNat 8 (b.get! idx).toNat else 0#8

private def mkZellicStackFrame : ZellicX86.Frame :=
  let retBytes := le64 x64RetAddr.toNat.toUInt64
  fun off =>
    let idx := off.toNat
    if idx ≥ 0xFF8 then retBytes.getD (idx - 0xFF8) 0#8 else 0#8

private def mkZellicState (code : ByteArray) (initRegs : Array UInt64) (initMem : ByteArray) :
    ZellicX86.State :=
  let ctxBuf := buildCtxBytes initRegs x64MemBase.toNat.toUInt64 initMem.size
  let rxProt : ZellicX86.Prot := { read := true, write := false, exec := true }
  let rwProt : ZellicX86.Prot := { read := true, write := true,  exec := false }
  let rwxProt : ZellicX86.Prot := { read := true, write := true, exec := true }
  let mkMap (prot : ZellicX86.Prot) (backing area : Nat) : ZellicX86.Mapping := {
    prot := prot, backing := backing, pkey := 0, special := false,
    origin := none, area := area, maxProt := rwxProt, growsDown := false
  }
  let cover : List (Nat × Nat) := [(x64CodePage, 1), (x64CtxPage, 1), (x64StackPage, 1), (x64MemPage, 1)]
  let pageMap : ZellicX86.PageNum → Option ZellicX86.Mapping :=
    ZellicX86.mapOn cover fun p =>
      if p == BitVec.ofNat 52 x64CodePage then some (mkMap rxProt 0 0)
      else if p == BitVec.ofNat 52 x64CtxPage then some (mkMap rwProt 1 1)
      else if p == BitVec.ofNat 52 x64StackPage then some (mkMap rwProt 2 2)
      else if p == BitVec.ofNat 52 x64MemPage then some (mkMap rwProt 3 3)
      else none
  let backings : Nat → ZellicX86.Backing := fun idx =>
    match idx with
    | 0 => .priv (mkZellicFrame code)
    | 1 => .priv (mkZellicFrame ctxBuf)
    | 2 => .priv mkZellicStackFrame
    | 3 => .priv (mkZellicFrame initMem)
    | _ => .priv (fun _ => 0#8)
  let mem : ZellicX86.Memory := {
    map := pageMap
    backings := backings
    files := { page := fun _ _ => 0#8, size := fun _ => 0, denyWrite := fun _ => false, regular := fun _ => false }
    growsDown := []
    fresh := 4
    cover := cover
    covers := ZellicX86.mapOn_covers
  }
  let gprs : ZellicX86.Gprs := {
    rax := 0, rcx := 0, rdx := 0, rbx := 0,
    rsp := x64StackInitSp, rbp := 0, rsi := 0, rdi := x64CtxBase,
    r8 := 0, r9 := 0, r10 := 0, r11 := 0, r12 := 0, r13 := 0, r14 := 0, r15 := 0
  }
  let rflags : ZellicX86.Rflags := {
    cf := false, pf := false, af := false, zf := false, sf := false,
    tf := false, if_ := true, df := false, of := false, iopl := 0,
    nt := false, rf := false, vm := false, ac := false, vif := false,
    vip := false, id := false
  }
  let cpu : ZellicX86.Cpu := {
    gpr := gprs
    rip := x64CodeBase
    rflags := rflags
    seg := { cs := 0x33, ss := 0x2B, ds := 0, es := 0, fs := 0, gs := 0, fsBase := 0, gsBase := 0 }
    x87 := { st := fun _ => 0, fcw := 0x037F, fsw := 0, full := 0, fop := 0, fip := 0, fdp := 0 }
    vec := { zmm := fun _ => 0, k := fun _ => 0, mxcsr := 0x1F80 }
    pkru := 0
  }
  let proc : ZellicX86.Proc := {
    mm := { mem := mem, brkMin := 0x500000, brk := 0x500000, startBrk := 0x500000, startData := 0x500000, endData := 0x500000 }
    files := fun _ => none
    opens := { pos := fun _ => { offset := 0, append := false, flags := 0 }, next := 0 }
    sighand := fun _ => ZellicX86.SigAction.dfl
    signal := { pending := [], rlimits := fun _ => { cur := ZellicX86.RLIM_INFINITY, max := ZellicX86.RLIM_INFINITY }, unkillable := false }
    fdMax := 64
  }
  let thread : ZellicX86.ThreadK := {
    tid := 1, sigmask := 0, pending := [], altStack := ZellicX86.AltStack.disabled,
    rseq := none, clearChildTid := 0, robustList := 0, cpuidFaults := false,
    tscFaults := false, shstk := none, uid := 1000
  }
  { proc := proc, cpu := cpu, thread := thread }

private def readZellicU64LE (m : ZellicX86.Memory) (addr : ZellicX86.Addr) : UInt64 :=
  let b0 := (m.readByte addr).toNat.toUInt64
  let b1 := (m.readByte (addr.add 1)).toNat.toUInt64 <<< 8
  let b2 := (m.readByte (addr.add 2)).toNat.toUInt64 <<< 16
  let b3 := (m.readByte (addr.add 3)).toNat.toUInt64 <<< 24
  let b4 := (m.readByte (addr.add 4)).toNat.toUInt64 <<< 32
  let b5 := (m.readByte (addr.add 5)).toNat.toUInt64 <<< 40
  let b6 := (m.readByte (addr.add 6)).toNat.toUInt64 <<< 48
  let b7 := (m.readByte (addr.add 7)).toNat.toUInt64 <<< 56
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7

private def readZellicBytes (m : ZellicX86.Memory) (addr : ZellicX86.Addr) (len : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  for i in [0:len] do
    out := out.push (m.readByte (addr.add i)).toNat.toUInt8
  return out

/-- Execute an x86-64 machine-code `ByteArray` through unmodified `ZellicX86.step` until `rip == x64RetAddr`. -/
private def evalX64Formal (code : ByteArray) (initRegs : Array UInt64) (initMem : ByteArray)
    (fillUndefOnes : Bool := false) (maxSteps : Nat := 256) :
    Except String (Array UInt64 × ByteArray) := Id.run do
  let oracle := mkQuietOracle fillUndefOnes
  let mut s := mkZellicState code initRegs initMem
  let mut t : Nat := 0
  for _ in [0:maxSteps] do
    if s.cpu.rip == x64RetAddr then
      let mut outRegs := Array.mkEmpty 7
      for i in [0:7] do
        outRegs := outRegs.push (readZellicU64LE s.proc.mm.mem (x64CtxBase.add (i * 8)))
      let outMem := readZellicBytes s.proc.mm.mem x64MemBase initMem.size
      return .ok (outRegs, outMem)
    match (ZellicX86.step zellicBaseProfile s).runStream oracle t with
    | (.running s' _, t') =>
      s := s'
      t := t'
    | (.stopped out, _) =>
      return .error s!"ZellicX86 stopped unexpectedly at rip={u64Hex s.cpu.rip.toNat.toUInt64}: {repr out}"
  return .error s!"ZellicX86 exceeded {maxSteps} steps (stuck at rip={u64Hex s.cpu.rip.toNat.toUInt64})"

private structure X64Case where
  name     : String
  body     : List ZellicX86.Byte
  initRegs : Array UInt64
  initMem  : ByteArray := mkZeroBytes scratchMemLen
  /-- Optional independent mathematical checks `(regIdx, expectedValue)` (`0..6` -> `rax,rcx,rdx,r8,r9,r10,r11`). -/
  expect   : List (Nat × UInt64) := []

/-! ## 5. x86-64 Comprehensive Edge-Case + PRNG-Fuzzed Corpus (110+ Cases) -/

private def x64EdgeCases : Array X64Case := Id.run do
  let mut cs : Array X64Case := #[]
  let poison : UInt64 := 0xDEADBEEF_CAFEBABE
  let i64Min : UInt64 := 0x8000000000000000
  let i64Max : UInt64 := 0x7FFFFFFFFFFFFFFF
  let u64Max : UInt64 := 0xFFFFFFFFFFFFFFFF

  -- (A) 32-bit zero-extension (including false-condition `CMOVcc r32`!) vs 8/16-bit preservation (6 cases)
  cs := cs.push {
    name := "x64_zext32_alu_add_sub_and_or_xor_neg_mov"
    body :=
      alu32rr .add rax rcx ++        -- 0xFFFFFFFF + 2 = 1 (clears upper 32 of rax!)
      alu32rr .sub r8  rdx ++        -- 2 - 5 = 0xFFFFFFFD (clears upper 32 of r8!)
      alu32rr .and r9  r10 ++        -- clears upper 32 of r9!
      neg32 r10 ++                   -- -0x80000000 = 0x80000000 zero-ext!
      mov32rr r11 rcx                -- mov r11d, ecx -> clears upper 32 of r11!
    initRegs := padRegs11 #[0xAAAA_BBBB_FFFF_FFFF, 0xCCCC_DDDD_0000_0002, 5, 0xFFFF_FFFF_0000_0002,
                            0xFFFF_FFFF_F0F0_F0F0, 0xFFFF_FFFF_8000_0000, poison]
    expect := [(0, 1), (3, 0xFFFFFFFD), (4, 0x8000_0000), (5, 0x8000_0000), (6, 2)]
  }
  cs := cs.push {
    name := "x64_zext32_cmovcc_false_still_clears_hi32"
    body :=
      alu64rr .cmp rax rax ++         -- ZF=1 (e true, ne false)
      cmov32rr .ne r8 r9 ++           -- FALSE condition: MUST STILL zero-extend r8[31:0]!
      cmov32rr .e  r10 r9 ++          -- TRUE condition: copies r9[31:0] and zero-extends!
      cmov64rr .ne r11 r9             -- 64-bit FALSE condition: preserves full 64-bit r11!
    initRegs := padRegs11 #[42, 0, 0, 0x1111_2222_3333_4444, 0x5555_6666_7777_8888, poison, 0x9999_AAAA_BBBB_CCCC]
    expect := [(3, 0x3333_4444), (5, 0x7777_8888), (6, 0x9999_AAAA_BBBB_CCCC)]
  }
  cs := cs.push {
    name := "x64_setcc_r8_and_rol16_preserve_upper_bits"
    body :=
      alu64rr .cmp rax rax ++         -- ZF=1
      setcc8r .e  r8 ++               -- writes ONLY r8b=1, preserves upper 56 bits!
      setcc8r .ne r9 ++               -- writes ONLY r9b=0, preserves upper 56 bits!
      rol16imm r10 8 ++               -- rotates ONLY low 16 bits, preserves upper 48 bits!
      ror16imm r11 8
    initRegs := padRegs11 #[7, 0, 0, 0x12345678_9ABCDEFF, 0xFEDCBA98_765432FF,
                            0xAABBCCDD_EEFF1234, 0xAABBCCDD_EEFF5678]
    expect := [
      (3, 0x12345678_9ABCDE01),
      (4, 0xFEDCBA98_76543200),
      (5, 0xAABBCCDD_EEFF3412),
      (6, 0xAABBCCDD_EEFF7856)
    ]
  }
  cs := cs.push {
    name := "x64_zext32_shl_cl0_still_clears_hi32"
    body :=
      shift32cl .shl rax ++           -- cl = 0: still zero-extends upper 32 of rax on x86-64!
      shift32cl .shr r8 ++
      shift32cl .sar r9 ++
      mov32ri r10 0x80000001 ++
      imul32rr r11 r10
    initRegs := padRegs11 #[0xDEAD_BEEF_1234_5678, 0, 0, 0xAAAA_BBBB_8000_0001,
                            0xCCCC_DDDD_F000_0001, poison, 0xFFFF_FFFF_0000_0003]
    expect := [(0, 0x1234_5678), (3, 0x8000_0001), (4, 0xF000_0001), (5, 0x8000_0001), (6, 0x8000_0003)]
  }

  -- (B) 128-bit `ADD`/`ADC` and `SUB`/`SBB` carry/borrow chains (8 cases)
  let carryPairs : Array (String × UInt64 × UInt64 × UInt64 × UInt64) := #[
    ("zero_zero",     0, 0, 0, 0),
    ("u64max_plus_1", u64Max, 0, 1, 0),
    ("u64max_u64max", u64Max, u64Max, u64Max, u64Max),
    ("i64max_plus_1", i64Max, 0, 1, 0),
    ("i64min_i64min", i64Min, 5, i64Min, 7),
    ("zero_minus_1",  0, 1, 1, 0),
    ("borrow_chain",  0, 0, 1, 0),
    ("mixed_hi_lo",   0x8000000000000001, 0x123456789ABCDEF0, 0x8000000000000000, 0x0FEDCBA987654321)
  ]
  for (tag, aLo, aHi, bLo, bHi) in carryPairs do
    let sumLo := aLo + bLo
    let addCarry : UInt64 := if sumLo < aLo then 1 else 0
    let sumHi := aHi + bHi + addCarry
    let diffLo := aLo - bLo
    let subBorrow : UInt64 := if aLo < bLo then 1 else 0
    let diffHi := aHi - bHi - subBorrow
    cs := cs.push {
      name := s!"x64_u128_add_adc_sub_sbb_{tag}"
      body :=
        -- Copy (aLo=rax, aHi=rcx), (bLo=rdx, bHi=r8) into outputs:
        -- r9 = aLo + bLo, r10 = aHi + bHi + CF
        mov64rr r9 rax ++
        mov64rr r10 rcx ++
        alu64rr .add r9 rdx ++
        adc64rr r10 r8 ++
        -- rax = aLo - bLo, rcx = aHi - bHi - borrow
        alu64rr .sub rax rdx ++
        sbb64rr rcx r8
      initRegs := padRegs11 #[aLo, aHi, bLo, bHi]
      expect := [(4, sumLo), (5, sumHi), (0, diffLo), (1, diffHi)]
    }

  -- (C) All 10 `JmpCond`s via `Jcc`, `CMOVcc`, AND `SETcc` across boundary matrix (16 cases)
  let x64CondTable : Array (X64Cond × (UInt64 → UInt64 → Bool)) := #[
    (.e,  fun a b => a == b),
    (.ne, fun a b => a != b),
    (.ae, fun a b => a ≥ b),
    (.b,  fun a b => a < b),
    (.a,  fun a b => a > b),
    (.be, fun a b => a ≤ b),
    (.ge, fun a b => decide (Int64.ofUInt64 a ≥ Int64.ofUInt64 b)),
    (.l,  fun a b => decide (Int64.ofUInt64 a < Int64.ofUInt64 b)),
    (.g,  fun a b => decide (Int64.ofUInt64 a > Int64.ofUInt64 b)),
    (.le, fun a b => decide (Int64.ofUInt64 a ≤ Int64.ofUInt64 b))
  ]
  let cmpPairs : Array (String × UInt64 × UInt64) := #[
    ("0_vs_0",       0, 0),
    ("0_vs_1",       0, 1),
    ("1_vs_0",       1, 0),
    ("0_vs_m1",      0, u64Max),
    ("m1_vs_0",      u64Max, 0),
    ("min_vs_max",   i64Min, i64Max),
    ("max_vs_min",   i64Max, i64Min),
    ("min_vs_m1",    i64Min, u64Max),
    ("m1_vs_max",    u64Max, i64Max),
    ("min_vs_0",     i64Min, 0),
    ("max_vs_0",     i64Max, 0),
    ("u64max_vs_m1", u64Max, u64Max)
  ]
  for (ptag, a, b) in cmpPairs do
    -- Pack all 10 condition results via `SETcc` (r8), `CMOVcc` (r9), AND `Jcc` (r10)!
    let mut body : List ZellicX86.Byte :=
      mov32ri r8 0 ++
      mov32ri r9 0 ++
      mov32ri r10 0
    let mut expMask : UInt64 := 0
    let mut idx : Nat := 0
    for (cc, fn) in x64CondTable do
      let bitVal : Int32 := Int32.ofInt (1 <<< idx)
      if fn a b then expMask := expMask ||| (1 <<< idx.toUInt64)
      let setBitJcc := alu64ri32 .or r10 bitVal
      let invCc : X64Cond := match cc with
        | .e => .ne | .ne => .e | .ae => .b | .b => .ae | .a => .be | .be => .a
        | .ge => .l | .l => .ge | .g => .le | .le => .g | other => other
      body := body ++
        -- 1. SETcc into r11
        mov32ri r11 0 ++
        alu64rr .cmp rax rcx ++
        setcc8r cc r11 ++
        (if idx > 0 then shift64imm .shl r11 idx.toUInt8 else []) ++
        alu64rr .or r8 r11 ++
        -- 2. CMOVcc into r11
        mov32ri r11 0 ++
        mov64ri32 rdx bitVal ++
        alu64rr .cmp rax rcx ++
        cmov64rr cc r11 rdx ++
        alu64rr .or r9 r11 ++
        -- 3. Jcc rel8 skipping `or r10, bitVal` when inverted condition holds
        alu64rr .cmp rax rcx ++
        jccRel8 invCc (Int8.ofInt setBitJcc.length) ++
        setBitJcc
      idx := idx + 1
    cs := cs.push {
      name := s!"x64_cmp64_all10_jcc_cmov_setcc_{ptag}"
      body := body
      initRegs := padRegs11 #[a, b]
      expect := [(3, expMask), (4, expMask), (5, expMask)]
    }

  -- 32-bit CMP with differing upper 32 bits
  let cmp32Pairs : Array (String × UInt64 × UInt64) := #[
    ("hi_diff_eq",    0xDEAD_0000_8000_0000, 0xBEEF_FFFF_8000_0000),
    ("i32min_vs_m1",  0x0000_0000_8000_0000, 0x0000_0000_FFFF_FFFF),
    ("i32max_vs_min", 0xFFFF_FFFF_7FFF_FFFF, 0x0000_0000_8000_0000),
    ("0_vs_m1_32",    0xFFFF_FFFF_0000_0000, 0x0000_0000_FFFF_FFFF)
  ]
  for (ptag, a, b) in cmp32Pairs do
    let a32 := a.toUInt32
    let b32 := b.toUInt32
    let c32 : Array (X64Cond × Bool) := #[
      (.e,  a32 == b32), (.ne, a32 != b32),
      (.ae, a32 ≥ b32),  (.b,  a32 < b32),
      (.a,  a32 > b32),  (.be, a32 ≤ b32),
      (.ge, decide (Int32.ofUInt32 a32 ≥ Int32.ofUInt32 b32)),
      (.l,  decide (Int32.ofUInt32 a32 < Int32.ofUInt32 b32)),
      (.g,  decide (Int32.ofUInt32 a32 > Int32.ofUInt32 b32)),
      (.le, decide (Int32.ofUInt32 a32 ≤ Int32.ofUInt32 b32))
    ]
    let mut body : List ZellicX86.Byte := mov32ri r8 0
    let mut expMask : UInt64 := 0
    let mut idx : Nat := 0
    for (cc, ok) in c32 do
      if ok then expMask := expMask ||| (1 <<< idx.toUInt64)
      body := body ++
        mov32ri r11 0 ++
        alu32rr .cmp rax rcx ++
        setcc8r cc r11 ++
        (if idx > 0 then shift64imm .shl r11 idx.toUInt8 else []) ++
        alu64rr .or r8 r11
      idx := idx + 1
    cs := cs.push {
      name := s!"x64_cmp32_all10_hi_ignored_{ptag}"
      body := body
      initRegs := padRegs11 #[a, b]
      expect := [(3, expMask)]
    }

  -- (D) Shift & rotate masking (`CL & 63` vs `CL & 31`), `SAR`, `ROL`/`ROR`, `MOVSXD`/`MOVZX`/`MOVSX` (12 cases)
  let shiftAmts : Array (String × UInt64) := #[
    ("sh0",   0),
    ("sh1",   1),
    ("sh31",  31),
    ("sh32",  32),
    ("sh33",  33),
    ("sh63",  63),
    ("sh64",  64),
    ("sh65",  65),
    ("shMax", u64Max)
  ]
  for (stag, sh) in shiftAmts do
    let x : UInt64 := 0x81234567_89ABCDEF
    let s64 := sh &&& 63
    let s32 := (sh &&& 31).toUInt32
    let x32 := x.toUInt32
    let expShl64 := x <<< s64
    let expShr64 := x >>> s64
    let expSar64 := Trjitt.Sbpf.arsh64 x sh
    let expRor64 := if s64 == 0 then x else (x >>> s64) ||| (x <<< (64 - s64))
    let expShl32 := (x32 <<< s32).toUInt64
    let expSar32 := Trjitt.Sbpf.arsh32 x sh
    cs := cs.push {
      name := s!"x64_shifts_rotates_cl_64_32_{stag}"
      body :=
        -- rcx holds `sh`; rax holds `x`
        mov64rr rdx rax ++ shift64cl .shl rdx ++
        mov64rr r8  rax ++ shift64cl .shr r8  ++
        mov64rr r9  rax ++ shift64cl .sar r9  ++
        mov64rr r10 rax ++ ror64cl r10        ++
        mov64rr r11 rax ++ shift32cl .shl r11 ++
        shift32cl .sar rax
      initRegs := padRegs11 #[x, sh, poison, poison, poison, poison, poison]
      expect := [
        (2, expShl64), (3, expShr64), (4, expSar64), (5, expRor64), (6, expShl32), (0, expSar32)
      ]
    }

  cs := cs.push {
    name := "x64_movsxd_movzx_movsx_ror_rol_imm"
    body :=
      movsxd    r8  rax ++       -- 0x89ABCDEF -> 0xFFFFFFFF_89ABCDEF
      movzx8_64 r9  rax ++       -- 0xEF
      movsx8_64 r10 rax ++       -- 0xFFFFFFFF_FFFFFFEF
      movsx16_64 r11 rax ++      -- 0xFFFFFFFF_FFFFCDEF
      ror64ri8  rdx 13 ++
      rol64ri8  rcx 13
    initRegs := padRegs11 #[0x01234567_89ABCDEF, 0x81234567_89ABCDEF, 0x81234567_89ABCDEF, poison, poison, poison, poison]
    expect := [
      (3, 0xFFFFFFFF_89ABCDEF), (4, 0xEF), (5, 0xFFFFFFFF_FFFFFFEF), (6, 0xFFFFFFFF_FFFFCDEF),
      (2, ((0x81234567_89ABCDEF : UInt64) >>> 13) ||| ((0x81234567_89ABCDEF : UInt64) <<< 51)),
      (1, ((0x81234567_89ABCDEF : UInt64) <<< 13) ||| ((0x81234567_89ABCDEF : UInt64) >>> 51))
    ]
  }

  -- (E) `MUL r64` high-64 (`ConstDiv` magic constants!), `IMUL` wide, `DIV`/`IDIV` 64 & 32 (10 cases)
  cs := cs.push {
    name := "x64_mul64_imul64_wide_128bit"
    body :=
      -- Unsigned: rdx:rax = rax * rcx
      mov64rr r8 rax ++
      mul64 rcx ++
      mov64rr r9 rax ++          -- lo64 unsigned
      mov64rr r10 rdx ++         -- hi64 unsigned
      -- Signed: rdx:rax = r8 * r11
      mov64rr rax r8 ++
      imul64Wide r11
      -- rax = lo64 signed, rdx = hi64 signed
    initRegs := padRegs11 #[u64Max, u64Max, 0, 0, 0, 0, i64Min]
    expect := [
      (4, 1), (5, u64Max - 1),
      (0, i64Min), (2, 0) -- (-1) * (-2^63) = +2^63 -> lo = 0x8000...0000, hi = 0!
    ]
  }
  let constDivDivisors : Array UInt64 := #[3, 7, 10, 250, 1000]
  for d in constDivDivisors do
    let n : UInt64 := 0xF1234567_89ABCDE7
    let mut body : List ZellicX86.Byte := mov64rr r8 rax
    match Trjitt.Emit.ConstDiv.chooseUdiv64Magic d with
    | some (.mulShift m sh) =>
      body := body ++
        mov64ri r9 m ++
        mul64 r9 ++
        (if sh > 0 then shift64imm .shr rdx sh.toUInt8 else [])
    | some (.mulAddShift mLow sh) =>
      body := body ++
        mov64ri r9 mLow ++
        mul64 r9 ++
        mov64rr r10 r8 ++
        alu64rr .sub r10 rdx ++
        shift64imm .shr r10 1 ++
        alu64rr .add rdx r10 ++
        (if sh > 1 then shift64imm .shr rdx (sh - 1).toUInt8 else [])
    | _ =>
      body := body ++ mov32ri rdx 0 ++ div64 rcx ++ mov64rr rdx rax
    -- Compare against hardware `DIV rcx`!
    body := body ++
      mov64rr r11 rdx ++         -- r11 = ConstDiv quotient
      mov64rr rax r8 ++
      mov32ri rdx 0 ++
      div64 rcx                  -- rax = n / d, rdx = n % d
    cs := cs.push {
      name := s!"x64_constdiv_mul64_vs_div_{d}"
      body := body
      initRegs := padRegs11 #[n, d]
      expect := [(6, n / d), (0, n / d), (2, n % d)]
    }

  cs := cs.push {
    name := "x64_cqo_idiv64_and_cdq_idiv32"
    body :=
      -- 64-bit signed: (-17) / 5 -> q=-3, r=-2
      cqo ++
      idiv64 rcx ++
      mov64rr r8 rax ++
      mov64rr r9 rdx ++
      -- 32-bit signed: (-17) / (-5) -> q=3 (zero-ext), r=-2 (0xFFFFFFFE zero-ext)
      mov64rr rax r10 ++
      cdq ++
      idiv32 r11
    initRegs := padRegs11 #[Int64.toUInt64 (-17), 5, poison, poison, poison,
                            0xAAAA_BBBB_FFFF_FFEF, 0xCCCC_DDDD_FFFF_FFFB]
    expect := [(3, Int64.toUInt64 (-3)), (4, Int64.toUInt64 (-2)), (0, 3), (2, 0xFFFFFFFE)]
  }
  cs := cs.push {
    name := "x64_div32_unsigned_zero_ext"
    body :=
      mov32ri rdx 0 ++
      div32 rcx                  -- 0xFFFFFFFE / 3 -> q=0x55555554, r=2 (both zero-extended!)
    initRegs := padRegs11 #[0xDEAD_BEEF_FFFF_FFFE, 0xAAAA_BBBB_0000_0003, poison]
    expect := [(0, 0x55555554), (2, 2)]
  }

  -- (F) Endian byte-swaps (`BSWAP r64`, `BSWAP r32`, `ROL r16, 8`) (2 cases)
  cs := cs.push {
    name := "x64_bswap64_bswap32_rol16"
    body :=
      mov64rr r8 rax ++ bswap64 r8 ++
      mov64rr r9 rax ++ bswap32 r9 ++    -- zero-extends upper 32 bits!
      mov64rr r10 r8 ++ bswap64 r10 ++   -- round-trip back to rax
      mov64rr r11 rax ++ rol16imm r11 8  -- swaps low 16 bits, preserves upper 48!
    initRegs := padRegs11 #[0x01234567_89ABCDEF, 0, 0, poison, poison, poison, poison]
    expect := [
      (3, 0xEFCDAB89_67452301),
      (4, 0x00000000_EFCDAB89),
      (5, 0x01234567_89ABCDEF),
      (6, 0x01234567_89ABEFCD)
    ]
  }

  -- (G) Little-endian 1/2/4/8-byte memory loads/stores + LEA SIB + PUSH/POP + CALL/RET (4 cases)
  cs := cs.push {
    name := "x64_mem_le_1_2_4_8_aliasing"
    body :=
      mov64mr rsi 0 rax ++       -- [rsi+0..7] = 0x0123456789ABCDEF
      movzx8rm r8 rsi 0 ++       -- 0xEF
      movzx16rm r9 rsi 2 ++      -- 0x89AB
      mov32rm r10 rsi 4 ++       -- 0x01234567 (zero-ext)
      mov8mr rsi 1 rcx ++        -- overwrite byte +1 with 0xAA
      mov16mr rsi 4 rdx ++       -- overwrite word +4 with 0xBBCC
      mov64rm r11 rsi 0          -- reload = 0x0123BBCC_89ABAAEF
    initRegs := padRegs11 #[0x01234567_89ABCDEF, 0xFFFF_AA, 0xFFFF_BBCC, poison, poison, poison, poison]
    initMem := mkPatternMem 0x4444
    expect := [(3, 0xEF), (4, 0x89AB), (5, 0x01234567), (6, 0x0123BBCC_89ABAAEF)]
  }
  cs := cs.push {
    name := "x64_mem_unaligned_and_lea_sib"
    body :=
      mov64mr rsi 3 rax ++       -- unaligned store at [rsi+3]
      mov64rm r8 rsi 3 ++        -- unaligned reload
      lea64Sib r9 rsi rcx ⟨2, by omega⟩ 7 ++  -- r9 = rsi + rcx*4 + 7 = rsi + 23
      mov32mr r9 0 rdx ++        -- store u32 at [rsi + 23]
      alu64rr .sub r9 rsi ++     -- normalize r9 to base-independent offset 23
      mov32rm r10 rsi 23 ++      -- reload at [rsi + 23]
      mov64rmSib r11 rsi rcx ⟨3, by omega⟩ 0  -- [rsi + rcx*8] = [rsi + 32]
    initRegs := padRegs11 #[0x11223344_55667788, 4, 0xCAFEBABE, poison, poison, poison, poison]
    initMem := writeU64LEArr (mkPatternMem 0x5555) 32 0x13579BDF_2468ACE0
    expect := [(3, 0x11223344_55667788), (4, 23), (5, 0xCAFEBABE), (6, 0x13579BDF_2468ACE0)]
  }
  cs := cs.push {
    name := "x64_push_pop_and_nested_call_ret"
    body :=
      let subB : List ZellicX86.Byte :=
        alu64rr .add rax rcx ++
        ret
      let callSubB := callRel32 (Int32.ofInt (1 + 0))  -- placeholder, computed below
      let subAHead : List ZellicX86.Byte :=
        push64 rdx ++
        alu64ri32 .add rax 10
      let subATail : List ZellicX86.Byte :=
        pop64 r8 ++
        alu64rr .add rax r8 ++
        ret
      -- Place subB right after subA! So callRel32 in subA skips `subATail.length` bytes:
      let subA : List ZellicX86.Byte :=
        subAHead ++
        callRel32 (Int32.ofInt subATail.length) ++
        subATail
      let jmpOver := jmpRel32 (Int32.ofInt (subA.length + subB.length))
      let _ := callSubB
      -- Entry calls subA (at offset `jmpOver.length` after the call!), then jumps over subA+subB:
      callRel32 (Int32.ofInt jmpOver.length) ++
      jmpOver ++
      subA ++
      subB
    initRegs := padRegs11 #[100, 37, 500]
    expect := [(0, 647), (3, 500)]
  }

  -- (H) PRNG-fuzzed x86-64 sequences (52 cases, avoiding #DE on DIV/IDIV and undefined-flag leaks!)
  let mut rng : UInt64 := 0x8664_5EED_C051_0001
  let workRegs : Array X64Reg := #[rax, rcx, rdx, r8, r9, r10, r11]
  for caseIdx in [0:52] do
    let mut initRs := Array.mkEmpty 11
    for j in [0:11] do
      let (v, rng') := splitMix64 rng
      rng := rng'
      let chosen := if (v &&& 3) == 0 then boundaryU64s[(v >>> 4).toNat % boundaryU64s.size]! else v
      initRs := initRs.push (if j < 7 then chosen else 0)
    let (memSeed, rng') := splitMix64 rng
    rng := rng'
    let mut body : List ZellicX86.Byte := []
    let nInsns := 12 + (caseIdx % 7)
    for _ in [0:nInsns] do
      let (k, r1) := splitMix64 rng
      let (p, r2) := splitMix64 r1
      rng := r2
      let dst := workRegs[p.toNat % workRegs.size]!
      let src := workRegs[(p >>> 8).toNat % workRegs.size]!
      let opSel := k.toNat % 28
      let insn : List ZellicX86.Byte := match opSel with
        | 0  => alu64rr .add dst src
        | 1  => alu64rr .sub dst src
        | 2  => alu64rr .and dst src
        | 3  => alu64rr .or  dst src
        | 4  => alu64rr .xor dst src
        | 5  => alu32rr .add dst src
        | 6  => alu32rr .sub dst src
        | 7  => alu32rr .and dst src
        | 8  => alu32rr .or  dst src
        | 9  => alu32rr .xor dst src
        | 10 => imul64rr dst src
        | 11 => imul32rr dst src
        | 12 => neg64 dst
        | 13 => neg32 dst
        | 14 => movsxd dst src
        | 15 => movzx8_64 dst src
        | 16 => movzx16_64 dst src
        | 17 => bswap64 dst
        | 18 => bswap32 dst
        | 19 => rol16imm dst 8
        | 20 => shift64cl .shl dst
        | 21 => shift64cl .shr dst
        | 22 => shift64cl .sar dst
        | 23 => shift32cl .sar dst
        | 24 => ror64cl dst
        | 25 =>
          -- Always precede ADC/SBB with deterministic ADD/SUB so CF is well-defined!
          alu64rr .add dst src ++ adc64rr src dst
        | 26 =>
          -- Always precede CMOV/SET with deterministic CMP so flags are well-defined!
          let cc : X64Cond := match (p >>> 16).toNat % 10 with
            | 0 => .e | 1 => .ne | 2 => .b | 3 => .be | 4 => .a
            | 5 => .ae | 6 => .l | 7 => .le | 8 => .g | _ => .ge
          alu64rr .cmp dst src ++ cmov32rr cc dst src
        | _ =>
          let off : Int32 := Int32.ofInt (((p >>> 16).toNat % 12) * 8)
          match (p >>> 24).toNat % 6 with
          | 0 => mov64mr rsi off src
          | 1 => mov64rm dst rsi off
          | 2 => mov8mr rsi off src
          | 3 => movzx16rm dst rsi off
          | 4 => mul64 src
          | _ => push64 src ++ pop64 dst
      body := body ++ insn
    cs := cs.push {
      name := s!"x64_fuzz_{caseIdx}"
      body := body
      initRegs := initRs
      initMem := mkPatternMem memSeed
    }
  return cs

/-! ## 6. Live Co-Simulation Suite Runner (`runIsaSemanticsSuite : IO Bool`) -/

/-- Run all ARM64 & x86-64 formal ISA semantics tests (deterministic edge-case corpus +
    PRNG-fuzzed sequences) against unmodified `Arm.Exec.run` / `Arm64Encoder.run_arm64`,
    unmodified `ZellicX86.step` (under both `undef=0` and `undef=allOnes` oracles), independent
    mathematical oracles, AND real host hardware silicon via `Trjitt.NativeExec`!
    Returns `true` iff every single test passes with 0-bit divergence across all registers
    and scratch memory. -/
def runIsaSemanticsSuite : IO Bool := do
  let arch ← hostArch
  let armCases := arm64EdgeCases
  let x64Cases := x64EdgeCases
  let mut failures : Array String := #[]
  let mut armNativeCount : Nat := 0
  let mut x64NativeCount : Nat := 0

  -- 1. ARM64 Suite (`Arm.Exec.run` + `Arm64ExtStepper.stepi_arm64_ext` + real Apple Silicon / ARM64 HW):
  for c in armCases do
    let words := wrapArm64Body c.body
    match evalArm64Formal words c.initRegs c.initMem c.mode with
    | .error err =>
      failures := failures.push s!"[ARM64 formal] {c.name}: {err}"
    | .ok (fRegs, fMem) =>
      -- Check independent mathematical expectations:
      for (ri, expVal) in c.expect do
        let got := fRegs.getD ri 0
        if got != expVal then
          failures := failures.push s!"[ARM64 oracle] {c.name}: reg[{ri}] formal={u64Hex got} != expected={u64Hex expVal}"
      -- On ARM64 silicon, execute the EXACT same machine code bytes natively & diff every bit!
      if arch == .arm64 then
        armNativeCount := armNativeCount + 1
        let codeBytes := wordsToBytes words
        let natRes ← execNativeFull codeBytes 0 c.initRegs 10000
          ByteArray.empty ByteArray.empty ByteArray.empty c.initMem 1
        match diffRegsAndMem c.name "LNSym/Arm64" "Silicon" 10 fRegs natRes.regs fMem natRes.input with
        | some msg => failures := failures.push msg
        | none => pure ()

  -- 2. x86-64 Suite (`ZellicX86.step` under undef=0 & undef=1 + real x86-64 HW):
  for c in x64Cases do
    let codeBytes := bytesToByteArray (wrapX64Body c.body)
    match evalX64Formal codeBytes c.initRegs c.initMem false with
    | .error err =>
      failures := failures.push s!"[x86-64 formal(undef=0)] {c.name}: {err}"
    | .ok (fRegs0, fMem0) =>
      -- Verify undefined-flag independence (`undef = allOnes` must agree bit-for-bit!):
      match evalX64Formal codeBytes c.initRegs c.initMem true with
      | .error err =>
        failures := failures.push s!"[x86-64 formal(undef=1)] {c.name}: {err}"
      | .ok (fRegs1, fMem1) =>
        match diffRegsAndMem c.name "ZellicX86(undef=0)" "ZellicX86(undef=1)" 7 fRegs0 fRegs1 fMem0 fMem1 with
        | some msg => failures := failures.push msg
        | none => pure ()
      -- Check independent mathematical expectations:
      for (ri, expVal) in c.expect do
        let got := fRegs0.getD ri 0
        if got != expVal then
          failures := failures.push s!"[x86-64 oracle] {c.name}: reg[{ri}] formal={u64Hex got} != expected={u64Hex expVal}"
      -- On x86-64 silicon, execute the EXACT same machine code bytes natively & diff every bit!
      if arch == .x86_64 then
        x64NativeCount := x64NativeCount + 1
        let natRes ← execNativeFull codeBytes 0 c.initRegs 10000
          ByteArray.empty ByteArray.empty ByteArray.empty c.initMem 1
        match diffRegsAndMem c.name "ZellicX86" "Silicon" 7 fRegs0 natRes.regs fMem0 natRes.input with
        | some msg => failures := failures.push msg
        | none => pure ()

  let archStr := match arch with | .arm64 => "arm64" | .x86_64 => "x86_64" | .unknown => "unknown"
  if failures.isEmpty then
    IO.println s!"[test-semantics] PASS (host={archStr}): ARM64={armCases.size} cases (LNSym Arm.run + Arm64ExtStepper.stepi_arm64_ext, {armNativeCount} live silicon) + x86-64={x64Cases.size} cases (ZellicX86.step undef=0/1, {x64NativeCount} live silicon) — 0 divergences!"
    return true
  else
    IO.println s!"[test-semantics] FAIL ({failures.size} failure(s) across {armCases.size} ARM64 + {x64Cases.size} x86-64 cases):"
    for f in failures.extract 0 (Nat.min failures.size 25) do
      IO.println s!"  ! {f}"
    return false

/-! ## 7. Kernel-Verified Structural Harness Theorems (`#trjitt_verify_axioms`) -/

theorem wrapArm64Body_size (body : Array (BitVec 32)) :
    (wrapArm64Body body).size = body.size + 25 := by
  simp only [wrapArm64Body, Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
  omega

theorem padRegs11_size (rs : Array UInt64) :
    (padRegs11 rs).size = 11 := by
  simp [padRegs11]

#trjitt_verify_axioms wrapArm64Body_size
#trjitt_verify_axioms padRegs11_size

end Trjitt.TestIsaSemantics
