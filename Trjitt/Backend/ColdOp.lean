import Std.Data.HashMap
import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.Ir.PackedIr
import Trjitt.Backend.MachPlan

/-!
# Target-Independent Compact Cold-Stepper Bytecode (`Trjitt.Backend.ColdOp`)

Canonical, version-independent 8-byte instruction encoding (`ColdOp64`) shared by both
`Arm64ColdStepper` (ARMv8-A) and `X64ColdStepper` (Zen 5 x86-64) to eliminate per-block
native cold OOC clones and per-slice native cold deopt clones (`< 16 B/insn` binary size!):

- Every straight-line sBPF instruction (`ALU64`, `ALU32`, `ENDIAN`, `LDX`, `STX`, `STImm`)
  encodes into a single 8-byte little-endian word (`16` bytes for `LDDW` with its 64-bit imm).
- All sBPF v0..v3 version flags (`swapSubImm`, `explicitSignExt`, `enablePqr`, `moveMemClasses`)
  are resolved statically at compile time into canonical opcodes + the `ALU32` sign-ext bit (`0x40`),
  so the shared native cold bytecode stepper has **zero** version branches at runtime!
- Every block qualifying for `canUseColdLinearOoc` (`blockMaxCu == rawInsnCount > 1`, no internal
  control transfer before the final instruction) is guaranteed to halt with `outOfCompute` or an
  earlier trap inside `[startPc, endPc)`, so it needs no native copy. The other blocks are copied slot by slot.
-/

namespace Trjitt.Backend.ColdOp

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend

/-! ## 1. Canonical `ColdOp64` Opcode Byte & Flag Bits -/

/-- Opcode bit 7 (`0x80`): register RHS (`ALU*Reg`, `LDX`, `STX`) vs immediate RHS (`ALU*Imm`, `STImm`). -/
abbrev coldFlagReg  : UInt8 := 0x80

/-- Opcode bit 6 (`0x40`): sign-extend 32-bit `ALU32` result to 64 bits (`SXTW`/`MOVSXD`). -/
abbrev coldFlagSext : UInt8 := 0x40

/-- Mask extracting the 6-bit canonical operation tag (`0x00 .. 0x3F`). -/
abbrev coldOpcMask  : UInt8 := 0x3F

-- Sentinel
abbrev coldOpcEnd         : UInt8 := 0x00

-- ALU64 canonical tags (`0x01 .. 0x15`)
abbrev coldOpcAdd64       : UInt8 := 0x01
abbrev coldOpcSub64       : UInt8 := 0x02
abbrev coldOpcSub64Rev    : UInt8 := 0x03  -- `dst := rhs - dst` (`ver.swapSubImm`)
abbrev coldOpcMul64       : UInt8 := 0x04
abbrev coldOpcDiv64       : UInt8 := 0x05  -- `rhs = sext32(imm)` or `regs[src]`
abbrev coldOpcOr64        : UInt8 := 0x06
abbrev coldOpcAnd64       : UInt8 := 0x07
abbrev coldOpcLsh64       : UInt8 := 0x08
abbrev coldOpcRsh64       : UInt8 := 0x09
abbrev coldOpcNeg64       : UInt8 := 0x0A
abbrev coldOpcMod64       : UInt8 := 0x0B
abbrev coldOpcXor64       : UInt8 := 0x0C
abbrev coldOpcMov64       : UInt8 := 0x0D
abbrev coldOpcArsh64      : UInt8 := 0x0E
abbrev coldOpcSdiv64      : UInt8 := 0x0F
abbrev coldOpcSmod64      : UInt8 := 0x10
abbrev coldOpcHor64       : UInt8 := 0x11
abbrev coldOpcUhmul64     : UInt8 := 0x12  -- `rhs = zext32(imm)` or `regs[src]`
abbrev coldOpcShmul64     : UInt8 := 0x13
abbrev coldOpcDiv64Zext   : UInt8 := 0x14  -- `ver.enablePqr` immediate `div`: `rhs = zext32(imm)`
abbrev coldOpcMod64Zext   : UInt8 := 0x15  -- `ver.enablePqr` immediate `mod`: `rhs = zext32(imm)`

-- Control-flow, call, exit, and empty-slot canonical tags (`0x16 .. 0x1D`) for shared mid-block `callx`
abbrev coldOpcEmpty       : UInt8 := 0x16  -- `.empty` (LDDW 2nd slot) / unsupported: `invalidCallTarget` + `FAULT_UNSUPPORTED_INSN`
abbrev coldOpcJa          : UInt8 := 0x17  -- `curPc += 1 + sext16(off)`
abbrev coldOpcJcc64       : UInt8 := 0x18  -- `isReg` (bit 7): `cond` in `imm` (reg) or `src` nibble (imm)
abbrev coldOpcJcc32       : UInt8 := 0x19  -- `isReg` (bit 7): `cond` in `imm` (reg) or `src` nibble (imm)
abbrev coldOpcCallImm     : UInt8 := 0x1A  -- `imm` = `targetPc : u32`
abbrev coldOpcCallSys     : UInt8 := 0x1B  -- `imm` = `syscallHash : u32`
abbrev coldOpcCallReg     : UInt8 := 0x1C  -- `dst` = guest register holding target vaddr
abbrev coldOpcExit        : UInt8 := 0x1D  -- callee return if `call_depth > 0`, else top-level `.ok` at `curPc`
abbrev coldOpcNop         : UInt8 := 0x1E  -- 1-CU architectural no-op (`.nop 1` / `.checkedWindow`), `curPc += 1`

/-- Canonical 4-bit `JmpCond` tag (`0 .. 10`) packed into `ColdOp64` `JCC64`/`JCC32` words. -/
@[inline] def coldJmpCondCode : JmpCond → UInt8
  | .eq  => 0
  | .gt  => 1
  | .ge  => 2
  | .set => 3
  | .ne  => 4
  | .sgt => 5
  | .sge => 6
  | .lt  => 7
  | .le  => 8
  | .slt => 9
  | .sle => 10

-- ALU32 canonical tags (`0x21 .. 0x30`; bit 6 `0x40` = sign-extend 32->64)
abbrev coldOpcAdd32       : UInt8 := 0x21
abbrev coldOpcSub32       : UInt8 := 0x22
abbrev coldOpcSub32Rev    : UInt8 := 0x23  -- `ver.swapSubImm`
abbrev coldOpcMul32       : UInt8 := 0x24
abbrev coldOpcDiv32       : UInt8 := 0x25
abbrev coldOpcOr32        : UInt8 := 0x26
abbrev coldOpcAnd32       : UInt8 := 0x27
abbrev coldOpcLsh32       : UInt8 := 0x28
abbrev coldOpcRsh32       : UInt8 := 0x29
abbrev coldOpcNeg32       : UInt8 := 0x2A
abbrev coldOpcMod32       : UInt8 := 0x2B
abbrev coldOpcXor32       : UInt8 := 0x2C
abbrev coldOpcMov32       : UInt8 := 0x2D
abbrev coldOpcArsh32      : UInt8 := 0x2E
abbrev coldOpcSdiv32      : UInt8 := 0x2F
abbrev coldOpcSmod32      : UInt8 := 0x30

-- LDDW (`0x31`, followed by 8-byte `imm64`, advances guest `pc` by `2`)
abbrev coldOpcLddw        : UInt8 := 0x31

-- Endian conversions (`0x32 .. 0x37`)
abbrev coldOpcLe16        : UInt8 := 0x32
abbrev coldOpcLe32        : UInt8 := 0x33
abbrev coldOpcLe64        : UInt8 := 0x34
abbrev coldOpcBe16        : UInt8 := 0x35
abbrev coldOpcBe32        : UInt8 := 0x36
abbrev coldOpcBe64        : UInt8 := 0x37

-- Memory loads (`0x38 .. 0x3B`: `b1, b2, b4, b8`)
abbrev coldOpcLdx1        : UInt8 := 0x38
abbrev coldOpcLdx2        : UInt8 := 0x39
abbrev coldOpcLdx4        : UInt8 := 0x3A
abbrev coldOpcLdx8        : UInt8 := 0x3B

-- Memory stores (`0x3C .. 0x3F`: `b1, b2, b4, b8`; bit 7 = `STX` reg vs `0` = `STImm`)
abbrev coldOpcSt1         : UInt8 := 0x3C
abbrev coldOpcSt2         : UInt8 := 0x3D
abbrev coldOpcSt4         : UInt8 := 0x3E
abbrev coldOpcSt8         : UInt8 := 0x3F

/-! ## 2. Exact `ColdOp64` Word Packing & `Insn` Encoding -/

/-- Pack one 8-byte `ColdOp64` word (`opc : u8`, `dst/src : 4b+4b`, `off : i16`, `imm : u32`). -/
@[inline] def packColdWord (opc : UInt8) (dst src : UInt8) (off : Int16) (imm : UInt32) : UInt64 :=
  let regs : UInt8 := (dst &&& (0x0F : UInt8)) ||| ((src &&& (0x0F : UInt8)) <<< (4 : UInt8))
  let o16 : UInt16 := off.toUInt16
  opc.toUInt64 |||
    (regs.toUInt64 <<< 8) |||
    (o16.toUInt64 <<< 16) |||
    (imm.toUInt64 <<< 32)

/-- Append a 64-bit little-endian word onto a `ByteArray`. -/
@[inline] def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray :=
  ba.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8
    |>.push (v >>> 32).toUInt8
    |>.push (v >>> 40).toUInt8
    |>.push (v >>> 48).toUInt8
    |>.push (v >>> 56).toUInt8

@[simp] theorem pushU64LE_size (ba : ByteArray) (v : UInt64) :
    (pushU64LE ba v).size = ba.size + 8 := by
  simp [pushU64LE, ByteArray.size_push, Nat.add_assoc]

/-- Exact sBPF v0..v3 `ALU32` 32→64 sign-extension predicate matching `SbpfSem.evalAlu32`. -/
@[inline] def coldAlu32NeedsSext (ver : Version) (op : AluOp) (isImm : Bool) : Bool :=
  match op with
  | .add | .sub => !ver.explicitSignExt
  | .mul => !ver.enablePqr && !ver.explicitSignExt
  | .mov => !isImm && ver.explicitSignExt
  | _    => false

/-- Encode a straight-line sBPF `Insn` into `1` or `2` canonical 8-byte `ColdOp64` words.
    Returns `none` for control-flow / call / exit terminators. -/
@[inline] def encodeColdInsn (ver : Version) : Insn → Option (UInt64 × Option UInt64)
  | .alu64Imm op dst imm =>
    let opc? : Option UInt8 :=
      match op with
      | .add   => some coldOpcAdd64
      | .sub   => some (if ver.swapSubImm then coldOpcSub64Rev else coldOpcSub64)
      | .mul   => some coldOpcMul64
      | .div   => some (if ver.enablePqr then coldOpcDiv64Zext else coldOpcDiv64)
      | .or    => some coldOpcOr64
      | .and   => some coldOpcAnd64
      | .lsh   => some coldOpcLsh64
      | .rsh   => some coldOpcRsh64
      | .neg   => some coldOpcNeg64
      | .mod   => some (if ver.enablePqr then coldOpcMod64Zext else coldOpcMod64)
      | .xor   => some coldOpcXor64
      | .mov   => some coldOpcMov64
      | .arsh  => some coldOpcArsh64
      | .sdiv  => some coldOpcSdiv64
      | .smod  => some coldOpcSmod64
      | .hor64 => some coldOpcHor64
      | .uhmul => some coldOpcUhmul64
      | .shmul => some coldOpcShmul64
    opc?.map fun opc => (packColdWord opc dst 0 0 imm.toUInt32, none)
  | .alu64Reg op dst src =>
    let opc? : Option UInt8 :=
      match op with
      | .add   => some coldOpcAdd64
      | .sub   => some coldOpcSub64
      | .mul   => some coldOpcMul64
      | .div   => some coldOpcDiv64
      | .or    => some coldOpcOr64
      | .and   => some coldOpcAnd64
      | .lsh   => some coldOpcLsh64
      | .rsh   => some coldOpcRsh64
      | .neg   => some coldOpcNeg64
      | .mod   => some coldOpcMod64
      | .xor   => some coldOpcXor64
      | .mov   => some coldOpcMov64
      | .arsh  => some coldOpcArsh64
      | .sdiv  => some coldOpcSdiv64
      | .smod  => some coldOpcSmod64
      | .uhmul => some coldOpcUhmul64
      | .shmul => some coldOpcShmul64
      | .hor64 => none
    opc?.map fun opc => (packColdWord (opc ||| coldFlagReg) dst src 0 0, none)
  | .alu32Imm op dst imm =>
    let sextBit : UInt8 := if coldAlu32NeedsSext ver op true then coldFlagSext else 0
    let opc? : Option UInt8 :=
      match op with
      | .add  => some coldOpcAdd32
      | .sub  => some (if ver.swapSubImm then coldOpcSub32Rev else coldOpcSub32)
      | .mul  => some coldOpcMul32
      | .div  => some coldOpcDiv32
      | .or   => some coldOpcOr32
      | .and  => some coldOpcAnd32
      | .lsh  => some coldOpcLsh32
      | .rsh  => some coldOpcRsh32
      | .neg  => some coldOpcNeg32
      | .mod  => some coldOpcMod32
      | .xor  => some coldOpcXor32
      | .mov  => some coldOpcMov32
      | .arsh => some coldOpcArsh32
      | .sdiv => some coldOpcSdiv32
      | .smod => some coldOpcSmod32
      | .uhmul | .shmul | .hor64 => none
    opc?.map fun opc => (packColdWord (opc ||| sextBit) dst 0 0 imm.toUInt32, none)
  | .alu32Reg op dst src =>
    let sextBit : UInt8 := if coldAlu32NeedsSext ver op false then coldFlagSext else 0
    let opc? : Option UInt8 :=
      match op with
      | .add  => some coldOpcAdd32
      | .sub  => some coldOpcSub32
      | .mul  => some coldOpcMul32
      | .div  => some coldOpcDiv32
      | .or   => some coldOpcOr32
      | .and  => some coldOpcAnd32
      | .lsh  => some coldOpcLsh32
      | .rsh  => some coldOpcRsh32
      | .neg  => some coldOpcNeg32
      | .mod  => some coldOpcMod32
      | .xor  => some coldOpcXor32
      | .mov  => some coldOpcMov32
      | .arsh => some coldOpcArsh32
      | .sdiv => some coldOpcSdiv32
      | .smod => some coldOpcSmod32
      | .uhmul | .shmul | .hor64 => none
    opc?.map fun opc => (packColdWord (opc ||| coldFlagReg ||| sextBit) dst src 0 0, none)
  | .lddw dst imm64 =>
    some (packColdWord coldOpcLddw dst 0 0 0, some imm64)
  | .endian kind dst =>
    let opc : UInt8 :=
      match kind with
      | .le16 => coldOpcLe16
      | .le32 => coldOpcLe32
      | .le64 => coldOpcLe64
      | .be16 => coldOpcBe16
      | .be32 => coldOpcBe32
      | .be64 => coldOpcBe64
    some (packColdWord opc dst 0 0 0, none)
  | .ldx w dst src off =>
    let opc : UInt8 :=
      match w with
      | .b1 => coldOpcLdx1 | .b2 => coldOpcLdx2 | .b4 => coldOpcLdx4 | .b8 => coldOpcLdx8
    some (packColdWord (opc ||| coldFlagReg) dst src off 0, none)
  | .stx w dst src off =>
    let opc : UInt8 :=
      match w with
      | .b1 => coldOpcSt1 | .b2 => coldOpcSt2 | .b4 => coldOpcSt4 | .b8 => coldOpcSt8
    some (packColdWord (opc ||| coldFlagReg) dst src off 0, none)
  | .stImm w dst off imm =>
    let opc : UInt8 :=
      match w with
      | .b1 => coldOpcSt1 | .b2 => coldOpcSt2 | .b4 => coldOpcSt4 | .b8 => coldOpcSt8
    some (packColdWord opc dst 0 off imm.toUInt32, none)
  | _ => none

/-- Total encoder for any decoded sBPF `Insn` (straight-line OR control-flow / call / exit) into
    `1` or `2` canonical 8-byte `ColdOp64` words for shared mid-block `callx` interpretation.
    Invalid or `.empty`-targeted `callImm` lowers directly to `coldOpcEmpty` so it halts with
    `invalidCallTarget` + `FAULT_UNSUPPORTED_INSN` before checking call depth. -/
def encodeColdMidInsn (ver : Version) (numSlots : Nat) (isEmptySlot : Nat → Bool)
    (insn : Insn) : UInt64 × Option UInt64 :=
  match encodeColdInsn ver insn with
  | some pair => pair
  | none =>
    match insn with
    | .ja off =>
      (packColdWord coldOpcJa 0 0 off 0, none)
    | .jcc64Imm cond dst off imm =>
      (packColdWord coldOpcJcc64 dst (coldJmpCondCode cond) off imm.toUInt32, none)
    | .jcc64Reg cond dst src off =>
      (packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode cond).toUInt32, none)
    | .jcc32Imm cond dst off imm =>
      (packColdWord coldOpcJcc32 dst (coldJmpCondCode cond) off imm.toUInt32, none)
    | .jcc32Reg cond dst src off =>
      (packColdWord (coldOpcJcc32 ||| coldFlagReg) dst src off (coldJmpCondCode cond).toUInt32, none)
    | .callImm tgt =>
      if tgt ≥ numSlots || isEmptySlot tgt then
        (packColdWord coldOpcEmpty 0 0 0 0, none)
      else
        (packColdWord coldOpcCallImm 0 0 0 tgt.toUInt32, none)
    | .callSyscall hash =>
      (packColdWord coldOpcCallSys 0 0 0 hash, none)
    | .callReg reg =>
      (packColdWord coldOpcCallReg reg 0 0 0, none)
    | .exit =>
      (packColdWord coldOpcExit 0 0 0 0, none)
    | _ =>
      (packColdWord coldOpcEmpty 0 0 0 0, none)

/-! ## 3. Exact Eligibility Checks & Pool Appenders for OOC Blocks and Deopt Slices -/

/-- The fusion pass replaces the head and leaves the optimized tails intact.
    Recover the first one-CU operation using the operands *after* copy propagation.
    Reading the original text here can read a register whose definition was eliminated.
    The shift following a 32-bit rotate's initial move discards the high half.
    Variable-cost diamonds keep their native refund and continuation logic. -/
private def coldMacroHead (ir : PackedIrProg) (pc : Nat) (kind : MacroKind)
    (span dst src idx : UInt8) (a b : UInt32) : Option Insn :=
  match kind, span with
  | .leaImm64, 2 | .zextShift64, 3 | .sextShift64, 3 | .ubfx64, 3 =>
    some (.alu64Reg .mov dst src)
  | .zextShift64, 2 | .sextShift64, 2 =>
    some (.alu64Imm .lsh dst (Int32.ofUInt32 (64 - a)))
  | .ubfx64, 2 => some (.alu64Imm .rsh dst (Int32.ofUInt32 a))
  | .shiftAdd64, 2 => some (.alu64Imm .lsh idx (Int32.ofUInt32 a))
  | .shiftAdd64, 3 | .rot64Imm, 4 | .rot64Imm, 5 | .rot32Imm, 4 | .rot32Imm, 5 =>
    match ir.getSlot (pc + 1) with
    | .alu64Imm _ tmp _ | .alu32Imm _ tmp _ =>
      some (.alu64Reg .mov tmp (if kind == .shiftAdd64 then idx else src))
    | _ => none
  | .constUdiv64, 1 =>
    if ((a &&& 2) != 0) == ir.version.enablePqr then
      some (.alu64Imm (if a &&& 1 == 1 then .mod else .div) dst (Int32.ofUInt32 b))
    else none
  | .constUdiv32, 1 =>
    some (.alu32Imm (if a &&& 1 == 1 then .mod else .div) dst (Int32.ofUInt32 b))
  | _, _ => none

/-- Encode one straight-line optimized `IrOpView` at `ir.getSlot pc` into `(slotStride, coldWords?)`
    for `coldOoc` (`allowPair := false`, strictly 1-CU ops) and `coldDeopt` (`allowPair := true`,
    un-windowing `.fastWin*`, `.fastFrame*`, `.frameBump`, `.checkedWindow`, `.nop 1`, and 2-slot
    `.winLoadPair64`/`.winStorePair64` directly over `ir.slots` — never reading dead `ir.rawText`!). -/
def decodeColdIrSlot (ir : PackedIrProg) (pc : Nat) (allowPair : Bool) :
    Except Unit (Nat × Option (UInt64 × Option UInt64)) :=
  if pc ≥ ir.numSlots then .error ()
  else
    let op := ir.getSlot pc
    let stride := op.slotStride
    match op with
    | .empty => .error ()
    | .alu64Imm aop dst imm => .ok (stride, encodeColdInsn ir.version (.alu64Imm aop dst imm))
    | .alu64Reg aop dst src => .ok (stride, encodeColdInsn ir.version (.alu64Reg aop dst src))
    | .alu32Imm aop dst imm => .ok (stride, encodeColdInsn ir.version (.alu32Imm aop dst imm))
    | .alu32Reg aop dst src => .ok (stride, encodeColdInsn ir.version (.alu32Reg aop dst src))
    | .lddw dst imm64 => .ok (stride, encodeColdInsn ir.version (.lddw dst imm64))
    | .endian k dst => .ok (stride, encodeColdInsn ir.version (.endian k dst))
    | .ldx w dst src off => .ok (stride, encodeColdInsn ir.version (.ldx w dst src off))
    | .stx w dst src off => .ok (stride, encodeColdInsn ir.version (.stx w dst src off))
    | .stImm w dst off imm => .ok (stride, encodeColdInsn ir.version (.stImm w dst off imm))
    | .nop c =>
      .ok (stride, if c ≤ 1 then some (packColdWord coldOpcNop 0 0 0 0, none) else none)
    | .checkedWindow .. =>
      .ok (stride, some (packColdWord coldOpcNop 0 0 0 0, none))
    | .frameBump delta =>
      .ok (stride, some (packColdWord coldOpcAdd64 10 0 0 delta.toUInt32, none))
    | .fastFrameLoad w dst off =>
      .ok (stride, encodeColdInsn ir.version (.ldx w dst 10 off))
    | .fastFrameStoreReg w src off =>
      .ok (stride, encodeColdInsn ir.version (.stx w 10 src off))
    | .fastFrameStoreImm w off imm =>
      .ok (stride, encodeColdInsn ir.version (.stImm w 10 off imm))
    | .fastWinLoad _ w dst base origOff _ =>
      let o16 := Int16.ofInt origOff.toInt
      .ok (stride, if o16.toInt == origOff.toInt then encodeColdInsn ir.version (.ldx w dst base o16) else none)
    | .fastWinStoreReg _ w base src origOff _ =>
      let o16 := Int16.ofInt origOff.toInt
      .ok (stride, if o16.toInt == origOff.toInt then encodeColdInsn ir.version (.stx w base src o16) else none)
    | .fastWinStoreImm _ w base origOff _ imm =>
      let o16 := Int16.ofInt origOff.toInt
      .ok (stride, if o16.toInt == origOff.toInt then encodeColdInsn ir.version (.stImm w base o16 imm) else none)
    | .fusedCmpBranch is32 isImm aop _ dst src _ imm _ =>
      -- First compute unit of the latch: the ALU op for a writer, nothing for the test `and`.
      if fusedWritesDst aop then
        let alu := if is32 then
            (if isImm then Insn.alu32Imm aop dst imm else .alu32Reg aop dst src)
          else (if isImm then .alu64Imm aop dst imm else .alu64Reg aop dst src)
        .ok (1, encodeColdInsn ir.version alu)
      else .ok (1, some (packColdWord coldOpcNop 0 0 0 0, none))
    | .macroOp .winLoadPair64 2 2 2 _ r1 r2 _ _ _ =>
      match ir.getSlot (pc + 1) with
        | .fastWinLoad _ .b8 _ base origOff2 _ =>
          let o1 := origOff2.toInt - 8
          let o2 := origOff2.toInt
          let s1 := Int16.ofInt o1
          let s2 := Int16.ofInt o2
          if s1.toInt == o1 && s2.toInt == o2 then
            let first := packColdWord (coldOpcLdx8 ||| coldFlagReg) r1 base s1 0
            if allowPair then
              .ok (stride, some (first, some (packColdWord (coldOpcLdx8 ||| coldFlagReg) r2 base s2 0)))
            else .ok (1, some (first, none))
          else .ok (stride, none)
        | _ => .ok (stride, none)
    | .macroOp .winStorePair64 2 2 2 _ r1 r2 _ _ _ =>
      match ir.getSlot (pc + 1) with
        | .fastWinStoreReg _ .b8 base _ origOff2 _ =>
          let o1 := origOff2.toInt - 8
          let o2 := origOff2.toInt
          let s1 := Int16.ofInt o1
          let s2 := Int16.ofInt o2
          if s1.toInt == o1 && s2.toInt == o2 then
            let first := packColdWord (coldOpcSt8 ||| coldFlagReg) base r1 s1 0
            if allowPair then
              .ok (stride, some (first, some (packColdWord (coldOpcSt8 ||| coldFlagReg) base r2 s2 0)))
            else .ok (1, some (first, none))
          else .ok (stride, none)
        | _ => .ok (stride, none)
    | .macroOp .pubkeyEqBranch 16 0 0 .. =>
      -- Slot 2 XORs the loads of slots 0 and 1, in either order, so the register it names that
      -- slot 1 does not load is the one slot 0 did. Slot 3 loads from the same base at +8.
      -- The terminal branch at slot 15 cannot execute on a linear OOC run.
      match ir.getSlot (pc + 1), ir.getSlot (pc + 2), ir.getSlot (pc + 3) with
      | .fastWinLoad _ .b8 other _ _ _, .alu64Reg .xor x y, .fastWinLoad _ .b8 _ base off _ =>
        let dst := if x == other then y else x
        let first := Int16.ofInt (off.toInt - 8)
        if first.toInt == off.toInt - 8 then
          .ok (1, encodeColdInsn ir.version (.ldx .b8 dst base first))
        else .ok (stride, none)
      | _, _, _ => .ok (stride, none)
    | .macroOp kind span ct ca dst src idx _ a b =>
      if span == ct && span == ca && pc + stride ≤ ir.numSlots then
        match coldMacroHead ir pc kind span dst src idx a b with
        | some insn => .ok (1, encodeColdInsn ir.version insn)
        | none => .ok (stride, none)
      else .ok (stride, none)
    | _ => .ok (stride, none)

/-- Check whether `ir.slots` in `[startPc, endPc)` form a linear block of `blockMaxCu` 1-CU ops
    where every op strictly before the final op is straight-line (`decodeColdIrSlot` succeeds).
    Whenever `old_cu < blockMaxCu`, the final op ALWAYS sees `cu ≤ 0` and halts with `outOfCompute`,
    so the shared stepper reports the halt exactly. Blocks that do not qualify are copied slot by slot. -/
def canUseColdLinearOoc (ir : PackedIrProg) (startPc endPc blockMaxCu : Nat) : Bool :=
  if blockMaxCu ≤ 1 || startPc ≥ endPc then false
  else
    let rec go (pc cnt fuel : Nat) : Bool :=
      match fuel with
      | 0 => false
      | fuel' + 1 =>
        if pc ≥ endPc then pc == endPc && cnt == blockMaxCu
        else
          match decodeColdIrSlot ir pc false with
          | .error _ => false
          | .ok p =>
            let nextPc := pc + p.1
            if nextPc > endPc then false
            else if nextPc == endPc then
              -- Final 1-CU op of block: never reached with `cu > 0` in OOC mode!
              (ir.getSlot pc).maxCu == 1 && cnt + 1 == blockMaxCu
            else
              match p.2 with
              | some _ => go nextPc (cnt + 1) fuel'
              | none => false
    go startPc 0 (endPc - startPc + 1)

/-- Append canonical `ColdOp64` words for all ops in `ir.slots` strictly before the final op
    of `[startPc, endPc)`, followed by a terminating `0` (`END`) word. -/
def appendColdOocPool (pool : ByteArray) (ir : PackedIrProg) (startPc endPc : Nat) : ByteArray :=
  let rec go (acc : ByteArray) (pc fuel : Nat) : ByteArray :=
    match fuel with
    | 0 => pushU64LE acc 0
    | fuel' + 1 =>
      if pc ≥ endPc then pushU64LE acc 0
      else
        match decodeColdIrSlot ir pc false with
        | .error _ => pushU64LE acc 0
        | .ok p =>
          let nextPc := pc + p.1
          if nextPc ≥ endPc then
            -- Do not emit final op (guaranteed OOC before execution).
            pushU64LE acc 0
          else
            match p.2 with
            | some (w0, none) => go (pushU64LE acc w0) nextPc fuel'
            | some (w0, some imm64) => go (pushU64LE (pushU64LE acc w0) imm64) nextPc fuel'
            | none => pushU64LE acc 0
  go pool startPc (endPc - startPc + 1)

/-- Check whether every optimized op in `ir.slots` across `[startPc, endPc)` is straight-line
    (`decodeColdIrSlot ir pc true` succeeds), so the shared cold bytecode stepper executes the
    deopt slice identically to `PackedSem.stepPackedIr`. -/
def canUseColdLinearDeopt (ir : PackedIrProg) (startPc endPc : Nat) : Bool :=
  if startPc ≥ endPc then false
  else
    let rec go (pc fuel : Nat) : Bool :=
      match fuel with
      | 0 => false
      | fuel' + 1 =>
        if pc ≥ endPc then pc == endPc
        else
          match decodeColdIrSlot ir pc true with
          | .error _ => false
          | .ok p =>
            let nextPc := pc + p.1
            if nextPc > endPc then false
            else
              match p.2 with
              | some _ => go nextPc fuel'
              | none => false
    go startPc (endPc - startPc + 1)

/-- Append canonical `ColdOp64` words for ALL optimized ops in `ir.slots` across `[startPc, endPc)`,
    followed by a terminating `0` (`END`) word. -/
def appendColdDeoptPool (pool : ByteArray) (ir : PackedIrProg) (startPc endPc : Nat) : ByteArray :=
  let rec go (acc : ByteArray) (pc fuel : Nat) : ByteArray :=
    match fuel with
    | 0 => pushU64LE acc 0
    | fuel' + 1 =>
      if pc ≥ endPc then pushU64LE acc 0
      else
        match decodeColdIrSlot ir pc true with
        | .error _ => pushU64LE acc 0
        | .ok p =>
          let nextPc := pc + p.1
          if nextPc > endPc then pushU64LE acc 0
          else
            match p.2 with
            | some (w0, none) => go (pushU64LE acc w0) nextPc fuel'
            | some (w0, some imm64) => go (pushU64LE (pushU64LE acc w0) imm64) nextPc fuel'
            | none => pushU64LE acc 0
  go pool startPc (endPc - startPc + 1)

/-- Append canonical `ColdOp64` words for ONE mid-block `callx` run `[startPc, nextLeaderPc)` onto
    `pool`, recording the 8-byte word index `(pool.size / 8)` for every slot in `[startPc, nextLeaderPc)`
    into `slotWordOffs` (`emptyWordOff` for `.empty` LDDW 2nd slots), followed by a terminating
    `0` (`coldOpcEnd`) sentinel word. -/
def appendColdMidBlockPool (pool : ByteArray) (slotWordOffs : Array UInt32)
    (emptyWordOff : UInt32) (ir : PackedIrProg) (startPc nextLeaderPc : Nat) :
    ByteArray × Array UInt32 :=
  let isEmpty (q : Nat) : Bool := q < ir.numSlots && (ir.getSlot q == .empty)
  let rec go (acc : ByteArray) (offs : Array UInt32) (pc fuel : Nat) : ByteArray × Array UInt32 :=
    match fuel with
    | 0 => (pushU64LE acc 0, offs)
    | fuel' + 1 =>
      if pc ≥ nextLeaderPc then
        (pushU64LE acc 0, offs)
      else if isEmpty pc then
        let offs' := if pc < offs.size then offs.set! pc emptyWordOff else offs
        go acc offs' (pc + 1) fuel'
      else
        match decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
        | .error _ =>
          let offs' := if pc < offs.size then offs.set! pc emptyWordOff else offs
          go (pushU64LE acc (packColdWord coldOpcEmpty 0 0 0 0)) offs' (pc + 1) fuel'
        | .ok insn =>
          let wOff : UInt32 := (acc.size / 8).toUInt32
          let offs' := if pc < offs.size then offs.set! pc wOff else offs
          let (w0, w1?) := encodeColdMidInsn ir.version ir.numSlots isEmpty insn
          match w1? with
          | none =>
            go (pushU64LE acc w0) offs' (pc + insn.slots) fuel'
          | some imm64 =>
            let offs2 := if pc + 1 < offs'.size then offs'.set! (pc + 1) emptyWordOff else offs'
            go (pushU64LE (pushU64LE acc w0) imm64) offs2 (pc + insn.slots) fuel'
  go pool slotWordOffs startPc (nextLeaderPc - startPc + 1)

/-- Encode all `.coldMidBlock` runs in `callxTable` into `pool0` and build the dense
    `slotWordOffs : Array UInt32` table in ONE strictly linear `RC=1` pass (zero `do`-loop
    `let mut` state-tuple retention, eliminating quadratic array copies on large ELFs!). -/
def encodeAllColdMidBlocks (pool0 : ByteArray) (ir : PackedIrProg) (callxTable : Array CallxEntryKind) :
    ByteArray × UInt32 × Array UInt32 :=
  let emptyOff : UInt32 := (pool0.size / 8).toUInt32
  let pool1 := pushU64LE pool0 (packColdWord coldOpcEmpty 0 0 0 0)
  let offs0 := Array.replicate ir.numSlots emptyOff
  let nTbl := callxTable.size
  let rec loop (cursor fuel : Nat) (pool : ByteArray) (offs : Array UInt32) :
      ByteArray × Array UInt32 :=
    match fuel with
    | 0 => (pool, offs)
    | fuel' + 1 =>
      if cursor ≥ nTbl then (pool, offs)
      else
        match callxTable[cursor]! with
        | .coldMidBlock pc nextLeader =>
          let (p', o') := appendColdMidBlockPool pool offs emptyOff ir pc.toNat nextLeader.toNat
          loop (Nat.max (cursor + 1) nextLeader.toNat) fuel' p' o'
        | _ =>
          loop (cursor + 1) fuel' pool offs
  let (poolFin, offsFin) := loop 0 (nTbl + 1) pool1 offs0
  (poolFin, emptyOff, offsFin)

/-! ## 4. Shared native representation

The PC table doubles as the raw mid-block instruction stream. A cold entry
indexes one canonical instruction.
OOC and deopt use short indices into the same dictionary, with a full-width
escape. This permits different operands for the same PC after optimization.
LDDW is one token and one CU, with its literal adjacent to its dictionary word. -/

structure ColdPool where
  words : ByteArray
  refs : ByteArray
  index : Std.HashMap UInt64 UInt32
  wide : Std.HashMap (UInt64 × UInt64) UInt32
  deriving Inhabited

namespace ColdPool

def init (slots : Nat) : ColdPool :=
  ⟨pushU64LE (ByteArray.emptyWithCapacity (2 * slots + 8)) 0,
   ByteArray.emptyWithCapacity (3 * slots), .emptyWithCapacity (slots / 8), {}⟩

/-- Empty dictionaries have no hits, independently of the platform
    word size used to compute a bucket index. Keep the first lookup
    reducible in the kernel, and use the standard lookup in native code. -/
def lookup {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (m : Std.HashMap α UInt32) (k : α) : Option UInt32 :=
  if m.isEmpty then none else m[k]?

@[inline] private def lookupFast {α : Type} [BEq α] [Hashable α] [EquivBEq α] [LawfulHashable α]
    (m : Std.HashMap α UInt32) (k : α) : Option UInt32 := m[k]?

@[csimp] theorem lookup_eq_fast : @lookup = @lookupFast := by
  funext α _ _ _ _ m k
  unfold lookup lookupFast
  split
  · exact (Std.HashMap.getElem?_of_isEmpty (by assumption)).symm
  · rfl

#trjitt_verify_axioms lookup_eq_fast

@[inline] def intern (pool : ColdPool) (w : UInt64) (lit : Option UInt64) : ColdPool × UInt32 :=
  match pool with
  | ⟨words, refs, index, wide⟩ =>
    let off := (words.size / 8).toUInt32
    match lit with
    | none =>
      match lookup index w with
      | some i => (⟨words, refs, index, wide⟩, i)
      | none => (⟨pushU64LE words w, refs, index.insert w off, wide⟩, off)
    | some v =>
      match lookup wide (w,v) with
      | some i => (⟨words, refs, index, wide⟩, i)
      | none => (⟨pushU64LE (pushU64LE words w) v, refs, index, wide.insert (w,v) off⟩, off)

def pushIndex (b : ByteArray) (i : UInt32) : ByteArray :=
  if i < 65535 then (b.push i.toUInt8).push (i >>> 8).toUInt8
  else (((((b.push 255).push 255).push i.toUInt8).push (i >>> 8).toUInt8).push
    (i >>> 16).toUInt8).push (i >>> 24).toUInt8

@[inline] def pushRef (pool : ColdPool) (i : UInt32) : ColdPool :=
  match pool with
  | ⟨words, refs, index, wide⟩ => ⟨words, pushIndex refs i, index, wide⟩

/-- One eligibility and emission walk. Each accepted iteration costs one CU.
    An OOC entry cannot execute its final instruction, even when it is a branch.
    On rejection the caller emits native code and no descriptor points at the prefix. -/
def appendRun (pool : ColdPool) (ir : PackedIrProg) (startPc endPc maxCu : Nat) :
    ColdPool × Bool :=
  let rec go (p : ColdPool) (pc count fuel : Nat) : ColdPool × Bool :=
    match fuel with
    | 0 => (p, false)
    | fuel' + 1 =>
      if pc ≥ endPc then
        if pc == endPc && maxCu == 0 then (p.pushRef 0, true) else (p, false)
      else
        match inline (decodeColdIrSlot ir pc false) with
        | .error _ => (p, false)
        | .ok (stride, pair) =>
          let next := pc + stride
          if maxCu != 0 && next == endPc then
            if count + 1 == maxCu && (ir.getSlot pc).maxCu == 1 then (p.pushRef 0, true)
            else (p, false)
          else
            match pair with
            | none => (p, false)
            | some (w, lit) =>
              let (p, i) := p.intern w lit
              go (p.pushRef i) next (count + 1) fuel'
  go pool startPc 0 (endPc - startPc + 1)

/-- `appendRun` with the pool's four parts as arguments, so that a dictionary hit only appends
    its reference. -/
private def appendRunLoop (ir : PackedIrProg) (endPc maxCu : Nat) :
    Nat → Nat → Nat → ByteArray → ByteArray → Std.HashMap UInt64 UInt32 →
      Std.HashMap (UInt64 × UInt64) UInt32 → ColdPool × Bool
  | 0, _, _, words, refs, index, wide => (⟨words, refs, index, wide⟩, false)
  | fuel + 1, pc, count, words, refs, index, wide =>
    if pc ≥ endPc then
      if pc == endPc && maxCu == 0 then (⟨words, pushIndex refs 0, index, wide⟩, true)
      else (⟨words, refs, index, wide⟩, false)
    else
      match inline (decodeColdIrSlot ir pc false) with
      | .error _ => (⟨words, refs, index, wide⟩, false)
      | .ok (stride, pair) =>
        let next := pc + stride
        if maxCu != 0 && next == endPc then
          if count + 1 == maxCu && (ir.getSlot pc).maxCu == 1 then
            (⟨words, pushIndex refs 0, index, wide⟩, true)
          else (⟨words, refs, index, wide⟩, false)
        else
          match pair with
          | none => (⟨words, refs, index, wide⟩, false)
          | some (w, none) =>
            match index[w]? with
            | some i => appendRunLoop ir endPc maxCu fuel next (count + 1) words (pushIndex refs i) index wide
            | none =>
              let off := (words.size / 8).toUInt32
              appendRunLoop ir endPc maxCu fuel next (count + 1) (pushU64LE words w)
                (pushIndex refs off) (index.insert w off) wide
          | some (w, some v) =>
            match wide[(w, v)]? with
            | some i => appendRunLoop ir endPc maxCu fuel next (count + 1) words (pushIndex refs i) index wide
            | none =>
              let off := (words.size / 8).toUInt32
              appendRunLoop ir endPc maxCu fuel next (count + 1) (pushU64LE (pushU64LE words w) v)
                (pushIndex refs off) index (wide.insert (w, v) off)

private def appendRunFast (pool : ColdPool) (ir : PackedIrProg) (startPc endPc maxCu : Nat) :
    ColdPool × Bool :=
  match pool with
  | ⟨words, refs, index, wide⟩ =>
    appendRunLoop ir endPc maxCu (endPc - startPc + 1) startPc 0 words refs index wide

private theorem appendRun_go_eq (ir : PackedIrProg) (endPc maxCu : Nat) :
    ∀ (fuel pc count : Nat) (p : ColdPool), appendRun.go ir endPc maxCu p pc count fuel =
      appendRunLoop ir endPc maxCu fuel pc count p.words p.refs p.index p.wide
  | 0, _, _, _ => rfl
  | fuel + 1, pc, count, ⟨words, refs, index, wide⟩ => by
    rw [appendRun.go, appendRunLoop]
    split
    · rfl
    · simp only [inline]
      cases decodeColdIrSlot ir pc false with
      | error => rfl
      | ok r =>
        obtain ⟨stride, pair⟩ := r
        dsimp only
        split
        · rfl
        · rcases pair with _ | ⟨w, _ | v⟩
          · rfl
          · simp only [intern, lookup_eq_fast, lookupFast]
            cases index[w]? <;> exact appendRun_go_eq ir endPc maxCu fuel _ _ _
          · simp only [intern, lookup_eq_fast, lookupFast]
            cases wide[(w, v)]? <;> exact appendRun_go_eq ir endPc maxCu fuel _ _ _

@[csimp] private theorem appendRun_eq_fast : appendRun = appendRunFast := by
  funext pool ir startPc endPc maxCu
  exact appendRun_go_eq ir endPc maxCu _ _ _ pool

#trjitt_verify_axioms appendRun_eq_fast

/-- Pass the cursor as a scalar argument before consuming the pool.
    Otherwise sinking the size read past appendRun retains the old byte
    array and forces a full copy at the start of every run. -/
@[noinline] private def appendFrom (pool : ColdPool) (ir : PackedIrProg)
    (sp ep cost : Nat) (off : UInt32) : ColdPool × UInt32 × Bool :=
  let (out, ok) := pool.appendRun ir sp ep cost
  (out, off, ok)

@[inline] def appendAt (pool : ColdPool) (ir : PackedIrProg) (sp ep cost : Nat) :
    ColdPool × UInt32 × Bool :=
  appendFrom pool ir sp ep cost pool.refs.size.toUInt32

/-- Only an indirect entry may read pre-optimization text. Invalid entries
    (including the second half of LDDW) share a single trap instruction. -/
@[inline] def addMidEntriesBy (pool : ColdPool) (ir : PackedIrProg) (count : Nat) (mid : Nat → Bool) :
    ColdPool × UInt32 × Array UInt32 :=
  let (p, empty) := pool.intern (packColdWord coldOpcEmpty 0 0 0 0) none
  let isEmpty (pc : Nat) := pc < ir.numSlots && ir.getSlot pc == .empty
  -- Only cache complete, single-word, PC-independent instructions.
  -- CALL_IMM is relative, and LDDW depends on the following word.
  -- Each 12-byte cache entry stores the full raw word and its dictionary
  -- index. A zero key means unused. Collisions only cause another decode.
  let buckets := (ir.numSlots / 4 + 1).toUInt64
  let rec @[specialize] go (pc fuel : Nat) (p : ColdPool) (offs : Array UInt32) (memo : ByteArray) :
      ColdPool × Array UInt32 :=
    match fuel with
    | 0 => (p, offs)
    | fuel' + 1 =>
      if pc ≥ count then (p, offs)
      else
        if mid pc then
          let raw := Trjitt.FastByteSlab.baReadU64LE ir.rawText (pc * 8)
          let cacheable := raw != 0 && raw.toUInt8 != 0x18 && raw.toUInt8 != 0x85
          let hash := ((raw ^^^ (raw >>> 32)) * 0x9e3779b97f4a7c15) >>> 32
          let pos := (hash % buckets).toNat * 12
          if cacheable && Trjitt.FastByteSlab.baReadU64LE memo pos == raw then
            let i := Trjitt.FastByteSlab.baReadU32LE memo (pos + 8)
            go (pc + 1) fuel' p (offs.push i) memo
          else
            match decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
            | .error _ => go (pc + 1) fuel' p (offs.push empty) memo
            | .ok insn =>
              let (w, lit) := inline (encodeColdMidInsn ir.version ir.numSlots isEmpty insn)
              let (p, i) := p.intern w lit
              let memo := if cacheable then
                  let m := Trjitt.FastByteSlab.baWriteU64LE memo pos raw
                  Trjitt.FastByteSlab.baWriteU32LE m (pos + 8) i
                else memo
              go (pc + 1) fuel' p (offs.push i) memo
        else go (pc + 1) fuel' p (offs.push empty) memo
  let (p', offs) := go 0 count p (Array.emptyWithCapacity count)
    (zeroByteArray (12 * buckets.toNat))
  (p', empty, offs)

def addMidEntries (pool : ColdPool) (ir : PackedIrProg) (table : Array CallxEntryKind) :
    ColdPool × UInt32 × Array UInt32 :=
  pool.addMidEntriesBy ir table.size fun pc => match table[pc]! with
    | .coldMidBlock .. => true
    | _ => false

theorem intern_aligned (p : ColdPool) (w : UInt64) (lit : Option UInt64)
    (h : p.words.size % 8 = 0) : (p.intern w lit).1.words.size % 8 = 0 := by
  cases p
  cases lit <;> simp only [intern] <;> split <;> simp_all

end ColdPool

#trjitt_verify_axioms ColdPool.intern_aligned

/-! ## 5. Alignment & Size Invariants (`#trjitt_verify_axioms`-Gated) -/

theorem appendColdOocPool_size_mod8 (pool : ByteArray) (ir : PackedIrProg) (startPc endPc : Nat)
    (h8 : pool.size % 8 = 0) :
    (appendColdOocPool pool ir startPc endPc).size % 8 = 0 := by
  unfold appendColdOocPool
  suffices ∀ (fuel : Nat) (acc : ByteArray) (pc : Nat),
      acc.size % 8 = 0 →
      (appendColdOocPool.go ir endPc acc pc fuel).size % 8 = 0 from
    this (endPc - startPc + 1) pool startPc h8
  intro fuel
  induction fuel with
  | zero =>
    intro acc pc hacc
    simp [appendColdOocPool.go, hacc]
  | succ f ih =>
    intro acc pc hacc
    unfold appendColdOocPool.go
    split
    · simp [hacc]
    · split
      · simp [hacc]
      · dsimp only
        split
        · simp [hacc]
        · split
          · exact ih _ _ (by simp [hacc])
          · exact ih _ _ (by simp [hacc])
          · simp [hacc]

theorem appendColdDeoptPool_size_mod8 (pool : ByteArray) (ir : PackedIrProg) (startPc endPc : Nat)
    (h8 : pool.size % 8 = 0) :
    (appendColdDeoptPool pool ir startPc endPc).size % 8 = 0 := by
  unfold appendColdDeoptPool
  suffices ∀ (fuel : Nat) (acc : ByteArray) (pc : Nat),
      acc.size % 8 = 0 →
      (appendColdDeoptPool.go ir endPc acc pc fuel).size % 8 = 0 from
    this (endPc - startPc + 1) pool startPc h8
  intro fuel
  induction fuel with
  | zero =>
    intro acc pc hacc
    simp [appendColdDeoptPool.go, hacc]
  | succ f ih =>
    intro acc pc hacc
    unfold appendColdDeoptPool.go
    split
    · simp [hacc]
    · split
      · simp [hacc]
      · dsimp only
        split
        · simp [hacc]
        · split
          · exact ih _ _ (by simp [hacc])
          · exact ih _ _ (by simp [hacc])
          · simp [hacc]

theorem appendColdMidBlockPool_size_mod8 (pool : ByteArray) (slotWordOffs : Array UInt32)
    (emptyWordOff : UInt32) (ir : PackedIrProg) (startPc nextLeaderPc : Nat)
    (h8 : pool.size % 8 = 0) :
    (appendColdMidBlockPool pool slotWordOffs emptyWordOff ir startPc nextLeaderPc).1.size % 8 = 0 := by
  unfold appendColdMidBlockPool
  suffices ∀ (fuel : Nat) (acc : ByteArray) (offs : Array UInt32) (pc : Nat),
      acc.size % 8 = 0 →
      (appendColdMidBlockPool.go emptyWordOff ir nextLeaderPc
        (fun q => q < ir.numSlots && (ir.getSlot q == .empty)) acc offs pc fuel).1.size % 8 = 0 from
    this (nextLeaderPc - startPc + 1) pool slotWordOffs startPc h8
  intro fuel
  induction fuel with
  | zero =>
    intro acc offs pc hacc
    simp [appendColdMidBlockPool.go, hacc]
  | succ f ih =>
    intro acc offs pc hacc
    unfold appendColdMidBlockPool.go
    split
    · simp [hacc]
    · split
      · exact ih _ _ _ hacc
      · dsimp only
        cases decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
        | error _ => exact ih _ _ _ (by simp [hacc])
        | ok insn =>
          dsimp only
          cases (encodeColdMidInsn ir.version ir.numSlots
            (fun q => q < ir.numSlots && (ir.getSlot q == .empty)) insn).2 with
          | none => exact ih _ _ _ (by simp [hacc])
          | some _ => exact ih _ _ _ (by simp [hacc])

#trjitt_verify_axioms pushU64LE_size
#trjitt_verify_axioms appendColdOocPool_size_mod8
#trjitt_verify_axioms appendColdDeoptPool_size_mod8
#trjitt_verify_axioms appendColdMidBlockPool_size_mod8

end Trjitt.Backend.ColdOp
