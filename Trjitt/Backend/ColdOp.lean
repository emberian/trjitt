import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.Ir.PackedIr
import Trjitt.Backend.MachPlan
import Trjitt.Backend.X64CodeBuf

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
def pushU64LE (ba : ByteArray) (v : UInt64) : ByteArray :=
  ba.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8
    |>.push (v >>> 32).toUInt8
    |>.push (v >>> 40).toUInt8
    |>.push (v >>> 48).toUInt8
    |>.push (v >>> 56).toUInt8

@[csimp] private theorem pushU64LE_eq_fast : pushU64LE = X64CodeBuf.pushLe64Fast := rfl

#trjitt_verify_axioms pushU64LE_eq_fast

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
LDDW is one token and one CU, with its literal adjacent to its dictionary word.

`index` finds one-word tokens and `wide` finds words with a literal. Both are open-addressed tables of
32-bit cells whose number is a power of two. A cell holds the index of a token in `words`. Index 0 is the end
mark, so a zero cell is free. The key is not stored: a search compares the words the cell points at. What a
search returns is therefore right whatever the table holds (`findWord_spec`). -/

structure ColdPool where
  words : ByteArray
  refs : ByteArray
  index : ByteArray
  wide : ByteArray
  deriving Inhabited

namespace ColdPool

@[inline] def hashWord (w : UInt64) : UInt64 := ((w ^^^ (w >>> 32)) * 0x9e3779b97f4a7c15) >>> 32

@[inline] def hashPair (w v : UInt64) : UInt64 := hashWord (w ^^^ (v * 0xff51afd7ed558ccd))

@[inline] def cellMask (tab : @& ByteArray) : UInt64 := (tab.size / 4).toUInt64 - 1

/-- A power of two above `2 * n`. -/
def tableBytes (n : Nat) : Nat := 2 ^ (Nat.log2 n + 2)

/-- The word at index `i`. The offset is computed on machine words: on `Nat` each product tests for a big number. -/
@[inline] def wordAt (words : @& ByteArray) (i : UInt32) : UInt64 := Trjitt.FastByteSlab.baReadU64LE words (8 * i.toUInt64).toNat

theorem wordAt_eq (words : ByteArray) (i : UInt32) : wordAt words i = Trjitt.FastByteSlab.baReadU64LE words (8 * i.toNat) := by
  unfold wordAt
  rw [UInt64.toNat_mul, UInt32.toNat_toUInt64]
  have := i.toNat_lt
  rw [show (8 : UInt64).toNat * i.toNat % 2 ^ 64 = 8 * i.toNat from Nat.mod_eq_of_lt (by show 8 * i.toNat < _; omega)]

/-- The index of the one-word token `w`, or 0. -/
def findWord (words tab : @& ByteArray) (w mask : UInt64) : Nat → UInt64 → UInt32
  | 0, _ => 0
  | fuel + 1, pos =>
    let i := Trjitt.FastByteSlab.baReadU32LE tab (pos * 4).toNat
    if i == 0 then 0
    else
      if wordAt words i == w && 8 * i.toNat + 8 ≤ words.size then i
      else findWord words tab w mask fuel ((pos + 1) &&& mask)

/-- The index of the word `w` with the literal `v` behind it, or 0. -/
def findPair (words tab : @& ByteArray) (w v mask : UInt64) : Nat → UInt64 → UInt32
  | 0, _ => 0
  | fuel + 1, pos =>
    let i := Trjitt.FastByteSlab.baReadU32LE tab (pos * 4).toNat
    if i == 0 then 0
    else
      let o := 8 * i.toNat
      if wordAt words i == w && Trjitt.FastByteSlab.baReadU64LE words (o + 8) == v && o + 16 ≤ words.size then i
      else findPair words tab w v mask fuel ((pos + 1) &&& mask)

@[inline] def lookupWord (words tab : @& ByteArray) (w : UInt64) : UInt32 :=
  let mask := cellMask tab
  findWord words tab w mask (tab.size / 4) (hashWord w &&& mask)

@[inline] def lookupPair (words tab : @& ByteArray) (w v : UInt64) : UInt32 :=
  let mask := cellMask tab
  findPair words tab w v mask (tab.size / 4) (hashPair w v &&& mask)

/-- Write `i` into the first free cell from `pos` on. -/
def place (tab : ByteArray) (mask : UInt64) (i : UInt32) : Nat → UInt64 → ByteArray
  | 0, _ => tab
  | fuel + 1, pos =>
    if Trjitt.FastByteSlab.baReadU32LE tab (pos * 4).toNat == 0 then
      Trjitt.FastByteSlab.baWriteU32LE tab (pos * 4).toNat i
    else place tab mask i fuel ((pos + 1) &&& mask)

@[inline] def hashAt (words : @& ByteArray) (lit : Bool) (i : UInt32) : UInt64 :=
  let o := 8 * i.toNat
  let w := Trjitt.FastByteSlab.baReadU64LE words o
  if lit then hashPair w (Trjitt.FastByteSlab.baReadU64LE words (o + 8)) else hashWord w

def rehash (words old : @& ByteArray) (lit : Bool) (mask : UInt64) (cells : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, tab => tab
  | n + 1, c, tab =>
    let i := Trjitt.FastByteSlab.baReadU32LE old (4 * c)
    rehash words old lit mask cells n (c + 1)
      (if i == 0 then tab else place tab mask i cells (hashAt words lit i &&& mask))

@[noinline] def growTable (words old : @& ByteArray) (lit : Bool) : ByteArray :=
  let bytes := tableBytes words.size
  rehash words old lit ((bytes / 4).toUInt64 - 1) (bytes / 4) (old.size / 4) 0 (zeroByteArray bytes)

/-- Enter the token at `i`, the last of `words`. At most half the cells are in use. -/
def enter (words : @& ByteArray) (tab : ByteArray) (lit : Bool) (i : UInt32) : ByteArray :=
  let tab := if (if lit then words.size / 2 else words.size) ≤ tab.size then tab else growTable words tab lit
  let mask := cellMask tab
  let cells := tab.size / 4
  place tab mask i cells (hashAt words lit i &&& mask)

def init (slots : Nat) : ColdPool :=
  ⟨pushU64LE (ByteArray.emptyWithCapacity (2 * slots + 8)) 0,
   ByteArray.emptyWithCapacity (3 * slots), zeroByteArray (tableBytes (slots / 2)), .empty⟩

@[inline] def intern (pool : ColdPool) (w : UInt64) (lit : Option UInt64) : ColdPool × UInt32 :=
  match pool with
  | ⟨words, refs, index, wide⟩ =>
    match lit with
    | none =>
      let i := lookupWord words index w
      if i != 0 then (⟨words, refs, index, wide⟩, i)
      else
        let off := (words.size / 8).toUInt32
        let words := pushU64LE words w
        (⟨words, refs, enter words index false off, wide⟩, off)
    | some v =>
      let i := lookupPair words wide w v
      if i != 0 then (⟨words, refs, index, wide⟩, i)
      else
        let off := (words.size / 8).toUInt32
        let words := pushU64LE (pushU64LE words w) v
        (⟨words, refs, index, enter words wide true off⟩, off)

def pushIndex (b : ByteArray) (i : UInt32) : ByteArray :=
  if i < 65535 then (b.push i.toUInt8).push (i >>> 8).toUInt8
  else (((((b.push 255).push 255).push i.toUInt8).push (i >>> 8).toUInt8).push
    (i >>> 16).toUInt8).push (i >>> 24).toUInt8

@[inline] private def pushIndexFast (b : ByteArray) (i : UInt32) : ByteArray :=
  if i < 65535 then Tactics.FrameSpec.CodeBuf.pushPair b i.toUInt8 (i >>> 8).toUInt8
  else Tactics.FrameSpec.CodeBuf.pushWord (Tactics.FrameSpec.CodeBuf.pushPair b 255 255) i

@[csimp] private theorem pushIndex_eq_fast : pushIndex = pushIndexFast := rfl

#trjitt_verify_axioms pushIndex_eq_fast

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

/-- Opcode byte of a 64-bit immediate operation. -/
@[inline] private def rawAlu64Imm (ver : Version) (op : UInt8) : UInt8 :=
  match aluOpOfU8 op with
  | .add   => coldOpcAdd64
  | .sub   => if ver.swapSubImm then coldOpcSub64Rev else coldOpcSub64
  | .mul   => coldOpcMul64
  | .div   => if ver.enablePqr then coldOpcDiv64Zext else coldOpcDiv64
  | .or    => coldOpcOr64
  | .and   => coldOpcAnd64
  | .lsh   => coldOpcLsh64
  | .rsh   => coldOpcRsh64
  | .neg   => coldOpcNeg64
  | .mod   => if ver.enablePqr then coldOpcMod64Zext else coldOpcMod64
  | .xor   => coldOpcXor64
  | .mov   => coldOpcMov64
  | .arsh  => coldOpcArsh64
  | .sdiv  => coldOpcSdiv64
  | .smod  => coldOpcSmod64
  | .hor64 => coldOpcHor64
  | .uhmul => coldOpcUhmul64
  | .shmul => coldOpcShmul64

/-- Opcode byte of a 64-bit register operation, 0 for the others. -/
@[inline] private def rawAlu64Reg (op : AluOp) : UInt8 :=
  match op with
  | .add => coldOpcAdd64 | .sub => coldOpcSub64 | .mul => coldOpcMul64 | .or => coldOpcOr64 | .and => coldOpcAnd64
  | .lsh => coldOpcLsh64 | .rsh => coldOpcRsh64 | .xor => coldOpcXor64 | .mov => coldOpcMov64 | .arsh => coldOpcArsh64
  | _ => 0

@[inline] private def rawLdx (w : UInt8) : UInt8 :=
  match memWidthOfU8 w with
  | .b1 => coldOpcLdx1 | .b2 => coldOpcLdx2 | .b4 => coldOpcLdx4 | .b8 => coldOpcLdx8

@[inline] private def rawSt (w : UInt8) : UInt8 :=
  match memWidthOfU8 w with
  | .b1 => coldOpcSt1 | .b2 => coldOpcSt2 | .b4 => coldOpcSt4 | .b8 => coldOpcSt8

/-- The word of a slot of the common kinds, straight from its two raw words, or 0. `decodeColdIrSlot` says the same with a view of the
    operation, an `Option`, a pair and a boxed word for every slot. -/
@[inline] private def rawColdWord (ver : Version) (lo hi : UInt64) : UInt64 :=
  let tag := IrOpView.byte0 lo
  let a := IrOpView.byte1 lo
  if tag == 1 then packColdWord (rawAlu64Imm ver a) (IrOpView.byte2 lo) 0 0 (IrOpView.word0 hi)
  else if tag == 2 then
    let opc := rawAlu64Reg (aluOpOfU8 a)
    if opc == 0 then 0 else packColdWord (opc ||| coldFlagReg) (IrOpView.byte2 lo) (IrOpView.byte3 lo) 0 0
  else if tag == 7 then
    packColdWord (rawLdx a ||| coldFlagReg) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (Int16.ofUInt16 (IrOpView.half2 lo)) 0
  else if tag == 8 then
    packColdWord (rawSt a ||| coldFlagReg) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (Int16.ofUInt16 (IrOpView.half2 lo)) 0
  else if tag == 9 then
    packColdWord (rawSt a) (IrOpView.byte2 lo) 0 (Int16.ofUInt16 (IrOpView.half2 lo)) (IrOpView.word0 hi)
  else if tag == 21 then
    packColdWord (rawLdx a ||| coldFlagReg) (IrOpView.byte2 lo) 10 (Int16.ofUInt16 (IrOpView.half2 lo)) 0
  else if tag == 22 then
    packColdWord (rawSt a ||| coldFlagReg) 10 (IrOpView.byte2 lo) (Int16.ofUInt16 (IrOpView.half2 lo)) 0
  else if tag == 23 then
    packColdWord (rawSt a) 10 0 (Int16.ofUInt16 (IrOpView.half2 lo)) (IrOpView.word0 hi)
  else if tag == 25 then
    packColdWord (rawLdx (a >>> 1) ||| coldFlagReg) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (Int16.ofUInt16 (IrOpView.half2 lo)) 0
  else if tag == 26 then
    packColdWord (rawSt (a >>> 1) ||| coldFlagReg) (IrOpView.byte2 lo) (IrOpView.byte3 lo) (Int16.ofUInt16 (IrOpView.half2 lo)) 0
  else if tag == 27 then
    packColdWord (rawSt (a >>> 1)) (IrOpView.byte2 lo) 0 (Int16.ofUInt16 (IrOpView.half2 lo)) (IrOpView.word0 hi)
  else if tag == 24 then packColdWord coldOpcNop 0 0 0 0
  else if tag == 20 then packColdWord coldOpcAdd64 10 0 0 (IrOpView.word0 hi)
  else 0

private theorem rawAlu64Reg_spec (ver : Version) (op : AluOp) (d r : UInt8) : (rawAlu64Reg op == 0) = false →
    encodeColdInsn ver (.alu64Reg op d r) = some (packColdWord (rawAlu64Reg op ||| coldFlagReg) d r 0 0, none) := by
  cases op <;> first | exact fun _ => rfl | exact fun h => absurd h (by decide)

private theorem rawColdWord_spec (ir : PackedIrProg) (pc : Nat) (h : pc < ir.numSlots)
    (hw : (rawColdWord ir.version (ir.getSlotRaw pc).1 (ir.getSlotRaw pc).2 != 0) = true) :
    decodeColdIrSlot ir pc false = .ok (1, some (rawColdWord ir.version (ir.getSlotRaw pc).1 (ir.getSlotRaw pc).2, none)) := by
  have hn : ¬ pc ≥ ir.numSlots := Nat.not_le.mpr h
  unfold decodeColdIrSlot PackedIrProg.getSlot
  rw [ite_eq_right hn]
  generalize ir.getSlotRaw pc = r at hw ⊢
  obtain ⟨lo, hi⟩ := r
  have off (x : UInt16) : (Int16.ofInt (Int16.ofUInt16 x).toInt) = Int16.ofUInt16 x := Int16.ofInt_toInt _
  unfold rawColdWord at hw ⊢
  dsimp only at hw ⊢
  unfold IrOpView.decodeSlot
  by_cases h1 : IrOpView.byte0 lo = 1
  · simp only [h1, beq_self_eq_true, ↓reduceIte, rawAlu64Imm]
    cases aluOpOfU8 (IrOpView.byte1 lo) <;> rfl
  by_cases h2 : IrOpView.byte0 lo = 2
  · simp only [h2, beq_self_eq_true, ↓reduceIte, show ((2 : UInt8) == 1) = false from rfl, Bool.false_eq_true] at hw ⊢
    cases ho : (rawAlu64Reg (aluOpOfU8 (IrOpView.byte1 lo)) == 0) with
    | true => rw [ho] at hw; exact absurd hw (by simp)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, rawAlu64Reg_spec _ _ _ _ ho]
      rfl
  by_cases h7 : IrOpView.byte0 lo = 7
  · simp only [h7, rawLdx]; cases memWidthOfU8 (IrOpView.byte1 lo) <;> rfl
  by_cases h8 : IrOpView.byte0 lo = 8
  · simp only [h8, rawSt]; cases memWidthOfU8 (IrOpView.byte1 lo) <;> rfl
  by_cases h9 : IrOpView.byte0 lo = 9
  · simp only [h9, rawSt]; cases memWidthOfU8 (IrOpView.byte1 lo) <;> rfl
  by_cases h21 : IrOpView.byte0 lo = 21
  · simp only [h21, rawLdx]; cases memWidthOfU8 (IrOpView.byte1 lo) <;> rfl
  by_cases h22 : IrOpView.byte0 lo = 22
  · simp only [h22, rawSt]; cases memWidthOfU8 (IrOpView.byte1 lo) <;> rfl
  by_cases h23 : IrOpView.byte0 lo = 23
  · simp only [h23, rawSt]; cases memWidthOfU8 (IrOpView.byte1 lo) <;> rfl
  by_cases h25 : IrOpView.byte0 lo = 25
  · simp only [h25, rawLdx, off, beq_self_eq_true, ↓reduceIte]
    cases memWidthOfU8 (IrOpView.byte1 lo >>> 1) <;> rfl
  by_cases h26 : IrOpView.byte0 lo = 26
  · simp only [h26, rawSt, off, beq_self_eq_true, ↓reduceIte]
    cases memWidthOfU8 (IrOpView.byte1 lo >>> 1) <;> rfl
  by_cases h27 : IrOpView.byte0 lo = 27
  · simp only [h27, rawSt, off, beq_self_eq_true, ↓reduceIte]
    cases memWidthOfU8 (IrOpView.byte1 lo >>> 1) <;> rfl
  by_cases h24 : IrOpView.byte0 lo = 24
  · simp only [h24]; rfl
  by_cases h20 : IrOpView.byte0 lo = 20
  · simp only [h20]; rfl
  · exact absurd hw (by
      simp only [beq_false_of_ne h24, beq_false_of_ne h20, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h7, beq_false_of_ne h8, beq_false_of_ne h9, beq_false_of_ne h21,
        beq_false_of_ne h22, beq_false_of_ne h23, beq_false_of_ne h25, beq_false_of_ne h26, beq_false_of_ne h27, Bool.false_eq_true, ↓reduceIte]
      decide)

#trjitt_verify_axioms rawColdWord_spec

private theorem lddw_spec (ir : PackedIrProg) (pc : Nat) (h : pc < ir.numSlots) (ht : IrOpView.byte0 (ir.getSlotRaw pc).1 = 6) :
    decodeColdIrSlot ir pc false =
      .ok (2, some (packColdWord coldOpcLddw (IrOpView.byte2 (ir.getSlotRaw pc).1) 0 0 0, some (ir.getSlotRaw pc).2)) := by
  unfold decodeColdIrSlot PackedIrProg.getSlot
  rw [ite_eq_right (Nat.not_le.mpr h)]
  generalize ir.getSlotRaw pc = r at ht ⊢
  obtain ⟨lo, hi⟩ := r
  dsimp only at ht ⊢
  unfold IrOpView.decodeSlot
  simp only [ht]
  rfl

/-- `ir.getSlotRaw` in two halves, with the offset on machine words. -/
@[inline] private def slotLo (ir : PackedIrProg) (pc : Nat) : UInt64 :=
  if pc < 0x100000000 then
    let o := 16 * pc.toUInt64
    if o + 16 ≤ ir.slots.size.toUInt64 then Trjitt.FastByteSlab.baReadU64LE ir.slots o.toNat else 0
  else 0

@[inline] private def slotHi (ir : PackedIrProg) (pc : Nat) : UInt64 :=
  if pc < 0x100000000 then
    let o := 16 * pc.toUInt64
    if o + 16 ≤ ir.slots.size.toUInt64 then Trjitt.FastByteSlab.baReadU64LE ir.slots (o + 8).toNat else 0
  else 0

private theorem slot_halves (ir : PackedIrProg) (hs : ir.slots.size < 2 ^ 36) (pc : Nat) :
    slotLo ir pc = (ir.getSlotRaw pc).1 ∧ slotHi ir pc = (ir.getSlotRaw pc).2 := by
  rw [PackedIrProg.getSlotRaw_eq_fast]
  unfold slotLo slotHi PackedIrProg.getSlotRawFast
  dsimp only
  by_cases h : pc < 0x100000000
  · have e0 : pc.toUInt64.toNat = pc := Nat.mod_eq_of_lt (by omega)
    have e1 : (16 * pc.toUInt64).toNat = 16 * pc := by
      rw [UInt64.toNat_mul, e0]; exact Nat.mod_eq_of_lt (by show 16 * pc < _; omega)
    have e2 : (16 * pc.toUInt64 + 16).toNat = 16 * pc + 16 := by
      rw [UInt64.toNat_add, e1]; exact Nat.mod_eq_of_lt (by show 16 * pc + 16 < _; omega)
    have e3 : (16 * pc.toUInt64 + 8).toNat = 16 * pc + 8 := by
      rw [UInt64.toNat_add, e1]; exact Nat.mod_eq_of_lt (by show 16 * pc + 8 < _; omega)
    have e4 : ir.slots.size.toUInt64.toNat = ir.slots.size := Nat.mod_eq_of_lt (by omega)
    have e5 : (16 * pc.toUInt64 + 16 ≤ ir.slots.size.toUInt64) ↔ 16 * pc + 16 ≤ ir.slots.size := by
      rw [UInt64.le_iff_toNat_le, e2, e4]
    rw [ite_eq_left h, ite_eq_left h, e1, e3]
    by_cases h' : 16 * pc + 16 ≤ ir.slots.size
    · rw [ite_eq_left h', ite_eq_left (e5.mpr h'), ite_eq_left (e5.mpr h')]; exact ⟨rfl, rfl⟩
    · rw [ite_eq_right h', ite_eq_right (fun x => h' (e5.mp x)), ite_eq_right (fun x => h' (e5.mp x))]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (show ¬ 16 * pc + 16 ≤ ir.slots.size by omega)]; exact ⟨rfl, rfl⟩

/-- `appendRun` with the pool's four parts as arguments, so that a dictionary hit only appends
    its reference. -/
private def appendRunLoop (ir : PackedIrProg) (endPc maxCu : Nat) :
    Nat → Nat → Nat → ByteArray → ByteArray → ByteArray → ByteArray → ColdPool × Bool
  | 0, _, _, words, refs, index, wide => (⟨words, refs, index, wide⟩, false)
  | fuel + 1, pc, count, words, refs, index, wide =>
    if pc ≥ endPc then
      if pc == endPc && maxCu == 0 then (⟨words, pushIndex refs 0, index, wide⟩, true)
      else (⟨words, refs, index, wide⟩, false)
    else
      let w := if pc < ir.numSlots then rawColdWord ir.version (slotLo ir pc) (slotHi ir pc) else 0
      if w != 0 then
        if maxCu != 0 && pc + 1 == endPc then
          if count + 1 == maxCu && (ir.getSlot pc).maxCu == 1 then
            (⟨words, pushIndex refs 0, index, wide⟩, true)
          else (⟨words, refs, index, wide⟩, false)
        else
          let i := lookupWord words index w
          if i != 0 then appendRunLoop ir endPc maxCu fuel (pc + 1) (count + 1) words (pushIndex refs i) index wide
          else
            let off := (words.size / 8).toUInt32
            let words := pushU64LE words w
            appendRunLoop ir endPc maxCu fuel (pc + 1) (count + 1) words (pushIndex refs off)
              (enter words index false off) wide
      else if pc < ir.numSlots && IrOpView.byte0 (slotLo ir pc) == 6 && !(maxCu != 0 && pc + 2 == endPc) then
        let w := packColdWord coldOpcLddw (IrOpView.byte2 (slotLo ir pc)) 0 0 0
        let v := slotHi ir pc
        let i := lookupPair words wide w v
        if i != 0 then appendRunLoop ir endPc maxCu fuel (pc + 2) (count + 1) words (pushIndex refs i) index wide
        else
          let off := (words.size / 8).toUInt32
          let words := pushU64LE (pushU64LE words w) v
          appendRunLoop ir endPc maxCu fuel (pc + 2) (count + 1) words (pushIndex refs off) index
            (enter words wide true off)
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
              let i := lookupWord words index w
              if i != 0 then appendRunLoop ir endPc maxCu fuel next (count + 1) words (pushIndex refs i) index wide
              else
                let off := (words.size / 8).toUInt32
                let words := pushU64LE words w
                appendRunLoop ir endPc maxCu fuel next (count + 1) words (pushIndex refs off)
                  (enter words index false off) wide
            | some (w, some v) =>
              let i := lookupPair words wide w v
              if i != 0 then appendRunLoop ir endPc maxCu fuel next (count + 1) words (pushIndex refs i) index wide
              else
                let off := (words.size / 8).toUInt32
                let words := pushU64LE (pushU64LE words w) v
                appendRunLoop ir endPc maxCu fuel next (count + 1) words (pushIndex refs off) index
                  (enter words wide true off)

/-- No program is this large. The loop above reads slots on machine words and needs a bound. -/
private def appendRunSlow (pool : ColdPool) (ir : PackedIrProg) (startPc endPc maxCu : Nat) : ColdPool × Bool :=
  appendRun.go ir endPc maxCu pool startPc 0 (endPc - startPc + 1)

private def appendRunFast (pool : ColdPool) (ir : PackedIrProg) (startPc endPc maxCu : Nat) :
    ColdPool × Bool :=
  if ir.slots.size < 0x1000000000 then
    match pool with
    | ⟨words, refs, index, wide⟩ =>
      appendRunLoop ir endPc maxCu (endPc - startPc + 1) startPc 0 words refs index wide
  else appendRunSlow pool ir startPc endPc maxCu

private theorem appendRun_go_eq (ir : PackedIrProg) (hs : ir.slots.size < 2 ^ 36) (endPc maxCu : Nat) :
    ∀ (fuel pc count : Nat) (p : ColdPool), appendRun.go ir endPc maxCu p pc count fuel =
      appendRunLoop ir endPc maxCu fuel pc count p.words p.refs p.index p.wide
  | 0, _, _, _ => rfl
  | fuel + 1, pc, count, ⟨words, refs, index, wide⟩ => by
    rw [appendRun.go, appendRunLoop]
    split
    · rfl
    · dsimp only
      rw [(slot_halves ir hs pc).1, (slot_halves ir hs pc).2]
      by_cases hw : ((if pc < ir.numSlots then rawColdWord ir.version (ir.getSlotRaw pc).1 (ir.getSlotRaw pc).2 else 0) != 0) = true
      · rw [ite_eq_left hw]
        by_cases hn : pc < ir.numSlots
        · rw [ite_eq_left hn] at hw ⊢
          simp only [inline, rawColdWord_spec ir pc hn hw]
          generalize rawColdWord ir.version (ir.getSlotRaw pc).1 (ir.getSlotRaw pc).2 = w
          split
          · rfl
          · by_cases hi : (lookupWord words index w != 0) = true <;> simp only [intern, hi, ↓reduceIte] <;>
              exact appendRun_go_eq ir hs endPc maxCu fuel _ _ _
        · rw [ite_eq_right hn] at hw
          exact absurd hw (by decide)
      rw [ite_eq_right hw]
      by_cases hl : (pc < ir.numSlots && IrOpView.byte0 (ir.getSlotRaw pc).1 == 6 && !(maxCu != 0 && pc + 2 == endPc)) = true
      · rw [ite_eq_left hl]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hl
        obtain ⟨⟨hn, ht⟩, hc⟩ := hl
        simp only [inline, lddw_spec ir pc hn ht, hc, Bool.false_eq_true, ↓reduceIte]
        generalize packColdWord coldOpcLddw (IrOpView.byte2 (ir.getSlotRaw pc).1) 0 0 0 = w
        generalize (ir.getSlotRaw pc).2 = v
        by_cases hi : (lookupPair words wide w v != 0) = true <;> simp only [intern, hi, ↓reduceIte] <;>
          exact appendRun_go_eq ir hs endPc maxCu fuel _ _ _
      rw [ite_eq_right hl]
      simp only [inline]
      cases decodeColdIrSlot ir pc false with
      | error => rfl
      | ok r =>
        obtain ⟨stride, pair⟩ := r
        dsimp only
        split
        · rfl
        · rcases pair with _ | ⟨w, _ | v⟩
          · rfl
          · by_cases hi : (lookupWord words index w != 0) = true <;> simp only [intern, hi, ↓reduceIte] <;>
              exact appendRun_go_eq ir hs endPc maxCu fuel _ _ _
          · by_cases hi : (lookupPair words wide w v != 0) = true <;> simp only [intern, hi, ↓reduceIte] <;>
              exact appendRun_go_eq ir hs endPc maxCu fuel _ _ _

@[csimp] private theorem appendRun_eq_fast : appendRun = appendRunFast := by
  funext pool ir startPc endPc maxCu
  unfold appendRunFast
  split
  · rename_i h
    exact appendRun_go_eq ir h endPc maxCu _ _ _ pool
  · rfl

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
  let mask := (2 ^ Nat.log2 (ir.numSlots / 4 + 1)).toUInt64 - 1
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
          let pos := (hashWord raw &&& mask).toNat * 12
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
    (zeroByteArray (12 * (mask.toNat + 1)))
  (p', empty, offs)

/-- The word of a mid-block instruction straight from its eight bytes, or 0 for what `decodeAtWithMode` and `encodeColdMidInsn` have to
    look at (calls, `lddw`, 32-bit operations, and v2, which moves the opcodes of loads and stores). -/
private def rawMidWord (ver : Version) (raw : UInt64) : UInt64 :=
  if ver.moveMemClasses then 0
  else
    let lo := raw.toUInt32
    let regs := (lo >>> 8).toUInt8
    let dst := regs &&& 15
    let src := (regs >>> 4) &&& 15
    let off := Int16.ofUInt16 (lo >>> 16).toUInt16
    let imm := (raw >>> 32).toUInt32
    match lo.toUInt8 with
    | 0x71 => packColdWord (coldOpcLdx1 ||| coldFlagReg) dst src off 0
    | 0x69 => packColdWord (coldOpcLdx2 ||| coldFlagReg) dst src off 0
    | 0x61 => packColdWord (coldOpcLdx4 ||| coldFlagReg) dst src off 0
    | 0x79 => packColdWord (coldOpcLdx8 ||| coldFlagReg) dst src off 0
    | 0x73 => packColdWord (coldOpcSt1 ||| coldFlagReg) dst src off 0
    | 0x6b => packColdWord (coldOpcSt2 ||| coldFlagReg) dst src off 0
    | 0x63 => packColdWord (coldOpcSt4 ||| coldFlagReg) dst src off 0
    | 0x7b => packColdWord (coldOpcSt8 ||| coldFlagReg) dst src off 0
    | 0x72 => packColdWord coldOpcSt1 dst 0 off imm
    | 0x6a => packColdWord coldOpcSt2 dst 0 off imm
    | 0x62 => packColdWord coldOpcSt4 dst 0 off imm
    | 0x7a => packColdWord coldOpcSt8 dst 0 off imm
    | 0x07 => packColdWord coldOpcAdd64 dst 0 0 imm
    | 0x0f => packColdWord (coldOpcAdd64 ||| coldFlagReg) dst src 0 0
    | 0x17 => packColdWord coldOpcSub64 dst 0 0 imm
    | 0x1f => packColdWord (coldOpcSub64 ||| coldFlagReg) dst src 0 0
    | 0x27 => packColdWord coldOpcMul64 dst 0 0 imm
    | 0x2f => packColdWord (coldOpcMul64 ||| coldFlagReg) dst src 0 0
    | 0x47 => packColdWord coldOpcOr64 dst 0 0 imm
    | 0x4f => packColdWord (coldOpcOr64 ||| coldFlagReg) dst src 0 0
    | 0x57 => packColdWord coldOpcAnd64 dst 0 0 imm
    | 0x5f => packColdWord (coldOpcAnd64 ||| coldFlagReg) dst src 0 0
    | 0x67 => packColdWord coldOpcLsh64 dst 0 0 imm
    | 0x6f => packColdWord (coldOpcLsh64 ||| coldFlagReg) dst src 0 0
    | 0x77 => packColdWord coldOpcRsh64 dst 0 0 imm
    | 0x7f => packColdWord (coldOpcRsh64 ||| coldFlagReg) dst src 0 0
    | 0xa7 => packColdWord coldOpcXor64 dst 0 0 imm
    | 0xaf => packColdWord (coldOpcXor64 ||| coldFlagReg) dst src 0 0
    | 0xb7 => packColdWord coldOpcMov64 dst 0 0 imm
    | 0xbf => packColdWord (coldOpcMov64 ||| coldFlagReg) dst src 0 0
    | 0xc7 => packColdWord coldOpcArsh64 dst 0 0 imm
    | 0xcf => packColdWord (coldOpcArsh64 ||| coldFlagReg) dst src 0 0
    | 0x15 => packColdWord coldOpcJcc64 dst (coldJmpCondCode .eq) off imm
    | 0x1d => packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode .eq).toUInt32
    | 0x25 => packColdWord coldOpcJcc64 dst (coldJmpCondCode .gt) off imm
    | 0x2d => packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode .gt).toUInt32
    | 0x35 => packColdWord coldOpcJcc64 dst (coldJmpCondCode .ge) off imm
    | 0x3d => packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode .ge).toUInt32
    | 0x45 => packColdWord coldOpcJcc64 dst (coldJmpCondCode .set) off imm
    | 0x4d => packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode .set).toUInt32
    | 0x55 => packColdWord coldOpcJcc64 dst (coldJmpCondCode .ne) off imm
    | 0x5d => packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode .ne).toUInt32
    | 0x65 => packColdWord coldOpcJcc64 dst (coldJmpCondCode .sgt) off imm
    | 0x6d => packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode .sgt).toUInt32
    | 0x75 => packColdWord coldOpcJcc64 dst (coldJmpCondCode .sge) off imm
    | 0x7d => packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode .sge).toUInt32
    | 0xa5 => packColdWord coldOpcJcc64 dst (coldJmpCondCode .lt) off imm
    | 0xad => packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode .lt).toUInt32
    | 0xb5 => packColdWord coldOpcJcc64 dst (coldJmpCondCode .le) off imm
    | 0xbd => packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode .le).toUInt32
    | 0xc5 => packColdWord coldOpcJcc64 dst (coldJmpCondCode .slt) off imm
    | 0xcd => packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode .slt).toUInt32
    | 0xd5 => packColdWord coldOpcJcc64 dst (coldJmpCondCode .sle) off imm
    | 0xdd => packColdWord (coldOpcJcc64 ||| coldFlagReg) dst src off (coldJmpCondCode .sle).toUInt32
    | 0x05 => packColdWord coldOpcJa 0 0 off 0
    | 0x95 => packColdWord coldOpcExit 0 0 0 0
    | _ => 0

set_option maxHeartbeats 4000000 in
private theorem rawMidWord_spec (ver : Version) (text : ByteArray) (pc : Nat) (perm : Bool)
    (h : (rawMidWord ver (Trjitt.FastByteSlab.baReadU64LE text (pc * 8)) != 0) = true)
    (h0 : (Trjitt.FastByteSlab.baReadU64LE text (pc * 8) != 0) = true) :
    ∃ insn, decodeAtWithMode ver text pc perm = .ok insn ∧
      ∀ n e, encodeColdMidInsn ver n e insn = (rawMidWord ver (Trjitt.FastByteSlab.baReadU64LE text (pc * 8)), none) := by
  have hs : pc * 8 + 8 ≤ text.size := Decidable.byContradiction fun hs => by
    rw [show Trjitt.FastByteSlab.baReadU64LE text (pc * 8) = 0 by unfold Trjitt.FastByteSlab.baReadU64LE; rw [ite_eq_right hs]] at h0
    exact absurd h0 (by decide)
  have hr : readRawWord text pc = readRawWordFast text pc := by rw [readRawWord_eq_fast]
  unfold readRawWordFast at hr
  dsimp only at hr
  rw [ite_eq_left hs] at hr
  unfold decodeAtWithMode
  rw [hr]
  unfold rawMidWord at h ⊢
  dsimp only at h ⊢
  generalize Trjitt.FastByteSlab.baReadU64LE text (pc * 8) = raw at h ⊢
  generalize ((raw.toUInt32 >>> 8).toUInt8 >>> 4) &&& 15 = src at h ⊢
  generalize (raw.toUInt32 >>> 8).toUInt8 &&& 15 = dst at h ⊢
  generalize Int16.ofUInt16 (raw.toUInt32 >>> 16).toUInt16 = off at h ⊢
  generalize (raw >>> 32).toUInt32 = imm at h ⊢
  generalize raw.toUInt32.toUInt8 = opc at h ⊢
  cases ver
  case v2 => exact absurd h (by simp [Version.moveMemClasses])
  all_goals
    simp only [Version.moveMemClasses, Bool.false_eq_true, ↓reduceIte] at h ⊢
    split at h
    all_goals first
      | exact absurd h (by decide)
      | exact ⟨_, rfl, fun _ _ => rfl⟩

#trjitt_verify_axioms rawMidWord_spec

/-- The word of a call straight from its eight bytes, or 0. -/
@[inline] private def rawCallWord (numInsns numSlots : Nat) (isEmpty : Nat → Bool) (pc : Nat) (raw : UInt64) : UInt64 :=
  let src := ((raw.toUInt32 >>> 8).toUInt8 >>> 4) &&& 15
  let imm := (raw >>> 32).toUInt32
  if src == 1 then
    let tgt : Int := (pc : Int) + 1 + (Int32.ofUInt32 imm).toInt
    if tgt < 0 || tgt ≥ numInsns then 0
    else
      let t := tgt.toNat
      if t ≥ numSlots || isEmpty t then packColdWord coldOpcEmpty 0 0 0 0 else packColdWord coldOpcCallImm 0 0 0 t.toUInt32
  else if src == 0 then packColdWord coldOpcCallSys 0 0 0 imm
  else 0

private theorem raw_fields {text : ByteArray} {pc : Nat} (hs : pc * 8 + 8 ≤ text.size) :
    let w := Trjitt.FastByteSlab.baReadU64LE text (pc * 8)
    readRawWord text pc = some ⟨w.toUInt8, (w.toUInt32 >>> 8).toUInt8 &&& 15, ((w.toUInt32 >>> 8).toUInt8 >>> 4) &&& 15,
      Int16.ofUInt16 (w.toUInt32 >>> 16).toUInt16, (w >>> 32).toUInt32⟩ := by
  dsimp only
  have hr : readRawWord text pc = readRawWordFast text pc := by rw [readRawWord_eq_fast]
  unfold readRawWordFast at hr
  dsimp only at hr
  rw [ite_eq_left hs] at hr
  rw [hr, show (Trjitt.FastByteSlab.baReadU64LE text (pc * 8)).toUInt32.toUInt8 = (Trjitt.FastByteSlab.baReadU64LE text (pc * 8)).toUInt8 from by
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, UInt64.toNat_toUInt32, UInt64.toNat_toUInt8]
    omega]

private theorem read_bound {text : ByteArray} {pc : Nat} (h0 : (Trjitt.FastByteSlab.baReadU64LE text (pc * 8)).toUInt8 ≠ 0) :
    pc * 8 + 8 ≤ text.size := Decidable.byContradiction fun hs => by
  rw [show Trjitt.FastByteSlab.baReadU64LE text (pc * 8) = 0 by unfold Trjitt.FastByteSlab.baReadU64LE; rw [ite_eq_right hs]] at h0
  exact h0 rfl

private theorem rawCallWord_spec (ver : Version) (text : ByteArray) (pc n : Nat) (perm : Bool) (e : Nat → Bool)
    (ho : (Trjitt.FastByteSlab.baReadU64LE text (pc * 8)).toUInt8 = 0x85)
    (h : (rawCallWord (text.size / 8) n e pc (Trjitt.FastByteSlab.baReadU64LE text (pc * 8)) != 0) = true) :
    ∃ insn, decodeAtWithMode ver text pc perm = .ok insn ∧
      encodeColdMidInsn ver n e insn = (rawCallWord (text.size / 8) n e pc (Trjitt.FastByteSlab.baReadU64LE text (pc * 8)), none) := by
  have hr := raw_fields (read_bound (by rw [ho]; decide))
  dsimp only at hr
  rw [ho] at hr
  unfold decodeAtWithMode
  rw [hr]
  unfold rawCallWord at h ⊢
  dsimp only at h ⊢
  generalize Trjitt.FastByteSlab.baReadU64LE text (pc * 8) = raw at h ⊢
  generalize ((raw.toUInt32 >>> 8).toUInt8 >>> 4) &&& 15 = src at h ⊢
  generalize (raw >>> 32).toUInt32 = imm at h ⊢
  by_cases h1 : (src == 1) = true
  · rw [ite_eq_left h1] at h
    by_cases ht : (decide ((pc : Int) + 1 + (Int32.ofUInt32 imm).toInt < 0) || decide ((pc : Int) + 1 + (Int32.ofUInt32 imm).toInt ≥ ((text.size / 8 : Nat) : Int))) = true
    · rw [ite_eq_left ht] at h; exact absurd h (by decide)
    · refine ⟨.callImm ((pc : Int) + 1 + (Int32.ofUInt32 imm).toInt).toNat, ?_, ?_⟩
      · cases ver <;> simp only [Version.staticSyscalls, h1, ht, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
      · simp only [h1, ht, Bool.false_eq_true, ↓reduceIte, encodeColdMidInsn, encodeColdInsn]
        split <;> rfl
  · rw [ite_eq_right h1] at h
    by_cases h0 : (src == 0) = true
    · refine ⟨.callSyscall imm, ?_, ?_⟩
      · cases ver <;> simp only [Version.staticSyscalls, h1, h0, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
      · simp only [h1, h0, Bool.false_eq_true, ↓reduceIte, encodeColdMidInsn, encodeColdInsn]
    · rw [ite_eq_right h0] at h; exact absurd h (by decide)

private theorem rawLddw_spec (ver : Version) (text : ByteArray) (pc : Nat) (perm : Bool) (hv : ver.disableLddw = false)
    (ho : (Trjitt.FastByteSlab.baReadU64LE text (pc * 8)).toUInt8 = 0x18) (hs : pc * 8 + 16 ≤ text.size)
    (h2 : (Trjitt.FastByteSlab.baReadU64LE text ((pc + 1) * 8)).toUInt8 = 0) :
    decodeAtWithMode ver text pc perm = .ok (.lddw (((Trjitt.FastByteSlab.baReadU64LE text (pc * 8)).toUInt32 >>> 8).toUInt8 &&& 15)
      ((Trjitt.FastByteSlab.baReadU64LE text (pc * 8) >>> 32).toUInt32.toUInt64 |||
        ((Trjitt.FastByteSlab.baReadU64LE text ((pc + 1) * 8) >>> 32).toUInt32.toUInt64 <<< 32))) := by
  have hr := raw_fields (text := text) (pc := pc) (by omega)
  have hr2 := raw_fields (text := text) (pc := pc + 1) (by omega)
  dsimp only at hr hr2
  rw [ho] at hr
  rw [h2] at hr2
  unfold decodeAtWithMode
  rw [hr]
  simp only [hv, hr2, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, ne_eq, not_true_eq_false]

#trjitt_verify_axioms rawCallWord_spec
#trjitt_verify_axioms rawLddw_spec

/-- The raw word of a slot, with the offset on machine words. -/
@[inline] private def textAt (b : ByteArray) (pc : Nat) : UInt64 :=
  if pc < 0x100000000 then Trjitt.FastByteSlab.baReadU64LE b (8 * pc.toUInt64).toNat else Trjitt.FastByteSlab.baReadU64LE b (pc * 8)

private theorem textAt_eq (b : ByteArray) (pc : Nat) : textAt b pc = Trjitt.FastByteSlab.baReadU64LE b (pc * 8) := by
  unfold textAt
  split
  · have e0 : pc.toUInt64.toNat = pc := Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_mul, e0, show (8 : UInt64).toNat * pc % 2 ^ 64 = pc * 8 from by
      rw [Nat.mul_comm pc 8]; exact Nat.mod_eq_of_lt (by show 8 * pc < _; omega)]
  · rfl

private theorem memo_off (h mask : UInt64) :
    ((hashWord h &&& mask) * 12).toNat = (hashWord h &&& mask).toNat * 12 ∧
      ((hashWord h &&& mask) * 12 + 8).toNat = (hashWord h &&& mask).toNat * 12 + 8 := by
  have h1 : (hashWord h &&& mask).toNat < 2 ^ 32 := by
    rw [UInt64.toNat_and]
    refine Nat.lt_of_le_of_lt Nat.and_le_left ?_
    unfold hashWord
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have := (((h ^^^ (h >>> 32)) * 0x9e3779b97f4a7c15)).toNat_lt
    show _ / 2 ^ 32 < _
    omega
  have h2 : ((hashWord h &&& mask) * 12).toNat = (hashWord h &&& mask).toNat * 12 := by
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by show _ * 12 < _; omega)
  exact ⟨h2, by rw [UInt64.toNat_add, h2]; exact Nat.mod_eq_of_lt (by show _ * 12 + 8 < _; omega)⟩

/-- One indirect entry, shared by the natural and machine-word walks.
    The continuation carries the pool and both arrays without a tuple per PC. -/
@[inline] private def midStep (ir : PackedIrProg) (empty : UInt32) (isEmpty : Nat → Bool)
    (mask : UInt64) (pc : Nat) (raw : UInt64) (p : ColdPool) (offs : Array UInt32) (memo : ByteArray)
    (next : ColdPool → Array UInt32 → ByteArray → ColdPool × Array UInt32) : ColdPool × Array UInt32 :=
  let cacheable := raw != 0 && raw.toUInt8 != 0x18 && raw.toUInt8 != 0x85
  let pos := (hashWord raw &&& mask) * 12
  if cacheable && Trjitt.FastByteSlab.baReadU64LE memo pos.toNat == raw then
    let i := Trjitt.FastByteSlab.baReadU32LE memo (pos + 8).toNat
    next p (offs.push i) memo
  else
    let w := if cacheable then rawMidWord ir.version raw
      else if raw.toUInt8 == 0x85 then rawCallWord (ir.rawText.size / 8) ir.numSlots isEmpty pc raw else 0
    if w != 0 then
      let (p, i) := p.intern w none
      let memo := if cacheable then
          let m := Trjitt.FastByteSlab.baWriteU64LE memo pos.toNat raw
          Trjitt.FastByteSlab.baWriteU32LE m (pos + 8).toNat i
        else memo
      next p (offs.push i) memo
    else if raw.toUInt8 == 0x18 && !ir.version.disableLddw && pc * 8 + 16 ≤ ir.rawText.size && (textAt ir.rawText (pc + 1)).toUInt8 == 0 then
      let (p, i) := p.intern (packColdWord coldOpcLddw ((raw.toUInt32 >>> 8).toUInt8 &&& 15) 0 0 0)
        (some ((raw >>> 32).toUInt32.toUInt64 ||| ((textAt ir.rawText (pc + 1) >>> 32).toUInt32.toUInt64 <<< 32)))
      next p (offs.push i) memo
    else
    match decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
    | .error _ => next p (offs.push empty) memo
    | .ok insn =>
      let (w, lit) := inline (encodeColdMidInsn ir.version ir.numSlots isEmpty insn)
      let (p, i) := p.intern w lit
      let memo := if cacheable then
          let m := Trjitt.FastByteSlab.baWriteU64LE memo pos.toNat raw
          Trjitt.FastByteSlab.baWriteU32LE m (pos + 8).toNat i
        else memo
      next p (offs.push i) memo

/-- For a table that fits in a word, the distance to the end is already the
    fuel. Fetch text only for a middle entry. The byte offset fits in 35 bits. -/
@[specialize] private def midCursor (ir : PackedIrProg) (stop : UInt32) (mid : Nat → Bool)
    (empty : UInt32) (isEmpty : Nat → Bool) (mask : UInt64)
    (pc : UInt32) (p : ColdPool) (offs : Array UInt32) (memo : ByteArray) : ColdPool × Array UInt32 :=
  if h : pc < stop then
    if mid pc.toNat then
      let raw := Trjitt.FastByteSlab.baReadU64LE ir.rawText (8 * pc.toUInt64).toNat
      midStep ir empty isEmpty mask pc.toNat raw p offs memo
        (fun q os m => midCursor ir stop mid empty isEmpty mask (pc + 1) q os m)
    else midCursor ir stop mid empty isEmpty mask (pc + 1) p (offs.push empty) memo
  else (p, offs)
termination_by stop.toNat - pc.toNat
decreasing_by
  all_goals
    have hp := UInt32.lt_iff_toNat_lt.mp h
    have hs := stop.toNat_lt
    rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]
    omega

/-- `addMidEntriesBy` with `rawMidWord` in front of the decoder. -/
@[inline] private def addMidEntriesByFast (pool : ColdPool) (ir : PackedIrProg) (count : Nat) (mid : Nat → Bool) :
    ColdPool × UInt32 × Array UInt32 :=
  let (p, empty) := pool.intern (packColdWord coldOpcEmpty 0 0 0 0) none
  let isEmpty (pc : Nat) := pc < ir.numSlots && ir.getSlot pc == .empty
  let mask := (2 ^ Nat.log2 (ir.numSlots / 4 + 1)).toUInt64 - 1
  let rec @[specialize] go (pc fuel : Nat) (p : ColdPool) (offs : Array UInt32) (memo : ByteArray) :
      ColdPool × Array UInt32 :=
    match fuel with
    | 0 => (p, offs)
    | fuel' + 1 =>
      if pc ≥ count then (p, offs)
      else
        if mid pc then
          midStep ir empty isEmpty mask pc (textAt ir.rawText pc) p offs memo
            (fun q os m => go (pc + 1) fuel' q os m)
        else go (pc + 1) fuel' p (offs.push empty) memo
  let start := Array.emptyWithCapacity count
  let memo := zeroByteArray (12 * (mask.toNat + 1))
  let (p', offs) := if count < 2 ^ 32 then
      midCursor ir count.toUInt32 mid empty isEmpty mask 0 p start memo
    else go 0 count p start memo
  (p', empty, offs)

private theorem addMid_go_eq (ir : PackedIrProg) (count : Nat) (mid : Nat → Bool) (empty : UInt32) (isEmpty : Nat → Bool) (mask : UInt64) :
    ∀ (fuel pc : Nat) (p : ColdPool) (offs : Array UInt32) (memo : ByteArray),
      addMidEntriesBy.go ir count mid empty isEmpty mask pc fuel p offs memo =
        addMidEntriesByFast.go ir count mid empty isEmpty mask pc fuel p offs memo := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro pc p offs memo
    rw [addMidEntriesBy.go, addMidEntriesByFast.go]
    dsimp only
    simp only [midStep, textAt_eq, (memo_off _ _).1, (memo_off _ _).2]
    split
    · rfl
    split
    rotate_left
    · exact ih _ _ _ _
    split
    · exact ih _ _ _ _
    generalize hc : (Trjitt.FastByteSlab.baReadU64LE ir.rawText (pc * 8) != 0 &&
      (Trjitt.FastByteSlab.baReadU64LE ir.rawText (pc * 8)).toUInt8 != 0x18 &&
      (Trjitt.FastByteSlab.baReadU64LE ir.rawText (pc * 8)).toUInt8 != 0x85) = c
    by_cases hw : ((if c = true then rawMidWord ir.version (Trjitt.FastByteSlab.baReadU64LE ir.rawText (pc * 8))
        else if (Trjitt.FastByteSlab.baReadU64LE ir.rawText (pc * 8)).toUInt8 == 0x85 then
          rawCallWord (ir.rawText.size / 8) ir.numSlots isEmpty pc (Trjitt.FastByteSlab.baReadU64LE ir.rawText (pc * 8)) else 0) != 0) = true
    · rw [ite_eq_left hw]
      cases c with
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hw ⊢
        by_cases ho : ((Trjitt.FastByteSlab.baReadU64LE ir.rawText (pc * 8)).toUInt8 == 0x85) = true
        · rw [ite_eq_left ho] at hw ⊢
          obtain ⟨insn, h1, h2⟩ := rawCallWord_spec ir.version ir.rawText pc ir.numSlots ir.version.staticSyscalls isEmpty (beq_iff_eq.mp ho) hw
          rw [h1]
          simp only [inline, h2, Bool.false_eq_true, ↓reduceIte]
          exact ih _ _ _ _
        · rw [ite_eq_right ho] at hw; exact absurd hw (by decide)
      | true =>
        rw [ite_eq_left rfl] at hw ⊢
        simp only [Bool.and_eq_true] at hc
        obtain ⟨insn, h1, h2⟩ := rawMidWord_spec ir.version ir.rawText pc ir.version.staticSyscalls hw hc.1.1
        rw [h1]
        simp only [inline, h2, ↓reduceIte]
        exact ih _ _ _ _
    rw [ite_eq_right hw]
    by_cases hl : ((Trjitt.FastByteSlab.baReadU64LE ir.rawText (pc * 8)).toUInt8 == 0x18 && !ir.version.disableLddw &&
        decide (pc * 8 + 16 ≤ ir.rawText.size) && (Trjitt.FastByteSlab.baReadU64LE ir.rawText ((pc + 1) * 8)).toUInt8 == 0) = true
    · rw [ite_eq_left hl]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hl
      obtain ⟨⟨⟨ho, hv⟩, hz⟩, h2⟩ := hl
      have hc' : c = false := by rw [← hc, ho]; simp
      subst hc'
      rw [rawLddw_spec ir.version ir.rawText pc ir.version.staticSyscalls hv ho hz h2]
      simp only [inline, encodeColdMidInsn, encodeColdInsn, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ _ _
    · rw [ite_eq_right hl]
      cases decodeAtWithMode ir.version ir.rawText pc ir.version.staticSyscalls with
      | error => exact ih _ _ _ _
      | ok insn => exact ih _ _ _ _

private theorem midCursor_eq (ir : PackedIrProg) (stop : UInt32) (mid : Nat → Bool)
    (empty : UInt32) (isEmpty : Nat → Bool) (mask : UInt64) :
    ∀ (fuel : Nat) (pc : UInt32) (p : ColdPool) (offs : Array UInt32) (memo : ByteArray),
      pc.toNat + fuel = stop.toNat →
      midCursor ir stop mid empty isEmpty mask pc p offs memo =
        addMidEntriesByFast.go ir stop.toNat mid empty isEmpty mask pc.toNat fuel p offs memo := by
  intro fuel
  induction fuel with
  | zero =>
    intro pc p offs memo eq
    rw [midCursor, dite_eq_right (show ¬ pc < stop from fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega), addMidEntriesByFast.go]
  | succ fuel ih =>
    intro pc p offs memo eq
    have h : pc < stop := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have hs := stop.toNat_lt
    have next : (pc + 1).toNat = pc.toNat + 1 := by
      rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl]
      omega
    have step := fun q os m => ih (pc + 1) q os m (by omega)
    simp only [next] at step
    have raw : textAt ir.rawText pc.toNat =
        Trjitt.FastByteSlab.baReadU64LE ir.rawText (8 * pc.toUInt64).toNat := by
      unfold textAt
      have less : pc.toNat < 0x100000000 := pc.toNat_lt
      have wide : pc.toNat.toUInt64 = pc.toUInt64 := by
        apply UInt64.toNat_inj.mp
        rw [UInt32.toNat_toUInt64]
        exact Nat.mod_eq_of_lt (by show pc.toNat < 2 ^ 64; omega)
      rw [ite_eq_left less, wide]
    have lt : ¬ pc.toNat ≥ stop.toNat := by omega
    rw [midCursor, dite_eq_left h, addMidEntriesByFast.go, ite_eq_right lt]
    simp only [raw, step]

@[csimp] private theorem addMidEntriesBy_eq_fast : addMidEntriesBy = addMidEntriesByFast := by
  funext pool ir count mid
  unfold addMidEntriesBy addMidEntriesByFast
  dsimp only
  rw [addMid_go_eq]
  split
  · rename_i h
    have e : count.toUInt32.toNat = count := Nat.mod_eq_of_lt h
    have start : (0 : UInt32).toNat + count = count.toUInt32.toNat := by rw [e, UInt32.toNat_zero, Nat.zero_add]
    rw [midCursor_eq _ _ _ _ _ _ count 0 _ _ _ start, e]
    rfl
  · rfl

#trjitt_verify_axioms addMidEntriesBy_eq_fast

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
