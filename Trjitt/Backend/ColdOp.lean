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
  earlier trap inside `[startPc, endPc)` — zero per-block native code duplication!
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
def encodeColdInsn (ver : Version) : Insn → Option (UInt64 × Option UInt64)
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
    | .macroOp .winLoadPair64 2 _ _ _ r1 r2 _ _ _ =>
      if !allowPair then .ok (stride, none)
      else
        match ir.getSlot (pc + 1) with
        | .fastWinLoad _ .b8 _ base origOff2 _ =>
          let o1 := origOff2.toInt - 8
          let o2 := origOff2.toInt
          let s1 := Int16.ofInt o1
          let s2 := Int16.ofInt o2
          if s1.toInt == o1 && s2.toInt == o2 then
            .ok (stride, some (packColdWord (coldOpcLdx8 ||| coldFlagReg) r1 base s1 0,
                               some (packColdWord (coldOpcLdx8 ||| coldFlagReg) r2 base s2 0)))
          else .ok (stride, none)
        | _ => .ok (stride, none)
    | .macroOp .winStorePair64 2 _ _ _ r1 r2 _ _ _ =>
      if !allowPair then .ok (stride, none)
      else
        match ir.getSlot (pc + 1) with
        | .fastWinStoreReg _ .b8 base _ origOff2 _ =>
          let o1 := origOff2.toInt - 8
          let o2 := origOff2.toInt
          let s1 := Int16.ofInt o1
          let s2 := Int16.ofInt o2
          if s1.toInt == o1 && s2.toInt == o2 then
            .ok (stride, some (packColdWord (coldOpcSt8 ||| coldFlagReg) base r1 s1 0,
                               some (packColdWord (coldOpcSt8 ||| coldFlagReg) base r2 s2 0)))
          else .ok (stride, none)
        | _ => .ok (stride, none)
    | _ => .ok (stride, none)

/-- Check whether `ir.slots` in `[startPc, endPc)` form a linear block of `blockMaxCu` 1-CU ops
    where every op strictly before the final op is straight-line (`decodeColdIrSlot` succeeds).
    Whenever `old_cu < blockMaxCu`, the final op ALWAYS sees `cu ≤ 0` and halts with `outOfCompute`,
    so the shared cold bytecode stepper is 100% exact with ZERO native block duplication! -/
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

/-! ## 4. Alignment & Size Invariants (`#trjitt_verify_axioms`-Gated) -/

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
