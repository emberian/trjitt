import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Backend.MachPlan
import Trjitt.Backend.Arm64IsaLemmas
import Trjitt.Emit.Arm64Encoder
import Trjitt.Emit.Arm64FastEncoder
import Trjitt.Emit.ConstDiv
import Trjitt.Tactics.FrameSpec

/-!
# ARMv8-A Core Direct `CodeBuf` Emitters & Closed-Form Word Measures (`Trjitt.Backend.Arm64EmitCore`)

Single-source ARMv8-A instruction emitters writing directly to `FrameSpec.CodeBuf` alongside
exact arithmetic-only closed-form word-count measures (`0` dummy-emit `List` passes, `0` mirror
functions, `0` `String` labels):

1. **Locked `TrjittNativeCtx` ABI (`0x918` = 2328 B) & Extra Encoders:**
   - `ADC`/`SBC` (`u128Add`/`u128Sub`), `CSINC`/`CSET` (`boolCset64` + branchless CU adjustment),
     `UXTB`/`SXTB`/`SXTH`, GPR `LDUR*`/`STUR*` (`b1/b2/b4/b8`), and `ADR`.
2. **Optimal Immediate Materialization (`emitMovImm64ToBuf`):**
   - 1-word `MOVN` for negative 16-bit constants (e.g. `-1`), 2-word `MOVN + MOVK` for negative
     32-bit constants, 1-word shifted `MOVZ` for single-lane constants (`0x1_0000_0000..0x4_0000_0000`),
     and 1..4-word `MOVZ + MOVK` general path.
3. **1-Instruction Zero-Check `xFrameTop` (`x20`) & Dual-Window (`xWin0`/`xWin1`) Lowering:**
   - `fastFrame*`: 1-word `LDUR`/`STUR` for `[-256, -1]`, 2-word `SUB + LDR/STR` for `[-4096, -257]`.
   - `WindowGuardPlan`: `writable = false` checks `*_ptr/*_len` AND `.rodata` (`+0x68/+0x70`) with
     `<=` span bounds (`span == 4096` succeeds in 1 `SUBS #1, LSL #12`!); `writable = true` checks
     `*_wptr/*_wlen` (`+0xC8..+0xF0`).
4. **Native Lowering of All 19 `MacroKind`s** with exact closed-form `*_size` theorems gated by
   `#trjitt_verify_axioms`.
-/

namespace Trjitt.Backend.Arm64Emit

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Backend.Arm64IsaLemmas
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.ConstDiv
open Trjitt.Tactics.FrameSpec

/-! ## 1. Locked `TrjittNativeCtx` ABI Constants (`sizeof = 0x918 = 2328 B`) & Fault Kinds -/

abbrev ctxOffRegs            : Nat := 0x00
abbrev ctxOffCu              : Nat := 0x58
abbrev ctxOffExitCode        : Nat := 0x60
abbrev ctxOffSyscallId       : Nat := 0x64
abbrev ctxOffRodataPtr       : Nat := 0x68
abbrev ctxOffRodataLen       : Nat := 0x70
abbrev ctxOffStackPtr        : Nat := 0x78
abbrev ctxOffStackLen        : Nat := 0x80
abbrev ctxOffHeapPtr         : Nat := 0x88
abbrev ctxOffHeapLen         : Nat := 0x90
abbrev ctxOffInputPtr        : Nat := 0x98
abbrev ctxOffInputLen        : Nat := 0xA0
abbrev ctxOffRodataVaddr     : Nat := 0xA8
abbrev ctxOffSyscallTramp    : Nat := 0xB0
abbrev ctxOffUserData        : Nat := 0xB8
abbrev ctxOffHaltPc          : Nat := 0xC0
abbrev ctxOffStackWptr       : Nat := 0xC8
abbrev ctxOffStackWlen       : Nat := 0xD0
abbrev ctxOffHeapWptr        : Nat := 0xD8
abbrev ctxOffHeapWlen        : Nat := 0xE0
abbrev ctxOffInputWptr       : Nat := 0xE8
abbrev ctxOffInputWlen       : Nat := 0xF0
abbrev ctxOffFaultVaddr      : Nat := 0xF8
abbrev ctxOffFaultLen        : Nat := 0x100
abbrev ctxOffFaultKind       : Nat := 0x104
abbrev ctxOffExtRegionsPtr   : Nat := 0x108
abbrev ctxOffExtRegionsCount : Nat := 0x110
abbrev ctxTotalSize          : Nat := 0x918

abbrev faultKindNone         : UInt32 := 0
abbrev faultKindLoadAv       : UInt32 := 1
abbrev faultKindStoreAv      : UInt32 := 2
abbrev faultKindStackGapAv   : UInt32 := 3
abbrev faultKindDivByZero    : UInt32 := 4
abbrev faultKindDivOverflow  : UInt32 := 5
abbrev faultKindUnsupported  : UInt32 := 6

/-- Pending ARMv8-A branch/address fixup kinds stored in `CodeBuf.fixups`. -/
abbrev fixupB26     : UInt8 := 0  -- `B imm26`
abbrev fixupBl26    : UInt8 := 1  -- `BL imm26`
abbrev fixupBcond19 : UInt8 := 2  -- `B.cond imm19` (preserves `cond` in bits `[3:0]`)
abbrev fixupCbz64   : UInt8 := 3  -- `CBZ Xt, imm19` (preserves `Rt` in bits `[4:0]`)
abbrev fixupCbnz64  : UInt8 := 4  -- `CBNZ Xt, imm19` (preserves `Rt` in bits `[4:0]`)
abbrev fixupAdr21   : UInt8 := 5  -- `ADR Xd, imm21` (preserves `Rd` in bits `[4:0]`)
abbrev fixupCbz32   : UInt8 := 6  -- `CBZ Wt, imm19` (preserves `Rt` in bits `[4:0]`)

/-- Register index for an sBPF register `r ∈ 0..10` (`x1..x11`). -/
@[inline] def gprOf (r : Reg) : BitVec 5 := sbpfGpr r.toNat

/-- Host window pointer register for `winSlot ∈ {0, 1}` (`x16 = xWin0`, `x17 = xWin1`). -/
@[inline] def winRegOf (winSlot : UInt8) : BitVec 5 :=
  if winSlot == 0 then xWin0 else xWin1

/-! ## 2. Additional ARMv8-A 32-Bit Instruction Encoders -/

/-- `NEG Xd, Xm` = `SUB Xd, XZR, Xm`. -/
@[inline] def encodeNeg64 (rd rm : BitVec 5) : BitVec 32 :=
  encodeSubReg64 rd 31#5 rm

/-- `ADC Xd, Xn, Xm` (`DPR.Add_sub_carry`, `sf=1, op=0, S=0`). -/
@[inline] def encodeAdc64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0x9a000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

def encodeAdc64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0x9a000000 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeAdc64_eq : @encodeAdc64 = @encodeAdc64W := by
  funext rd rn rm; simp only [encodeAdc64, encodeAdc64W, UInt32.toBitVec_or, fld_word, low_word]; rfl
#trjitt_verify_axioms encodeAdc64_eq

/-- `SBC Xd, Xn, Xm` (`DPR.Add_sub_carry`, `sf=1, op=1, S=0`). -/
@[inline] def encodeSbc64 (rd rn rm : BitVec 5) : BitVec 32 :=
  0xda000000#32 ||| (rm.setWidth 32 <<< 16) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

def encodeSbc64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) : BitVec 32 := UInt32.toBitVec (0xda000000 ||| fld rm 16 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeSbc64_eq : @encodeSbc64 = @encodeSbc64W := by
  funext rd rn rm; simp only [encodeSbc64, encodeSbc64W, UInt32.toBitVec_or, fld_word, low_word]; rfl
#trjitt_verify_axioms encodeSbc64_eq

/-- `CSINC Xd, Xn, Xm, cond` (`DPR.Conditional_select`, `sf=1, op=0, S=0, op2=0b01`). -/
@[inline] def encodeCsinc64 (rd rn rm : BitVec 5) (cond : BitVec 4) : BitVec 32 :=
  0x9a800400#32 ||| (rm.setWidth 32 <<< 16) ||| (cond.setWidth 32 <<< 12) |||
    (rn.setWidth 32 <<< 5) ||| rd.setWidth 32

def encodeCsinc64W (rd : BitVec 5) (rn : BitVec 5) (rm : BitVec 5) (cond : BitVec 4) : BitVec 32 := UInt32.toBitVec (0x9a800400 ||| fld rm 16 ||| fld cond 12 ||| fld rn 5 ||| low rd)
@[csimp] theorem encodeCsinc64_eq : @encodeCsinc64 = @encodeCsinc64W := by
  funext rd rn rm cond; simp only [encodeCsinc64, encodeCsinc64W, UInt32.toBitVec_or, fld_word, low_word]; rfl
#trjitt_verify_axioms encodeCsinc64_eq

/-- `CSET Xd, cond` = `CSINC Xd, XZR, XZR, invert(cond)`. -/
@[inline] def encodeCset64 (rd : BitVec 5) (cond : BitVec 4) : BitVec 32 :=
  encodeCsinc64 rd 31#5 31#5 (cond ^^^ 1#4)

/-- `UXTB Xd, Wn` (`UBFM Xd, Xn, #0, #7`). -/
@[inline] def encodeUxtb64 (rd rn : BitVec 5) : BitVec 32 :=
  encodeUbfm64 rd rn 0#6 7#6

/-- `SXTB Xd, Wn` (`SBFM Xd, Xn, #0, #7`). -/
@[inline] def encodeSxtb64 (rd rn : BitVec 5) : BitVec 32 :=
  encodeSbfm64 rd rn 0#6 7#6

/-- `SXTH Xd, Wn` (`SBFM Xd, Xn, #0, #15`). -/
@[inline] def encodeSxth64 (rd rn : BitVec 5) : BitVec 32 :=
  encodeSbfm64 rd rn 0#6 15#6

/-- `CMP Xn, #imm12 {, LSL #12}` (`SUBS XZR, Xn, #imm12`). -/
@[inline] def encodeCmpImm64 (rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1 := 0#1) : BitVec 32 :=
  encodeSubsImm64 31#5 rn imm12 sh

/-- `CMP Wn, #imm12 {, LSL #12}` (`SUBS WZR, Wn, #imm12`). -/
@[inline] def encodeCmpImm32 (rn : BitVec 5) (imm12 : BitVec 12) (sh : BitVec 1 := 0#1) : BitVec 32 :=
  encodeSubsImm32 31#5 rn imm12 sh

/-- `LDUR Wt, [Xn, #simm9]` (`LDST.Reg_unscaled_imm`, `size=10, VR=0, opc=01`). -/
@[inline] def encodeLdur32 (rt rn : BitVec 5) (imm9 : BitVec 9 := 0#9) : BitVec 32 :=
  0xb8400000#32 ||| (imm9.setWidth 32 <<< 12) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

def encodeLdur32W (rt : BitVec 5) (rn : BitVec 5) (imm9 : BitVec 9) : BitVec 32 := UInt32.toBitVec (0xb8400000 ||| fld imm9 12 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeLdur32_eq : @encodeLdur32 = @encodeLdur32W := by
  funext rt rn imm9; simp only [encodeLdur32, encodeLdur32W, UInt32.toBitVec_or, fld_word, low_word]; rfl
#trjitt_verify_axioms encodeLdur32_eq

/-- `STUR Wt, [Xn, #simm9]` (`LDST.Reg_unscaled_imm`, `size=10, VR=0, opc=00`). -/
@[inline] def encodeStur32 (rt rn : BitVec 5) (imm9 : BitVec 9 := 0#9) : BitVec 32 :=
  0xb8000000#32 ||| (imm9.setWidth 32 <<< 12) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

def encodeStur32W (rt : BitVec 5) (rn : BitVec 5) (imm9 : BitVec 9) : BitVec 32 := UInt32.toBitVec (0xb8000000 ||| fld imm9 12 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeStur32_eq : @encodeStur32 = @encodeStur32W := by
  funext rt rn imm9; simp only [encodeStur32, encodeStur32W, UInt32.toBitVec_or, fld_word, low_word]; rfl
#trjitt_verify_axioms encodeStur32_eq

/-- `LDURH Wt, [Xn, #simm9]` (`LDST.Reg_unscaled_imm`, `size=01, VR=0, opc=01`). -/
@[inline] def encodeLdurh (rt rn : BitVec 5) (imm9 : BitVec 9 := 0#9) : BitVec 32 :=
  0x78400000#32 ||| (imm9.setWidth 32 <<< 12) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

def encodeLdurhW (rt : BitVec 5) (rn : BitVec 5) (imm9 : BitVec 9) : BitVec 32 := UInt32.toBitVec (0x78400000 ||| fld imm9 12 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeLdurh_eq : @encodeLdurh = @encodeLdurhW := by
  funext rt rn imm9; simp only [encodeLdurh, encodeLdurhW, UInt32.toBitVec_or, fld_word, low_word]; rfl
#trjitt_verify_axioms encodeLdurh_eq

/-- `STURH Wt, [Xn, #simm9]` (`LDST.Reg_unscaled_imm`, `size=01, VR=0, opc=00`). -/
@[inline] def encodeSturh (rt rn : BitVec 5) (imm9 : BitVec 9 := 0#9) : BitVec 32 :=
  0x78000000#32 ||| (imm9.setWidth 32 <<< 12) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

def encodeSturhW (rt : BitVec 5) (rn : BitVec 5) (imm9 : BitVec 9) : BitVec 32 := UInt32.toBitVec (0x78000000 ||| fld imm9 12 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeSturh_eq : @encodeSturh = @encodeSturhW := by
  funext rt rn imm9; simp only [encodeSturh, encodeSturhW, UInt32.toBitVec_or, fld_word, low_word]; rfl
#trjitt_verify_axioms encodeSturh_eq

/-- `LDURB Wt, [Xn, #simm9]` (`LDST.Reg_unscaled_imm`, `size=00, VR=0, opc=01`). -/
@[inline] def encodeLdurb (rt rn : BitVec 5) (imm9 : BitVec 9 := 0#9) : BitVec 32 :=
  0x38400000#32 ||| (imm9.setWidth 32 <<< 12) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

def encodeLdurbW (rt : BitVec 5) (rn : BitVec 5) (imm9 : BitVec 9) : BitVec 32 := UInt32.toBitVec (0x38400000 ||| fld imm9 12 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeLdurb_eq : @encodeLdurb = @encodeLdurbW := by
  funext rt rn imm9; simp only [encodeLdurb, encodeLdurbW, UInt32.toBitVec_or, fld_word, low_word]; rfl
#trjitt_verify_axioms encodeLdurb_eq

/-- `STURB Wt, [Xn, #simm9]` (`LDST.Reg_unscaled_imm`, `size=00, VR=0, opc=00`). -/
@[inline] def encodeSturb (rt rn : BitVec 5) (imm9 : BitVec 9 := 0#9) : BitVec 32 :=
  0x38000000#32 ||| (imm9.setWidth 32 <<< 12) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32

def encodeSturbW (rt : BitVec 5) (rn : BitVec 5) (imm9 : BitVec 9) : BitVec 32 := UInt32.toBitVec (0x38000000 ||| fld imm9 12 ||| fld rn 5 ||| low rt)
@[csimp] theorem encodeSturb_eq : @encodeSturb = @encodeSturbW := by
  funext rt rn imm9; simp only [encodeSturb, encodeSturbW, UInt32.toBitVec_or, fld_word, low_word]; rfl
#trjitt_verify_axioms encodeSturb_eq

/-- `ADR Xd, #simm21` (`DPI.PC_rel_addressing`, `op=0`). -/
@[inline] def encodeAdr (rd : BitVec 5) (imm21 : BitVec 21) : BitVec 32 :=
  0x10000000#32 ||| ((BitVec.extractLsb' 0 2 imm21).setWidth 32 <<< 29) |||
    ((BitVec.extractLsb' 2 19 imm21).setWidth 32 <<< 5) ||| rd.setWidth 32

/-- `MOV Xd, SP` encoded as `ADD Xd, SP, #0` (100% unmodified `LNSym`). -/
@[inline] def encodeMovFromSp (rd : BitVec 5) : BitVec 32 :=
  encodeAddImm64 rd 31#5 0#12

/-- `MOV SP, Xn` encoded as `ADD SP, Xn, #0` (100% unmodified `LNSym`). -/
@[inline] def encodeMovToSp (rn : BitVec 5) : BitVec 32 :=
  encodeAddImm64 31#5 rn 0#12

/-- Width-indexed unsigned-offset load (`LDRB`/`LDRH`/`LDR W`/`LDR X`). -/
@[inline] def encodeLoadWidth (w : MemWidth) (rt rn : BitVec 5) (imm12 : BitVec 12 := 0#12) : BitVec 32 :=
  match w with
  | .b1 => encodeLdrb rt rn imm12
  | .b2 => encodeLdrh rt rn imm12
  | .b4 => encodeLdr32 rt rn imm12
  | .b8 => encodeLdr64 rt rn imm12

/-- Width-indexed unsigned-offset store (`STRB`/`STRH`/`STR W`/`STR X`). -/
@[inline] def encodeStoreWidth (w : MemWidth) (rt rn : BitVec 5) (imm12 : BitVec 12 := 0#12) : BitVec 32 :=
  match w with
  | .b1 => encodeStrb rt rn imm12
  | .b2 => encodeStrh rt rn imm12
  | .b4 => encodeStr32 rt rn imm12
  | .b8 => encodeStr64 rt rn imm12

/-- Width-indexed unscaled signed-offset load (`LDURB`/`LDURH`/`LDUR W`/`LDUR X`). -/
@[inline] def encodeLdurWidth (w : MemWidth) (rt rn : BitVec 5) (imm9 : BitVec 9 := 0#9) : BitVec 32 :=
  match w with
  | .b1 => encodeLdurb rt rn imm9
  | .b2 => encodeLdurh rt rn imm9
  | .b4 => encodeLdur32 rt rn imm9
  | .b8 => encodeLdur64 rt rn imm9

/-- Width-indexed unscaled signed-offset store (`STURB`/`STURH`/`STUR W`/`STUR X`). -/
@[inline] def encodeSturWidth (w : MemWidth) (rt rn : BitVec 5) (imm9 : BitVec 9 := 0#9) : BitVec 32 :=
  match w with
  | .b1 => encodeSturb rt rn imm9
  | .b2 => encodeSturh rt rn imm9
  | .b4 => encodeStur32 rt rn imm9
  | .b8 => encodeStur64 rt rn imm9

/-! ## 3. Direct `CodeBuf` Word/Fixup Pushers & Elementary Size Lemmas -/

/-- Append a single ARMv8-A word with a pending branch/address fixup `(byteOff, targetId, kind)`. -/
@[inline] def emitFixupWord (b : CodeBuf) (placeholder : BitVec 32)
    (targetId : UInt32) (kind : UInt8) : CodeBuf :=
  let patchOff := b.bytes.size.toUInt32
  let b1 := { b with fixupData := CodeBuf.pushFixup b.fixupData patchOff targetId kind }
  b1.emitArm64Word placeholder

@[simp] theorem emitArm64Word_size (b : CodeBuf) (w : BitVec 32) :
    (b.emitArm64Word w).bytes.size = b.bytes.size + 4 := by
  simp [CodeBuf.emitArm64Word, CodeBuf.emitU32LE, Nat.add_assoc]

@[simp] theorem emitFixupWord_size (b : CodeBuf) (w : BitVec 32) (tgt : UInt32) (kind : UInt8) :
    (emitFixupWord b w tgt kind).bytes.size = b.bytes.size + 4 := by
  simp only [emitFixupWord, emitArm64Word_size]

@[simp] theorem emitArm64Words_size (b : CodeBuf) (ws : List (BitVec 32)) :
    (b.emitArm64Words ws).bytes.size = b.bytes.size + 4 * ws.length := by
  induction ws generalizing b with
  | nil => simp [CodeBuf.emitArm64Words]
  | cons w ws ih =>
    simp only [CodeBuf.emitArm64Words, ih, emitArm64Word_size, List.length_cons]
    omega

/-- Emit a branch `B targetId` (always 1 word, `imm26`, range `±128 MiB`). -/
@[inline] def emitBToTarget (b : CodeBuf) (targetId : UInt32) : CodeBuf :=
  emitFixupWord b (encodeB 0#26) targetId fixupB26

/-- Emit a call `BL targetId` (always 1 word, `imm26`, range `±128 MiB`). -/
@[inline] def emitBlToTarget (b : CodeBuf) (targetId : UInt32) : CodeBuf :=
  emitFixupWord b (encodeBl 0#26) targetId fixupBl26

/-- Emit a conditional branch `B.cond targetId` (1 word if `near`, else 2-word `B.!cond +2; B target`). -/
@[inline] def emitBcondToTarget (b : CodeBuf) (cond : BitVec 4) (targetId : UInt32) (near : Bool) : CodeBuf :=
  if near then
    emitFixupWord b (encodeBcond cond 0#19) targetId fixupBcond19
  else
    let b1 := b.emitArm64Word (encodeBcond (cond ^^^ 1#4) 2#19)
    emitBToTarget b1 targetId

@[inline] def measureBcondWords (near : Bool) : Nat := if near then 1 else 2

/-- Emit `CBZ Xt, targetId` (1 word if `near`, else 2-word `CBNZ Xt, +2; B target`). -/
@[inline] def emitCbzToTarget (b : CodeBuf) (rt : BitVec 5) (targetId : UInt32) (near : Bool) : CodeBuf :=
  if near then
    emitFixupWord b (encodeCbz64 rt 0#19) targetId fixupCbz64
  else
    let b1 := b.emitArm64Word (encodeCbnz64 rt 2#19)
    emitBToTarget b1 targetId

/-- Emit `CBZ Wt, targetId` (1 word): the upper half of the register does not matter. -/
@[inline] def emitCbz32ToTarget (b : CodeBuf) (rt : BitVec 5) (targetId : UInt32) : CodeBuf :=
  emitFixupWord b (encodeCbz32 rt 0#19) targetId fixupCbz32

/-- Emit `CBNZ Xt, targetId` (1 word if `near`, else 2-word `CBZ Xt, +2; B target`). -/
@[inline] def emitCbnzToTarget (b : CodeBuf) (rt : BitVec 5) (targetId : UInt32) (near : Bool) : CodeBuf :=
  if near then
    emitFixupWord b (encodeCbnz64 rt 0#19) targetId fixupCbnz64
  else
    let b1 := b.emitArm64Word (encodeCbz64 rt 2#19)
    emitBToTarget b1 targetId

@[simp] theorem emitBToTarget_size (b : CodeBuf) (t : UInt32) :
    (emitBToTarget b t).bytes.size = b.bytes.size + 4 := by
  simp [emitBToTarget]

@[simp] theorem emitBlToTarget_size (b : CodeBuf) (t : UInt32) :
    (emitBlToTarget b t).bytes.size = b.bytes.size + 4 := by
  simp [emitBlToTarget]

@[simp] theorem emitBcondToTarget_size (b : CodeBuf) (c : BitVec 4) (t : UInt32) (near : Bool) :
    (emitBcondToTarget b c t near).bytes.size = b.bytes.size + 4 * measureBcondWords near := by
  cases near <;> simp [emitBcondToTarget, measureBcondWords] <;> omega

@[simp] theorem emitCbzToTarget_size (b : CodeBuf) (rt : BitVec 5) (t : UInt32) (near : Bool) :
    (emitCbzToTarget b rt t near).bytes.size = b.bytes.size + 4 * measureBcondWords near := by
  cases near <;> simp [emitCbzToTarget, measureBcondWords] <;> omega

@[simp] theorem emitCbz32ToTarget_size (b : CodeBuf) (rt : BitVec 5) (t : UInt32) :
    (emitCbz32ToTarget b rt t).bytes.size = b.bytes.size + 4 := by
  simp [emitCbz32ToTarget]

@[simp] theorem emitCbnzToTarget_size (b : CodeBuf) (rt : BitVec 5) (t : UInt32) (near : Bool) :
    (emitCbnzToTarget b rt t near).bytes.size = b.bytes.size + 4 * measureBcondWords near := by
  cases near <;> simp [emitCbnzToTarget, measureBcondWords] <;> omega

/-! ## 4. Immediate Materialization (`emitMovImm64ToBuf` with `MOVN` & Shifted `MOVZ`) -/

/-- Exact closed-form word count for `emitMovImm64ToBuf` (1..4 words). -/
@[inline] def measureMovImm64Words (imm : UInt64) : Nat :=
  let h0 : BitVec 16 := BitVec.ofNat 16 (imm.toNat % 65536)
  let h1 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)
  let h2 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)
  let h3 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)
  if h1 == 0xFFFF#16 && h2 == 0xFFFF#16 && h3 == 0xFFFF#16 then
    1
  else if h2 == 0xFFFF#16 && h3 == 0xFFFF#16 then
    2
  else if h0 == 0#16 && h1 == 0#16 && h3 == 0#16 && h2 != 0#16 then
    1
  else if h0 == 0#16 && h2 == 0#16 && h3 == 0#16 && h1 != 0#16 then
    1
  else if h0 == 0#16 && h1 == 0#16 && h2 == 0#16 && h3 != 0#16 then
    1
  else
    1 + (if h1 == 0#16 then 0 else 1) +
        (if h2 == 0#16 then 0 else 1) +
        (if h3 == 0#16 then 0 else 1)

/-- Single-source optimal 64-bit constant materializer directly into `CodeBuf`:
    - 1-word `MOVN` for negative 16-bit values (`[-65536, -1]`, including `-1`);
    - 2-word `MOVN + MOVK` for negative 32-bit values (`[-2^31, -65537]`);
    - 1-word shifted `MOVZ` for single-lane constants (`0x1_0000_0000..0x4_0000_0000`, `INT_MIN`);
    - 1..4-word `MOVZ + non-zero MOVK` general path. -/
def emitMovImm64ToBuf (b : CodeBuf) (rd : BitVec 5) (imm : UInt64) : CodeBuf :=
  let h0 : BitVec 16 := BitVec.ofNat 16 (imm.toNat % 65536)
  let h1 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)
  let h2 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)
  let h3 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)
  if h1 == 0xFFFF#16 && h2 == 0xFFFF#16 && h3 == 0xFFFF#16 then
    b.emitArm64Word (encodeMovn64 rd (~~~h0) 0#2)
  else if h2 == 0xFFFF#16 && h3 == 0xFFFF#16 then
    (b.emitArm64Word (encodeMovn64 rd (~~~h1) 1#2)).emitArm64Word (encodeMovk64 rd h0 0#2)
  else if h0 == 0#16 && h1 == 0#16 && h3 == 0#16 && h2 != 0#16 then
    b.emitArm64Word (encodeMovz64 rd h2 2#2)
  else if h0 == 0#16 && h2 == 0#16 && h3 == 0#16 && h1 != 0#16 then
    b.emitArm64Word (encodeMovz64 rd h1 1#2)
  else if h0 == 0#16 && h1 == 0#16 && h2 == 0#16 && h3 != 0#16 then
    b.emitArm64Word (encodeMovz64 rd h3 3#2)
  else
    let b0 := b.emitArm64Word (encodeMovz64 rd h0 0#2)
    let b1 := if h1 == 0#16 then b0 else b0.emitArm64Word (encodeMovk64 rd h1 1#2)
    let b2 := if h2 == 0#16 then b1 else b1.emitArm64Word (encodeMovk64 rd h2 2#2)
    if h3 == 0#16 then b2 else b2.emitArm64Word (encodeMovk64 rd h3 3#2)

@[simp] theorem emitMovImm64ToBuf_size (b : CodeBuf) (rd : BitVec 5) (imm : UInt64) :
    (emitMovImm64ToBuf b rd imm).bytes.size = b.bytes.size + 4 * measureMovImm64Words imm := by
  unfold emitMovImm64ToBuf measureMovImm64Words
  dsimp only
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split
        · simp
        · split
          · simp
          · split <;> split <;> split <;> simp <;> omega

/-! The compiled code reads the lanes with machine shifts. `imm.toNat` allocates a big number for every constant with the top
bit set, which every negative immediate has. -/

/-- The 16 bits of `imm` from bit `sh` on. -/
@[inline] def movLane (imm sh : UInt64) : BitVec 16 := (imm >>> sh).toUInt16.toBitVec

theorem movLane_eq (imm sh : UInt64) (h : sh.toNat < 64) : movLane imm sh = BitVec.ofNat 16 ((imm.toNat / 2 ^ sh.toNat) % 65536) := by
  apply BitVec.eq_of_toNat_eq
  have e : (movLane imm sh).toNat = (imm >>> sh).toNat % 2 ^ 16 := UInt64.toNat_toUInt16 _
  rw [e, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  exact (Nat.mod_mod _ 65536).symm

theorem movLane_0 (imm : UInt64) : movLane imm 0 = BitVec.ofNat 16 (imm.toNat % 65536) :=
  (movLane_eq imm 0 (by decide)).trans (congrArg (fun n => BitVec.ofNat 16 (n % 65536)) (Nat.div_one _))
theorem movLane_16 (imm : UInt64) : movLane imm 16 = BitVec.ofNat 16 ((imm.toNat / 65536) % 65536) := movLane_eq imm 16 (by decide)
theorem movLane_32 (imm : UInt64) : movLane imm 32 = BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536) := movLane_eq imm 32 (by decide)
theorem movLane_48 (imm : UInt64) : movLane imm 48 = BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536) := movLane_eq imm 48 (by decide)

@[inline] private def lane1 (h : UInt16) : Nat := if h == 0 then 0 else 1

/-- The words of a constant whose lanes are not mostly ones. -/
@[inline] private def laneSum (h0 h1 h2 h3 : UInt16) : Nat :=
  let s := lane1 h1 + lane1 h2 + lane1 h3
  if s == 1 then (if h0 == 0 then 1 else 2) else 1 + s

def measureMovImm64Lanes (imm : UInt64) : Nat :=
  let h0 := (imm >>> 0).toUInt16
  let h1 := (imm >>> 16).toUInt16
  let h2 := (imm >>> 32).toUInt16
  let h3 := (imm >>> 48).toUInt16
  if imm >>> 32 == 0xFFFFFFFF then (if h1 == 0xFFFF then 1 else 2) else laneSum h0 h1 h2 h3

private theorem ones_iff (x : UInt64) : (x >>> 32 == 0xFFFFFFFF) = ((x >>> 32).toUInt16 == 0xFFFF && (x >>> 48).toUInt16 == 0xFFFF) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq, ← UInt64.toNat_inj, ← UInt16.toNat_inj, ← UInt16.toNat_inj]
  have := x.toNat_lt
  simp only [UInt64.toNat_toUInt16, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, UInt16.reduceToNat, Nat.reduceMod, Nat.reducePow]
  omega

private theorem lane_beq (h k : UInt16) : (h.toBitVec == k.toBitVec) = (h == k) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨UInt16.eq_of_toBitVec_eq, congrArg _⟩

@[csimp] theorem measureMovImm64Words_eq_lanes : @measureMovImm64Words = @measureMovImm64Lanes := by
  funext imm
  unfold measureMovImm64Words measureMovImm64Lanes
  rw [← movLane_0, ← movLane_16, ← movLane_32, ← movLane_48]
  unfold movLane laneSum lane1
  dsimp only
  rw [ones_iff]
  generalize (imm >>> 0).toUInt16 = h0
  generalize (imm >>> 16).toUInt16 = h1
  generalize (imm >>> 32).toUInt16 = h2
  generalize (imm >>> 48).toUInt16 = h3
  rw [show (0xFFFF#16 : BitVec 16) = (0xFFFF : UInt16).toBitVec from rfl, show (0#16 : BitVec 16) = (0 : UInt16).toBitVec from rfl]
  simp only [bne, lane_beq]
  have hn : ∀ h : UInt16, (h == 0) = true → (h == 0xFFFF) = false := fun h e => by rw [beq_iff_eq.mp e]; rfl
  have n1 := hn h1; have n2 := hn h2; have n3 := hn h3
  cases a0 : h0 == 0 <;> cases a1 : h1 == 0 <;> cases a2 : h2 == 0 <;> cases a3 : h3 == 0 <;>
    cases b1 : h1 == 0xFFFF <;> cases b2 : h2 == 0xFFFF <;> cases b3 : h3 == 0xFFFF <;> simp_all

def emitMovImm64Lanes (b : CodeBuf) (rd : BitVec 5) (imm : UInt64) : CodeBuf :=
  let h0 : BitVec 16 := movLane imm 0
  let h1 : BitVec 16 := movLane imm 16
  let h2 : BitVec 16 := movLane imm 32
  let h3 : BitVec 16 := movLane imm 48
  if h1 == 0xFFFF#16 && h2 == 0xFFFF#16 && h3 == 0xFFFF#16 then
    b.emitArm64Word (encodeMovn64 rd (~~~h0) 0#2)
  else if h2 == 0xFFFF#16 && h3 == 0xFFFF#16 then
    (b.emitArm64Word (encodeMovn64 rd (~~~h1) 1#2)).emitArm64Word (encodeMovk64 rd h0 0#2)
  else if h0 == 0#16 && h1 == 0#16 && h3 == 0#16 && h2 != 0#16 then
    b.emitArm64Word (encodeMovz64 rd h2 2#2)
  else if h0 == 0#16 && h2 == 0#16 && h3 == 0#16 && h1 != 0#16 then
    b.emitArm64Word (encodeMovz64 rd h1 1#2)
  else if h0 == 0#16 && h1 == 0#16 && h2 == 0#16 && h3 != 0#16 then
    b.emitArm64Word (encodeMovz64 rd h3 3#2)
  else
    let b0 := b.emitArm64Word (encodeMovz64 rd h0 0#2)
    let b1 := if h1 == 0#16 then b0 else b0.emitArm64Word (encodeMovk64 rd h1 1#2)
    let b2 := if h2 == 0#16 then b1 else b1.emitArm64Word (encodeMovk64 rd h2 2#2)
    if h3 == 0#16 then b2 else b2.emitArm64Word (encodeMovk64 rd h3 3#2)

@[csimp] theorem emitMovImm64ToBuf_eq_lanes : @emitMovImm64ToBuf = @emitMovImm64Lanes := by
  funext b rd imm
  unfold emitMovImm64ToBuf emitMovImm64Lanes
  rw [movLane_0, movLane_16, movLane_32, movLane_48]

/-! ## 5. Arithmetic, Endian, & Guarded Division Emitters + Closed-Form Measures -/

/-- A step one `ADD`/`SUB #imm12, LSL #12` takes: a multiple of 4096 below 16 MiB. -/
@[inline] def isPageStep (v : Int) : Bool := v % 4096 == 0 && v.natAbs / 4096 < 4096

/-- `rd := rn + v` for a page step `v`. -/
@[inline] def encodeAddPage (rd rn : BitVec 5) (v : Int) : BitVec 32 :=
  if v < 0 then encodeSubImm64 rd rn (BitVec.ofNat 12 (v.natAbs / 4096)) 1#1
  else encodeAddImm64 rd rn (BitVec.ofNat 12 (v.natAbs / 4096)) 1#1

/-- Exact word count of `emitAddFarToBuf`. -/
def measureAddFarWords (delta : Int32) : Nat :=
  if isPageStep delta.toInt then 1 else measureMovImm64Words (sext32To64 delta) + 1

/-- `rd := rn + sext32To64(delta)` for a step outside the unshifted 12 bits. Any but a page step goes through `xTmp1`. -/
def emitAddFarToBuf (b : CodeBuf) (rd rn : BitVec 5) (delta : Int32) : CodeBuf :=
  if isPageStep delta.toInt then b.emitArm64Word (encodeAddPage rd rn delta.toInt)
  else (emitMovImm64ToBuf b xTmp1 (sext32To64 delta)).emitArm64Word (encodeAddReg64 rd rn xTmp1)

@[simp] theorem emitAddFarToBuf_size (b : CodeBuf) (rd rn : BitVec 5) (delta : Int32) :
    (emitAddFarToBuf b rd rn delta).bytes.size = b.bytes.size + 4 * measureAddFarWords delta := by
  unfold emitAddFarToBuf measureAddFarWords
  split <;> simp <;> omega

/-- Exact closed-form word count for `emitAddImm64DeltaToBuf` (`rd := rn + delta`). -/
@[inline] def measureAddImm64DeltaWords (rd rn : BitVec 5) (delta : Int32) : Nat :=
  let v := delta.toInt
  if v == 0 then
    if rd == rn then 0 else 1
  else if 0 < v && v < 4096 then 1
  else if -4096 < v && v < 0 then 1
  else measureAddFarWords delta

/-- Emit `rd := rn + sext32To64(delta)` using 1-word `ADD`/`SUB #imm12` whenever possible. -/
def emitAddImm64DeltaToBuf (b : CodeBuf) (rd rn : BitVec 5) (delta : Int32) : CodeBuf :=
  let v := delta.toInt
  if v == 0 then
    if rd == rn then b else b.emitArm64Word (encodeMovReg64 rd rn)
  else if 0 < v && v < 4096 then
    b.emitArm64Word (encodeAddImm64 rd rn (BitVec.ofNat 12 v.toNat))
  else if -4096 < v && v < 0 then
    b.emitArm64Word (encodeSubImm64 rd rn (BitVec.ofNat 12 (-v).toNat))
  else emitAddFarToBuf b rd rn delta

@[simp] theorem emitAddImm64DeltaToBuf_size (b : CodeBuf) (rd rn : BitVec 5) (delta : Int32) :
    (emitAddImm64DeltaToBuf b rd rn delta).bytes.size =
      b.bytes.size + 4 * measureAddImm64DeltaWords rd rn delta := by
  unfold emitAddImm64DeltaToBuf measureAddImm64DeltaWords
  dsimp only
  split
  · split <;> simp
  · split
    · simp
    · split
      · simp
      · simp

/-- Measure 64-bit `alu64Imm` words (`divZeroStub`/`divOvfStub` are island-local `imm19`-near). -/
def measureAlu64ImmWords (ver : Version) (op : AluOp) (imm : Int32) : Nat :=
  let u64 := sext32To64 imm
  let u32z := imm.toUInt32.toUInt64
  match op with
  | .add =>
    let v := imm.toInt
    if v == 0 then 0
    else if 0 < v && v < 4096 then 1
    else if -4096 < v && v < 0 then 1
    else measureAddFarWords imm
  | .sub =>
    if ver.swapSubImm then
      measureMovImm64Words u64 + 1
    else
      let v := imm.toInt
      if v == 0 then 0
      else if 0 < v && v < 4096 then 1
      else if -4096 < v && v < 0 then 1
      else measureMovImm64Words u64 + 1
  | .mul => measureMovImm64Words u64 + 1
  | .div =>
    let d := if ver.enablePqr then u32z else u64
    if d == 0 then 1
    else measureMovImm64Words d + 1
  | .mod =>
    let d := if ver.enablePqr then u32z else u64
    if d == 0 then 1
    else measureMovImm64Words d + 2
  | .sdiv =>
    if u64 == 0 then 1
    else if imm == (-1 : Int32) then 5
    else measureMovImm64Words u64 + 1
  | .smod =>
    if u64 == 0 then 1
    else if imm == (-1 : Int32) then 5
    else measureMovImm64Words u64 + 2
  | .or | .and | .xor | .shmul => measureMovImm64Words u64 + 1
  | .uhmul => measureMovImm64Words u32z + 1
  | .lsh | .rsh | .arsh =>
    let sh := (u64 &&& 63).toNat
    if sh == 0 then 0 else 1
  | .neg => 1
  | .mov => measureMovImm64Words u64
  | .hor64 =>
    let hi := u32z <<< 32
    if hi == 0 then 0 else measureMovImm64Words hi + 1

/-- Emit 64-bit `alu64Imm` directly into `CodeBuf` (`divZeroStub`/`divOvfStub` are island-local). -/
def emitAlu64ImmToBuf (b : CodeBuf) (ver : Version) (op : AluOp) (dst : Reg) (imm : Int32)
    (divZeroStub divOvfStub : UInt32) : CodeBuf :=
  let rd := gprOf dst
  let u64 := sext32To64 imm
  let u32z := imm.toUInt32.toUInt64
  match op with
  | .add =>
    let v := imm.toInt
    if v == 0 then b
    else if 0 < v && v < 4096 then
      b.emitArm64Word (encodeAddImm64 rd rd (BitVec.ofNat 12 v.toNat))
    else if -4096 < v && v < 0 then
      b.emitArm64Word (encodeSubImm64 rd rd (BitVec.ofNat 12 (-v).toNat))
    else emitAddFarToBuf b rd rd imm
  | .sub =>
    if ver.swapSubImm then
      (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeSubReg64 rd xTmp1 rd)
    else
      let v := imm.toInt
      if v == 0 then b
      else if 0 < v && v < 4096 then
        b.emitArm64Word (encodeSubImm64 rd rd (BitVec.ofNat 12 v.toNat))
      else if -4096 < v && v < 0 then
        b.emitArm64Word (encodeAddImm64 rd rd (BitVec.ofNat 12 (-v).toNat))
      else
        (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeSubReg64 rd rd xTmp1)
  | .mul => (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeMul64 rd rd xTmp1)
  | .div =>
    let d := if ver.enablePqr then u32z else u64
    if d == 0 then emitBToTarget b divZeroStub
    else (emitMovImm64ToBuf b xTmp1 d).emitArm64Word (encodeUdiv64 rd rd xTmp1)
  | .mod =>
    let d := if ver.enablePqr then u32z else u64
    if d == 0 then emitBToTarget b divZeroStub
    else
      let b1 := emitMovImm64ToBuf b xTmp1 d
      let b2 := b1.emitArm64Word (encodeUdiv64 xTmp2 rd xTmp1)
      b2.emitArm64Word (encodeMsub64 rd xTmp2 xTmp1 rd)
  | .sdiv =>
    if u64 == 0 then emitBToTarget b divZeroStub
    else if imm == (-1 : Int32) then
      let b1 := b.emitArm64Word (encodeMovz64 xTmp1 0x8000#16 3#2)
      let b2 := b1.emitArm64Word (encodeCmpReg64 rd xTmp1)
      let b3 := emitBcondToTarget b2 Cond.eq divOvfStub true
      let b4 := b3.emitArm64Word (encodeNeg64 rd rd)
      b4.emitArm64Word encodeNop
    else
      (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeSdiv64 rd rd xTmp1)
  | .smod =>
    if u64 == 0 then emitBToTarget b divZeroStub
    else if imm == (-1 : Int32) then
      let b1 := b.emitArm64Word (encodeMovz64 xTmp1 0x8000#16 3#2)
      let b2 := b1.emitArm64Word (encodeCmpReg64 rd xTmp1)
      let b3 := emitBcondToTarget b2 Cond.eq divOvfStub true
      let b4 := b3.emitArm64Word (encodeMovz64 rd 0#16 0#2)
      b4.emitArm64Word encodeNop
    else
      let b1 := emitMovImm64ToBuf b xTmp1 u64
      let b2 := b1.emitArm64Word (encodeSdiv64 xTmp2 rd xTmp1)
      b2.emitArm64Word (encodeMsub64 rd xTmp2 xTmp1 rd)
  | .or    => (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeOrrReg64 rd rd xTmp1)
  | .and   => (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeAndReg64 rd rd xTmp1)
  | .xor   => (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeEorReg64 rd rd xTmp1)
  | .uhmul => (emitMovImm64ToBuf b xTmp1 u32z).emitArm64Word (encodeUmulh64 rd rd xTmp1)
  | .shmul => (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeSmulh64 rd rd xTmp1)
  | .lsh =>
    let sh := (u64 &&& 63).toNat
    if sh == 0 then b else b.emitArm64Word (encodeLslImm64 rd rd sh)
  | .rsh =>
    let sh := (u64 &&& 63).toNat
    if sh == 0 then b else b.emitArm64Word (encodeLsrImm64 rd rd (BitVec.ofNat 6 sh))
  | .arsh =>
    let sh := (u64 &&& 63).toNat
    if sh == 0 then b else b.emitArm64Word (encodeAsrImm64 rd rd (BitVec.ofNat 6 sh))
  | .neg   => b.emitArm64Word (encodeNeg64 rd rd)
  | .mov   => emitMovImm64ToBuf b rd u64
  | .hor64 =>
    let hi := u32z <<< 32
    if hi == 0 then b
    else (emitMovImm64ToBuf b xTmp1 hi).emitArm64Word (encodeOrrReg64 rd rd xTmp1)

@[simp] theorem emitAlu64ImmToBuf_size (b : CodeBuf) (ver : Version) (op : AluOp) (dst : Reg)
    (imm : Int32) (dz dov : UInt32) :
    (emitAlu64ImmToBuf b ver op dst imm dz dov).bytes.size =
      b.bytes.size + 4 * measureAlu64ImmWords ver op imm := by
  cases op <;> unfold emitAlu64ImmToBuf measureAlu64ImmWords <;> dsimp only
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals simp [measureBcondWords]
  all_goals omega

/-- Exact closed-form word count for `alu64Reg`. -/
def measureAlu64RegWords (op : AluOp) (dst src : Reg) : Nat :=
  match op with
  | .add | .sub | .mul | .or | .and | .lsh | .rsh | .neg | .xor | .arsh | .uhmul | .shmul => 1
  | .mov => if dst == src then 0 else 1
  | .div => 2
  | .mod => 3
  | .sdiv => 7
  | .smod => 8
  | .hor64 => 0

/-- Emit 64-bit `alu64Reg` directly into `CodeBuf`. -/
def emitAlu64RegToBuf (b : CodeBuf) (op : AluOp) (dst src : Reg)
    (divZeroStub divOvfStub : UInt32) : CodeBuf :=
  let rd := gprOf dst
  let rs := gprOf src
  match op with
  | .add   => b.emitArm64Word (encodeAddReg64 rd rd rs)
  | .sub   => b.emitArm64Word (encodeSubReg64 rd rd rs)
  | .mul   => b.emitArm64Word (encodeMul64 rd rd rs)
  | .or    => b.emitArm64Word (encodeOrrReg64 rd rd rs)
  | .and   => b.emitArm64Word (encodeAndReg64 rd rd rs)
  | .xor   => b.emitArm64Word (encodeEorReg64 rd rd rs)
  | .lsh   => b.emitArm64Word (encodeLslv64 rd rd rs)
  | .rsh   => b.emitArm64Word (encodeLsrv64 rd rd rs)
  | .arsh  => b.emitArm64Word (encodeAsrv64 rd rd rs)
  | .neg   => b.emitArm64Word (encodeNeg64 rd rd)
  | .mov   => if dst == src then b else b.emitArm64Word (encodeMovReg64 rd rs)
  | .uhmul => b.emitArm64Word (encodeUmulh64 rd rd rs)
  | .shmul => b.emitArm64Word (encodeSmulh64 rd rd rs)
  | .div   =>
    let b1 := emitCbzToTarget b rs divZeroStub true
    b1.emitArm64Word (encodeUdiv64 rd rd rs)
  | .mod   =>
    let b1 := emitCbzToTarget b rs divZeroStub true
    let b2 := b1.emitArm64Word (encodeUdiv64 xTmp2 rd rs)
    b2.emitArm64Word (encodeMsub64 rd xTmp2 rs rd)
  | .sdiv  =>
    -- Guard `rs == 0` -> `divZeroStub`; guard `rs == -1 && rd == INT64_MIN` -> `divOvfStub`
    let b1 := emitCbzToTarget b rs divZeroStub true
    let b2 := b1.emitArm64Word (encodeAddsImm64 31#5 rs 1#12)         -- `CMN rs, #1` (Z=1 iff rs == -1)
    let b3 := b2.emitArm64Word (encodeBcond Cond.ne 4#19)             -- skip 3 words to `SDIV`
    let b4 := b3.emitArm64Word (encodeMovz64 xTmp1 0x8000#16 3#2)     -- `INT64_MIN`
    let b5 := b4.emitArm64Word (encodeCmpReg64 rd xTmp1)
    let b6 := emitBcondToTarget b5 Cond.eq divOvfStub true
    b6.emitArm64Word (encodeSdiv64 rd rd rs)
  | .smod  =>
    let b1 := emitCbzToTarget b rs divZeroStub true
    let b2 := b1.emitArm64Word (encodeAddsImm64 31#5 rs 1#12)
    let b3 := b2.emitArm64Word (encodeBcond Cond.ne 4#19)
    let b4 := b3.emitArm64Word (encodeMovz64 xTmp1 0x8000#16 3#2)
    let b5 := b4.emitArm64Word (encodeCmpReg64 rd xTmp1)
    let b6 := emitBcondToTarget b5 Cond.eq divOvfStub true
    let b7 := b6.emitArm64Word (encodeSdiv64 xTmp2 rd rs)
    b7.emitArm64Word (encodeMsub64 rd xTmp2 rs rd)
  | .hor64 => b

@[simp] theorem emitAlu64RegToBuf_size (b : CodeBuf) (op : AluOp) (dst src : Reg)
    (dz dov : UInt32) :
    (emitAlu64RegToBuf b op dst src dz dov).bytes.size =
      b.bytes.size + 4 * measureAlu64RegWords op dst src := by
  cases op <;> unfold emitAlu64RegToBuf measureAlu64RegWords <;> dsimp only
  all_goals try split
  all_goals simp [measureBcondWords]
  all_goals omega

/-- Exact sBPF v0..v3 trailing 32-to-64 sign-extension predicate matching `SbpfSem.evalAlu32`. -/
@[inline] def alu32NeedsSext (ver : Version) (op : AluOp) (isImm : Bool) : Bool :=
  match op with
  | .add | .sub => !ver.explicitSignExt
  | .mul => !ver.enablePqr && !ver.explicitSignExt
  | .mov => !isImm && ver.explicitSignExt
  | _    => false

/-- Exact closed-form word count for `alu32Imm` (1-word 32-bit `#imm12` for `add`/`sub`!). -/
def measureAlu32ImmWords (ver : Version) (op : AluOp) (imm : Int32) : Nat :=
  let u32 := imm.toUInt32
  let u64 := u32.toUInt64
  let extW := if alu32NeedsSext ver op true then 1 else 0
  match op with
  | .add =>
    let v := imm.toInt
    if v == 0 then 1
    else if 0 < v && v < 4096 then 1 + extW
    else if -4096 < v && v < 0 then 1 + extW
    else measureMovImm64Words u64 + 1 + extW
  | .sub =>
    if ver.swapSubImm then
      measureMovImm64Words u64 + 1 + extW
    else
      let v := imm.toInt
      if v == 0 then 1
      else if 0 < v && v < 4096 then 1 + extW
      else if -4096 < v && v < 0 then 1 + extW
      else measureMovImm64Words u64 + 1 + extW
  | .mul => measureMovImm64Words u64 + 1 + extW
  | .div =>
    if u32 == 0 then 1 else measureMovImm64Words u64 + 1
  | .mod =>
    if u32 == 0 then 1 else measureMovImm64Words u64 + 2
  | .sdiv =>
    if u32 == 0 then 1
    else if imm == (-1 : Int32) then 6
    else measureMovImm64Words u64 + 1
  | .smod =>
    if u32 == 0 then 1
    else if imm == (-1 : Int32) then 6
    else measureMovImm64Words u64 + 2
  | .or | .and | .xor => measureMovImm64Words u64 + 1
  | .lsh | .rsh | .arsh => 1
  | .neg => 1
  | .mov => measureMovImm64Words u64
  | .uhmul | .shmul | .hor64 => 0

/-- Emit 32-bit `alu32Imm` directly into `CodeBuf` using 1-word 32-bit `#imm12` for `add`/`sub`! -/
def emitAlu32ImmToBuf (b : CodeBuf) (ver : Version) (op : AluOp) (dst : Reg) (imm : Int32)
    (divZeroStub divOvfStub : UInt32) : CodeBuf :=
  let rd := gprOf dst
  let u32 := imm.toUInt32
  let u64 := u32.toUInt64
  let finish (b' : CodeBuf) : CodeBuf :=
    if alu32NeedsSext ver op true then b'.emitArm64Word (encodeSxtw rd rd) else b'
  match op with
  | .add =>
    let v := imm.toInt
    if v == 0 then
      if alu32NeedsSext ver op true then b.emitArm64Word (encodeSxtw rd rd)
      else b.emitArm64Word (encodeMovReg32 rd rd)
    else if 0 < v && v < 4096 then
      finish (b.emitArm64Word (encodeAddImm32 rd rd (BitVec.ofNat 12 v.toNat)))
    else if -4096 < v && v < 0 then
      finish (b.emitArm64Word (encodeSubImm32 rd rd (BitVec.ofNat 12 (-v).toNat)))
    else
      finish ((emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeAddReg32 rd rd xTmp1))
  | .sub =>
    if ver.swapSubImm then
      finish ((emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeSubReg32 rd xTmp1 rd))
    else
      let v := imm.toInt
      if v == 0 then
        if alu32NeedsSext ver op true then b.emitArm64Word (encodeSxtw rd rd)
        else b.emitArm64Word (encodeMovReg32 rd rd)
      else if 0 < v && v < 4096 then
        finish (b.emitArm64Word (encodeSubImm32 rd rd (BitVec.ofNat 12 v.toNat)))
      else if -4096 < v && v < 0 then
        finish (b.emitArm64Word (encodeAddImm32 rd rd (BitVec.ofNat 12 (-v).toNat)))
      else
        finish ((emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeSubReg32 rd rd xTmp1))
  | .mul => finish ((emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeMul32 rd rd xTmp1))
  | .div =>
    if u32 == 0 then emitBToTarget b divZeroStub
    else (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeUdiv32 rd rd xTmp1)
  | .mod =>
    if u32 == 0 then emitBToTarget b divZeroStub
    else
      let b1 := emitMovImm64ToBuf b xTmp1 u64
      let b2 := b1.emitArm64Word (encodeUdiv32 xTmp2 rd xTmp1)
      b2.emitArm64Word (encodeMsub32 rd xTmp2 xTmp1 rd)
  | .sdiv =>
    if u32 == 0 then emitBToTarget b divZeroStub
    else if imm == (-1 : Int32) then
      let b1 := b.emitArm64Word (encodeMovz32 xTmp1 0x8000#16 1#2)
      let b2 := b1.emitArm64Word (encodeCmpReg32 rd xTmp1)
      let b3 := emitBcondToTarget b2 Cond.eq divOvfStub true
      let b4 := b3.emitArm64Word (encodeSubReg32 rd 31#5 rd)
      let b5 := b4.emitArm64Word encodeNop
      b5.emitArm64Word encodeNop
    else
      (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeSdiv32 rd rd xTmp1)
  | .smod =>
    if u32 == 0 then emitBToTarget b divZeroStub
    else if imm == (-1 : Int32) then
      let b1 := b.emitArm64Word (encodeMovz32 xTmp1 0x8000#16 1#2)
      let b2 := b1.emitArm64Word (encodeCmpReg32 rd xTmp1)
      let b3 := emitBcondToTarget b2 Cond.eq divOvfStub true
      let b4 := b3.emitArm64Word (encodeMovz64 rd 0#16 0#2)
      let b5 := b4.emitArm64Word encodeNop
      b5.emitArm64Word encodeNop
    else
      let b1 := emitMovImm64ToBuf b xTmp1 u64
      let b2 := b1.emitArm64Word (encodeSdiv32 xTmp2 rd xTmp1)
      b2.emitArm64Word (encodeMsub32 rd xTmp2 xTmp1 rd)
  | .or  => (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeOrrReg32 rd rd xTmp1)
  | .and => (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeAndReg32 rd rd xTmp1)
  | .xor => (emitMovImm64ToBuf b xTmp1 u64).emitArm64Word (encodeEorReg32 rd rd xTmp1)
  | .lsh =>
    let sh := (u32 &&& 31).toNat
    if sh == 0 then b.emitArm64Word (encodeMovReg32 rd rd)
    else b.emitArm64Word (encodeLslImm32 rd rd sh)
  | .rsh =>
    let sh := (u32 &&& 31).toNat
    if sh == 0 then b.emitArm64Word (encodeMovReg32 rd rd)
    else b.emitArm64Word (encodeLsrImm32 rd rd (BitVec.ofNat 5 sh))
  | .arsh =>
    let sh := (u32 &&& 31).toNat
    if sh == 0 then b.emitArm64Word (encodeMovReg32 rd rd)
    else b.emitArm64Word (encodeAsrImm32 rd rd (BitVec.ofNat 5 sh))
  | .neg => b.emitArm64Word (encodeSubReg32 rd 31#5 rd)
  | .mov => emitMovImm64ToBuf b rd u64
  | .uhmul | .shmul | .hor64 => b

@[simp] theorem emitAlu32ImmToBuf_size (b : CodeBuf) (ver : Version) (op : AluOp) (dst : Reg)
    (imm : Int32) (dz dov : UInt32) :
    (emitAlu32ImmToBuf b ver op dst imm dz dov).bytes.size =
      b.bytes.size + 4 * measureAlu32ImmWords ver op imm := by
  cases op <;> unfold emitAlu32ImmToBuf measureAlu32ImmWords <;> dsimp only
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals simp [measureBcondWords]
  all_goals omega

/-- Exact closed-form word count for `alu32Reg` (`CBZ Wrs` for the 32-bit zero guard). -/
def measureAlu32RegWords (ver : Version) (op : AluOp) : Nat :=
  let extW := if alu32NeedsSext ver op false then 1 else 0
  match op with
  | .add | .sub | .mul => 1 + extW
  | .mov => 1
  | .or | .and | .lsh | .rsh | .neg | .xor | .arsh => 1
  | .div => 2
  | .mod => 3
  | .sdiv => 7
  | .smod => 8
  | .uhmul | .shmul | .hor64 => 0

/-- Emit 32-bit `alu32Reg` directly into `CodeBuf` (exact 32-bit zero & `INT32_MIN / -1` guards). -/
def emitAlu32RegToBuf (b : CodeBuf) (ver : Version) (op : AluOp) (dst src : Reg)
    (divZeroStub divOvfStub : UInt32) : CodeBuf :=
  let rd := gprOf dst
  let rs := gprOf src
  let finish (b' : CodeBuf) : CodeBuf :=
    if alu32NeedsSext ver op false then b'.emitArm64Word (encodeSxtw rd rd) else b'
  match op with
  | .add  => finish (b.emitArm64Word (encodeAddReg32 rd rd rs))
  | .sub  => finish (b.emitArm64Word (encodeSubReg32 rd rd rs))
  | .mul  => finish (b.emitArm64Word (encodeMul32 rd rd rs))
  | .mov  =>
    if alu32NeedsSext ver op false then b.emitArm64Word (encodeSxtw rd rs)
    else b.emitArm64Word (encodeMovReg32 rd rs)
  | .or   => b.emitArm64Word (encodeOrrReg32 rd rd rs)
  | .and  => b.emitArm64Word (encodeAndReg32 rd rd rs)
  | .xor  => b.emitArm64Word (encodeEorReg32 rd rd rs)
  | .lsh  => b.emitArm64Word (encodeLslv32 rd rd rs)
  | .rsh  => b.emitArm64Word (encodeLsrv32 rd rd rs)
  | .arsh => b.emitArm64Word (encodeAsrv32 rd rd rs)
  | .neg  => b.emitArm64Word (encodeSubReg32 rd 31#5 rd)
  | .div  =>
    let b2 := emitCbz32ToTarget b rs divZeroStub
    b2.emitArm64Word (encodeUdiv32 rd rd rs)
  | .mod  =>
    let b2 := emitCbz32ToTarget b rs divZeroStub
    let b3 := b2.emitArm64Word (encodeUdiv32 xTmp2 rd rs)
    b3.emitArm64Word (encodeMsub32 rd xTmp2 rs rd)
  | .sdiv =>
    let b2 := emitCbz32ToTarget b rs divZeroStub
    let b3 := b2.emitArm64Word (encodeAddsImm32 31#5 rs 1#12)
    let b4 := b3.emitArm64Word (encodeBcond Cond.ne 4#19)
    let b5 := b4.emitArm64Word (encodeMovz32 xTmp1 0x8000#16 1#2)
    let b6 := b5.emitArm64Word (encodeCmpReg32 rd xTmp1)
    let b7 := emitBcondToTarget b6 Cond.eq divOvfStub true
    b7.emitArm64Word (encodeSdiv32 rd rd rs)
  | .smod =>
    let b2 := emitCbz32ToTarget b rs divZeroStub
    let b3 := b2.emitArm64Word (encodeAddsImm32 31#5 rs 1#12)
    let b4 := b3.emitArm64Word (encodeBcond Cond.ne 4#19)
    let b5 := b4.emitArm64Word (encodeMovz32 xTmp1 0x8000#16 1#2)
    let b6 := b5.emitArm64Word (encodeCmpReg32 rd xTmp1)
    let b7 := emitBcondToTarget b6 Cond.eq divOvfStub true
    let b8 := b7.emitArm64Word (encodeSdiv32 xTmp2 rd rs)
    b8.emitArm64Word (encodeMsub32 rd xTmp2 rs rd)
  | .uhmul | .shmul | .hor64 => b

@[simp] theorem emitAlu32RegToBuf_size (b : CodeBuf) (ver : Version) (op : AluOp)
    (dst src : Reg) (dz dov : UInt32) :
    (emitAlu32RegToBuf b ver op dst src dz dov).bytes.size =
      b.bytes.size + 4 * measureAlu32RegWords ver op := by
  cases op <;> unfold emitAlu32RegToBuf measureAlu32RegWords <;> dsimp only
  all_goals try split
  all_goals simp [measureBcondWords]
  all_goals omega

/-- Exact closed-form word count for `endian`. -/
@[inline] def measureEndianWords : EndianKind → Nat
  | .le16 => 1
  | .le32 => 1
  | .le64 => 0
  | .be16 => 2
  | .be32 => 1
  | .be64 => 1

/-- Emit sBPF `endian` conversion directly into `CodeBuf`. -/
def emitEndianToBuf (b : CodeBuf) (kind : EndianKind) (dst : Reg) : CodeBuf :=
  let rd := gprOf dst
  match kind with
  | .le16 => b.emitArm64Word (encodeUxth64 rd rd)
  | .le32 => b.emitArm64Word (encodeMovReg32 rd rd)
  | .le64 => b
  | .be16 => (b.emitArm64Word (encodeRev16_32 rd rd)).emitArm64Word (encodeUxth64 rd rd)
  | .be32 => b.emitArm64Word (encodeRev32 rd rd)
  | .be64 => b.emitArm64Word (encodeRev64 rd rd)

@[simp] theorem emitEndianToBuf_size (b : CodeBuf) (kind : EndianKind) (dst : Reg) :
    (emitEndianToBuf b kind dst).bytes.size = b.bytes.size + 4 * measureEndianWords kind := by
  cases kind <;> simp [emitEndianToBuf, measureEndianWords] <;> omega

/-! ## 6. Zero-Check `xFrameTop` (`x20`) Frame Accesses & Fast Window Accesses -/

/-- Exact closed-form word count for `emitFastFrameLoadToBuf` (1 word for `[-256, -1]`, 2 for `[-4096, -257]`). -/
@[inline] def measureFastFrameLoadWords (off : Int16) : Nat :=
  let v := off.toInt
  if -256 ≤ v && v ≤ 255 then 1
  else if -4095 ≤ v && v < -256 then 2
  else if 256 ≤ v && v ≤ 4095 then 2
  else measureMovImm64Words (sextInt64 v) + 2

/-- Emit zero-check `xFrameTop` (`x20`) stack load directly into `CodeBuf` (`1` `LDUR` for `[-256, -1]`). -/
def emitFastFrameLoadToBuf (b : CodeBuf) (w : MemWidth) (dst : Reg) (off : Int16) : CodeBuf :=
  let rd := gprOf dst
  let v := off.toInt
  if -256 ≤ v && v ≤ 255 then
    b.emitArm64Word (encodeLdurWidth w rd xFrameTop (BitVec.ofInt 9 v))
  else if -4095 ≤ v && v < -256 then
    let b1 := b.emitArm64Word (encodeSubImm64 xTmp1 xFrameTop (BitVec.ofNat 12 (-v).toNat))
    b1.emitArm64Word (encodeLoadWidth w rd xTmp1 0#12)
  else if 256 ≤ v && v ≤ 4095 then
    let b1 := b.emitArm64Word (encodeAddImm64 xTmp1 xFrameTop (BitVec.ofNat 12 v.toNat))
    b1.emitArm64Word (encodeLoadWidth w rd xTmp1 0#12)
  else
    let b1 := emitMovImm64ToBuf b xTmp1 (sextInt64 v)
    let b2 := b1.emitArm64Word (encodeAddReg64 xTmp1 xFrameTop xTmp1)
    b2.emitArm64Word (encodeLoadWidth w rd xTmp1 0#12)

@[simp] theorem emitFastFrameLoadToBuf_size (b : CodeBuf) (w : MemWidth) (dst : Reg) (off : Int16) :
    (emitFastFrameLoadToBuf b w dst off).bytes.size =
      b.bytes.size + 4 * measureFastFrameLoadWords off := by
  unfold emitFastFrameLoadToBuf measureFastFrameLoadWords
  dsimp only
  split
  · simp
  · split
    · simp
    · split <;> simp <;> omega

/-- Exact closed-form word count for `emitFastFrameStoreRegToBuf`. -/
@[inline] def measureFastFrameStoreRegWords (off : Int16) : Nat :=
  measureFastFrameLoadWords off

/-- Emit zero-check `xFrameTop` (`x20`) stack register store (`1` `STUR` for `[-256, -1]`). -/
def emitFastFrameStoreRegToBuf (b : CodeBuf) (w : MemWidth) (src : Reg) (off : Int16) : CodeBuf :=
  let rs := gprOf src
  let v := off.toInt
  if -256 ≤ v && v ≤ 255 then
    b.emitArm64Word (encodeSturWidth w rs xFrameTop (BitVec.ofInt 9 v))
  else if -4095 ≤ v && v < -256 then
    let b1 := b.emitArm64Word (encodeSubImm64 xTmp1 xFrameTop (BitVec.ofNat 12 (-v).toNat))
    b1.emitArm64Word (encodeStoreWidth w rs xTmp1 0#12)
  else if 256 ≤ v && v ≤ 4095 then
    let b1 := b.emitArm64Word (encodeAddImm64 xTmp1 xFrameTop (BitVec.ofNat 12 v.toNat))
    b1.emitArm64Word (encodeStoreWidth w rs xTmp1 0#12)
  else
    let b1 := emitMovImm64ToBuf b xTmp1 (sextInt64 v)
    let b2 := b1.emitArm64Word (encodeAddReg64 xTmp1 xFrameTop xTmp1)
    b2.emitArm64Word (encodeStoreWidth w rs xTmp1 0#12)

@[simp] theorem emitFastFrameStoreRegToBuf_size (b : CodeBuf) (w : MemWidth) (src : Reg) (off : Int16) :
    (emitFastFrameStoreRegToBuf b w src off).bytes.size =
      b.bytes.size + 4 * measureFastFrameStoreRegWords off := by
  unfold emitFastFrameStoreRegToBuf measureFastFrameStoreRegWords measureFastFrameLoadWords
  dsimp only
  split
  · simp
  · split
    · simp
    · split <;> simp <;> omega

/-- Exact closed-form word count for `emitFastFrameStoreImmToBuf` (`XZR` fast path for `imm == 0`!). -/
@[inline] def measureFastFrameStoreImmWords (off : Int16) (imm : Int32) : Nat :=
  (if imm == 0 then 0 else measureMovImm64Words (sext32To64 imm)) + measureFastFrameLoadWords off

/-- Emit zero-check `xFrameTop` (`x20`) stack immediate store (`STUR XZR` in 1 word when `imm == 0`!). -/
def emitFastFrameStoreImmToBuf (b : CodeBuf) (w : MemWidth) (off : Int16) (imm : Int32) : CodeBuf :=
  let (b0, valReg) :=
    if imm == 0 then (b, 31#5)
    else (emitMovImm64ToBuf b xTmp2 (sext32To64 imm), xTmp2)
  let v := off.toInt
  if -256 ≤ v && v ≤ 255 then
    b0.emitArm64Word (encodeSturWidth w valReg xFrameTop (BitVec.ofInt 9 v))
  else if -4095 ≤ v && v < -256 then
    let b1 := b0.emitArm64Word (encodeSubImm64 xTmp1 xFrameTop (BitVec.ofNat 12 (-v).toNat))
    b1.emitArm64Word (encodeStoreWidth w valReg xTmp1 0#12)
  else if 256 ≤ v && v ≤ 4095 then
    let b1 := b0.emitArm64Word (encodeAddImm64 xTmp1 xFrameTop (BitVec.ofNat 12 v.toNat))
    b1.emitArm64Word (encodeStoreWidth w valReg xTmp1 0#12)
  else
    let b1 := emitMovImm64ToBuf b0 xTmp1 (sextInt64 v)
    let b2 := b1.emitArm64Word (encodeAddReg64 xTmp1 xFrameTop xTmp1)
    b2.emitArm64Word (encodeStoreWidth w valReg xTmp1 0#12)

@[simp] theorem emitFastFrameStoreImmToBuf_size (b : CodeBuf) (w : MemWidth) (off : Int16) (imm : Int32) :
    (emitFastFrameStoreImmToBuf b w off imm).bytes.size =
      b.bytes.size + 4 * measureFastFrameStoreImmWords off imm := by
  unfold emitFastFrameStoreImmToBuf measureFastFrameStoreImmWords measureFastFrameLoadWords
  dsimp only
  cases _h0 : (imm == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · simp; omega
    · split
      · simp; omega
      · split <;> simp <;> omega
  · simp only [↓reduceIte]
    split
    · simp
    · split
      · simp
      · split <;> simp <;> omega

/-- Exact closed-form word count for `emitFrameBumpToBuf` (updates both `r10` and `xFrameTop`). -/
@[inline] def measureFrameBumpWords (delta : Int32) : Nat :=
  let v := delta.toInt
  if v == 0 then 0
  else if 0 < v && v < 4096 then 2
  else if -4096 < v && v < 0 then 2
  else if isPageStep v then 2
  else measureMovImm64Words (sext32To64 delta) + 2

/-- Emit dynamic stack frame bump (`r10 += delta; xFrameTop += delta`). -/
def emitFrameBumpToBuf (b : CodeBuf) (delta : Int32) : CodeBuf :=
  let r10 := gprOf 10
  let v := delta.toInt
  if v == 0 then b
  else if 0 < v && v < 4096 then
    let imm12 := BitVec.ofNat 12 v.toNat
    (b.emitArm64Word (encodeAddImm64 r10 r10 imm12)).emitArm64Word
      (encodeAddImm64 xFrameTop xFrameTop imm12)
  else if -4096 < v && v < 0 then
    let imm12 := BitVec.ofNat 12 (-v).toNat
    (b.emitArm64Word (encodeSubImm64 r10 r10 imm12)).emitArm64Word
      (encodeSubImm64 xFrameTop xFrameTop imm12)
  else if isPageStep v then
    (b.emitArm64Word (encodeAddPage r10 r10 v)).emitArm64Word (encodeAddPage xFrameTop xFrameTop v)
  else
    let b1 := emitMovImm64ToBuf b xTmp1 (sext32To64 delta)
    let b2 := b1.emitArm64Word (encodeAddReg64 r10 r10 xTmp1)
    b2.emitArm64Word (encodeAddReg64 xFrameTop xFrameTop xTmp1)

@[simp] theorem emitFrameBumpToBuf_size (b : CodeBuf) (delta : Int32) :
    (emitFrameBumpToBuf b delta).bytes.size = b.bytes.size + 4 * measureFrameBumpWords delta := by
  unfold emitFrameBumpToBuf measureFrameBumpWords
  dsimp only
  (repeat' split) <;> simp <;> omega

/-- Byte alignment scale (`1, 2, 4, 8`) of `MemWidth` for ARMv8-A scaled unsigned offset `LDR`/`STR`. -/
@[inline] def memWidthScale : MemWidth → Nat
  | .b1 => 1 | .b2 => 2 | .b4 => 4 | .b8 => 8

/-- Exact closed-form word count for 1-instruction `fastWinLoad` / `fastWinStoreReg`. -/
@[inline] def measureFastWinAccessWords (w : MemWidth) (delta : Nat) : Nat :=
  let sc := memWidthScale w
  if delta % sc == 0 && delta / sc < 4096 then 1
  else if delta < 256 then 1
  else if delta < 4096 then 2
  else measureMovImm64Words (UInt64.ofNat delta) + 2

/-- Emit 1-instruction windowed load `[xWin, #delta]` directly into `CodeBuf` (`0` guards!).
    Uses `dst` itself as the scratch address register whenever `dst ≠ winReg` so `xTmp1` is never clobbered. -/
def emitFastWinLoadToBuf (b : CodeBuf) (winReg : BitVec 5) (w : MemWidth) (dst : BitVec 5) (delta : Nat) :
    CodeBuf :=
  let sc := memWidthScale w
  let tmp := if dst == winReg then xTmp1 else dst
  if delta % sc == 0 && delta / sc < 4096 then
    b.emitArm64Word (encodeLoadWidth w dst winReg (BitVec.ofNat 12 (delta / sc)))
  else if delta < 256 then
    b.emitArm64Word (encodeLdurWidth w dst winReg (BitVec.ofNat 9 delta))
  else if delta < 4096 then
    let b1 := b.emitArm64Word (encodeAddImm64 tmp winReg (BitVec.ofNat 12 delta))
    b1.emitArm64Word (encodeLoadWidth w dst tmp 0#12)
  else
    let b1 := emitMovImm64ToBuf b tmp (UInt64.ofNat delta)
    let b2 := b1.emitArm64Word (encodeAddReg64 tmp winReg tmp)
    b2.emitArm64Word (encodeLoadWidth w dst tmp 0#12)

/-- Emit 1-instruction windowed register store `[xWin, #delta]` directly into `CodeBuf` (`0` guards!). -/
def emitFastWinStoreRegToBuf (b : CodeBuf) (winReg : BitVec 5) (w : MemWidth) (src : BitVec 5) (delta : Nat) :
    CodeBuf :=
  let sc := memWidthScale w
  if delta % sc == 0 && delta / sc < 4096 then
    b.emitArm64Word (encodeStoreWidth w src winReg (BitVec.ofNat 12 (delta / sc)))
  else if delta < 256 then
    b.emitArm64Word (encodeSturWidth w src winReg (BitVec.ofNat 9 delta))
  else if delta < 4096 then
    let b1 := b.emitArm64Word (encodeAddImm64 xTmp1 winReg (BitVec.ofNat 12 delta))
    b1.emitArm64Word (encodeStoreWidth w src xTmp1 0#12)
  else
    let b1 := emitMovImm64ToBuf b xTmp1 (UInt64.ofNat delta)
    let b2 := b1.emitArm64Word (encodeAddReg64 xTmp1 winReg xTmp1)
    b2.emitArm64Word (encodeStoreWidth w src xTmp1 0#12)

/-- The scaled field counts accesses, including byte deltas above 4095.
    Both directions must select the same one-word addressing mode. -/
theorem fastWin_scaled (b : CodeBuf) (w : MemWidth) (rt rn : BitVec 5) (d : Nat)
    (aligned : d % memWidthScale w = 0) (fits : d / memWidthScale w < 4096) :
    measureFastWinAccessWords w d = 1 ∧
    emitFastWinLoadToBuf b rn w rt d =
      b.emitArm64Word (encodeLoadWidth w rt rn (BitVec.ofNat 12 (d / memWidthScale w))) ∧
    emitFastWinStoreRegToBuf b rn w rt d =
      b.emitArm64Word (encodeStoreWidth w rt rn (BitVec.ofNat 12 (d / memWidthScale w))) := by
  simp [measureFastWinAccessWords, emitFastWinLoadToBuf, emitFastWinStoreRegToBuf, aligned, fits]

/-- Windows are based at their low address. A small non-aligned byte
    displacement fits the nonnegative half of the signed imm9 field. -/
theorem fastWin_unscaled (b : CodeBuf) (w : MemWidth) (rt rn : BitVec 5) (d : Nat)
    (unaligned : d % memWidthScale w ≠ 0) (fits : d < 256) :
    measureFastWinAccessWords w d = 1 ∧
    emitFastWinLoadToBuf b rn w rt d =
      b.emitArm64Word (encodeLdurWidth w rt rn (BitVec.ofNat 9 d)) ∧
    emitFastWinStoreRegToBuf b rn w rt d =
      b.emitArm64Word (encodeSturWidth w rt rn (BitVec.ofNat 9 d)) := by
  simp [measureFastWinAccessWords, emitFastWinLoadToBuf, emitFastWinStoreRegToBuf, unaligned, fits]

#trjitt_verify_axioms fastWin_scaled
#trjitt_verify_axioms fastWin_unscaled

@[inline] def measureFastWinStoreImmWords (w : MemWidth) (delta : Nat) (imm : Int32) : Nat :=
  (if imm == 0 then 0 else measureMovImm64Words (sext32To64 imm)) + measureFastWinAccessWords w delta

/-- Emit windowed immediate store `[xWin, #delta] := imm` (`XZR` fast path when `imm == 0`!). -/
def emitFastWinStoreImmToBuf (b : CodeBuf) (winReg : BitVec 5) (w : MemWidth) (delta : Nat) (imm : Int32) :
    CodeBuf :=
  if imm == 0 then
    emitFastWinStoreRegToBuf b winReg w 31#5 delta
  else
    let b1 := emitMovImm64ToBuf b xTmp2 (sext32To64 imm)
    emitFastWinStoreRegToBuf b1 winReg w xTmp2 delta

@[simp] theorem emitFastWinLoadToBuf_size (b : CodeBuf) (wr : BitVec 5) (w : MemWidth)
    (dst : BitVec 5) (delta : Nat) :
    (emitFastWinLoadToBuf b wr w dst delta).bytes.size =
      b.bytes.size + 4 * measureFastWinAccessWords w delta := by
  unfold emitFastWinLoadToBuf measureFastWinAccessWords
  dsimp only
  (repeat' split) <;> simp <;> omega

@[simp] theorem emitFastWinStoreRegToBuf_size (b : CodeBuf) (wr : BitVec 5) (w : MemWidth)
    (src : BitVec 5) (delta : Nat) :
    (emitFastWinStoreRegToBuf b wr w src delta).bytes.size =
      b.bytes.size + 4 * measureFastWinAccessWords w delta := by
  unfold emitFastWinStoreRegToBuf measureFastWinAccessWords
  dsimp only
  (repeat' split) <;> simp <;> omega

@[simp] theorem emitFastWinStoreImmToBuf_size (b : CodeBuf) (wr : BitVec 5) (w : MemWidth)
    (delta : Nat) (imm : Int32) :
    (emitFastWinStoreImmToBuf b wr w delta imm).bytes.size =
      b.bytes.size + 4 * measureFastWinStoreImmWords w delta imm := by
  unfold emitFastWinStoreImmToBuf measureFastWinStoreImmWords
  split <;> simp <;> omega

/-! ## 7. Dual-Window Guard (`WindowGuardPlan`) with Read-Only `.rodata` & `span == 4096` Support -/

/-- Exact closed-form word count for checking `span ≤ xTmp3` (`C=1` iff `span ≤ xTmp3`, `LO` on miss). -/
@[inline] def measureCheckSpanLeWords (span : UInt32) : Nat :=
  let s := span.toNat
  if s < 4096 then 1
  else if s % 4096 == 0 && s / 4096 < 4096 then 1
  else measureMovImm64Words span.toUInt64 + 1

/-- Emit `CMP xTmp3, span` (`SUBS XZR, xTmp3, span`) so `B.LO` triggers iff `xTmp3 <u span`
    (so `xTmp3 == span`, including `span == 4096`, SUCCEEDS in 1 `SUBS #1, LSL #12`!). -/
def emitCmpSpanToBuf (b : CodeBuf) (span : UInt32) : CodeBuf :=
  let s := span.toNat
  if s < 4096 then
    b.emitArm64Word (encodeCmpImm64 xTmp3 (BitVec.ofNat 12 s) 0#1)
  else if s % 4096 == 0 && s / 4096 < 4096 then
    b.emitArm64Word (encodeCmpImm64 xTmp3 (BitVec.ofNat 12 (s / 4096)) 1#1)
  else
    (emitMovImm64ToBuf b xTmp2 span.toUInt64).emitArm64Word (encodeCmpReg64 xTmp3 xTmp2)

@[simp] theorem emitCmpSpanToBuf_size (b : CodeBuf) (span : UInt32) :
    (emitCmpSpanToBuf b span).bytes.size = b.bytes.size + 4 * measureCheckSpanLeWords span := by
  unfold emitCmpSpanToBuf measureCheckSpanLeWords
  dsimp only
  split
  · simp
  · split <;> simp <;> omega

/-- Measure one region probe (`baseImm2 ∈ {2,3,4}` for stack/heap/input) in `emitWindowGuardToBuf`.
    When `checkGap = true` (sBPF v0 stack guard gaps), adds 4 words rejecting windows overlapping odd frames. -/
@[inline] def measureRegionProbeWords (span : UInt32) (checkGap : Bool) (isLast : Bool) : Nat :=
  -- 1. `MOVZ xTmp2, #regionHi, LSL #32`
  -- 2. `SUBS xTmp2, xTmp1, xTmp2` (`C=0` if `vaddr < base`)
  -- 3. `B.LO next`
  -- 4. `LDP xWin, xTmp3, [xCtx, #pairOff]` (loads `(ptr, len)` or `(wptr, wlen)`)
  -- 5. `SUBS xTmp3, xTmp3, xTmp2` (`len - off`, `C=0` if `off > len`)
  -- 6. `B.LO next`
  -- 7.. `emitCmpSpanToBuf span` (`C=0` if `len - off < span`; `<=` passes when `len - off == span`!)
  -- +1 `B.LO next`
  -- [optional gap check: 4 words if `checkGap`: `ADD xTmp3, xTmp2, #span-1` / test bit 12]
  -- +1 `ADD xWin, xWin, xTmp2`
  -- +1 `B done` (omitted on `isLast`? wait: on miss jumps to `coldDeoptTarget`, so no `B done` on last!)
  let cmpW := measureCheckSpanLeWords span
  let gapW := if checkGap then (if span.toNat ≤ 4096 then 4 else 5) else 0
  let tailW := if isLast then 1 else 2
  7 + cmpW + gapW + tailW

/-- Exact closed-form word count for `emitWindowGuardToBuf` (1-branch miss -> `coldDeoptTarget`).
    - When `g.writable = false`: checks `stack` (`+0x78`), `input` (`+0x98`), `heap` (`+0x88`), AND
      `.rodata` (`+0x68`, `rodata_vaddr` at `+0xA8` or `0` on `v3`) using `*_ptr/*_len`!
    - When `g.writable = true`: checks `stack` (`+0xC8`), `input` (`+0xE8`), `heap` (`+0xD8`)
      using `*_wptr/*_wlen` (so read-only regions automatically miss to `coldDeoptTarget`)! -/
def measureWindowGuardWords (_ver : Version) (cfg : AgaveConfig) (g : WindowGuardPlan) : Nat :=
  let addrW := measureAddImm64DeltaWords xTmp1 (gprOf g.baseReg) g.minOff
  let checkGap := cfg.enableStackFrameGaps && cfg.stackFrameSize == 4096
  let stackW := measureRegionProbeWords g.span checkGap false
  let inputW := measureRegionProbeWords g.span false false
  if g.writable then
    let heapW := measureRegionProbeWords g.span false true
    -- On miss of last probe, jumps directly to `coldDeoptTarget` (0 extra words!)
    addrW + stackW + inputW + heapW
  else
    let heapW := measureRegionProbeWords g.span false false
    -- `.rodata` probe: `LDR xTmp2, [xCtx, #0xA8]` (or `MOVZ xTmp2, #0` if `lowerRodataVaddr`) + 6 + cmpW + 1
    let rodataW := 7 + measureCheckSpanLeWords g.span + 1
    addrW + stackW + inputW + heapW + rodataW

/-- Emit a single region probe (base `regionHi << 32`, ctx pair `pairImm7`, miss branch `missWords` ahead
    or directly to `coldDeoptTarget` when `isLast = true`, success branch `doneWords` ahead when `!isLast`). -/
def emitRegionProbeToBuf (b : CodeBuf) (winReg : BitVec 5) (regionHi : BitVec 16)
    (pairImm7 : BitVec 7) (span : UInt32) (checkGap : Bool) (isLast : Bool)
    (doneWords : Nat) (coldDeoptTarget : UInt32) : CodeBuf :=
  let cmpW := measureCheckSpanLeWords span
  let gapW := if checkGap then (if span.toNat ≤ 4096 then 4 else 5) else 0
  let tailW := if isLast then 1 else 2
  -- Total words from start of this probe = 7 + cmpW + gapW + tailW.
  -- Word indices:
  --  0: MOVZ xTmp2, #regionHi, LSL #32
  --  1: SUBS xTmp2, xTmp1, xTmp2
  --  2: B.LO miss  (distance = (7 + cmpW + gapW + tailW) - 2 = 5 + cmpW + gapW + tailW)
  --  3: LDP winReg, xTmp3, [xCtx, #pairImm7*8]
  --  4: SUBS xTmp3, xTmp3, xTmp2
  --  5: B.LO miss  (distance = 2 + cmpW + gapW + tailW)
  --  6 .. 6+cmpW-1: emitCmpSpanToBuf span
  --  6+cmpW: B.LO miss (distance = 1 + gapW + tailW)
  let missAt2 := BitVec.ofInt 19 (Int.ofNat (5 + cmpW + gapW + tailW))
  let missAt5 := BitVec.ofInt 19 (Int.ofNat (2 + cmpW + gapW + tailW))
  let missAt6 := BitVec.ofInt 19 (Int.ofNat (1 + gapW + tailW))
  let emitMiss (b' : CodeBuf) (imm : BitVec 19) : CodeBuf :=
    if isLast then emitBcondToTarget b' Cond.cc coldDeoptTarget true
    else b'.emitArm64Word (encodeBcond Cond.cc imm)
  let b1 := b.emitArm64Word (encodeMovz64 xTmp2 regionHi 2#2)
  let b2 := b1.emitArm64Word (encodeSubsReg64 xTmp2 xTmp1 xTmp2)
  let b3 := emitMiss b2 missAt2
  let b4 := b3.emitArm64Word (encodeLdp64Signed winReg xTmp3 xCtx pairImm7)
  let b5 := b4.emitArm64Word (encodeSubsReg64 xTmp3 xTmp3 xTmp2)
  let b6 := emitMiss b5 missAt5
  let b7 := emitCmpSpanToBuf b6 span
  let b8 := emitMiss b7 missAt6
  let b9 :=
    if checkGap then
      -- Reject if `off` OR `off + span - 1` lies in an odd 4 KiB stack frame (bit 12 set),
      -- or if `span > 4096` (conservatively deopt to slow path).
      if span.toNat ≤ 4096 then
        let spanSub1 := if span.toNat == 0 then 0 else span.toNat - 1
        let ba := b8.emitArm64Word (encodeAddImm64 xTmp3 xTmp2 (BitVec.ofNat 12 spanSub1))
        let bb := ba.emitArm64Word (encodeOrrReg64 xTmp3 xTmp3 xTmp2)
        let bc := bb.emitArm64Word (encodeUbfx64 xTmp3 xTmp3 12 1)
        if isLast then emitCbnzToTarget bc xTmp3 coldDeoptTarget true
        else bc.emitArm64Word (encodeCbnz64 xTmp3 (BitVec.ofInt 19 (Int.ofNat (1 + tailW))))
      else
        -- Span > 4096 with stack gaps: always miss stack probe to cold deopt
        let ba := b8.emitArm64Word encodeNop
        let bb := ba.emitArm64Word encodeNop
        let bc := bb.emitArm64Word encodeNop
        let bd := bc.emitArm64Word encodeNop
        if isLast then emitBToTarget bd coldDeoptTarget
        else bd.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat (1 + tailW))))
    else b8
  let b10 := b9.emitArm64Word (encodeAddReg64 winReg winReg xTmp2)
  if isLast then b10
  else b10.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat doneWords)))

@[simp] theorem emitRegionProbeToBuf_size (b : CodeBuf) (wr : BitVec 5) (rhi : BitVec 16)
    (p7 : BitVec 7) (span : UInt32) (cg il : Bool) (dw : Nat) (cold : UInt32) :
    (emitRegionProbeToBuf b wr rhi p7 span cg il dw cold).bytes.size =
      b.bytes.size + 4 * measureRegionProbeWords span cg il := by
  unfold emitRegionProbeToBuf measureRegionProbeWords
  dsimp only
  cases cg <;> cases il <;> simp [measureBcondWords] <;> try omega
  all_goals (split <;> simp [measureBcondWords] <;> omega)

/-- Emit dual-window 1-branch guard for `WindowGuardPlan`:
    - `writable = false`: checks `stack` (`+0x78`), `input` (`+0x98`), `heap` (`+0x88`), `.rodata` (`+0x68`).
    - `writable = true`: checks `stack` (`+0xC8`), `input` (`+0xE8`), `heap` (`+0xD8`).
    On hit, `xWin0`/`xWin1` holds the exact host base pointer `region_ptr + (baseReg + minOff - region_vaddr)`
    with `span` valid bytes (`<=` bound, so `span == 4096` succeeds!). On miss, jumps straight to
    `coldDeoptTarget` (island-local `imm19`-near cold deopt slice). -/
def emitWindowGuardToBuf (b : CodeBuf) (ver : Version) (cfg : AgaveConfig)
    (g : WindowGuardPlan) (coldDeoptTarget : UInt32) : CodeBuf :=
  let winReg := winRegOf g.winSlot
  let b0 := emitAddImm64DeltaToBuf b xTmp1 (gprOf g.baseReg) g.minOff
  let checkGap := cfg.enableStackFrameGaps && cfg.stackFrameSize == 4096
  let inputW := measureRegionProbeWords g.span false false
  if g.writable then
    let heapW := measureRegionProbeWords g.span false true
    let b1 := emitRegionProbeToBuf b0 winReg 2#16 25#7 g.span checkGap false (1 + inputW + heapW) coldDeoptTarget
    let b2 := emitRegionProbeToBuf b1 winReg 4#16 29#7 g.span false    false (1 + heapW)          coldDeoptTarget
    emitRegionProbeToBuf           b2 winReg 3#16 27#7 g.span false    true  0                    coldDeoptTarget
  else
    let heapW := measureRegionProbeWords g.span false false
    let rodataW := 7 + measureCheckSpanLeWords g.span + 1
    let b1 := emitRegionProbeToBuf b0 winReg 2#16 15#7 g.span checkGap false (1 + inputW + heapW + rodataW) coldDeoptTarget
    let b2 := emitRegionProbeToBuf b1 winReg 4#16 19#7 g.span false    false (1 + heapW + rodataW)          coldDeoptTarget
    let b3 := emitRegionProbeToBuf b2 winReg 3#16 17#7 g.span false    false (1 + rodataW)                  coldDeoptTarget
    -- Final read-only `.rodata` probe (`+0x68/+0x70`, `imm7 = 13`, `rodata_vaddr` at `+0xA8`, `imm12 = 21`)
    let r1 :=
      if ver.lowerRodataVaddr then b3.emitArm64Word (encodeMovz64 xTmp2 0#16 0#2)
      else b3.emitArm64Word (encodeLdr64 xTmp2 xCtx 21#12)
    let r2 := r1.emitArm64Word (encodeSubsReg64 xTmp2 xTmp1 xTmp2)
    let r3 := emitBcondToTarget r2 Cond.cc coldDeoptTarget true
    let r4 := r3.emitArm64Word (encodeLdp64Signed winReg xTmp3 xCtx 13#7)
    let r5 := r4.emitArm64Word (encodeSubsReg64 xTmp3 xTmp3 xTmp2)
    let r6 := emitBcondToTarget r5 Cond.cc coldDeoptTarget true
    let r7 := emitCmpSpanToBuf r6 g.span
    let r8 := emitBcondToTarget r7 Cond.cc coldDeoptTarget true
    r8.emitArm64Word (encodeAddReg64 winReg winReg xTmp2)

@[simp] theorem emitWindowGuardToBuf_size (b : CodeBuf) (ver : Version) (cfg : AgaveConfig)
    (g : WindowGuardPlan) (cold : UInt32) :
    (emitWindowGuardToBuf b ver cfg g cold).bytes.size =
      b.bytes.size + 4 * measureWindowGuardWords ver cfg g := by
  unfold emitWindowGuardToBuf measureWindowGuardWords
  dsimp only
  cases g.writable
  · cases ver.lowerRodataVaddr <;> simp [measureBcondWords] <;> omega
  · simp; omega

/-- Exact closed-form word count of `emitWindowGuardWithExtToBuf` (flat 4-region probes +
    `ext_regions` fast resolution tail for `direct_mapping` accounts). -/
def measureWindowGuardWithExtWords (_ver : Version) (cfg : AgaveConfig) (g : WindowGuardPlan) : Nat :=
  let baseW := measureAddImm64DeltaWords xTmp1 (gprOf g.baseReg) g.minOff
  let checkGap := cfg.enableStackFrameGaps && cfg.stackFrameSize == 4096
  let stackW := measureRegionProbeWords g.span checkGap false
  let inputW := measureRegionProbeWords g.span false false
  let heapW  := measureRegionProbeWords g.span false false
  let extW   := 7 + measureMovImm64Words g.span.toUInt64
  if g.writable then
    baseW + stackW + inputW + heapW + extW
  else
    let rodataW := 9 + measureCheckSpanLeWords g.span
    baseW + stackW + inputW + heapW + rodataW + extW

/-- Emit dual-window 1-branch guard with `direct_mapping` `ext_regions` fast resolution:
    - First probes the 4 standard flat regions (`stack`, `input`, `heap`, and `.rodata` if `!writable`).
    - On flat miss, checks `ctx->ext_regions_count` (`+0x110`): if `0`, jumps immediately to
      `coldDeoptTarget`; otherwise calls shared `extHelperTarget` (`helperResolveWindowExtLoad` /
      `helperResolveWindowExtStore`, preserving `x30` & all guest/window regs) to resolve
      `[baseReg + minOff, baseReg + minOff + span)` directly into `xWin0`/`xWin1`!
    - Thus `direct_mapping` (`10 × 1 MB`) executes straight-line 1-instruction `[xWin + delta]`
      loads/stores at full native speed and ONLY deopts on true OOB / RO / COW traps. -/
def emitWindowGuardWithExtToBuf (b : CodeBuf) (ver : Version) (cfg : AgaveConfig)
    (g : WindowGuardPlan) (extHelperTarget coldDeoptTarget : UInt32) : CodeBuf :=
  let winReg := winRegOf g.winSlot
  let b0 := emitAddImm64DeltaToBuf b xTmp1 (gprOf g.baseReg) g.minOff
  let checkGap := cfg.enableStackFrameGaps && cfg.stackFrameSize == 4096
  let inputW := measureRegionProbeWords g.span false false
  let heapW  := measureRegionProbeWords g.span false false
  let extW   := 7 + measureMovImm64Words g.span.toUInt64
  let emitTryExt (bIn : CodeBuf) : CodeBuf :=
    let e1 := bIn.emitArm64Word (encodeLdr64 xTmp2 xCtx 34#12)
    let e2 := emitCbzToTarget e1 xTmp2 coldDeoptTarget true
    let e3 := emitMovImm64ToBuf e2 xTmp2 g.span.toUInt64
    let e4 := e3.emitArm64Word (encodeStp64Pre 30#5 31#5 31#5 (BitVec.ofInt 7 (-2)))
    let e5 := emitBlToTarget e4 extHelperTarget
    let e6 := e5.emitArm64Word (encodeLdp64Post 30#5 31#5 31#5 2#7)
    let e7 := emitCbzToTarget e6 xTmp1 coldDeoptTarget true
    e7.emitArm64Word (encodeMovReg64 winReg xTmp1)
  if g.writable then
    let b1 := emitRegionProbeToBuf b0 winReg 2#16 25#7 g.span checkGap false (1 + inputW + heapW + extW) coldDeoptTarget
    let b2 := emitRegionProbeToBuf b1 winReg 4#16 29#7 g.span false    false (1 + heapW + extW)          coldDeoptTarget
    let b3 := emitRegionProbeToBuf b2 winReg 3#16 27#7 g.span false    false (1 + extW)                  coldDeoptTarget
    emitTryExt b3
  else
    let cmpW := measureCheckSpanLeWords g.span
    let rodataW := 9 + cmpW
    let b1 := emitRegionProbeToBuf b0 winReg 2#16 15#7 g.span checkGap false (1 + inputW + heapW + rodataW + extW) coldDeoptTarget
    let b2 := emitRegionProbeToBuf b1 winReg 4#16 19#7 g.span false    false (1 + heapW + rodataW + extW)          coldDeoptTarget
    let b3 := emitRegionProbeToBuf b2 winReg 3#16 17#7 g.span false    false (1 + rodataW + extW)                  coldDeoptTarget
    let r1 :=
      if ver.lowerRodataVaddr then b3.emitArm64Word (encodeMovz64 xTmp2 0#16 0#2)
      else b3.emitArm64Word (encodeLdr64 xTmp2 xCtx 21#12)
    let r2 := r1.emitArm64Word (encodeSubsReg64 xTmp2 xTmp1 xTmp2)
    let r3 := r2.emitArm64Word (encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (7 + cmpW))))
    let r4 := r3.emitArm64Word (encodeLdp64Signed winReg xTmp3 xCtx 13#7)
    let r5 := r4.emitArm64Word (encodeSubsReg64 xTmp3 xTmp3 xTmp2)
    let r6 := r5.emitArm64Word (encodeBcond Cond.cc (BitVec.ofInt 19 (Int.ofNat (4 + cmpW))))
    let r7 := emitCmpSpanToBuf r6 g.span
    let r8 := r7.emitArm64Word (encodeBcond Cond.cc 3#19)
    let r9 := r8.emitArm64Word (encodeAddReg64 winReg winReg xTmp2)
    let r10 := r9.emitArm64Word (encodeB (BitVec.ofInt 26 (Int.ofNat (1 + extW))))
    emitTryExt r10

@[simp] theorem emitWindowGuardWithExtToBuf_size (b : CodeBuf) (ver : Version) (cfg : AgaveConfig)
    (g : WindowGuardPlan) (extH cold : UInt32) :
    (emitWindowGuardWithExtToBuf b ver cfg g extH cold).bytes.size =
      b.bytes.size + 4 * measureWindowGuardWithExtWords ver cfg g := by
  unfold emitWindowGuardWithExtToBuf measureWindowGuardWithExtWords
  dsimp only
  cases g.writable
  · cases ver.lowerRodataVaddr <;> simp [measureBcondWords] <;> omega
  · simp [measureBcondWords]; omega

/-! ### 7B. Single-Source 5-Entry Indexed Region Table `WinGuard` (10 words) -/

/-- Size in bytes of one 5-entry `(adj_base, eff_len)` region table (`5 × 16 B = 80 B`). -/
abbrev arm64RegionTableBytes : Nat := 80

/-- Total 16-byte-aligned stack reservation for both `roTbl` and `wrTbl` (`2 × 80 B = 160 B`). -/
abbrev arm64RegionTablesTotalBytes : Nat := 160

/-- Offset of `roTbl` (`[x29 + 0 .. 80)`) and `wrTbl` (`[x29 + 80 .. 160)`) anchored at `x29` (FP). -/
abbrev arm64RoWinTblOff : Nat := 0
abbrev arm64WrWinTblOff : Nat := 80

/-- Emit ARMv8-A code populating one 16-byte table slot `[tblBase + tblOff + tag * 16]`
    from `(ptrCtxOff, lenCtxOff)` in `xCtx` (`x0`), clamping `eff_len := 0` when `len > 2^32`
    (or when `checkRoVaddr = true` and `ctx.rodata_vaddr ≠ tag * 2^32`).
    Defaults `tblBase := 29#5` (`x29` permanent entry frame pointer, valid at ALL call depths
    and inside `helperSyscall`!). Clobbers only `xTmp1`, `xTmp2`, `xTmp3`, `xWin0`, and NZCV. -/
def emitArm64InitRegionSlot (b : CodeBuf) (tblOff : Nat) (tag : Nat)
    (ctxPairImm7 : BitVec 7) (checkRoVaddr : Bool := false) (tblBase : BitVec 5 := 29#5) : CodeBuf :=
  -- `LDP xTmp1, xTmp2, [xCtx, #ctxPairImm7 * 8]` -> `xTmp1 = host_ptr`, `xTmp2 = len`
  let b1 := b.emitArm64Word (encodeLdp64Signed xTmp1 xTmp2 xCtx ctxPairImm7)
  -- `MOVZ xTmp3, #1, LSL #32` (`0x1_0000_0000`)
  let b2 := b1.emitArm64Word (encodeMovz64 xTmp3 1#16 2#2)
  -- `CMP xTmp2, xTmp3; CSEL xTmp2, xTmp2, XZR, LS` (`eff_len := if len ≤ 2^32 then len else 0`)
  let b3 := b2.emitArm64Word (encodeCmpReg64 xTmp2 xTmp3)
  let b4 := b3.emitArm64Word (encodeCsel64 xTmp2 xTmp2 31#5 Cond.ls)
  let b5 :=
    if checkRoVaddr then
      -- `LDR xTmp3, [xCtx, #0xA8]` (`ctxOffRodataVaddr = 21 * 8`); verify `== tag << 32`
      let c1 := b4.emitArm64Word (encodeLdr64 xTmp3 xCtx 21#12)
      let c2 := c1.emitArm64Word (encodeMovz64 xWin0 (BitVec.ofNat 16 tag) 2#2)
      let c3 := c2.emitArm64Word (encodeCmpReg64 xTmp3 xWin0)
      c3.emitArm64Word (encodeCsel64 xTmp2 xTmp2 31#5 Cond.eq)
    else b4
  -- `adj_base := host_ptr - (tag << 32)` (no-op when `tag == 0`)
  let b6 :=
    if tag == 0 then b5
    else
      let d1 := b5.emitArm64Word (encodeMovz64 xTmp3 (BitVec.ofNat 16 tag) 2#2)
      d1.emitArm64Word (encodeSubReg64 xTmp1 xTmp1 xTmp3)
  -- `STP xTmp1, xTmp2, [tblBase, #(tblOff + tag * 16)]`
  let imm7 := BitVec.ofInt 7 (Int.ofNat ((tblOff + tag * 16) / 8))
  b6.emitArm64Word (encodeStp64Signed xTmp1 xTmp2 tblBase imm7)

/-- Emit ARMv8-A code populating one 16-byte table slot `[tblBase + tblOff + tag * 16]`
    from `(ptrCtxOff, lenCtxOff)` in `xCtx` (`x0`), clamping `eff_len := 0` when `len > 2^32`.
    `xWin0` holds `2^32` on entry and keeps it: it is the limit, the base of tag 1, and the address `checkRoVaddr` (for tag 1 alone)
    compares `ctx.rodata_vaddr` with.
    Defaults `tblBase := 29#5` (`x29` permanent entry frame pointer, valid at ALL call depths
    and inside `helperSyscall`!). Clobbers only `xTmp1`, `xTmp2`, `xTmp3`, and NZCV. -/
def emitRegionSlotWithLimit (b : CodeBuf) (tblOff : Nat) (tag : Nat)
    (ctxPairImm7 : BitVec 7) (checkRoVaddr : Bool := false) (tblBase : BitVec 5 := 29#5) : CodeBuf :=
  -- `LDP xTmp1, xTmp2, [xCtx, #ctxPairImm7 * 8]` -> `xTmp1 = host_ptr`, `xTmp2 = len`
  let b1 := b.emitArm64Word (encodeLdp64Signed xTmp1 xTmp2 xCtx ctxPairImm7)
  -- `CMP xTmp2, xWin0; CSEL xTmp2, xTmp2, XZR, LS` (`eff_len := if len ≤ 2^32 then len else 0`)
  let b3 := b1.emitArm64Word (encodeCmpReg64 xTmp2 xWin0)
  let b4 := b3.emitArm64Word (encodeCsel64 xTmp2 xTmp2 31#5 Cond.ls)
  let b5 :=
    if checkRoVaddr then
      -- `LDR xTmp3, [xCtx, #0xA8]` (`ctxOffRodataVaddr = 21 * 8`); verify `== 1 << 32`
      let c1 := b4.emitArm64Word (encodeLdr64 xTmp3 xCtx 21#12)
      let c3 := c1.emitArm64Word (encodeCmpReg64 xTmp3 xWin0)
      c3.emitArm64Word (encodeCsel64 xTmp2 xTmp2 31#5 Cond.eq)
    else b4
  -- `adj_base := host_ptr - (tag << 32)` (no-op when `tag == 0`)
  let b6 :=
    if tag == 0 then b5
    else if tag == 1 then b5.emitArm64Word (encodeSubReg64 xTmp1 xTmp1 xWin0)
    else
      let d1 := b5.emitArm64Word (encodeMovz64 xTmp3 (BitVec.ofNat 16 tag) 2#2)
      d1.emitArm64Word (encodeSubReg64 xTmp1 xTmp1 xTmp3)
  -- `STP xTmp1, xTmp2, [tblBase, #(tblOff + tag * 16)]`
  let imm7 := BitVec.ofInt 7 (Int.ofNat ((tblOff + tag * 16) / 8))
  b6.emitArm64Word (encodeStp64Signed xTmp1 xTmp2 tblBase imm7)

/-- Emit ARMv8-A initializer populating BOTH 5-entry tables `roTbl` (`[tblBase + roTblOff]`)
    and `wrTbl` (`[tblBase + wrTblOff]`) once in prologue and on syscall return
    (requires `roTblOff, wrTblOff` 16-byte aligned with `roTblOff + 80 ≤ 512`, `wrTblOff + 80 ≤ 512`).
    `2^32` is materialized once, in `xWin0`. -/
def emitArm64InitRegionTables (b : CodeBuf) (ver : Version) (cfg : AgaveConfig)
    (roTblOff wrTblOff : Nat) (tblBase : BitVec 5 := 29#5) : CodeBuf :=
  let zeroSlot (bIn : CodeBuf) (off : Nat) : CodeBuf :=
    bIn.emitArm64Word (encodeStp64Signed 31#5 31#5 tblBase (BitVec.ofInt 7 (Int.ofNat (off / 8))))
  let b := b.emitArm64Word (encodeMovz64 xWin0 1#16 2#2)
  -- `roTbl`: tag 0/1 = rodata (inactive slot zeroed), tag 2 = stack (zeroed if gaps), tag 3 = heap, tag 4 = input
  let b :=
    if ver.lowerRodataVaddr then
      let b := emitRegionSlotWithLimit b roTblOff 0 13#7 false tblBase  -- rodata (+0x68/+0x70) at tag 0
      zeroSlot b (roTblOff + 16)                                        -- tag 1 unused in v3
    else
      let b := zeroSlot b roTblOff                                      -- tag 0 unused in v0..v2
      emitRegionSlotWithLimit b roTblOff 1 13#7 true tblBase            -- rodata (+0x68/+0x70) at tag 1
  let b :=
    if cfg.enableStackFrameGaps then zeroSlot b (roTblOff + 32)
    else emitRegionSlotWithLimit b roTblOff 2 15#7 false tblBase        -- stack (+0x78/+0x80) at tag 2
  let b := emitRegionSlotWithLimit b roTblOff 3 17#7 false tblBase      -- heap  (+0x88/+0x90) at tag 3
  let b := emitRegionSlotWithLimit b roTblOff 4 19#7 false tblBase      -- input (+0x98/+0xA0) at tag 4
  -- `wrTbl`: tags 0, 1 always zeroed (rodata RO), tag 2 = stack_w (zeroed if gaps), tag 3 = heap_w, tag 4 = input_w
  let b := zeroSlot b wrTblOff
  let b := zeroSlot b (wrTblOff + 16)
  let b :=
    if cfg.enableStackFrameGaps then zeroSlot b (wrTblOff + 32)
    else emitRegionSlotWithLimit b wrTblOff 2 25#7 false tblBase        -- stack wptr/wlen (+0xC8/+0xD0)
  let b := emitRegionSlotWithLimit b wrTblOff 3 27#7 false tblBase      -- heap  wptr/wlen (+0xD8/+0xE0)
  emitRegionSlotWithLimit b wrTblOff 4 29#7 false tblBase               -- input wptr/wlen (+0xE8/+0xF0)

/-- The words of `emitArm64InitRegionTables`: 1 for the limit, 4 for an entry, 1 more for tag 1 and 2 more for a tag above it, 3 more for the check of the read-only address, 1 for an empty entry. -/
def measureArm64InitRegionTablesWords (ver : Version) (cfg : AgaveConfig) : Nat :=
  1 + (if ver.lowerRodataVaddr then 5 else 9) + (if cfg.enableStackFrameGaps then 1 else 6) + 12 + 2 + (if cfg.enableStackFrameGaps then 1 else 6) + 12

theorem emitArm64InitRegionTables_size (b : CodeBuf) (ver : Version) (cfg : AgaveConfig) (x y : Nat) (r : BitVec 5) :
    (emitArm64InitRegionTables b ver cfg x y r).bytes.size = b.bytes.size + 4 * measureArm64InitRegionTablesWords ver cfg := by
  unfold emitArm64InitRegionTables measureArm64InitRegionTablesWords emitRegionSlotWithLimit
  cases ver.lowerRodataVaddr <;> cases cfg.enableStackFrameGaps <;> simp

/-- Exact closed-form word count for subtracting `span` from `xTmp3` and setting NZCV flags. -/
@[inline] def measureArm64SubSpanWords (span : UInt32) : Nat :=
  let n := span.toNat
  if n < 4096 then 1
  else if n % 4096 == 0 && n / 4096 < 4096 then 1
  else measureMovImm64Words span.toUInt64 + 1

/-- Emit `SUBS xTmp3, xTmp3, #span` (1 word for `span < 4096` OR 4 KiB-aligned `span < 16 MiB`;
    general fallback materializes `span` into `xTmp2` and executes `SUBS xTmp3, xTmp3, xTmp2`). -/
def emitArm64SubSpanFlagsToBuf (b : CodeBuf) (span : UInt32) : CodeBuf :=
  let n := span.toNat
  if n < 4096 then
    b.emitArm64Word (encodeSubsImm64 xTmp3 xTmp3 (BitVec.ofNat 12 n) 0#1)
  else if n % 4096 == 0 && n / 4096 < 4096 then
    b.emitArm64Word (encodeSubsImm64 xTmp3 xTmp3 (BitVec.ofNat 12 (n / 4096)) 1#1)
  else
    let b1 := emitMovImm64ToBuf b xTmp2 span.toUInt64
    b1.emitArm64Word (encodeSubsReg64 xTmp3 xTmp3 xTmp2)

@[simp] theorem emitArm64SubSpanFlagsToBuf_size (b : CodeBuf) (span : UInt32) :
    (emitArm64SubSpanFlagsToBuf b span).bytes.size =
      b.bytes.size + 4 * measureArm64SubSpanWords span := by
  unfold emitArm64SubSpanFlagsToBuf measureArm64SubSpanWords
  dsimp only
  split
  · simp
  · split
    · simp
    · simp; omega

/-- CMP Xn, Wm, UXTW (SUBS XZR with a zero-extended 32-bit operand). -/
@[inline] def encodeCmpUxtw (rn rm : BitVec 5) : BitVec 32 :=
  0b11101011001#11 ++ rm ++ 0b010000#6 ++ rn ++ 31#5

/-- Ten words with a one-word address, small span and local miss branches. -/
@[inline] def measureArm64IndexedWinGuardWords (g : WindowGuardPlan) (near : Bool := true) : Nat :=
  measureAddImm64DeltaWords (winRegOf g.winSlot) (gprOf g.baseReg) g.minOff +
    6 + measureArm64SubSpanWords g.span + 2 * measureBcondWords near

/-- Table displacements are 0 and 80, both signed scaled LDP immediates.
    A signed comparison rejects subtraction underflow and excess offsets together.
    The window register still holds the virtual address at both miss exits. -/
def emitArm64IndexedWinGuard (b : CodeBuf) (g : WindowGuardPlan) (tblOff : Nat)
    (missTarget : UInt32) (near : Bool := true) (tblBase : BitVec 5 := 29#5) : CodeBuf :=
  let wReg := winRegOf g.winSlot
  let b1 := emitAddImm64DeltaToBuf b wReg (gprOf g.baseReg) g.minOff
  let b2 := b1.emitArm64Word (encodeLsrImm64 xTmp1 wReg 32#6)
  let b3 := b2.emitArm64Word (encodeCmpImm64 xTmp1 4#12)
  let b4 := emitBcondToTarget b3 Cond.hi missTarget near
  let b5 := b4.emitArm64Word (encodeAddReg64 xTmp2 tblBase xTmp1 0#2 4#6)
  let b6 := b5.emitArm64Word (encodeLdp64Signed xTmp1 xTmp3 xTmp2 (BitVec.ofNat 7 (tblOff / 8)))
  let b7 := emitArm64SubSpanFlagsToBuf b6 g.span
  let b8 := b7.emitArm64Word (encodeCmpUxtw xTmp3 wReg)
  let b9 := emitBcondToTarget b8 Cond.lt missTarget near
  b9.emitArm64Word (encodeAddReg64 wReg wReg xTmp1)

@[simp] theorem emitArm64IndexedWinGuard_size (b : CodeBuf) (g : WindowGuardPlan) (tblOff : Nat)
    (missTarget : UInt32) (near : Bool) (tblBase : BitVec 5 := 29#5) :
    (emitArm64IndexedWinGuard b g tblOff missTarget near tblBase).bytes.size =
      b.bytes.size + 4 * measureArm64IndexedWinGuardWords g near := by
  unfold emitArm64IndexedWinGuard measureArm64IndexedWinGuardWords
  simp [measureBcondWords]
  omega

/-! ## 8. Native ARMv8-A Lowering of ALL 19 `MacroKind`s + Closed-Form Measures -/

/-- Exact closed-form word count for `emitCmp64FlagsToBuf` (`CMP`/`TST` setting ARMv8-A NZCV). -/
@[inline] def measureCmp64FlagsWords (cond : JmpCond) (isImm : Bool) (cmpImm : Int32) : Nat :=
  if isImm then
    if cond == .set then
      measureMovImm64Words (sext32To64 cmpImm) + 1
    else
      let v := cmpImm.toInt
      if 0 ≤ v && v < 4096 then 1
      else measureMovImm64Words (sext32To64 cmpImm) + 1
  else 1

/-- Emit 64-bit `CMP` / `TST` setting NZCV flags for `(cond, lhs, rhs/imm)`, returning the
    corresponding ARMv8-A `cond` code (`Cond.ne` for `.set`, `jmpCondToArmCond cond` otherwise). -/
def emitCmp64FlagsToBuf (b : CodeBuf) (cond : JmpCond) (lhs : BitVec 5)
    (isImm : Bool) (rhs : BitVec 5) (cmpImm : Int32) : CodeBuf × BitVec 4 :=
  if isImm then
    if cond == .set then
      let b1 := emitMovImm64ToBuf b xTmp1 (sext32To64 cmpImm)
      (b1.emitArm64Word (encodeTstReg64 lhs xTmp1), Cond.ne)
    else
      let v := cmpImm.toInt
      if 0 ≤ v && v < 4096 then
        (b.emitArm64Word (encodeCmpImm64 lhs (BitVec.ofNat 12 v.toNat)), jmpCondToArmCond cond)
      else
        let b1 := emitMovImm64ToBuf b xTmp1 (sext32To64 cmpImm)
        (b1.emitArm64Word (encodeCmpReg64 lhs xTmp1), jmpCondToArmCond cond)
  else
    if cond == .set then
      (b.emitArm64Word (encodeTstReg64 lhs rhs), Cond.ne)
    else
      (b.emitArm64Word (encodeCmpReg64 lhs rhs), jmpCondToArmCond cond)

@[simp] theorem emitCmp64FlagsToBuf_size (b : CodeBuf) (cond : JmpCond) (lhs : BitVec 5)
    (isImm : Bool) (rhs : BitVec 5) (cmpImm : Int32) :
    (emitCmp64FlagsToBuf b cond lhs isImm rhs cmpImm).1.bytes.size =
      b.bytes.size + 4 * measureCmp64FlagsWords cond isImm cmpImm := by
  unfold emitCmp64FlagsToBuf measureCmp64FlagsWords
  dsimp only
  cases isImm
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split <;> simp
  · simp only [↓reduceIte]
    split
    · simp; omega
    · split <;> simp <;> omega

/-- Exact closed-form word count for branchless `xCu` delta refund (`cuTaken` vs `cuAlt`):
    - `cuTaken == cuAlt`: `0` words;
    - `|cuTaken - cuAlt| == 1` (standard 2/3-CU diamond): **`1` word (`CSINC xCu, xCu, xCu, ...`)**!
    - `|cuTaken - cuAlt| > 1`: `2` words (`ADD xTmp2, xCu, #diff; CSEL xCu, ...`). -/
@[inline] def measureCuDeltaWords (cuTaken cuAlt : UInt8) : Nat :=
  if cuTaken == cuAlt then 0
  else if cuTaken < cuAlt then
    if cuAlt - cuTaken == 1 then 1 else 2
  else
    if cuTaken - cuAlt == 1 then 1 else 2

/-- Emit branchless `xCu` adjustment after flags are set for `armCond` (`blockMaxCu` pre-charged `max(cuTaken, cuAlt)`). -/
def emitCuDeltaToBuf (b : CodeBuf) (armCond : BitVec 4) (cuTaken cuAlt : UInt8) : CodeBuf :=
  if cuTaken == cuAlt then b
  else if cuTaken < cuAlt then
    let diff := (cuAlt - cuTaken).toNat
    if cuAlt - cuTaken == 1 then
      -- Refund 1 CU when `armCond` holds (`invert(armCond)` is false -> `xCu + 1`)
      b.emitArm64Word (encodeCsinc64 xCu xCu xCu (armCond ^^^ 1#4))
    else
      let b1 := b.emitArm64Word (encodeAddImm64 xTmp2 xCu (BitVec.ofNat 12 diff))
      b1.emitArm64Word (encodeCsel64 xCu xTmp2 xCu armCond)
  else
    let diff := (cuTaken - cuAlt).toNat
    if cuTaken - cuAlt == 1 then
      -- Refund 1 CU when `armCond` is false -> `xCu + 1`
      b.emitArm64Word (encodeCsinc64 xCu xCu xCu armCond)
    else
      let b1 := b.emitArm64Word (encodeAddImm64 xTmp2 xCu (BitVec.ofNat 12 diff))
      b1.emitArm64Word (encodeCsel64 xCu xCu xTmp2 armCond)

@[simp] theorem emitCuDeltaToBuf_size (b : CodeBuf) (armCond : BitVec 4) (ct ca : UInt8) :
    (emitCuDeltaToBuf b armCond ct ca).bytes.size = b.bytes.size + 4 * measureCuDeltaWords ct ca := by
  unfold emitCuDeltaToBuf measureCuDeltaWords
  dsimp only
  split
  · simp
  · split
    · split <;> simp
    · split <;> simp

/-- Exact closed-form word count of `ConstDiv.emitImm64`. -/
@[inline] def measureConstDivImm64Words (imm : UInt64) : Nat :=
  let h1 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 65536) % 65536)
  let h2 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 4294967296) % 65536)
  let h3 : BitVec 16 := BitVec.ofNat 16 ((imm.toNat / 281474976710656) % 65536)
  1 + (if h1 = 0#16 then 0 else 1) + (if h2 = 0#16 then 0 else 1) + (if h3 = 0#16 then 0 else 1)

theorem emitImm64_length_eq (rd : BitVec 5) (imm : UInt64) :
    (emitImm64 rd imm).length = measureConstDivImm64Words imm := by
  unfold emitImm64 measureConstDivImm64Words
  dsimp only
  split <;> split <;> split <;> simp <;> omega

/-- Exact closed-form word count of `ConstDiv.emitConstUdiv64` / `emitConstUmod64`. -/
def measureConstUdiv64Words (isMod : Bool) (d : UInt64) : Nat :=
  match chooseUdiv64Magic d with
  | none => 0
  | some plan =>
    if !isMod then
      match plan with
      | .one => 0
      | .pow2 _ => 1
      | .mulShift m sh => measureConstDivImm64Words m + 1 + (if sh == 0 then 0 else 1)
      | .mulAddShift mLow sh => measureConstDivImm64Words mLow + 3 + (if sh ≤ 1 then 0 else 1)
    else
      match plan with
      | .one => 1
      | .pow2 _ => 1
      | .mulShift m sh =>
        measureConstDivImm64Words m + 1 + (if sh == 0 then 0 else 1) + measureConstDivImm64Words d + 1
      | .mulAddShift mLow sh =>
        measureConstDivImm64Words mLow + 3 + (if sh ≤ 1 then 0 else 1) + measureConstDivImm64Words d + 1

/-- Exact closed-form word count of `ConstDiv.emitConstUdiv32` / `emitConstUmod32`. -/
def measureConstUdiv32Words (isMod : Bool) (d : UInt32) : Nat :=
  match chooseUdiv32Magic d with
  | none => 0
  | some plan =>
    if !isMod then
      match plan with
      | .one => 1
      | .pow2 _ => 1
      | .umulh m => 1 + measureConstDivImm64Words m + 1
    else
      match plan with
      | .one => 1
      | .pow2 _ => 1
      | .umulh m => 1 + measureConstDivImm64Words m + 1 + measureConstDivImm64Words d.toUInt64 + 1

theorem emitConstUdiv64_length_eq (rd t1 t2 t3 : BitVec 5) (isMod : Bool) (d : UInt64)
    (plan : Udiv64Magic) (h : chooseUdiv64Magic d = some plan) :
    (if !isMod then emitConstUdiv64 rd t1 t2 plan
     else emitConstUmod64 rd t1 t2 t3 d plan).length =
      measureConstUdiv64Words isMod d := by
  unfold measureConstUdiv64Words
  rw [h]
  cases isMod <;> cases plan <;>
    simp [emitConstUdiv64, emitConstUmod64, emitImm64_length_eq] <;>
    (try split) <;> simp <;> omega

theorem emitConstUdiv32_length_eq (rd t1 t2 t3 : BitVec 5) (isMod : Bool) (d : UInt32)
    (plan : Udiv32Magic) (h : chooseUdiv32Magic d = some plan) :
    (if !isMod then emitConstUdiv32 rd t1 t2 plan
     else emitConstUmod32 rd t1 t2 t3 d plan).length =
      measureConstUdiv32Words isMod d := by
  unfold measureConstUdiv32Words
  rw [h]
  cases isMod <;> cases plan <;>
    simp [emitConstUdiv32, emitConstUmod32, emitImm64_length_eq] <;> omega

/-- Exact closed-form word count for ALL 19 `MacroKind`s (`pubkeyNear` = true iff `pubkeyEqBranch`
    target is in the same `<= 640 KiB` island). -/
def measureMacroWords (kind : MacroKind) (cuTaken cuAlt : UInt8)
    (r0 r1 r2 r3 : UInt8) (arg0 arg1 : UInt32) (pubkeyNear : Bool := true) : Nat :=
  match kind with
  | .rot64Imm => 1
  | .rot32Imm => 1
  | .csel64 =>
    let cond := jmpCondOfU8 (arg0 &&& 0xFF).toUInt8
    let isImm := ((arg0 >>> 8) &&& 1) != 0
    measureCmp64FlagsWords cond isImm (Int32.ofUInt32 arg1) + 1 + measureCuDeltaWords cuTaken cuAlt
  | .boolCset64 =>
    let cond := jmpCondOfU8 (arg0 &&& 0xFF).toUInt8
    let isImm := ((arg0 >>> 8) &&& 1) != 0
    measureCmp64FlagsWords cond isImm (Int32.ofUInt32 arg1) + 1 + measureCuDeltaWords cuTaken cuAlt
  | .satSub64 => 2 + measureCuDeltaWords cuTaken cuAlt
  | .uMin64   => 2 + measureCuDeltaWords cuTaken cuAlt
  | .uMax64   => 2 + measureCuDeltaWords cuTaken cuAlt
  | .zextShift64 => 1
  | .sextShift64 => 1
  | .ubfx64 =>
    let lsb := arg0.toNat
    let width := arg1.toNat
    if 1 ≤ width && width < 64 && lsb + width ≤ 64 then 1 else 1
  | .shiftAdd64 => 1
  | .leaImm64 => measureAddImm64DeltaWords (gprOf r0) (gprOf r1) (Int32.ofUInt32 arg0)
  | .u128Add => (if r0 == r3 then 3 else 2) + measureCuDeltaWords cuTaken cuAlt
  | .u128Sub => (if r0 == r3 then 3 else 2) + measureCuDeltaWords cuTaken cuAlt
  | .constUdiv64 =>
    let isMod := (arg0 &&& 1) == 1
    let zextImm := ((arg0 >>> 1) &&& 1) == 1
    let d : UInt64 := if zextImm then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)
    measureConstUdiv64Words isMod d
  | .constUdiv32 => measureConstUdiv32Words ((arg0 &&& 1) == 1) arg1
  | .pubkeyEqBranch =>
    let dA := (arg0 &&& 0xFFFF).toNat
    let dB := ((arg0 >>> 16) &&& 0xFFFF).toNat
    let pairA := if dA % 8 == 0 && dA ≤ 504 then 1
                 else measureFastWinAccessWords .b8 dA + measureFastWinAccessWords .b8 (dA + 8)
    let wB0 := measureFastWinAccessWords .b8 dB
    let wB1 := measureFastWinAccessWords .b8 (dB + 8)
    let wA2 := measureFastWinAccessWords .b8 (dA + 16)
    let wB2 := measureFastWinAccessWords .b8 (dB + 16)
    let wA3 := measureFastWinAccessWords .b8 (dA + 24)
    let wB3 := measureFastWinAccessWords .b8 (dB + 24)
    pairA + wB0 + 1 + wB1 + 2 + wA2 + wB2 + 2 + wA3 + wB3 + 2 + measureBcondWords pubkeyNear
  | .winLoadPair64 =>
    let d := (arg0 &&& 0xFFFF).toNat
    if d % 8 == 0 && d ≤ 504 && r1 != r2 then 1
    else measureFastWinAccessWords .b8 d + measureFastWinAccessWords .b8 (d + 8)
  | .winStorePair64 =>
    let d := (arg0 &&& 0xFFFF).toNat
    if d % 8 == 0 && d ≤ 504 then 1
    else measureFastWinAccessWords .b8 d + measureFastWinAccessWords .b8 (d + 8)

/-- Single-source native ARMv8-A emitter for ALL 19 `MacroKind`s directly into `CodeBuf`,
    strictly following the locked `(r0, r1, r2, r3, arg0, arg1)` convention. -/
def emitMacroToBuf (b : CodeBuf) (kind : MacroKind) (cuTaken cuAlt : UInt8)
    (r0 r1 r2 r3 : UInt8) (arg0 arg1 : UInt32)
    (pubkeyTargetId : UInt32 := 0) (pubkeyNear : Bool := true) : CodeBuf :=
  match kind with
  | .rot64Imm =>
    let rotL := arg0.toNat % 64
    let rorAmt := (64 - rotL) % 64
    b.emitArm64Word (encodeRorImm64 (gprOf r0) (gprOf r1) (BitVec.ofNat 6 rorAmt))
  | .rot32Imm =>
    let rotL := arg0.toNat % 32
    let rorAmt := (32 - rotL) % 32
    b.emitArm64Word (encodeRorImm32 (gprOf r0) (gprOf r1) (BitVec.ofNat 5 rorAmt))
  | .csel64 =>
    let cond := jmpCondOfU8 (arg0 &&& 0xFF).toUInt8
    let isImm := ((arg0 >>> 8) &&& 1) != 0
    let rhsR := ((arg0 >>> 16) &&& 0xFF).toUInt8
    let (b1, armCond) := emitCmp64FlagsToBuf b cond (gprOf r1) isImm (gprOf rhsR) (Int32.ofUInt32 arg1)
    let b2 := b1.emitArm64Word (encodeCsel64 (gprOf r0) (gprOf r2) (gprOf r3) armCond)
    emitCuDeltaToBuf b2 armCond cuTaken cuAlt
  | .boolCset64 =>
    let cond := jmpCondOfU8 (arg0 &&& 0xFF).toUInt8
    let isImm := ((arg0 >>> 8) &&& 1) != 0
    let invert := ((arg0 >>> 16) &&& 1) == 1
    let (b1, armCond) := emitCmp64FlagsToBuf b cond (gprOf r1) isImm (gprOf r2) (Int32.ofUInt32 arg1)
    let csetCond := if invert then armCond ^^^ 1#4 else armCond
    let b2 := b1.emitArm64Word (encodeCset64 (gprOf r0) csetCond)
    emitCuDeltaToBuf b2 armCond cuTaken cuAlt
  | .satSub64 =>
    let rd := gprOf r0
    let b1 := b.emitArm64Word (encodeSubsReg64 rd (gprOf r1) (gprOf r2))
    let b2 := b1.emitArm64Word (encodeCsel64 rd rd 31#5 Cond.cs)
    emitCuDeltaToBuf b2 Cond.cs cuTaken cuAlt
  | .uMin64 =>
    let b1 := b.emitArm64Word (encodeCmpReg64 (gprOf r1) (gprOf r2))
    let b2 := b1.emitArm64Word (encodeCsel64 (gprOf r0) (gprOf r1) (gprOf r2) Cond.cc)
    emitCuDeltaToBuf b2 Cond.cc cuTaken cuAlt
  | .uMax64 =>
    let b1 := b.emitArm64Word (encodeCmpReg64 (gprOf r1) (gprOf r2))
    let b2 := b1.emitArm64Word (encodeCsel64 (gprOf r0) (gprOf r1) (gprOf r2) Cond.hi)
    emitCuDeltaToBuf b2 Cond.hi cuTaken cuAlt
  | .zextShift64 =>
    let rd := gprOf r0
    let rs := gprOf r1
    match arg0 with
    | 8  => b.emitArm64Word (encodeUxtb64 rd rs)
    | 16 => b.emitArm64Word (encodeUxth64 rd rs)
    | 32 => b.emitArm64Word (encodeMovReg32 rd rs)
    | w  => b.emitArm64Word (encodeUbfm64 rd rs 0#6 (BitVec.ofNat 6 ((w.toNat - 1) % 64)))
  | .sextShift64 =>
    let rd := gprOf r0
    let rs := gprOf r1
    match arg0 with
    | 8  => b.emitArm64Word (encodeSxtb64 rd rs)
    | 16 => b.emitArm64Word (encodeSxth64 rd rs)
    | 32 => b.emitArm64Word (encodeSxtw rd rs)
    | w  => b.emitArm64Word (encodeSbfm64 rd rs 0#6 (BitVec.ofNat 6 ((w.toNat - 1) % 64)))
  | .ubfx64 =>
    let lsb := arg0.toNat
    let width := arg1.toNat
    if 1 ≤ width && width < 64 && lsb + width ≤ 64 then
      b.emitArm64Word (encodeUbfx64 (gprOf r0) (gprOf r1) lsb width)
    else
      b.emitArm64Word (encodeMovz64 (gprOf r0) 0#16 0#2)
  | .shiftAdd64 =>
    b.emitArm64Word (encodeAddReg64 (gprOf r0) (gprOf r1) (gprOf r2) 0#2 (BitVec.ofNat 6 (arg0.toNat % 64)))
  | .leaImm64 =>
    emitAddImm64DeltaToBuf b (gprOf r0) (gprOf r1) (Int32.ofUInt32 arg0)
  | .u128Add =>
    let loD := gprOf r0; let hiD := gprOf r1; let loS := gprOf r2; let hiS := gprOf r3
    let b3 :=
      if r0 == r3 then
        let b1 := b.emitArm64Word (encodeMovReg64 xTmp1 hiS)
        let b2 := b1.emitArm64Word (encodeAddsReg64 loD loD loS)
        b2.emitArm64Word (encodeAdc64 hiD hiD xTmp1)
      else
        let b1 := b.emitArm64Word (encodeAddsReg64 loD loD loS)
        b1.emitArm64Word (encodeAdc64 hiD hiD hiS)
    -- `ADC` does not modify flags; `C == 0` (`Cond.cc`) iff `noCarry`!
    emitCuDeltaToBuf b3 Cond.cc cuTaken cuAlt
  | .u128Sub =>
    let loD := gprOf r0; let hiD := gprOf r1; let loS := gprOf r2; let hiS := gprOf r3
    let b3 :=
      if r0 == r3 then
        let b1 := b.emitArm64Word (encodeMovReg64 xTmp1 hiS)
        let b2 := b1.emitArm64Word (encodeSubsReg64 loD loD loS)
        b2.emitArm64Word (encodeSbc64 hiD hiD xTmp1)
      else
        let b1 := b.emitArm64Word (encodeSubsReg64 loD loD loS)
        b1.emitArm64Word (encodeSbc64 hiD hiD hiS)
    -- `SBC` does not modify flags; `C == 1` (`Cond.cs`) iff `noBorrow`!
    emitCuDeltaToBuf b3 Cond.cs cuTaken cuAlt
  | .constUdiv64 =>
    let isMod := (arg0 &&& 1) == 1
    let zextImm := ((arg0 >>> 1) &&& 1) == 1
    let d : UInt64 := if zextImm then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)
    match chooseUdiv64Magic d with
    | none => b
    | some plan =>
      if !isMod then
        b.emitArm64Words (emitConstUdiv64 (gprOf r0) xTmp1 xTmp2 plan)
      else
        b.emitArm64Words (emitConstUmod64 (gprOf r0) xTmp1 xTmp2 xTmp3 d plan)
  | .constUdiv32 =>
    let isMod := (arg0 &&& 1) == 1
    let d := arg1
    match chooseUdiv32Magic d with
    | none => b
    | some plan =>
      if !isMod then
        b.emitArm64Words (emitConstUdiv32 (gprOf r0) xTmp1 xTmp2 plan)
      else
        b.emitArm64Words (emitConstUmod32 (gprOf r0) xTmp1 xTmp2 xTmp3 d plan)
  | .pubkeyEqBranch =>
    let winA := winRegOf r0
    let winB := winRegOf r1
    let isNe := r2 != 0
    let dA := (arg0 &&& 0xFFFF).toNat
    let dB := ((arg0 >>> 16) &&& 0xFFFF).toNat
    let b1 :=
      if dA % 8 == 0 && dA ≤ 504 then
        b.emitArm64Word (encodeLdp64Signed xTmp1 xTmp2 winA (BitVec.ofInt 7 (Int.ofNat (dA / 8))))
      else
        let ba := emitFastWinLoadToBuf b winA .b8 xTmp1 dA
        emitFastWinLoadToBuf ba winA .b8 xTmp2 (dA + 8)
    let b2 := emitFastWinLoadToBuf b1 winB .b8 xTmp3 dB
    let b3 := b2.emitArm64Word (encodeEorReg64 xTmp1 xTmp1 xTmp3)
    let b4 := emitFastWinLoadToBuf b3 winB .b8 xTmp3 (dB + 8)
    let b5 := b4.emitArm64Word (encodeEorReg64 xTmp2 xTmp2 xTmp3)
    let b6 := b5.emitArm64Word (encodeOrrReg64 xTmp1 xTmp1 xTmp2)
    let b7 := emitFastWinLoadToBuf b6 winA .b8 xTmp2 (dA + 16)
    let b8 := emitFastWinLoadToBuf b7 winB .b8 xTmp3 (dB + 16)
    let b9 := b8.emitArm64Word (encodeEorReg64 xTmp2 xTmp2 xTmp3)
    let b10 := b9.emitArm64Word (encodeOrrReg64 xTmp1 xTmp1 xTmp2)
    let b11 := emitFastWinLoadToBuf b10 winA .b8 xTmp2 (dA + 24)
    let b12 := emitFastWinLoadToBuf b11 winB .b8 xTmp3 (dB + 24)
    let b13 := b12.emitArm64Word (encodeEorReg64 xTmp2 xTmp2 xTmp3)
    let b14 := b13.emitArm64Word (encodeOrrReg64 xTmp1 xTmp1 xTmp2)
    if isNe then emitCbnzToTarget b14 xTmp1 pubkeyTargetId pubkeyNear
    else emitCbzToTarget b14 xTmp1 pubkeyTargetId pubkeyNear
  | .winLoadPair64 =>
    let winReg := winRegOf r0
    let d := (arg0 &&& 0xFFFF).toNat
    if d % 8 == 0 && d ≤ 504 && r1 != r2 then
      b.emitArm64Word (encodeLdp64Signed (gprOf r1) (gprOf r2) winReg (BitVec.ofInt 7 (Int.ofNat (d / 8))))
    else
      let b1 := emitFastWinLoadToBuf b winReg .b8 (gprOf r1) d
      emitFastWinLoadToBuf b1 winReg .b8 (gprOf r2) (d + 8)
  | .winStorePair64 =>
    let winReg := winRegOf r0
    let d := (arg0 &&& 0xFFFF).toNat
    if d % 8 == 0 && d ≤ 504 then
      b.emitArm64Word (encodeStp64Signed (gprOf r1) (gprOf r2) winReg (BitVec.ofInt 7 (Int.ofNat (d / 8))))
    else
      let b1 := emitFastWinStoreRegToBuf b winReg .b8 (gprOf r1) d
      emitFastWinStoreRegToBuf b1 winReg .b8 (gprOf r2) (d + 8)

@[simp] theorem emitMacroToBuf_size (b : CodeBuf) (kind : MacroKind) (cuTaken cuAlt : UInt8)
    (r0 r1 r2 r3 : UInt8) (arg0 arg1 : UInt32) (pt : UInt32) (pn : Bool) :
    (emitMacroToBuf b kind cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pt pn).bytes.size =
      b.bytes.size + 4 * measureMacroWords kind cuTaken cuAlt r0 r1 r2 r3 arg0 arg1 pn := by
  cases kind <;> unfold emitMacroToBuf measureMacroWords <;> dsimp only
  · simp
  · simp
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · split <;> simp
  · split <;> simp
  · split <;> simp
  · simp
  · simp
  · split <;> simp <;> omega
  · split <;> simp <;> omega
  · cases h : chooseUdiv64Magic (if ((arg0 >>> 1) &&& 1) == 1 then arg1.toUInt64 else sext32To64 (Int32.ofUInt32 arg1)) with
    | none => unfold measureConstUdiv64Words; rw [h]; simp
    | some plan =>
      have hlen := emitConstUdiv64_length_eq (gprOf r0) xTmp1 xTmp2 xTmp3 ((arg0 &&& 1) == 1) _ plan h
      cases hmod : ((arg0 &&& 1) == 1) <;> simp [hmod] at hlen ⊢ <;> rw [← hlen]
  · cases h : chooseUdiv32Magic arg1 with
    | none => simp [measureConstUdiv32Words, h]
    | some plan =>
      have hlen := emitConstUdiv32_length_eq (gprOf r0) xTmp1 xTmp2 xTmp3 ((arg0 &&& 1) == 1) arg1 plan h
      cases hmod : ((arg0 &&& 1) == 1) <;> simp [hmod] at hlen ⊢ <;> rw [← hlen]
  · split <;> split <;> simp <;> omega
  · split <;> simp <;> omega
  · split <;> simp <;> omega

#trjitt_verify_axioms emitMovImm64ToBuf_size
#trjitt_verify_axioms emitAlu64ImmToBuf_size
#trjitt_verify_axioms emitAlu64RegToBuf_size
#trjitt_verify_axioms emitAlu32ImmToBuf_size
#trjitt_verify_axioms emitAlu32RegToBuf_size
#trjitt_verify_axioms emitEndianToBuf_size
#trjitt_verify_axioms emitFastFrameLoadToBuf_size
#trjitt_verify_axioms emitFastFrameStoreRegToBuf_size
#trjitt_verify_axioms emitFastFrameStoreImmToBuf_size
#trjitt_verify_axioms emitFrameBumpToBuf_size
#trjitt_verify_axioms emitFastWinLoadToBuf_size
#trjitt_verify_axioms emitFastWinStoreRegToBuf_size
#trjitt_verify_axioms emitFastWinStoreImmToBuf_size
#trjitt_verify_axioms emitWindowGuardToBuf_size
#trjitt_verify_axioms emitWindowGuardWithExtToBuf_size
#trjitt_verify_axioms emitArm64SubSpanFlagsToBuf_size
#trjitt_verify_axioms emitArm64IndexedWinGuard_size
#trjitt_verify_axioms emitMacroToBuf_size

#trjitt_verify_axioms measureMovImm64Words_eq_lanes
#trjitt_verify_axioms emitMovImm64ToBuf_eq_lanes
#trjitt_verify_axioms emitAddFarToBuf_size
#trjitt_verify_axioms emitCbz32ToTarget_size
#trjitt_verify_axioms emitArm64InitRegionTables_size

end Trjitt.Backend.Arm64Emit
