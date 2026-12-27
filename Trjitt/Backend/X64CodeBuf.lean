import ZellicX86.Spec.Step
import Trjitt.AxiomGate
import Trjitt.Tactics.ZellicX86Sim
import Trjitt.Tactics.FrameSpec
import Trjitt.Emit.X64Encoder
import Trjitt.Emit.X64Step
import Trjitt.Emit.MemAndCallSim.X64
import Trjitt.Backend.X64IsaLemmas

/-!
# Zero-Allocation `CodeBuf` Emitters & Zen 5 Single-Step `ZellicX86` Lemmas (`Trjitt.Backend.X64CodeBuf`)

Single-source zero-allocation `CodeBuf` instruction emitters directly pushing raw bytes onto
`CodeBuf.bytes` (zero intermediate `List Byte` allocation at runtime), together with:
1. Definitional `pushBytes` / `CodeBuf.SliceAt` / `CodeBuf.IsPrefix` bridges to `X64Encoder`
   specifications (`0` mirror functions!).
2. Universal single-step `ZellicX86.step` theorems (`ExecSteps prof 1`) for all Zen 5 hardware
   idioms: `IMUL rri32` (64/32), `ROR ri8` (64/32), `SETcc r8`, `MOVZX`/`MOVSX` (8/16→64),
   3-operand `LEA` (`disp` & `SIB`), `ADC`/`SBB ri8`, `MOV` 64/32/16/8 mem loads & stores,
   `XOR r64, [base+disp]`, `PUSH`/`POP`, `CALL rel32`/`CALL r64`/`JMP r64`/`RET`.
3. `X64StepSpec` bitmask-footprint lifters for `FrameSpec.trjitt_x64_seq` & `trjitt_frame`.
-/

namespace Trjitt.Backend.X64CodeBuf

open ZellicX86 ZellicX86.Decode
open Trjitt.Tactics.ZellicX86Sim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Emit.X64Step
open Trjitt.Emit.MemAndCallSim
open Trjitt.Backend.X64IsaLemmas

/-! ## 1. `Byte` ↔ `UInt8` `CodeBuf.SliceAt` Bridge -/

theorem pushByteList_eq_pushBytes (buf : ByteArray) (bs : List Byte) :
    pushByteList buf bs = CodeBuf.pushBytes buf (bs.map byteToU8) := by
  induction bs generalizing buf with
  | nil => rfl
  | cons b bs ih => exact ih (buf.push (byteToU8 b))

theorem map_byteToU8_toBitVec (bs : List Byte) :
    (bs.map byteToU8).map UInt8.toBitVec = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

/-- Direct `CodeBuf.LoadedX64` + `SliceAt` → `ZellicX86Sim.BytesAt` bridge for x86-64 encodings. -/
theorem bytesAt_of_sliceAt_x64 {feat : Features} {s : State} {base : Addr} {buf : ByteArray}
    {off : Nat} {bs : List Byte}
    (hload : CodeBuf.LoadedX64 feat s base buf)
    (hs : CodeBuf.SliceAt buf off (bs.map byteToU8)) :
    BytesAt feat s (base.add off) bs := by
  have h := CodeBuf.sliceAt_to_bytesAt hload hs
  rwa [map_byteToU8_toBitVec] at h

/-- Append an arbitrary `List Byte` onto `CodeBuf` (specification reference & fallback). -/
@[inline] def emitX64List (b : CodeBuf) (bs : List Byte) : CodeBuf :=
  b.withBytes fun bytes =>
    pushByteList bytes bs 

theorem emitX64List_bytes (b : CodeBuf) (bs : List Byte) :
    (emitX64List b bs).bytes = CodeBuf.pushBytes b.bytes (bs.map byteToU8) :=
  pushByteList_eq_pushBytes b.bytes bs

theorem sliceAt_emitX64List (b : CodeBuf) (bs : List Byte) :
    CodeBuf.SliceAt (emitX64List b bs).bytes b.bytes.size (bs.map byteToU8) := by
  rw [emitX64List_bytes]
  exact CodeBuf.sliceAt_pushBytes b.bytes (bs.map byteToU8)

theorem isPrefix_emitX64List (b : CodeBuf) (bs : List Byte) :
    CodeBuf.IsPrefix b.bytes (emitX64List b bs).bytes := by
  rw [emitX64List_bytes]
  exact CodeBuf.isPrefix_pushBytes b.bytes (bs.map byteToU8)

/-! ## 2. Zero-Allocation `@[inline]` Direct `CodeBuf` Instruction Emitters -/

/-- Keep displacements and immediates in machine integers through encoding. -/
@[inline] def pushLe32Fast (buf : ByteArray) (v : UInt32) : ByteArray :=
  CodeBuf.pushWord buf v

@[extern "trjitt_ba_push_u64_le"]
def pushLe64Fast (buf : ByteArray) (v : UInt64) : ByteArray :=
  buf.push v.toUInt8 |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8 |>.push (v >>> 24).toUInt8
    |>.push (v >>> 32).toUInt8 |>.push (v >>> 40).toUInt8
    |>.push (v >>> 48).toUInt8 |>.push (v >>> 56).toUInt8

@[csimp] theorem pushLe32_eq_fast : pushLe32 = pushLe32Fast := by
  funext buf v
  rfl

@[inline] def pushLe32iFast (buf : ByteArray) (v : Int32) := pushLe32Fast buf v.toUInt32

@[csimp] theorem pushLe32i_eq_fast : pushLe32i = pushLe32iFast := by
  funext buf v
  exact congrFun (congrFun pushLe32_eq_fast buf) v.toUInt32

@[csimp] theorem pushLe64_eq_fast : pushLe64 = pushLe64Fast := by
  funext buf v
  rfl

#trjitt_verify_axioms pushLe32_eq_fast
#trjitt_verify_axioms pushLe32i_eq_fast
#trjitt_verify_axioms pushLe64_eq_fast

/-- Scalar forms of the byte specifications. Keep the original terms reducible
    for instruction proofs while compiling the arithmetic at byte width. -/
def imm8U8 (x : UInt8) := x.toNat.toUInt8

@[inline] def imm8U8Fast (x : UInt8) := x

@[csimp] theorem imm8U8_eq : imm8U8 = imm8U8Fast := by
  funext x
  simp [imm8U8, imm8U8Fast, Nat.toUInt8]

#trjitt_verify_axioms imm8U8_eq

def rexU8 (w r x b : Bool) := byteToU8 (rexByte w r x b)
def modrmU8 (md reg rm : Nat) := byteToU8 (modrmByte md reg rm)

@[inline] def rexU8Fast (w r x b : Bool) : UInt8 :=
  0x40 + (if w then 8 else 0) + (if r then 4 else 0) +
    (if x then 2 else 0) + (if b then 1 else 0)

@[inline] def modrmU8Fast (md reg rm : Nat) : UInt8 :=
  md.toUInt8 * 64 + reg.toUInt8 % 8 * 8 + rm.toUInt8 % 8

@[csimp] theorem rexU8_eq : rexU8 = rexU8Fast := by
  funext w r x b
  cases w <;> cases r <;> cases x <;> cases b <;> rfl

@[csimp] theorem modrmU8_eq : modrmU8 = modrmU8Fast := by
  funext md reg rm
  change (md * 64 + reg % 8 * 8 + rm % 8).toUInt8 = _
  apply UInt8.toNat_inj.mp
  simp [modrmU8Fast, UInt8.toNat_add, UInt8.toNat_mul, UInt8.toNat_mod, Nat.toUInt8]

#trjitt_verify_axioms rexU8_eq
#trjitt_verify_axioms modrmU8_eq

@[inline] def pushMemRMFast (buf : ByteArray) (regField : Nat) (base : X64Reg) (disp : Int32) : ByteArray :=
  let needSib := base.val % 8 == 4
  if disp == 0 && base.val % 8 != 5 then
    let b1 := buf.push (modrmU8 0 regField base.val)
    if needSib then b1.push 0x24 else b1
  else if fitsInt8 disp then
    let b1 := buf.push (modrmU8 1 regField base.val)
    let b2 := if needSib then b1.push 0x24 else b1
    b2.push (disp.toUInt32.toUInt8)
  else
    let b1 := buf.push (modrmU8 2 regField base.val)
    let b2 := if needSib then b1.push 0x24 else b1
    pushLe32iFast b2 disp

@[inline] def pushSibRMFast (buf : ByteArray) (regField : Nat) (base idx : X64Reg)
    (scaleLog2 : Fin 4) (disp : Int32) : ByteArray :=
  let sib := modrmU8 scaleLog2.val idx.val base.val
  if disp == 0 && base.val % 8 != 5 then
    (buf.push (modrmU8 0 regField 4)).push sib
  else if fitsInt8 disp then
    ((buf.push (modrmU8 1 regField 4)).push sib).push (disp.toUInt32.toUInt8)
  else
    pushLe32iFast ((buf.push (modrmU8 2 regField 4)).push sib) disp


@[inline] def pushRexOptFast (buf : ByteArray) (r x b : Bool) : ByteArray :=
  if r || x || b then buf.push (rexU8 false r x b) else buf

@[csimp] theorem pushRexOpt_eq_fast : pushRexOpt = pushRexOptFast := by
  funext buf r x b
  rfl

@[csimp] theorem pushMemRM_eq_fast : pushMemRM = pushMemRMFast := by
  funext buf field base disp
  rfl

@[csimp] theorem pushSibRM_eq_fast : pushSibRM = pushSibRMFast := by
  funext buf field base idx scale disp
  rfl

#trjitt_verify_axioms pushRexOpt_eq_fast
#trjitt_verify_axioms pushMemRM_eq_fast
#trjitt_verify_axioms pushSibRM_eq_fast

/-- Fixup kinds stored in `CodeBuf.fixups : Array (UInt32 × UInt32 × UInt8)`. -/
abbrev fixupKindRel32 : UInt8 := 0
abbrev fixupKindRel8  : UInt8 := 1

@[inline] def emitMovqXmmFromGpr (b : CodeBuf) (xmm : UInt8) (gpr : X64Reg) : CodeBuf :=
  b.withBytes fun bytes => pushMovq bytes 0x6e xmm gpr

@[inline] def emitMovqGprFromXmm (b : CodeBuf) (gpr : X64Reg) (xmm : UInt8) : CodeBuf :=
  b.withBytes fun bytes => pushMovq bytes 0x7e xmm gpr

@[inline] def emitMov64rr (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true (src.val ≥ 8) false (dst.val ≥ 8)) 0x89 (modrmU8 3 src.val dst.val)

@[inline] def emitMov32rr (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushPair (pushRexOpt bytes (src.val ≥ 8) false (dst.val ≥ 8)) 0x89 (modrmU8 3 src.val dst.val)

@[inline] def emitMov64ri (b : CodeBuf) (dst : X64Reg) (imm : UInt64) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (bytes.push (rexU8 true false false (dst.val ≥ 8)))
      |>.push ((0xB8 + dst.val % 8).toUInt8)
    pushLe64 b0 imm

@[inline] def emitMov64ri32 (b : CodeBuf) (dst : X64Reg) (imm : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := CodeBuf.pushTriple bytes (rexU8 true false false (dst.val ≥ 8)) 0xC7 (modrmU8 3 0 dst.val)
    pushLe32i b0 imm

@[inline] def emitMov32ri (b : CodeBuf) (dst : X64Reg) (imm : UInt32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (pushRexOpt bytes false false (dst.val ≥ 8))
      |>.push ((0xB8 + dst.val % 8).toUInt8)
    pushLe32 b0 imm

@[inline] def emitMovsxd (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true (dst.val ≥ 8) false (src.val ≥ 8)) 0x63 (modrmU8 3 dst.val src.val)

@[inline] def emitMovzx8_64 (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := if legacyByteOperands dst src then bytes
              else bytes.push (rexU8 true (dst.val ≥ 8) false (src.val ≥ 8))
    CodeBuf.pushTriple b0 0x0F 0xB6 (modrmU8 3 dst.val src.val)

@[inline] def emitMovzx16_64 (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := if legacyWordOperands dst src then bytes
              else bytes.push (rexU8 true (dst.val ≥ 8) false (src.val ≥ 8))
    CodeBuf.pushTriple b0 0x0F 0xB7 (modrmU8 3 dst.val src.val)

@[inline] def emitMovsx8_64 (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true (dst.val ≥ 8) false (src.val ≥ 8)) 0x0F 0xBE
        |>.push (modrmU8 3 dst.val src.val)

@[inline] def emitMovsx16_64 (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true (dst.val ≥ 8) false (src.val ≥ 8)) 0x0F 0xBF
        |>.push (modrmU8 3 dst.val src.val)

@[inline] def emitSetcc8r (b : CodeBuf) (cc : X64Cond) (dst : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    let bytes :=
      if dst.val ≥ 4 then
        CodeBuf.pushTriple bytes (rexU8 false false false (dst.val ≥ 8)) 0x0F ((0x90 + cc.code).toUInt8)
          |>.push (modrmU8 3 0 dst.val)
      else
        CodeBuf.pushTriple bytes 0x0F ((0x90 + cc.code).toUInt8) (modrmU8 3 0 dst.val)
    bytes

@[inline] def emitMov64rm (b : CodeBuf) (dst base : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (bytes.push (rexU8 true (dst.val ≥ 8) false (base.val ≥ 8))).push 0x8B
    pushMemRM b0 dst.val base disp

@[inline] def emitMov32rm (b : CodeBuf) (dst base : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (pushRexOpt bytes (dst.val ≥ 8) false (base.val ≥ 8)).push 0x8B
    pushMemRM b0 dst.val base disp

@[inline] def emitMovzx8rm (b : CodeBuf) (dst base : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := ((pushRexOpt bytes (dst.val ≥ 8) false (base.val ≥ 8)).push 0x0F).push 0xB6
    pushMemRM b0 dst.val base disp

@[inline] def emitMovzx16rm (b : CodeBuf) (dst base : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := ((pushRexOpt bytes (dst.val ≥ 8) false (base.val ≥ 8)).push 0x0F).push 0xB7
    pushMemRM b0 dst.val base disp

@[inline] def emitMov64rmSib (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32 := 0) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (bytes.push (rexU8 true (dst.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8))).push 0x8B
    pushSibRM b0 dst.val base idx scaleLog2 disp

@[inline] def emitMov64mr (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (bytes.push (rexU8 true (src.val ≥ 8) false (base.val ≥ 8))).push 0x89
    pushMemRM b0 src.val base disp

@[inline] def emitMov32mr (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (pushRexOpt bytes (src.val ≥ 8) false (base.val ≥ 8)).push 0x89
    pushMemRM b0 src.val base disp

@[inline] def emitMov16mr (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (pushRexOpt (bytes.push 0x66) (src.val ≥ 8) false (base.val ≥ 8)).push 0x89
    pushMemRM b0 src.val base disp

@[inline] def emitMov8mr (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := if legacyByteOperands base src then bytes
              else bytes.push (rexU8 false (src.val ≥ 8) false (base.val ≥ 8))
    pushMemRM (b0.push 0x88) src.val base disp

@[inline] def emitMov64mi (b : CodeBuf) (base : X64Reg) (disp imm : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := CodeBuf.pushPair bytes (rexU8 true false false (base.val ≥ 8)) 0xC7
    pushLe32 (pushMemRM b0 0 base disp) imm.toUInt32

@[inline] def emitMov32mi (b : CodeBuf) (base : X64Reg) (disp : Int32) (imm : UInt32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := pushMemRM ((pushRexOpt bytes false false (base.val ≥ 8)).push 0xC7) 0 base disp
    pushLe32 b0 imm

@[inline] def emitXor64rm (b : CodeBuf) (dst base : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (bytes.push (rexU8 true (dst.val ≥ 8) false (base.val ≥ 8))).push 0x33
    pushMemRM b0 dst.val base disp

@[inline] def emitAlu64rr (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true (src.val ≥ 8) false (dst.val ≥ 8)) (byteToU8 op.rmRegOpc) (modrmU8 3 src.val dst.val)

@[inline] def emitAlu32rr (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushPair (pushRexOpt bytes (src.val ≥ 8) false (dst.val ≥ 8)) (byteToU8 op.rmRegOpc) (modrmU8 3 src.val dst.val)

@[inline] def emitAlu64ri32 (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let bytes :=
      if fitsInt8 imm then
        CodeBuf.pushTriple bytes (rexU8 true false false (dst.val ≥ 8)) 0x83 (modrmU8 3 op.grp1Ext dst.val)
          |>.push (imm.toUInt32.toUInt8)
      else
        let b0 := CodeBuf.pushTriple bytes (rexU8 true false false (dst.val ≥ 8)) 0x81 (modrmU8 3 op.grp1Ext dst.val)
        pushLe32i b0 imm
    bytes

@[inline] def emitAlu32ri32 (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let bytes :=
      if fitsInt8 imm then
        CodeBuf.pushTriple (pushRexOpt bytes false false (dst.val ≥ 8)) 0x83 (modrmU8 3 op.grp1Ext dst.val) (imm.toUInt32.toUInt8)
      else
        let b0 := CodeBuf.pushPair (pushRexOpt bytes false false (dst.val ≥ 8)) 0x81 (modrmU8 3 op.grp1Ext dst.val)
        pushLe32i b0 imm
    bytes

@[inline] def emitAdc64rr (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true (src.val ≥ 8) false (dst.val ≥ 8)) 0x11 (modrmU8 3 src.val dst.val)

@[inline] def emitSbb64rr (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true (src.val ≥ 8) false (dst.val ≥ 8)) 0x19 (modrmU8 3 src.val dst.val)

@[inline] def emitAdc64ri8 (b : CodeBuf) (dst : X64Reg) (imm : Int8) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true false false (dst.val ≥ 8)) 0x83 (modrmU8 3 2 dst.val)
        |>.push (imm8U8 imm.toUInt8)

@[inline] def emitSbb64ri8 (b : CodeBuf) (dst : X64Reg) (imm : Int8) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true false false (dst.val ≥ 8)) 0x83 (modrmU8 3 3 dst.val)
        |>.push (imm8U8 imm.toUInt8)

@[inline] def emitCmovcc64rr (b : CodeBuf) (cc : X64Cond) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true (dst.val ≥ 8) false (src.val ≥ 8)) 0x0F ((0x40 + cc.code).toUInt8)
        |>.push (modrmU8 3 dst.val src.val)

@[inline] def emitTest64rr (b : CodeBuf) (x y : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true (y.val ≥ 8) false (x.val ≥ 8)) 0x85 (modrmU8 3 y.val x.val)

@[inline] def emitTest32rr (b : CodeBuf) (x y : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushPair (pushRexOpt bytes (y.val ≥ 8) false (x.val ≥ 8)) 0x85 (modrmU8 3 y.val x.val)

@[inline] def emitTest64ri32 (b : CodeBuf) (x : X64Reg) (imm : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := CodeBuf.pushTriple bytes (rexU8 true false false (x.val ≥ 8)) 0xF7 (modrmU8 3 0 x.val)
    pushLe32i b0 imm

@[inline] def emitTest32ri32 (b : CodeBuf) (x : X64Reg) (imm : UInt32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := CodeBuf.pushPair (pushRexOpt bytes false false (x.val ≥ 8)) 0xF7 (modrmU8 3 0 x.val)
    pushLe32 b0 imm

@[inline] def emitNeg64 (b : CodeBuf) (dst : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true false false (dst.val ≥ 8)) 0xF7 (modrmU8 3 3 dst.val)

@[inline] def emitNeg32 (b : CodeBuf) (dst : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushPair (pushRexOpt bytes false false (dst.val ≥ 8)) 0xF7 (modrmU8 3 3 dst.val)

@[inline] def emitImul64rr (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true (dst.val ≥ 8) false (src.val ≥ 8)) 0x0F 0xAF
        |>.push (modrmU8 3 dst.val src.val)

@[inline] def emitImul32rr (b : CodeBuf) (dst src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple (pushRexOpt bytes (dst.val ≥ 8) false (src.val ≥ 8)) 0x0F 0xAF (modrmU8 3 dst.val src.val)

@[inline] def emitImul64rri32 (b : CodeBuf) (dst src : X64Reg) (imm : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let bytes :=
      if fitsInt8 imm then
        CodeBuf.pushTriple bytes (rexU8 true (dst.val ≥ 8) false (src.val ≥ 8)) 0x6B (modrmU8 3 dst.val src.val)
          |>.push (imm.toUInt32.toUInt8)
      else
        let b0 := CodeBuf.pushTriple bytes (rexU8 true (dst.val ≥ 8) false (src.val ≥ 8)) 0x69 (modrmU8 3 dst.val src.val)
        pushLe32i b0 imm
    bytes

@[inline] def emitImul32rri32 (b : CodeBuf) (dst src : X64Reg) (imm : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let bytes :=
      if fitsInt8 imm then
        CodeBuf.pushTriple (pushRexOpt bytes (dst.val ≥ 8) false (src.val ≥ 8)) 0x6B (modrmU8 3 dst.val src.val) (imm.toUInt32.toUInt8)
      else
        let b0 := CodeBuf.pushPair (pushRexOpt bytes (dst.val ≥ 8) false (src.val ≥ 8)) 0x69 (modrmU8 3 dst.val src.val)
        pushLe32i b0 imm
    bytes

@[inline] def emitMul64 (b : CodeBuf) (src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true false false (src.val ≥ 8)) 0xF7 (modrmU8 3 4 src.val)

@[inline] def emitImul64Wide (b : CodeBuf) (src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true false false (src.val ≥ 8)) 0xF7 (modrmU8 3 5 src.val)

@[inline] def emitDiv64 (b : CodeBuf) (src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true false false (src.val ≥ 8)) 0xF7 (modrmU8 3 6 src.val)

@[inline] def emitIdiv64 (b : CodeBuf) (src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true false false (src.val ≥ 8)) 0xF7 (modrmU8 3 7 src.val)

@[inline] def emitDiv32 (b : CodeBuf) (src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushPair (pushRexOpt bytes false false (src.val ≥ 8)) 0xF7 (modrmU8 3 6 src.val)

@[inline] def emitIdiv32 (b : CodeBuf) (src : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushPair (pushRexOpt bytes false false (src.val ≥ 8)) 0xF7 (modrmU8 3 7 src.val)

@[inline] def emitCqo (b : CodeBuf) : CodeBuf :=
  b.withBytes fun bytes =>
    (bytes.push 0x48).push 0x99

@[inline] def emitCdq (b : CodeBuf) : CodeBuf :=
  b.withBytes fun bytes =>
    bytes.push 0x99

@[inline] def emitShift64cl (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true false false (dst.val ≥ 8)) 0xD3 (modrmU8 3 op.grp2Ext dst.val)

@[inline] def emitShift32cl (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushPair (pushRexOpt bytes false false (dst.val ≥ 8)) 0xD3 (modrmU8 3 op.grp2Ext dst.val)

@[inline] def emitShift64imm (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true false false (dst.val ≥ 8)) 0xC1 (modrmU8 3 op.grp2Ext dst.val)
        |>.push (imm8U8 imm)

@[inline] def emitShift32imm (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple (pushRexOpt bytes false false (dst.val ≥ 8)) 0xC1 (modrmU8 3 op.grp2Ext dst.val) (imm8U8 imm)

@[inline] def emitRor64ri8 (b : CodeBuf) (dst : X64Reg) (imm : UInt8) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true false false (dst.val ≥ 8)) 0xC1 (modrmU8 3 1 dst.val)
        |>.push (imm8U8 imm)

@[inline] def emitRor32ri8 (b : CodeBuf) (dst : X64Reg) (imm : UInt8) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple (pushRexOpt bytes false false (dst.val ≥ 8)) 0xC1 (modrmU8 3 1 dst.val) (imm8U8 imm)

@[inline] def emitRor16imm (b : CodeBuf) (dst : X64Reg) (imm : UInt8) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes 0x66 (rexU8 false false false (dst.val ≥ 8)) 0xC1
        |>.push (modrmU8 3 1 dst.val)
        |>.push (imm8U8 imm)

@[inline] def emitBswap64 (b : CodeBuf) (dst : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushTriple bytes (rexU8 true false false (dst.val ≥ 8)) 0x0F ((0xC8 + dst.val % 8).toUInt8)

@[inline] def emitBswap32 (b : CodeBuf) (dst : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushPair (pushRexOpt bytes false false (dst.val ≥ 8)) 0x0F ((0xC8 + dst.val % 8).toUInt8)

@[inline] def emitLeaRipRel (b : CodeBuf) (dst : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := CodeBuf.pushTriple bytes (rexU8 true (dst.val ≥ 8) false false) 0x8D (modrmU8 0 dst.val 5)
    pushLe32i b0 disp

@[inline] def emitLea64Disp (b : CodeBuf) (dst base : X64Reg) (disp : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (bytes.push (rexU8 true (dst.val ≥ 8) false (base.val ≥ 8))).push 0x8D
    pushMemRM b0 dst.val base disp

@[inline] def emitLea64Sib (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32 := 0) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (bytes.push (rexU8 true (dst.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8))).push 0x8D
    pushSibRM b0 dst.val base idx scaleLog2 disp

@[inline] def emitJmpRel8 (b : CodeBuf) (off : Int8) : CodeBuf :=
  b.withBytes fun bytes =>
    (bytes.push 0xEB).push (imm8U8 off.toUInt8)

@[inline] def emitJmpRel32 (b : CodeBuf) (off : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    pushLe32i (bytes.push 0xE9) off

@[inline] def emitJmpReg (b : CodeBuf) (tgt : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushPair (pushRexOpt bytes false false (tgt.val ≥ 8)) 0xFF (modrmU8 3 4 tgt.val)

@[inline] def emitJccRel8 (b : CodeBuf) (cc : X64Cond) (off : Int8) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := CodeBuf.pushPair bytes ((0x70 + cc.code).toUInt8) (imm8U8 off.toUInt8)
    b0

@[inline] def emitJccRel32 (b : CodeBuf) (cc : X64Cond) (off : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (bytes.push 0x0F).push ((0x80 + cc.code).toUInt8)
    pushLe32i b0 off

@[inline] def emitPush64 (b : CodeBuf) (r : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (pushRexOpt bytes false false (r.val ≥ 8)).push ((0x50 + r.val % 8).toUInt8)
    b0

@[inline] def emitPop64 (b : CodeBuf) (r : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    let b0 := (pushRexOpt bytes false false (r.val ≥ 8)).push ((0x58 + r.val % 8).toUInt8)
    b0

@[inline] def emitCallRel32 (b : CodeBuf) (off : Int32) : CodeBuf :=
  b.withBytes fun bytes =>
    pushLe32i (bytes.push 0xE8) off

@[inline] def emitCallReg (b : CodeBuf) (tgt : X64Reg) : CodeBuf :=
  b.withBytes fun bytes =>
    CodeBuf.pushPair (pushRexOpt bytes false false (tgt.val ≥ 8)) 0xFF (modrmU8 3 2 tgt.val)

@[inline] def emitRet (b : CodeBuf) : CodeBuf :=
  b.withBytes fun bytes =>
    bytes.push 0xC3

@[inline] def emitNop (b : CodeBuf) : CodeBuf :=
  b.withBytes fun bytes =>
    bytes.push 0x90

/-! ### Pending Rel32 Fixup Emitters (Zero-String Integer Target IDs) -/


@[inline] def emitJmpFixup (b : CodeBuf) (targetId : UInt32) : CodeBuf :=
  (b.emitU8 0xE9).emitRel32Fixup targetId fixupKindRel32

@[inline] def emitJccFixup (b : CodeBuf) (cc : X64Cond) (targetId : UInt32) : CodeBuf :=
  ((b.emitU8 0x0F).emitU8 ((0x80 + cc.code).toUInt8)).emitRel32Fixup targetId fixupKindRel32

@[inline] def emitCallFixup (b : CodeBuf) (targetId : UInt32) : CodeBuf :=
  (b.emitU8 0xE8).emitRel32Fixup targetId fixupKindRel32

@[inline] def emitLeaRipFixup (b : CodeBuf) (dst : X64Reg) (targetId : UInt32) : CodeBuf :=
  let b0 := ((b.emitU8 (rexU8 true (dst.val ≥ 8) false false)).emitU8 0x8D)
  (b0.emitU8 (modrmU8 0 dst.val 5)).emitRel32Fixup targetId fixupKindRel32

/-! ## 3. Exact `CodeBuf` ↔ `X64Encoder` Single-Source Equivalence Lemmas -/

section CodeBufEquiv

theorem emitMov64rr_bytes (b : CodeBuf) (dst src : X64Reg) :
    (emitMov64rr b dst src).bytes = CodeBuf.pushBytes b.bytes ((mov64rr dst src).map byteToU8) := rfl

theorem emitMov32rr_bytes (b : CodeBuf) (dst src : X64Reg) :
    (emitMov32rr b dst src).bytes = CodeBuf.pushBytes b.bytes ((mov32rr dst src).map byteToU8) := by
  simp only [emitMov32rr, mov32rr, pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitMov64ri_bytes (b : CodeBuf) (dst : X64Reg) (imm : UInt64) :
    (emitMov64ri b dst imm).bytes = CodeBuf.pushBytes b.bytes ((mov64ri dst imm).map byteToU8) := by
  simp only [emitMov64ri, mov64ri, pushLe64_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList]
  rfl

theorem emitMov64ri32_bytes (b : CodeBuf) (dst : X64Reg) (imm : Int32) :
    (emitMov64ri32 b dst imm).bytes = CodeBuf.pushBytes b.bytes ((mov64ri32 dst imm).map byteToU8) := by
  simp only [emitMov64ri32, mov64ri32, pushLe32i_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitMov32ri_bytes (b : CodeBuf) (dst : X64Reg) (imm : UInt32) :
    (emitMov32ri b dst imm).bytes = CodeBuf.pushBytes b.bytes ((mov32ri dst imm).map byteToU8) := by
  simp only [emitMov32ri, mov32ri, pushRexOpt_eq, pushLe32_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList]
  rfl

theorem emitMovsxd_bytes (b : CodeBuf) (dst src : X64Reg) :
    (emitMovsxd b dst src).bytes = CodeBuf.pushBytes b.bytes ((movsxd dst src).map byteToU8) := rfl

theorem emitMovzx8_64_bytes (b : CodeBuf) (dst src : X64Reg) :
    (emitMovzx8_64 b dst src).bytes = CodeBuf.pushBytes b.bytes ((movzx8_64 dst src).map byteToU8) := by
  unfold emitMovzx8_64 movzx8_64
  cases b
  dsimp only [CodeBuf.withBytes]
  split <;> rfl

theorem emitMovzx16_64_bytes (b : CodeBuf) (dst src : X64Reg) :
    (emitMovzx16_64 b dst src).bytes = CodeBuf.pushBytes b.bytes ((movzx16_64 dst src).map byteToU8) := by
  unfold emitMovzx16_64 movzx16_64
  cases b
  dsimp only [CodeBuf.withBytes]
  split <;> rfl

theorem emitMovsx8_64_bytes (b : CodeBuf) (dst src : X64Reg) :
    (emitMovsx8_64 b dst src).bytes = CodeBuf.pushBytes b.bytes ((movsx8_64 dst src).map byteToU8) := rfl

theorem emitMovsx16_64_bytes (b : CodeBuf) (dst src : X64Reg) :
    (emitMovsx16_64 b dst src).bytes = CodeBuf.pushBytes b.bytes ((movsx16_64 dst src).map byteToU8) := rfl

theorem emitSetcc8r_bytes (b : CodeBuf) (cc : X64Cond) (dst : X64Reg) :
    (emitSetcc8r b cc dst).bytes = CodeBuf.pushBytes b.bytes ((setcc8r cc dst).map byteToU8) := by
  unfold emitSetcc8r setcc8r; split <;> rfl

theorem emitMov64rm_bytes (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    (emitMov64rm b dst base disp).bytes = CodeBuf.pushBytes b.bytes ((mov64rm dst base disp).map byteToU8) := by
  simp only [emitMov64rm, mov64rm, pushMemRM_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitMov64mr_bytes (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) :
    (emitMov64mr b base disp src).bytes = CodeBuf.pushBytes b.bytes ((mov64mr base disp src).map byteToU8) := by
  simp only [emitMov64mr, mov64mr, pushMemRM_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitXor64rm_bytes (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    (emitXor64rm b dst base disp).bytes = CodeBuf.pushBytes b.bytes ((xor64rm dst base disp).map byteToU8) := by
  simp only [emitXor64rm, xor64rm, pushMemRM_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitAlu64rr_bytes (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) :
    (emitAlu64rr b op dst src).bytes = CodeBuf.pushBytes b.bytes ((alu64rr op dst src).map byteToU8) := rfl

theorem emitAlu32rr_bytes (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) :
    (emitAlu32rr b op dst src).bytes = CodeBuf.pushBytes b.bytes ((alu32rr op dst src).map byteToU8) := by
  simp only [emitAlu32rr, alu32rr, pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append, pushByteList]
  rfl

theorem emitAlu64ri32_bytes (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) :
    (emitAlu64ri32 b op dst imm).bytes = CodeBuf.pushBytes b.bytes ((alu64ri32 op dst imm).map byteToU8) := by
  unfold emitAlu64ri32 alu64ri32
  split
  · rfl
  · simp only [pushLe32i_eq, ← pushByteList_eq_pushBytes, pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitAlu32ri32_bytes (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) :
    (emitAlu32ri32 b op dst imm).bytes = CodeBuf.pushBytes b.bytes ((alu32ri32 op dst imm).map byteToU8) := by
  unfold emitAlu32ri32 alu32ri32
  split
  · simp only [pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append, pushByteList, byteToU8]; rfl
  · simp only [pushRexOpt_eq, pushLe32i_eq, ← pushByteList_eq_pushBytes, pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitAdc64rr_bytes (b : CodeBuf) (dst src : X64Reg) :
    (emitAdc64rr b dst src).bytes = CodeBuf.pushBytes b.bytes ((adc64rr dst src).map byteToU8) := rfl

theorem emitSbb64rr_bytes (b : CodeBuf) (dst src : X64Reg) :
    (emitSbb64rr b dst src).bytes = CodeBuf.pushBytes b.bytes ((sbb64rr dst src).map byteToU8) := rfl

theorem emitAdc64ri8_bytes (b : CodeBuf) (dst : X64Reg) (imm : Int8) :
    (emitAdc64ri8 b dst imm).bytes = CodeBuf.pushBytes b.bytes ((adc64ri8 dst imm).map byteToU8) := rfl

theorem emitSbb64ri8_bytes (b : CodeBuf) (dst : X64Reg) (imm : Int8) :
    (emitSbb64ri8 b dst imm).bytes = CodeBuf.pushBytes b.bytes ((sbb64ri8 dst imm).map byteToU8) := rfl

theorem emitCmovcc64rr_bytes (b : CodeBuf) (cc : X64Cond) (dst src : X64Reg) :
    (emitCmovcc64rr b cc dst src).bytes = CodeBuf.pushBytes b.bytes ((cmovcc64rr cc dst src).map byteToU8) := rfl

theorem emitTest64rr_bytes (b : CodeBuf) (x y : X64Reg) :
    (emitTest64rr b x y).bytes = CodeBuf.pushBytes b.bytes ((test64rr x y).map byteToU8) := rfl

theorem emitImul64rr_bytes (b : CodeBuf) (dst src : X64Reg) :
    (emitImul64rr b dst src).bytes = CodeBuf.pushBytes b.bytes ((imul64rr dst src).map byteToU8) := rfl

theorem emitImul64rri32_bytes (b : CodeBuf) (dst src : X64Reg) (imm : Int32) :
    (emitImul64rri32 b dst src imm).bytes = CodeBuf.pushBytes b.bytes ((imul64rri32 dst src imm).map byteToU8) := by
  unfold emitImul64rri32 imul64rri32
  split
  · rfl
  · simp only [pushLe32i_eq, ← pushByteList_eq_pushBytes, pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitImul32rri32_bytes (b : CodeBuf) (dst src : X64Reg) (imm : Int32) :
    (emitImul32rri32 b dst src imm).bytes = CodeBuf.pushBytes b.bytes ((imul32rri32 dst src imm).map byteToU8) := by
  unfold emitImul32rri32 imul32rri32
  split
  · simp only [pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append, pushByteList, byteToU8]; rfl
  · simp only [pushRexOpt_eq, pushLe32i_eq, ← pushByteList_eq_pushBytes, pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitMul64_bytes (b : CodeBuf) (src : X64Reg) :
    (emitMul64 b src).bytes = CodeBuf.pushBytes b.bytes ((mul64 src).map byteToU8) := rfl

theorem emitShift64imm_bytes (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) :
    (emitShift64imm b op dst imm).bytes = CodeBuf.pushBytes b.bytes ((shift64imm op dst imm).map byteToU8) := rfl

theorem emitShift32imm_bytes (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) :
    (emitShift32imm b op dst imm).bytes = CodeBuf.pushBytes b.bytes ((shift32imm op dst imm).map byteToU8) := by
  simp only [emitShift32imm, shift32imm, pushRexOpt_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitRor64ri8_bytes (b : CodeBuf) (dst : X64Reg) (imm : UInt8) :
    (emitRor64ri8 b dst imm).bytes = CodeBuf.pushBytes b.bytes ((ror64ri8 dst imm).map byteToU8) := rfl

theorem emitRor32ri8_bytes (b : CodeBuf) (dst : X64Reg) (imm : UInt8) :
    (emitRor32ri8 b dst imm).bytes = CodeBuf.pushBytes b.bytes ((ror32ri8 dst imm).map byteToU8) := by
  simp only [emitRor32ri8, ror32ri8, pushRexOpt_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitLea64Disp_bytes (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    (emitLea64Disp b dst base disp).bytes = CodeBuf.pushBytes b.bytes ((lea64Disp dst base disp).map byteToU8) := by
  simp only [emitLea64Disp, lea64Disp, pushMemRM_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitLea64Sib_bytes (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32) :
    (emitLea64Sib b dst base idx scaleLog2 disp).bytes =
      CodeBuf.pushBytes b.bytes ((lea64Sib dst base idx scaleLog2 disp).map byteToU8) := by
  simp only [emitLea64Sib, lea64Sib, pushSibRM_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitJmpRel8_bytes (b : CodeBuf) (off : Int8) :
    (emitJmpRel8 b off).bytes = CodeBuf.pushBytes b.bytes ((jmpRel8 off).map byteToU8) := rfl

theorem emitJmpRel32_bytes (b : CodeBuf) (off : Int32) :
    (emitJmpRel32 b off).bytes = CodeBuf.pushBytes b.bytes ((jmpRel32 off).map byteToU8) := by
  simp only [emitJmpRel32, jmpRel32, pushLe32i_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitJccRel8_bytes (b : CodeBuf) (cc : X64Cond) (off : Int8) :
    (emitJccRel8 b cc off).bytes = CodeBuf.pushBytes b.bytes ((jccRel8 cc off).map byteToU8) := rfl

theorem emitJccRel32_bytes (b : CodeBuf) (cc : X64Cond) (off : Int32) :
    (emitJccRel32 b cc off).bytes = CodeBuf.pushBytes b.bytes ((jccRel32 cc off).map byteToU8) := by
  simp only [emitJccRel32, jccRel32, pushLe32i_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitPush64_bytes (b : CodeBuf) (r : X64Reg) :
    (emitPush64 b r).bytes = CodeBuf.pushBytes b.bytes ((Trjitt.Emit.X64Encoder.push64 r).map byteToU8) := by
  simp only [emitPush64, Trjitt.Emit.X64Encoder.push64, pushRexOpt_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList]
  rfl

theorem emitPop64_bytes (b : CodeBuf) (r : X64Reg) :
    (emitPop64 b r).bytes = CodeBuf.pushBytes b.bytes ((Trjitt.Emit.X64Encoder.pop64 r).map byteToU8) := by
  simp only [emitPop64, Trjitt.Emit.X64Encoder.pop64, pushRexOpt_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList]
  rfl

theorem emitCallRel32_bytes (b : CodeBuf) (off : Int32) :
    (emitCallRel32 b off).bytes = CodeBuf.pushBytes b.bytes ((callRel32 off).map byteToU8) := by
  simp only [emitCallRel32, callRel32, pushLe32i_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitCallReg_bytes (b : CodeBuf) (tgt : X64Reg) :
    (emitCallReg b tgt).bytes = CodeBuf.pushBytes b.bytes ((callReg tgt).map byteToU8) := by
  simp only [emitCallReg, callReg, pushRexOpt_eq, ← pushByteList_eq_pushBytes, pushByteList_append,
             pushByteList, byteToU8]; rfl

theorem emitRet_bytes (b : CodeBuf) :
    (emitRet b).bytes = CodeBuf.pushBytes b.bytes (ret.map byteToU8) := rfl

theorem emitNop_bytes (b : CodeBuf) :
    (emitNop b).bytes = CodeBuf.pushBytes b.bytes (nop.map byteToU8) := rfl

end CodeBufEquiv

/-! ## 4. Universal Single-Step `ZellicX86.step` Theorems for New Zen 5 Instructions -/

section NewStepLemmas

/-- `IMUL r64, r64, imm32` (`0x6B` / `0x69`, truncated 64-bit product). -/
theorem step_imul64rri32 (prof : Profile) (s : State) (dst src : X64Reg) (imm : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (imul64rri32 dst src imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (imul64rri32 dst src imm).length)
        (s.cpu.gpr.set dst (s.cpu.gpr.get src * imm.toBitVec.signExtend 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_imul64rri32 prof.feat f dst src imm) ?_
  have hsext := decode_sext32_64_toNat imm.toUInt32
  have heq : imm.toUInt32.toBitVec = imm.toBitVec := rfl
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simpa [hsext, heq, setWidth_64_self] using
    congrArg (s.cpu.gpr.set dst) (bitvec_signExtend_mul_setWidth (w := 64) (s.cpu.gpr.get src) (imm.toBitVec.signExtend 64))

/-- `IMUL r32, r32, imm32` (`0x6B` / `0x69`, truncated 32-bit product zero-extended to 64 bits). -/
theorem step_imul32rri32 (prof : Profile) (s : State) (dst src : X64Reg) (imm : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (imul32rri32 dst src imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (imul32rri32 dst src imm).length)
        (s.cpu.gpr.set dst (((s.cpu.gpr.get src).setWidth 32 * imm.toBitVec).setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_imul32rri32 prof.feat f dst src imm) ?_
  have himm : BitVec.ofNat 32 imm.toUInt32.toNat = imm.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have : imm.toUInt32.toNat = imm.toBitVec.toNat := rfl
    simp [BitVec.toNat_ofNat, this, Nat.mod_eq_of_lt imm.toBitVec.isLt]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simpa [himm] using
    congrArg (fun v => s.cpu.gpr.set dst (v.setWidth 64))
      (bitvec_signExtend_mul_setWidth (w := 32) ((s.cpu.gpr.get src).setWidth 32) imm.toBitVec)

private theorem bv_rotateRight_zero {w : Nat} (x : BitVec w) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_rotateRight, hi]

/-- `ROR r64, imm8` (`REX.W C1 /1 ib`). -/
theorem step_ror64ri8 (prof : Profile) (s : State) (dst : X64Reg) (imm : UInt8)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (ror64ri8 dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 4)
        (s.cpu.gpr.set dst ((s.cpu.gpr.get dst).rotateRight (imm.toNat % 64)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_ror64ri8 prof.feat f dst imm) ?_
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    simp [Nat.mod_eq_of_lt imm.toBitVec.isLt]
  trjitt_x86_req
  by_cases hc0 : imm.toNat % 64 = 0
  · simp only [himm, hc0, ↓reduceIte]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
    simp [bv_rotateRight_zero]
  · have hmod : (imm.toNat % 64) % 64 = imm.toNat % 64 := Nat.mod_mod _ _
    by_cases hc1 : imm.toNat % 64 = 1
    · simp only [himm, hc0, hc1, hmod, ↓reduceIte, setWidth_64_self]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
      simp [setWidth_64_self, hc1]
    · simp only [himm, hc0, hc1, hmod, ↓reduceIte, setWidth_64_self]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
      simp [setWidth_64_self]

/-- `ROR r32, imm8` (`[REX] C1 /1 ib`, zero-extending to 64 bits). -/
theorem step_ror32ri8 (prof : Profile) (s : State) (dst : X64Reg) (imm : UInt8)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (ror32ri8 dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (ror32ri8 dst imm).length)
        (s.cpu.gpr.set dst (((s.cpu.gpr.get dst).setWidth 32).rotateRight (imm.toNat % 32) |>.setWidth 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_ror32ri8 prof.feat f dst imm) ?_
  have himm : (BitVec.ofNat 8 imm.toNat).toNat = imm.toNat := by
    simp [Nat.mod_eq_of_lt imm.toBitVec.isLt]
  trjitt_x86_req
  by_cases hc0 : imm.toNat % 32 = 0
  · simp only [himm, hc0, ↓reduceIte]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
    simp [bv_rotateRight_zero]
  · have hmod : (imm.toNat % 32) % 32 = imm.toNat % 32 := Nat.mod_mod _ _
    by_cases hc1 : imm.toNat % 32 = 1
    · simp only [himm, hc0, hc1, hmod, ↓reduceIte]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
      simp [hc1]
    · simp only [himm, hc0, hc1, hmod, ↓reduceIte]
      trjitt_x86_req
      refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
      simp

/-- `SETcc r8`: sets low 8 bits of `dst` to `1` if `cond cc` else `0`, preserving upper 56 bits & RFLAGS. -/
theorem step_setcc8r (prof : Profile) (s : State) (cc : X64Cond) (dst : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (setcc8r cc dst)) :
    ExecSteps prof 1 s (fun s' =>
      let old := s.cpu.gpr.get dst
      let b : BitVec 64 := if s.cpu.rflags.cond cc.code then 1#64 else 0#64
      StateAtFlags s s' (s.cpu.rip.add (setcc8r cc dst).length)
        (s.cpu.gpr.set dst ((old &&& BitVec.ofNat 64 0xFFFFFFFFFFFFFF00) ||| b))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_setcc8r prof.feat f cc dst) ?_
  have hcond_eq : ({ s.cpu.rflags with rf := false } : Rflags).cond cc.code = s.cpu.rflags.cond cc.code := by
    cases cc <;> rfl
  have hmask : ~~~(BitVec.ofNat 64 0xFF) = BitVec.ofNat 64 0xFFFFFFFFFFFFFF00 := by decide
  have hbool : ∀ b : Bool, ((BitVec.ofBool b).setWidth 8).setWidth 64 = if b then 1#64 else 0#64 := by
    intro b; cases b <;> decide
  dsimp only [exec, Sem.setcc]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [htf], ?_, rfl, rfl, rfl⟩, rfl⟩⟩
  simp [hcond_eq, hmask, hbool]

theorem step_movzx8_64 (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (movzx8_64 dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (movzx8_64 dst src).length)
        (s.cpu.gpr.set dst (((s.cpu.gpr.get src).setWidth 8).setWidth 64))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_movzx8_64 prof.feat f dst src) ?_
  by_cases h : legacyByteOperands dst src = true
  · simp only [h, ↓reduceIte]
    dsimp only [exec, Sem.movzx]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
    have hz (v : BitVec 8) : (v.setWidth 32).setWidth 64 = v.setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show v.toNat < 2^32 from
        Nat.lt_trans v.isLt (by decide))]
    simp [setWidth_64_self, hz]
  · simp only [h, ↓reduceIte]
    dsimp only [exec, Sem.movzx]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
    simp [setWidth_64_self]

theorem step_movzx16_64 (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (movzx16_64 dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (movzx16_64 dst src).length)
        (s.cpu.gpr.set dst (((s.cpu.gpr.get src).setWidth 16).setWidth 64))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_movzx16_64 prof.feat f dst src) ?_
  by_cases h : legacyWordOperands dst src = true
  · simp only [h, ↓reduceIte]
    dsimp only [exec, Sem.movzx]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
    have hz (v : BitVec 16) : (v.setWidth 32).setWidth 64 = v.setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show v.toNat < 2^32 from
        Nat.lt_trans v.isLt (by decide))]
    simp [setWidth_64_self, hz]
  · simp only [h, ↓reduceIte]
    dsimp only [exec, Sem.movzx]
    trjitt_x86_req
    refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
    simp [setWidth_64_self]

/-- `MOVSX r64, r8` (`REX.W 0F BE /r`). -/
theorem step_movsx8_64 (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (movsx8_64 dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 4)
        (s.cpu.gpr.set dst (((s.cpu.gpr.get src).setWidth 8).signExtend 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_movsx8_64 prof.feat f dst src) ?_
  dsimp only [exec, Sem.movsx, movSigned]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [htf], ?_, rfl, rfl, rfl⟩⟩
  simp [setWidth_64_self]

/-- `MOVSX r64, r16` (`REX.W 0F BF /r`). -/
theorem step_movsx16_64 (prof : Profile) (s : State) (dst src : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (movsx16_64 dst src)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 4)
        (s.cpu.gpr.set dst (((s.cpu.gpr.get src).setWidth 16).signExtend 64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_movsx16_64 prof.feat f dst src) ?_
  dsimp only [exec, Sem.movsx, movSigned]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [htf], ?_, rfl, rfl, rfl⟩⟩
  simp [setWidth_64_self]

/-- `LEA r64, [base + disp]` (`dst := base + sext32(disp)`, preserves RFLAGS!). -/
theorem step_lea64Disp (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (lea64Disp dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (lea64Disp dst base disp).length)
        (s.cpu.gpr.set dst (s.cpu.gpr.get base + disp.toBitVec.signExtend 64))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_lea64Disp prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.lea, effOffset]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [htf], ?_, rfl, rfl, rfl⟩, rfl⟩⟩
  simp [hsext, heq, setWidth_64_self]

/-- `LEA r64, [base + idx * (1 << scaleLog2) + disp]` (`idx ≠ rsp`, preserves RFLAGS!). -/
theorem step_lea64Sib (prof : Profile) (s : State) (dst base idx : X64Reg)
    (scaleLog2 : Fin 4) (disp : Int32) (hidx_ne : idx ≠ rsp)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (lea64Sib dst base idx scaleLog2 disp)) :
    ExecSteps prof 1 s (fun s' =>
      StateAtFlags s s' (s.cpu.rip.add (lea64Sib dst base idx scaleLog2 disp).length)
        (s.cpu.gpr.set dst
          (s.cpu.gpr.get base + s.cpu.gpr.get idx * BitVec.ofNat 64 (2 ^ scaleLog2.val) +
           disp.toBitVec.signExtend 64))
        (fun f' => f' = { s.cpu.rflags with rf := false })) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_lea64Sib prof.feat f dst base idx scaleLog2 disp hidx_ne) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.lea, effOffset]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨⟨rfl, rfl, rfl, by simp [htf], ?_, rfl, rfl, rfl⟩, rfl⟩⟩
  simp [hsext, heq, setWidth_64_self]

/-- `ADC r64, sign-ext imm8` (`dst := dst + sext8(imm) + CF`). -/
theorem step_adc64ri8 (prof : Profile) (s : State) (dst : X64Reg) (imm : Int8)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (adc64ri8 dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 4)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst + imm.toBitVec.signExtend 64 +
          if s.cpu.rflags.cf then 1#64 else 0#64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_adc64ri8 prof.feat f dst imm) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 imm.toUInt8.toNat) = imm.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat imm.toBitVec
  have hcf : (BitVec.ofBool s.cpu.rflags.cf).setWidth 64 = if s.cpu.rflags.cf then 1#64 else 0#64 := by
    cases s.cpu.rflags.cf <;> decide
  dsimp only [exec, Sem.adc]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
  simp [hsext, hcf, setWidth_64_self]

/-- `SBB r64, sign-ext imm8` (`dst := dst - sext8(imm) - CF`). -/
theorem step_sbb64ri8 (prof : Profile) (s : State) (dst : X64Reg) (imm : Int8)
    (htf : s.cpu.rflags.tf = false)
    (hcode : BytesAt prof.feat s s.cpu.rip (sbb64ri8 dst imm)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add 4)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst - imm.toBitVec.signExtend 64 -
          if s.cpu.rflags.cf then 1#64 else 0#64))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_sbb64ri8 prof.feat f dst imm) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 imm.toUInt8.toNat) = imm.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat imm.toBitVec
  have hcf : (BitVec.ofBool s.cpu.rflags.cf).setWidth 64 = if s.cpu.rflags.cf then 1#64 else 0#64 := by
    cases s.cpu.rflags.cf <;> decide
  dsimp only [exec, Sem.sbb]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
  simp [hsext, hcf, setWidth_64_self]

/-- `JMP r64` (`[REX] FF /4`). -/
theorem step_jmpReg (prof : Profile) (s : State) (tgt : X64Reg)
    (htf : s.cpu.rflags.tf = false)
    (hcan : Addr.canonical prof.feat.la57 (s.cpu.gpr.get tgt) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (jmpReg tgt)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.gpr.get tgt) s.cpu.gpr) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_jmpReg prof.feat f tgt) ?_
  dsimp only [exec, Sem.jmp, jumpTo]
  trjitt_x86_req
  simp only [setWidth_64_self, hcan, ↓reduceIte]
  trjitt_x86_req
  exact ⟨_, rfl, ⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩⟩

private theorem x86_checkAccess_rip_rf (feat : Features) (s : State) (sp : HostSpan)
    (acc : Access) (stack : Bool) (off n : Nat) (rip' : Addr) (rf' : Bool)
    (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm feat s sp acc)
    (hin : off + n ≤ sp.len) :
    checkAccess feat
      { proc := s.proc,
        cpu := { gpr := s.cpu.gpr, rip := rip',
                 rflags := { cf := s.cpu.rflags.cf, pf := s.cpu.rflags.pf, af := s.cpu.rflags.af,
                             zf := s.cpu.rflags.zf, sf := s.cpu.rflags.sf, tf := s.cpu.rflags.tf,
                             if_ := s.cpu.rflags.if_, df := s.cpu.rflags.df, of := s.cpu.rflags.of,
                             iopl := s.cpu.rflags.iopl, nt := s.cpu.rflags.nt, rf := rf',
                             vm := s.cpu.rflags.vm, ac := s.cpu.rflags.ac, vif := s.cpu.rflags.vif,
                             vip := s.cpu.rflags.vip, id := s.cpu.rflags.id },
                 seg := s.cpu.seg, x87 := s.cpu.x87, vec := s.cpu.vec, pkru := s.cpu.pkru },
        thread := s.thread }
      ⟨Addr.add sp.base off, stack⟩ acc n = Pure.pure none :=
  x86_checkAccess_of_spanPerm feat _ sp acc stack off n hac hperm hin

/-- `MOV r64, [base + disp]` over `ZellicX86.step` when `[ea, ea+8)` lies inside a readable `HostSpan`. -/
theorem step_mov64rm (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (s.cpu.rip.add (mov64rm dst base disp).length)
        (s.cpu.gpr.set dst (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base off) 8)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      x86_checkAccess_rip_rf prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, htf, ?_, rfl, rfl, rfl⟩⟩
  simp [setWidth_64_self]

/-- `MOV [base + disp], r64` over `ZellicX86.step` when `[ea, ea+8)` lies inside a writable `HostSpan`.
    Besides the stored bytes and `rip`, nothing changes: general and vector registers and the
    thread record are kept. -/
theorem step_mov64mr_df (prof : Profile) (s : State) (base : X64Reg) (disp : Int32) (src : X64Reg)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64mr base disp src)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base off)
        (ZellicX86.toBytesLE (s.cpu.gpr.get src) 8))).proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = s.cpu.rip.add (mov64mr base disp src).length ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr ∧
      s'.cpu.vec = s.cpu.vec ∧
      s'.thread = s.thread ∧
      s'.cpu.rflags.df = s.cpu.rflags.df) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_mov64mr prof.feat f base disp src) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.mov, readOp, writeOp, memRef, effOffset, Prog.write]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      x86_checkAccess_rip_rf prof.feat s sp .write _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨by simp [setWidth_64_self, State.withMem], rfl, rfl, htf, hac, rfl, rfl, rfl, rfl⟩⟩

/-- `step_mov64mr_df` without the direction flag. -/
theorem step_mov64mr (prof : Profile) (s : State) (base : X64Reg) (disp : Int32) (src : X64Reg)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (mov64mr base disp src)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base off)
        (ZellicX86.toBytesLE (s.cpu.gpr.get src) 8))).proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = s.cpu.rip.add (mov64mr base disp src).length ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr ∧
      s'.cpu.vec = s.cpu.vec ∧
      s'.thread = s.thread) :=
  (step_mov64mr_df prof s base disp src sp off htf hac hperm hin hea hcode).mono
    fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- `XOR r64, [base + disp]` over `ZellicX86.step` (used by 13-insn branchless `pubkeyEqBranch`). -/
theorem step_xor64rm (prof : Profile) (s : State) (dst base : X64Reg) (disp : Int32)
    (sp : HostSpan) (off : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hin : off + 8 ≤ sp.len)
    (hea : s.cpu.gpr.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hcode : BytesAt prof.feat s s.cpu.rip (xor64rm dst base disp)) :
    ExecSteps prof 1 s (fun s' =>
      let rhs := ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base off) 8)
      StateAt s s' (s.cpu.rip.add (xor64rm dst base disp).length)
        (s.cpu.gpr.set dst (s.cpu.gpr.get dst ^^^ rhs))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_xor64rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.xor, alu, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 + BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) =
      Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      x86_checkAccess_rip_rf prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl, rfl, rfl, by simp [Rflags.arith, htf], ?_, rfl, rfl, rfl⟩⟩
  simp [setWidth_64_self]

/-- Hardware RSB `CALL rel32` (`E8 cd`) over `ZellicX86.step`: pushes return RIP `rip + 5`
    onto `sp` at `rsp - 8`, decrements `rsp`, and jumps to `rip + 5 + sext32(off)`. -/
theorem step_callRel32 (prof : Profile) (s : State) (off : Int32)
    (sp : HostSpan) (spOff : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hshstk : s.thread.shstk = none)
    (hperm : X86SpanPerm prof.feat s sp .write)
    (hsp_lo : 8 ≤ spOff) (hsp_hi : spOff ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hcan : Addr.canonical prof.feat.la57 ((s.cpu.rip.add 5) + off.toBitVec.signExtend 64) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip (callRel32 off)) :
    ExecSteps prof 1 s (fun s' =>
      s'.proc = (s.withMem (writeBytes s.proc.mm.mem (Addr.add sp.base (spOff - 8))
        (ZellicX86.toBytesLE (s.cpu.rip.add 5) 8))).proc ∧
      s'.cpu.pkru = s.cpu.pkru ∧
      s'.cpu.rip = (s.cpu.rip.add 5) + off.toBitVec.signExtend 64 ∧
      s'.cpu.rflags.tf = false ∧
      s'.cpu.rflags.ac = false ∧
      s'.cpu.gpr = s.cpu.gpr.set rsp (Addr.add sp.base (spOff - 8))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (fun f => decode_callRel32 prof.feat f off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 32 64 off.toUInt32.toNat) = off.toBitVec.signExtend 64 := by
    simpa using decode_sext32_64_toNat off.toUInt32
  have hsp_sub : Addr.add sp.base spOff - 8 = Addr.add sp.base (spOff - 8) := by
    simp only [Addr.add]
    have hsplit : spOff = (spOff - 8) + 8 := by omega
    conv => lhs; rw [hsplit, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.add_sub_cancel]
  have h4 : (4 : Reg) = rsp := rfl
  simp only [exec, Sem.call, Prog.readThread, Prog.readRip, ZellicX86.push64, Prog.readReg,
             Prog.writeReg, Prog.writeRip, Prog.write, done, Prog.bind, Bind.bind, Pure.pure,
             Prog.run, State.modCpu, hshstk, hsext, hcan, Bool.not_true, Bool.false_eq_true,
             ↓reduceIte, h4, hsp_eq, hsp_sub, show (64 / 8 : Nat) = 8 by decide]
  rw [x86_checkAccess_rip_rf prof.feat s sp .write true (spOff - 8) 8 _ false hac hperm (by omega)]
  simp only [Pure.pure, Req.bind, State.withMem]
  exact ReqAll.pure ⟨_, rfl, ⟨rfl, rfl, rfl, htf, hac, rfl⟩⟩

/-- Hardware RSB `RET` (`C3`) over `ZellicX86.step`: pops return address from `[rsp]` inside `sp`,
    increments `rsp` by 8, and jumps to the popped canonical address. -/
theorem step_ret (prof : Profile) (s : State) (sp : HostSpan) (spOff : Nat)
    (htf : s.cpu.rflags.tf = false) (hac : s.cpu.rflags.ac = false)
    (hshstk : s.thread.shstk = none)
    (hperm : X86SpanPerm prof.feat s sp .read)
    (hsp_hi : spOff + 8 ≤ sp.len)
    (hsp_eq : s.cpu.gpr.get rsp = Addr.add sp.base spOff)
    (hcan : Addr.canonical prof.feat.la57
      (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base spOff) 8)) = true)
    (hcode : BytesAt prof.feat s s.cpu.rip ret) :
    ExecSteps prof 1 s (fun s' =>
      StateAt s s' (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem (Addr.add sp.base spOff) 8))
        (s.cpu.gpr.set rsp (Addr.add sp.base (spOff + 8)))) := by
  refine ExecSteps.one_of_bytesAt htf hcode (decode_ret prof.feat) ?_
  have hsp_add : Addr.add sp.base spOff + 8 = Addr.add sp.base (spOff + 8) := by
    simp only [Addr.add, BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add spOff 8).symm
  have h4 : (4 : Reg) = rsp := rfl
  dsimp only [exec, Sem.ret]
  simp only [Bool.false_eq_true, ↓reduceIte, Prog.readThread, Prog.readReg, Prog.read,
             Prog.writeReg, Prog.writeRip, done, Prog.bind, Bind.bind, Pure.pure, Prog.run,
             State.modCpu, hshstk, h4, hsp_eq, show (64 / 8 : Nat) = 8 by decide]
  rw [x86_checkAccess_rip_rf prof.feat s sp .read true spOff 8 _ false hac hperm hsp_hi]
  simp only [Pure.pure, Req.bind, Prog.run, State.modCpu, h4, hsp_eq, show (64 / 8 : Nat) = 8 by decide,
             hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsp_add]
  exact ReqAll.pure ⟨_, rfl, ⟨rfl, rfl, rfl, htf, rfl, rfl, rfl, rfl⟩⟩

end NewStepLemmas

/-! ## 5. `X64StepSpec` Lifters for Bitmask-Footprint Composition (`trjitt_x64_seq`) -/

section StepSpecLifters

private theorem flagsBit_self_ne_zero : ¬ ((flagsBit &&& flagsBit) == 0) = true := by decide

/-- Lift a single-register-modifying `StateAt` step (`ExecSteps prof k`) into a pure (`zoneMod = 0`)
    `X64StepSpec` with footprint `(regBit dst.val ||| flagsBit)`. -/
theorem x64StepSpec_of_stateAt_reg {prof : Profile} {zones : ZoneMap} {k : Nat}
    {dst : X64Reg} {Pre : State → Prop} {valFn : State → BitVec 64} {ripFn : State → Addr}
    (h : ∀ s, s.cpu.rflags.tf = false → Pre s →
      ExecSteps prof k s (fun s' => StateAt s s' (ripFn s) (s.cpu.gpr.set dst (valFn s)))) :
    X64StepSpec prof zones k (regBit dst.val ||| flagsBit) 0 Pre
      (fun s s' => s'.cpu.rip = ripFn s ∧ s'.cpu.gpr.get dst = valFn s) := by
  refine ⟨fun s htf hpre => (h s htf hpre).mono fun s' hst => ?_⟩
  refine ⟨X64Frame.of_proc_eq hst.tf_false hst.pkru_eq hst.proc_eq hst.vec_eq hst.thread_eq hst.acdf_eq ?_
            (fun h0 => absurd (u32_and_or_eq_zero_right h0) flagsBit_self_ne_zero),
          hst.rip_eq, by rw [hst.gprs_eq, gprs_get_set_self]⟩
  intro r hclear
  rw [hst.gprs_eq]
  have hne : dst ≠ r := by
    intro heq; subst heq
    have h0 := u32_and_or_eq_zero_left (a := regBit dst.val) (b := flagsBit) (m := regBit dst.val) hclear
    rw [u32_and_eq_zero_iff] at h0
    have hlt : dst.val < 32 := by have := dst.isLt; omega
    have hbit := congrArg (fun x : BitVec 32 => x.getLsbD dst.val) h0
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
    have hr1 : (regBit dst.val).toBitVec.getLsbD dst.val = true := by
      unfold regBit
      have htoNat : dst.val.toUInt32.toNat = dst.val := by
        simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
      rw [Trjitt.Tactics.u32_toBitVec_shiftLeft_lt (1 : UInt32) dst.val.toUInt32 (by omega), htoNat,
          BitVec.getLsbD_shiftLeft]
      simp [hlt]
    simp [hr1] at hbit
  exact gprs_get_set_ne s.cpu.gpr hne (valFn s)

/-- Lift a flag-preserving single-register `StateAtFlags` step into a pure `X64StepSpec`
    with footprint `(regBit dst.val)` (does not clobber `RFLAGS`, except clearing `RF`). -/
theorem x64StepSpec_of_stateAt_noReg {prof : Profile} {zones : ZoneMap} {k : Nat}
    {Pre : State → Prop} {ripFn : State → Addr} {Post : State → State → Prop}
    (h : ∀ s, s.cpu.rflags.tf = false → Pre s →
      ExecSteps prof k s (fun s' => StateAt s s' (ripFn s) s.cpu.gpr ∧ Post s s')) :
    X64StepSpec prof zones k flagsBit 0 Pre
      (fun s s' => s'.cpu.rip = ripFn s ∧ Post s s') := by
  refine ⟨fun s htf hpre => (h s htf hpre).mono fun s' ⟨hst, hpo⟩ => ?_⟩
  refine ⟨X64Frame.of_proc_eq hst.tf_false hst.pkru_eq hst.proc_eq hst.vec_eq hst.thread_eq hst.acdf_eq
            (fun r _ => by rw [hst.gprs_eq]) (fun h0 => absurd h0 (by decide)),
          hst.rip_eq, hpo⟩

end StepSpecLifters

#trjitt_verify_axioms bytesAt_of_sliceAt_x64
#trjitt_verify_axioms step_imul64rri32
#trjitt_verify_axioms step_imul32rri32
#trjitt_verify_axioms step_ror64ri8
#trjitt_verify_axioms step_ror32ri8
#trjitt_verify_axioms step_setcc8r
#trjitt_verify_axioms step_movzx8_64
#trjitt_verify_axioms step_movzx16_64
#trjitt_verify_axioms step_movsx8_64
#trjitt_verify_axioms step_movsx16_64
#trjitt_verify_axioms step_lea64Disp
#trjitt_verify_axioms step_lea64Sib
#trjitt_verify_axioms step_adc64ri8
#trjitt_verify_axioms step_sbb64ri8
#trjitt_verify_axioms step_mov64rm
#trjitt_verify_axioms step_mov64mr
#trjitt_verify_axioms step_xor64rm
#trjitt_verify_axioms step_callRel32
#trjitt_verify_axioms step_ret
#trjitt_verify_axioms x64StepSpec_of_stateAt_reg

end Trjitt.Backend.X64CodeBuf
