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

/-! ## 6. Translation-Invariant Pre-Baked `CodeBuf` Template Algebra (`ShiftEmit`) -/

section ShiftEmit

abbrev emptyCodeBuf : CodeBuf := ⟨ByteArray.empty, #[], ⟨ByteArray.empty, rfl⟩⟩

theorem ba_append_empty (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ByteArray.ext; apply Array.ext'; simp

theorem ba_empty_append (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ByteArray.ext; apply Array.ext'; simp

theorem ba_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext; apply Array.ext'; simp [List.append_assoc]

theorem ba_push_append (a b : ByteArray) (v : UInt8) : (a ++ b).push v = a ++ b.push v := by
  apply ByteArray.ext; apply Array.ext'; simp

theorem ba_pushPair_append (a b : ByteArray) (u v : UInt8) :
    CodeBuf.pushPair (a ++ b) u v = a ++ CodeBuf.pushPair b u v := by
  simp only [CodeBuf.pushPair, ba_push_append]

theorem ba_pushTriple_append (a b : ByteArray) (u v w : UInt8) :
    CodeBuf.pushTriple (a ++ b) u v w = a ++ CodeBuf.pushTriple b u v w := by
  simp only [CodeBuf.pushTriple, ba_push_append]

theorem ba_pushBytes_append (a b : ByteArray) (bs : List UInt8) :
    CodeBuf.pushBytes (a ++ b) bs = a ++ CodeBuf.pushBytes b bs := by
  induction bs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [CodeBuf.pushBytes, ba_push_append, ih]

theorem ba_pushByteList_append (a b : ByteArray) (bs : List Byte) :
    pushByteList (a ++ b) bs = a ++ pushByteList b bs := by
  rw [pushByteList_eq_pushBytes, pushByteList_eq_pushBytes, ba_pushBytes_append]

theorem ba_appendWord_append (a b : ByteArray) (v : UInt32) :
    CodeBuf.appendWord (a ++ b) v = a ++ CodeBuf.appendWord b v := by
  rw [CodeBuf.appendWord_eq_pushWord]
  simp only [CodeBuf.pushWord, ba_push_append]

theorem ba_pushLe32_append (a b : ByteArray) (v : UInt32) :
    pushLe32 (a ++ b) v = a ++ pushLe32 b v := by
  rw [pushLe32_eq, pushLe32_eq, ba_pushByteList_append]

theorem ba_pushLe32i_append (a b : ByteArray) (v : Int32) :
    pushLe32i (a ++ b) v = a ++ pushLe32i b v := by
  rw [pushLe32i_eq, pushLe32i_eq, ba_pushByteList_append]

theorem ba_pushLe64_append (a b : ByteArray) (v : UInt64) :
    pushLe64 (a ++ b) v = a ++ pushLe64 b v := by
  rw [pushLe64_eq, pushLe64_eq, ba_pushByteList_append]

theorem ba_pushRexOpt_append (a b : ByteArray) (r xx bb : Bool) :
    pushRexOpt (a ++ b) r xx bb = a ++ pushRexOpt b r xx bb := by
  rw [pushRexOpt_eq, pushRexOpt_eq, ba_pushByteList_append]

theorem ba_pushMemRM_append (a b : ByteArray) (f : Nat) (base : X64Reg) (disp : Int32) :
    pushMemRM (a ++ b) f base disp = a ++ pushMemRM b f base disp := by
  rw [pushMemRM_eq, pushMemRM_eq, ba_pushByteList_append]

theorem ba_pushSibRM_append (a b : ByteArray) (f : Nat) (base idx : X64Reg) (sc : Fin 4) (disp : Int32) :
    pushSibRM (a ++ b) f base idx sc disp = a ++ pushSibRM b f base idx sc disp := by
  rw [pushSibRM_eq, pushSibRM_eq, ba_pushByteList_append]

theorem ba_pushMovq_append (a b : ByteArray) (opc xmm : UInt8) (gpr : X64Reg) :
    pushMovq (a ++ b) opc xmm gpr = a ++ pushMovq b opc xmm gpr := by
  simp only [pushMovq, ba_push_append]

private theorem list_set_append (xs ys : List UInt8) (k : Nat) (v : UInt8) :
    (xs ++ ys).set (xs.length + k) v = xs ++ ys.set k v := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hidx : (x :: xs).length + k = (xs.length + k) + 1 := by simp [Nat.add_right_comm, Nat.add_assoc]
    rw [List.cons_append, hidx, List.set_cons_succ, ih, List.cons_append]

theorem ba_set_append (a b : ByteArray) (k : Nat) (v : UInt8) :
    (a ++ b).set! (a.size + k) v = a ++ b.set! k v := by
  apply ByteArray.ext
  apply Array.ext'
  have hd : ∀ (x : ByteArray) (i : Nat) (u : UInt8), (x.set! i u).data = x.data.setIfInBounds i u := by
    intro ⟨xd⟩ i u; rfl
  rw [hd, ByteArray.data_append, ByteArray.data_append, hd]
  simp only [ByteArray.size, Array.toList_setIfInBounds, Array.toList_append, ← Array.length_toList]
  exact list_set_append a.data.toList b.data.toList k v

theorem ba_patchU32LE_append (a b : ByteArray) (k : Nat) (w : UInt32) :
    CodeBuf.patchU32LE (a ++ b) (a.size + k) w = a ++ CodeBuf.patchU32LE b k w := by
  unfold CodeBuf.patchU32LE
  simp only [Nat.add_assoc, ba_set_append]

theorem ba_patchI32LE_append (a b : ByteArray) (k : Nat) (d : Int32) :
    CodeBuf.patchI32LE (a ++ b) (a.size + k) d = a ++ CodeBuf.patchI32LE b k d :=
  ba_patchU32LE_append a b k d.toUInt32

theorem nat_add_toUInt32 (a b : Nat) : (a + b).toUInt32 = a.toUInt32 + b.toUInt32 := by
  apply UInt32.toNat_inj.mp
  simp [Nat.toUInt32, UInt32.toNat_add, Nat.add_mod]

/-- Replay pre-baked template fixups onto `fx₀` shifted by `base` and mapped through `mapTgt`. -/
@[inline] def replayFixups (base : UInt32) (mapTgt : UInt32 → UInt32)
    (arr : Array FixupSlab.Entry) (fx₀ : FixupSlab) : FixupSlab :=
  arr.foldl (fun s (pos, sym, kind) =>
    CodeBuf.pushFixup s (base + pos) (mapTgt sym) kind) fx₀

theorem replayFixups_empty (base : UInt32) (mapTgt : UInt32 → UInt32) (fx₀ : FixupSlab) :
    replayFixups base mapTgt #[] fx₀ = fx₀ := rfl

theorem emptyCodeBuf_fixups : emptyCodeBuf.fixups = #[] := by
  unfold emptyCodeBuf CodeBuf.fixups FixupSlab.toArray FixupSlab.size
  have h0 : ByteArray.empty.size / 9 = 0 := rfl
  simp [h0]

theorem replayFixups_push (base : UInt32) (mapTgt : UInt32 → UInt32)
    (arr : Array FixupSlab.Entry) (e : FixupSlab.Entry) (fx₀ : FixupSlab) :
    replayFixups base mapTgt (arr.push e) fx₀ =
      CodeBuf.pushFixup (replayFixups base mapTgt arr fx₀) (base + e.1) (mapTgt e.2.1) e.2.2 := by
  unfold replayFixups
  rw [Array.foldl_push]

/-- Lockstep translation invariance: running an emitter from `b₀` appends the exact bytes of running
    it from `emptyCodeBuf` and shifts all recorded fixups by `b₀.bytes.size.toUInt32`. -/
class ShiftedFx (b₀ : CodeBuf) (mapTgt : UInt32 → UInt32) (be bf : CodeBuf) : Prop where
  bytes_eq : bf.bytes = b₀.bytes ++ be.bytes
  pcs_eq   : bf.pcOffs = b₀.pcOffs
  fx_eq    : bf.fixupData = replayFixups b₀.bytes.size.toUInt32 mapTgt be.fixups b₀.fixupData

theorem ShiftedFx.size_eq {b₀ : CodeBuf} {m : UInt32 → UInt32} {be bf : CodeBuf}
    (h : ShiftedFx b₀ m be bf) : bf.bytes.size = b₀.bytes.size + be.bytes.size := by
  rw [h.bytes_eq, ByteArray.size_append]

theorem ShiftedFx.to_emitByteArray {b₀ : CodeBuf} {m : UInt32 → UInt32} {be bf : CodeBuf}
    (h : ShiftedFx b₀ m be bf) (hfx : be.fixups = #[]) :
    bf = b₀.emitByteArray be.bytes := by
  cases bf; cases b₀
  rcases h with ⟨hb, hp, hf⟩
  rw [hfx, replayFixups_empty] at hf
  dsimp only [CodeBuf.emitByteArray] at *
  subst hb; subst hp; subst hf; rfl

theorem ShiftedFx.to_template {b₀ : CodeBuf} {m : UInt32 → UInt32} {be bf : CodeBuf}
    (h : ShiftedFx b₀ m be bf) :
    bf = ⟨b₀.bytes ++ be.bytes, b₀.pcOffs,
          replayFixups b₀.bytes.size.toUInt32 m be.fixups b₀.fixupData⟩ := by
  cases bf
  rcases h with ⟨hb, hp, hf⟩
  dsimp only at *
  subst hb; subst hp; subst hf; rfl

instance ShiftedFx.base (b₀ : CodeBuf) (m : UInt32 → UInt32) :
    ShiftedFx b₀ m emptyCodeBuf b₀ where
  bytes_eq := (ba_append_empty b₀.bytes).symm
  pcs_eq := rfl
  fx_eq := by rw [emptyCodeBuf_fixups, replayFixups_empty]

theorem ShiftedFx.of_withBytes {b₀ : CodeBuf} {m : UInt32 → UInt32} {be bf : CodeBuf}
    {f : ByteArray → ByteArray}
    (hf : ∀ x, f (b₀.bytes ++ x) = b₀.bytes ++ f x)
    [h : ShiftedFx b₀ m be bf] :
    ShiftedFx b₀ m (be.withBytes f) (bf.withBytes f) where
  bytes_eq := by
    have hb := h.bytes_eq
    rcases be with ⟨eb, _, _⟩; rcases bf with ⟨fb, _, _⟩
    dsimp only [CodeBuf.withBytes] at *
    rw [hb, hf]
  pcs_eq := by rcases bf with ⟨_, _, _⟩; exact h.pcs_eq
  fx_eq := by
    have hf := h.fx_eq
    rcases be with ⟨_, _, _⟩; rcases bf with ⟨_, _, _⟩
    exact hf

macro "x64_shift_pure" fn:ident : tactic => `(tactic| (
  unfold $fn
  refine ShiftedFx.of_withBytes (fun _ => ?_)
  try (split <;> simp only [ba_pushSibRM_append, ba_pushMovq_append, ba_pushMemRM_append,
    ba_pushRexOpt_append, ba_pushLe32i_append, ba_pushLe32_append, ba_pushLe64_append,
    ba_pushByteList_append, ba_pushBytes_append, ba_appendWord_append,
    ba_pushTriple_append, ba_pushPair_append, ba_push_append, ba_append_assoc])
  try simp only [ba_pushSibRM_append, ba_pushMovq_append, ba_pushMemRM_append,
    ba_pushRexOpt_append, ba_pushLe32i_append, ba_pushLe32_append, ba_pushLe64_append,
    ba_pushByteList_append, ba_pushBytes_append, ba_appendWord_append,
    ba_pushTriple_append, ba_pushPair_append, ba_push_append, ba_append_assoc]))

instance shifted_emitX64List {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (bs : List Byte)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitX64List be bs) (emitX64List bf bs) := by x64_shift_pure emitX64List
instance shifted_emitMovqXmmFromGpr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (x : UInt8) (g : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMovqXmmFromGpr be x g) (emitMovqXmmFromGpr bf x g) := by x64_shift_pure emitMovqXmmFromGpr
instance shifted_emitMovqGprFromXmm {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (g : X64Reg) (x : UInt8)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMovqGprFromXmm be g x) (emitMovqGprFromXmm bf g x) := by x64_shift_pure emitMovqGprFromXmm
instance shifted_emitMov64rr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov64rr be d s) (emitMov64rr bf d s) := by x64_shift_pure emitMov64rr
instance shifted_emitMov32rr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov32rr be d s) (emitMov32rr bf d s) := by x64_shift_pure emitMov32rr
instance shifted_emitMov64ri {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d : X64Reg) (i : UInt64)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov64ri be d i) (emitMov64ri bf d i) := by x64_shift_pure emitMov64ri
instance shifted_emitMov64ri32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d : X64Reg) (i : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov64ri32 be d i) (emitMov64ri32 bf d i) := by x64_shift_pure emitMov64ri32
instance shifted_emitMov32ri {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d : X64Reg) (i : UInt32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov32ri be d i) (emitMov32ri bf d i) := by x64_shift_pure emitMov32ri
instance shifted_emitMovsxd {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMovsxd be d s) (emitMovsxd bf d s) := by x64_shift_pure emitMovsxd
instance shifted_emitMovzx8_64 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMovzx8_64 be d s) (emitMovzx8_64 bf d s) := by x64_shift_pure emitMovzx8_64
instance shifted_emitMovzx16_64 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMovzx16_64 be d s) (emitMovzx16_64 bf d s) := by x64_shift_pure emitMovzx16_64
instance shifted_emitMovsx8_64 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMovsx8_64 be d s) (emitMovsx8_64 bf d s) := by x64_shift_pure emitMovsx8_64
instance shifted_emitMovsx16_64 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMovsx16_64 be d s) (emitMovsx16_64 bf d s) := by x64_shift_pure emitMovsx16_64
instance shifted_emitSetcc8r {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (cc : X64Cond) (d : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitSetcc8r be cc d) (emitSetcc8r bf cc d) := by x64_shift_pure emitSetcc8r
instance shifted_emitMov64rm {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d base : X64Reg) (disp : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov64rm be d base disp) (emitMov64rm bf d base disp) := by x64_shift_pure emitMov64rm
instance shifted_emitMov32rm {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d base : X64Reg) (disp : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov32rm be d base disp) (emitMov32rm bf d base disp) := by x64_shift_pure emitMov32rm
instance shifted_emitMovzx8rm {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d base : X64Reg) (disp : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMovzx8rm be d base disp) (emitMovzx8rm bf d base disp) := by x64_shift_pure emitMovzx8rm
instance shifted_emitMovzx16rm {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d base : X64Reg) (disp : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMovzx16rm be d base disp) (emitMovzx16rm bf d base disp) := by x64_shift_pure emitMovzx16rm
instance shifted_emitMov64rmSib {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d base idx : X64Reg) (sc : Fin 4) (disp : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov64rmSib be d base idx sc disp) (emitMov64rmSib bf d base idx sc disp) := by x64_shift_pure emitMov64rmSib
instance shifted_emitMov64mr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (base : X64Reg) (disp : Int32) (s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov64mr be base disp s) (emitMov64mr bf base disp s) := by x64_shift_pure emitMov64mr
instance shifted_emitMov32mr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (base : X64Reg) (disp : Int32) (s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov32mr be base disp s) (emitMov32mr bf base disp s) := by x64_shift_pure emitMov32mr
instance shifted_emitMov16mr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (base : X64Reg) (disp : Int32) (s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov16mr be base disp s) (emitMov16mr bf base disp s) := by x64_shift_pure emitMov16mr
instance shifted_emitMov8mr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (base : X64Reg) (disp : Int32) (s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov8mr be base disp s) (emitMov8mr bf base disp s) := by x64_shift_pure emitMov8mr
instance shifted_emitMov64mi {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (base : X64Reg) (disp imm : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov64mi be base disp imm) (emitMov64mi bf base disp imm) := by x64_shift_pure emitMov64mi
instance shifted_emitMov32mi {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (base : X64Reg) (disp : Int32) (imm : UInt32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMov32mi be base disp imm) (emitMov32mi bf base disp imm) := by x64_shift_pure emitMov32mi
instance shifted_emitXor64rm {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d base : X64Reg) (disp : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitXor64rm be d base disp) (emitXor64rm bf d base disp) := by x64_shift_pure emitXor64rm
instance shifted_emitAlu64rr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (op : X64AluOp) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitAlu64rr be op d s) (emitAlu64rr bf op d s) := by x64_shift_pure emitAlu64rr
instance shifted_emitAlu32rr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (op : X64AluOp) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitAlu32rr be op d s) (emitAlu32rr bf op d s) := by x64_shift_pure emitAlu32rr
instance shifted_emitAlu64ri32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (op : X64AluOp) (d : X64Reg) (imm : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitAlu64ri32 be op d imm) (emitAlu64ri32 bf op d imm) := by x64_shift_pure emitAlu64ri32
instance shifted_emitAlu32ri32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (op : X64AluOp) (d : X64Reg) (imm : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitAlu32ri32 be op d imm) (emitAlu32ri32 bf op d imm) := by x64_shift_pure emitAlu32ri32
instance shifted_emitAdc64rr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitAdc64rr be d s) (emitAdc64rr bf d s) := by x64_shift_pure emitAdc64rr
instance shifted_emitSbb64rr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitSbb64rr be d s) (emitSbb64rr bf d s) := by x64_shift_pure emitSbb64rr
instance shifted_emitCmovcc64rr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (cc : X64Cond) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitCmovcc64rr be cc d s) (emitCmovcc64rr bf cc d s) := by x64_shift_pure emitCmovcc64rr
instance shifted_emitTest64rr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (x y : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitTest64rr be x y) (emitTest64rr bf x y) := by x64_shift_pure emitTest64rr
instance shifted_emitTest32rr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (x y : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitTest32rr be x y) (emitTest32rr bf x y) := by x64_shift_pure emitTest32rr
instance shifted_emitTest64ri32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (x : X64Reg) (imm : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitTest64ri32 be x imm) (emitTest64ri32 bf x imm) := by x64_shift_pure emitTest64ri32
instance shifted_emitTest32ri32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (x : X64Reg) (imm : UInt32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitTest32ri32 be x imm) (emitTest32ri32 bf x imm) := by x64_shift_pure emitTest32ri32
instance shifted_emitNeg64 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitNeg64 be d) (emitNeg64 bf d) := by x64_shift_pure emitNeg64
instance shifted_emitNeg32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitNeg32 be d) (emitNeg32 bf d) := by x64_shift_pure emitNeg32
instance shifted_emitImul64rr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitImul64rr be d s) (emitImul64rr bf d s) := by x64_shift_pure emitImul64rr
instance shifted_emitImul32rr {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitImul32rr be d s) (emitImul32rr bf d s) := by x64_shift_pure emitImul32rr
instance shifted_emitImul64rri32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg) (imm : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitImul64rri32 be d s imm) (emitImul64rri32 bf d s imm) := by x64_shift_pure emitImul64rri32
instance shifted_emitImul32rri32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d s : X64Reg) (imm : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitImul32rri32 be d s imm) (emitImul32rri32 bf d s imm) := by x64_shift_pure emitImul32rri32
instance shifted_emitMul64 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitMul64 be s) (emitMul64 bf s) := by x64_shift_pure emitMul64
instance shifted_emitImul64Wide {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitImul64Wide be s) (emitImul64Wide bf s) := by x64_shift_pure emitImul64Wide
instance shifted_emitDiv64 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitDiv64 be s) (emitDiv64 bf s) := by x64_shift_pure emitDiv64
instance shifted_emitIdiv64 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitIdiv64 be s) (emitIdiv64 bf s) := by x64_shift_pure emitIdiv64
instance shifted_emitDiv32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitDiv32 be s) (emitDiv32 bf s) := by x64_shift_pure emitDiv32
instance shifted_emitIdiv32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (s : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitIdiv32 be s) (emitIdiv32 bf s) := by x64_shift_pure emitIdiv32
instance shifted_emitCqo {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitCqo be) (emitCqo bf) := by x64_shift_pure emitCqo
instance shifted_emitCdq {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitCdq be) (emitCdq bf) := by x64_shift_pure emitCdq
instance shifted_emitShift64cl {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (op : X64ShiftOp) (d : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitShift64cl be op d) (emitShift64cl bf op d) := by x64_shift_pure emitShift64cl
instance shifted_emitShift32cl {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (op : X64ShiftOp) (d : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitShift32cl be op d) (emitShift32cl bf op d) := by x64_shift_pure emitShift32cl
instance shifted_emitShift64imm {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (op : X64ShiftOp) (d : X64Reg) (imm : UInt8)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitShift64imm be op d imm) (emitShift64imm bf op d imm) := by x64_shift_pure emitShift64imm
instance shifted_emitShift32imm {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (op : X64ShiftOp) (d : X64Reg) (imm : UInt8)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitShift32imm be op d imm) (emitShift32imm bf op d imm) := by x64_shift_pure emitShift32imm
instance shifted_emitRor64ri8 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d : X64Reg) (imm : UInt8)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitRor64ri8 be d imm) (emitRor64ri8 bf d imm) := by x64_shift_pure emitRor64ri8
instance shifted_emitRor32ri8 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d : X64Reg) (imm : UInt8)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitRor32ri8 be d imm) (emitRor32ri8 bf d imm) := by x64_shift_pure emitRor32ri8
instance shifted_emitRor16imm {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d : X64Reg) (imm : UInt8)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitRor16imm be d imm) (emitRor16imm bf d imm) := by x64_shift_pure emitRor16imm
instance shifted_emitBswap64 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitBswap64 be d) (emitBswap64 bf d) := by x64_shift_pure emitBswap64
instance shifted_emitBswap32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitBswap32 be d) (emitBswap32 bf d) := by x64_shift_pure emitBswap32
instance shifted_emitLeaRipRel {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d : X64Reg) (disp : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitLeaRipRel be d disp) (emitLeaRipRel bf d disp) := by x64_shift_pure emitLeaRipRel
instance shifted_emitLea64Disp {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d base : X64Reg) (disp : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitLea64Disp be d base disp) (emitLea64Disp bf d base disp) := by x64_shift_pure emitLea64Disp
instance shifted_emitLea64Sib {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (d base idx : X64Reg) (sc : Fin 4) (disp : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitLea64Sib be d base idx sc disp) (emitLea64Sib bf d base idx sc disp) := by x64_shift_pure emitLea64Sib
instance shifted_emitJmpRel8 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (off : Int8)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitJmpRel8 be off) (emitJmpRel8 bf off) := by x64_shift_pure emitJmpRel8
instance shifted_emitJmpRel32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (off : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitJmpRel32 be off) (emitJmpRel32 bf off) := by x64_shift_pure emitJmpRel32
instance shifted_emitJmpReg {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (t : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitJmpReg be t) (emitJmpReg bf t) := by x64_shift_pure emitJmpReg
instance shifted_emitJccRel8 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (cc : X64Cond) (off : Int8)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitJccRel8 be cc off) (emitJccRel8 bf cc off) := by x64_shift_pure emitJccRel8
instance shifted_emitJccRel32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (cc : X64Cond) (off : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitJccRel32 be cc off) (emitJccRel32 bf cc off) := by x64_shift_pure emitJccRel32
instance shifted_emitPush64 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (r : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitPush64 be r) (emitPush64 bf r) := by x64_shift_pure emitPush64
instance shifted_emitPop64 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (r : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitPop64 be r) (emitPop64 bf r) := by x64_shift_pure emitPop64
instance shifted_emitCallRel32 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (off : Int32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitCallRel32 be off) (emitCallRel32 bf off) := by x64_shift_pure emitCallRel32
instance shifted_emitCallReg {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (t : X64Reg)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitCallReg be t) (emitCallReg bf t) := by x64_shift_pure emitCallReg
instance shifted_emitRet {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitRet be) (emitRet bf) := by x64_shift_pure emitRet
instance shifted_emitNop {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitNop be) (emitNop bf) := by x64_shift_pure emitNop
instance shifted_emitU8 {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (v : UInt8)
    [h : ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (be.emitU8 v) (bf.emitU8 v) := by
  exact ShiftedFx.of_withBytes (be := be) (bf := bf) (f := fun x => x.push v) (fun _ => ba_push_append _ _ _) (h := h)
instance shifted_emitU16LE {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (v : UInt16)
    [h : ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (be.emitU16LE v) (bf.emitU16LE v) := by
  exact ShiftedFx.of_withBytes (be := be) (bf := bf) (f := fun x => CodeBuf.pushPair x v.toUInt8 (v >>> 8).toUInt8)
    (fun _ => ba_pushPair_append _ _ _ _) (h := h)
instance shifted_emitU32LE {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (v : UInt32)
    [h : ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (be.emitU32LE v) (bf.emitU32LE v) := by
  exact ShiftedFx.of_withBytes (be := be) (bf := bf) (f := fun x => CodeBuf.appendWord x v)
    (fun _ => ba_appendWord_append _ _ _) (h := h)

instance shifted_emitRel32Fixup {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    (sym : UInt32) (kind : UInt8) [h : ShiftedFx b₀ m be bf] :
    ShiftedFx b₀ m (be.emitRel32Fixup sym kind) (bf.emitRel32Fixup (m sym) kind) where
  bytes_eq := by
    have hb := h.bytes_eq
    rcases be with ⟨eb, ep, ef⟩
    rcases bf with ⟨fb, fp, ff⟩
    dsimp only [CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE] at *
    rw [hb, ba_appendWord_append]
  pcs_eq := by
    rcases bf with ⟨fb, fp, ff⟩
    exact h.pcs_eq
  fx_eq := by
    have hsz := h.size_eq
    have hfx := h.fx_eq
    rcases be with ⟨eb, ep, ef⟩
    rcases bf with ⟨fb, fp, ff⟩
    dsimp only [CodeBuf.emitRel32Fixup, CodeBuf.emitU32LE, CodeBuf.fixups] at *
    rw [CodeBuf.toArray_pushFixup, replayFixups_push, hfx, hsz, nat_add_toUInt32]

instance shifted_emitJmpFixup {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (sym : UInt32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitJmpFixup be sym) (emitJmpFixup bf (m sym)) := by
  unfold emitJmpFixup; infer_instance

instance shifted_emitJccFixup {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (cc : X64Cond) (sym : UInt32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitJccFixup be cc sym) (emitJccFixup bf cc (m sym)) := by
  unfold emitJccFixup; infer_instance

instance shifted_emitCallFixup {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (sym : UInt32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitCallFixup be sym) (emitCallFixup bf (m sym)) := by
  unfold emitCallFixup; infer_instance

instance shifted_emitLeaRipFixup {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf) (dst : X64Reg) (sym : UInt32)
    [ShiftedFx b₀ m be bf] : ShiftedFx b₀ m (emitLeaRipFixup be dst sym) (emitLeaRipFixup bf dst (m sym)) := by
  unfold emitLeaRipFixup; infer_instance

/-- Byte-buffer shift invariance across local displacement patching (`set!`, `patchI32LE`, `patchRel8At`, `patchRel32At`). -/
class BytesShift (b₀ : CodeBuf) (m : UInt32 → UInt32) (ye yf : ByteArray) : Prop where
  eq : yf = b₀.bytes ++ ye

instance BytesShift.of_buf {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    [h : ShiftedFx b₀ m be bf] : BytesShift b₀ m be.bytes bf.bytes := ⟨h.bytes_eq⟩

instance BytesShift.set_rel8 {b₀ : CodeBuf} {m : UInt32 → UInt32} {ye yf : ByteArray}
    (Xe Xf Te Tf : CodeBuf) [hb : BytesShift b₀ m ye yf]
    [hX : ShiftedFx b₀ m Xe Xf] [hT : ShiftedFx b₀ m Te Tf] :
    BytesShift b₀ m
      (ye.set! (Xe.bytes.size + 1) (Int8.ofInt ((Te.bytes.size : Int) - ((Xe.bytes.size + 2 : Nat) : Int))).toUInt8)
      (yf.set! (Xf.bytes.size + 1) (Int8.ofInt ((Tf.bytes.size : Int) - ((Xf.bytes.size + 2 : Nat) : Int))).toUInt8) where
  eq := by
    have hd : ((Tf.bytes.size : Int) - ((Xf.bytes.size + 2 : Nat) : Int)) =
        ((Te.bytes.size : Int) - ((Xe.bytes.size + 2 : Nat) : Int)) := by
      rw [hT.size_eq, hX.size_eq]; omega
    rw [hb.eq, hd, hX.size_eq, Nat.add_assoc, ba_set_append]

instance BytesShift.patchI32_rel32 {b₀ : CodeBuf} {m : UInt32 → UInt32} {ye yf : ByteArray}
    (Xe Xf Te Tf : CodeBuf) (k : Nat) [hb : BytesShift b₀ m ye yf]
    [hX : ShiftedFx b₀ m Xe Xf] [hT : ShiftedFx b₀ m Te Tf] :
    BytesShift b₀ m
      (CodeBuf.patchI32LE ye (Xe.bytes.size + k) (Int32.ofInt ((Te.bytes.size : Int) - (((Xe.bytes.size + k) + 4 : Nat) : Int))))
      (CodeBuf.patchI32LE yf (Xf.bytes.size + k) (Int32.ofInt ((Tf.bytes.size : Int) - (((Xf.bytes.size + k) + 4 : Nat) : Int)))) where
  eq := by
    have hd : ((Tf.bytes.size : Int) - (((Xf.bytes.size + k) + 4 : Nat) : Int)) =
        ((Te.bytes.size : Int) - (((Xe.bytes.size + k) + 4 : Nat) : Int)) := by
      rw [hT.size_eq, hX.size_eq]; omega
    rw [hb.eq, hd, hX.size_eq, Nat.add_assoc, ba_patchI32LE_append]

instance shifted_withBytes {b₀ : CodeBuf} {m : UInt32 → UInt32} (be bf : CodeBuf)
    (fe ff : ByteArray → ByteArray) [h : ShiftedFx b₀ m be bf]
    [hb : BytesShift b₀ m (fe be.bytes) (ff bf.bytes)] :
    ShiftedFx b₀ m (be.withBytes fe) (bf.withBytes ff) where
  bytes_eq := by rcases be with ⟨_, _, _⟩; rcases bf with ⟨_, _, _⟩; exact hb.eq
  pcs_eq := by rcases bf with ⟨_, _, _⟩; exact h.pcs_eq
  fx_eq := by
    rcases be with ⟨_, _, _⟩; rcases bf with ⟨_, _, _⟩
    exact h.fx_eq

instance shifted_ite {b₀ : CodeBuf} {m : UInt32 → UInt32} {c : Prop} [Decidable c]
    (xe xf ye yf : CodeBuf) [h1 : ShiftedFx b₀ m xe xf] [h2 : ShiftedFx b₀ m ye yf] :
    ShiftedFx b₀ m (if c then xe else ye) (if c then xf else yf) := by
  split <;> assumption

instance BytesShift.ite {b₀ : CodeBuf} {m : UInt32 → UInt32} {c : Prop} [Decidable c]
    (xe xf ye yf : ByteArray) [h1 : BytesShift b₀ m xe xf] [h2 : BytesShift b₀ m ye yf] :
    BytesShift b₀ m (if c then xe else ye) (if c then xf else yf) := by
  split <;> assumption

class NoFixups (b : CodeBuf) : Prop where
  eq : b.fixups = #[]

instance NoFixups.empty : NoFixups emptyCodeBuf := ⟨emptyCodeBuf_fixups⟩

theorem NoFixups.of_withBytes {b : CodeBuf} (f : ByteArray → ByteArray) [h : NoFixups b] :
    NoFixups (b.withBytes f) := ⟨by rcases b with ⟨_, _, _⟩; exact h.eq⟩

instance nofx_withBytes (b : CodeBuf) (f : ByteArray → ByteArray) [NoFixups b] :
    NoFixups (b.withBytes f) := NoFixups.of_withBytes f

macro "x64_nofx" fn:ident : tactic => `(tactic| (unfold $fn; exact NoFixups.of_withBytes _))

instance nofx_emitX64List (b : CodeBuf) (bs : List Byte) [NoFixups b] : NoFixups (emitX64List b bs) := by x64_nofx emitX64List
instance nofx_emitMovqXmmFromGpr (b : CodeBuf) (x : UInt8) (g : X64Reg) [NoFixups b] : NoFixups (emitMovqXmmFromGpr b x g) := by x64_nofx emitMovqXmmFromGpr
instance nofx_emitMovqGprFromXmm (b : CodeBuf) (g : X64Reg) (x : UInt8) [NoFixups b] : NoFixups (emitMovqGprFromXmm b g x) := by x64_nofx emitMovqGprFromXmm
instance nofx_emitMov64rr (b : CodeBuf) (d s : X64Reg) [NoFixups b] : NoFixups (emitMov64rr b d s) := by x64_nofx emitMov64rr
instance nofx_emitMov32rr (b : CodeBuf) (d s : X64Reg) [NoFixups b] : NoFixups (emitMov32rr b d s) := by x64_nofx emitMov32rr
instance nofx_emitMov64ri (b : CodeBuf) (d : X64Reg) (i : UInt64) [NoFixups b] : NoFixups (emitMov64ri b d i) := by x64_nofx emitMov64ri
instance nofx_emitMov64ri32 (b : CodeBuf) (d : X64Reg) (i : Int32) [NoFixups b] : NoFixups (emitMov64ri32 b d i) := by x64_nofx emitMov64ri32
instance nofx_emitMov32ri (b : CodeBuf) (d : X64Reg) (i : UInt32) [NoFixups b] : NoFixups (emitMov32ri b d i) := by x64_nofx emitMov32ri
instance nofx_emitMovsxd (b : CodeBuf) (d s : X64Reg) [NoFixups b] : NoFixups (emitMovsxd b d s) := by x64_nofx emitMovsxd
instance nofx_emitMovzx8_64 (b : CodeBuf) (d s : X64Reg) [NoFixups b] : NoFixups (emitMovzx8_64 b d s) := by x64_nofx emitMovzx8_64
instance nofx_emitMovzx16_64 (b : CodeBuf) (d s : X64Reg) [NoFixups b] : NoFixups (emitMovzx16_64 b d s) := by x64_nofx emitMovzx16_64
instance nofx_emitMovsx8_64 (b : CodeBuf) (d s : X64Reg) [NoFixups b] : NoFixups (emitMovsx8_64 b d s) := by x64_nofx emitMovsx8_64
instance nofx_emitMovsx16_64 (b : CodeBuf) (d s : X64Reg) [NoFixups b] : NoFixups (emitMovsx16_64 b d s) := by x64_nofx emitMovsx16_64
instance nofx_emitSetcc8r (b : CodeBuf) (cc : X64Cond) (d : X64Reg) [NoFixups b] : NoFixups (emitSetcc8r b cc d) := by x64_nofx emitSetcc8r
instance nofx_emitMov64rm (b : CodeBuf) (d base : X64Reg) (disp : Int32) [NoFixups b] : NoFixups (emitMov64rm b d base disp) := by x64_nofx emitMov64rm
instance nofx_emitMov32rm (b : CodeBuf) (d base : X64Reg) (disp : Int32) [NoFixups b] : NoFixups (emitMov32rm b d base disp) := by x64_nofx emitMov32rm
instance nofx_emitMovzx8rm (b : CodeBuf) (d base : X64Reg) (disp : Int32) [NoFixups b] : NoFixups (emitMovzx8rm b d base disp) := by x64_nofx emitMovzx8rm
instance nofx_emitMovzx16rm (b : CodeBuf) (d base : X64Reg) (disp : Int32) [NoFixups b] : NoFixups (emitMovzx16rm b d base disp) := by x64_nofx emitMovzx16rm
instance nofx_emitMov64rmSib (b : CodeBuf) (d base idx : X64Reg) (sc : Fin 4) (disp : Int32) [NoFixups b] : NoFixups (emitMov64rmSib b d base idx sc disp) := by x64_nofx emitMov64rmSib
instance nofx_emitMov64mr (b : CodeBuf) (base : X64Reg) (disp : Int32) (s : X64Reg) [NoFixups b] : NoFixups (emitMov64mr b base disp s) := by x64_nofx emitMov64mr
instance nofx_emitMov32mr (b : CodeBuf) (base : X64Reg) (disp : Int32) (s : X64Reg) [NoFixups b] : NoFixups (emitMov32mr b base disp s) := by x64_nofx emitMov32mr
instance nofx_emitMov16mr (b : CodeBuf) (base : X64Reg) (disp : Int32) (s : X64Reg) [NoFixups b] : NoFixups (emitMov16mr b base disp s) := by x64_nofx emitMov16mr
instance nofx_emitMov8mr (b : CodeBuf) (base : X64Reg) (disp : Int32) (s : X64Reg) [NoFixups b] : NoFixups (emitMov8mr b base disp s) := by x64_nofx emitMov8mr
instance nofx_emitMov64mi (b : CodeBuf) (base : X64Reg) (disp imm : Int32) [NoFixups b] : NoFixups (emitMov64mi b base disp imm) := by x64_nofx emitMov64mi
instance nofx_emitMov32mi (b : CodeBuf) (base : X64Reg) (disp : Int32) (imm : UInt32) [NoFixups b] : NoFixups (emitMov32mi b base disp imm) := by x64_nofx emitMov32mi
instance nofx_emitXor64rm (b : CodeBuf) (d base : X64Reg) (disp : Int32) [NoFixups b] : NoFixups (emitXor64rm b d base disp) := by x64_nofx emitXor64rm
instance nofx_emitAlu64rr (b : CodeBuf) (op : X64AluOp) (d s : X64Reg) [NoFixups b] : NoFixups (emitAlu64rr b op d s) := by x64_nofx emitAlu64rr
instance nofx_emitAlu32rr (b : CodeBuf) (op : X64AluOp) (d s : X64Reg) [NoFixups b] : NoFixups (emitAlu32rr b op d s) := by x64_nofx emitAlu32rr
instance nofx_emitAlu64ri32 (b : CodeBuf) (op : X64AluOp) (d : X64Reg) (imm : Int32) [NoFixups b] : NoFixups (emitAlu64ri32 b op d imm) := by x64_nofx emitAlu64ri32
instance nofx_emitAlu32ri32 (b : CodeBuf) (op : X64AluOp) (d : X64Reg) (imm : Int32) [NoFixups b] : NoFixups (emitAlu32ri32 b op d imm) := by x64_nofx emitAlu32ri32
instance nofx_emitCmovcc64rr (b : CodeBuf) (cc : X64Cond) (d s : X64Reg) [NoFixups b] : NoFixups (emitCmovcc64rr b cc d s) := by x64_nofx emitCmovcc64rr
instance nofx_emitTest64rr (b : CodeBuf) (x y : X64Reg) [NoFixups b] : NoFixups (emitTest64rr b x y) := by x64_nofx emitTest64rr
instance nofx_emitTest32rr (b : CodeBuf) (x y : X64Reg) [NoFixups b] : NoFixups (emitTest32rr b x y) := by x64_nofx emitTest32rr
instance nofx_emitShift64imm (b : CodeBuf) (op : X64ShiftOp) (d : X64Reg) (imm : UInt8) [NoFixups b] : NoFixups (emitShift64imm b op d imm) := by x64_nofx emitShift64imm
instance nofx_emitShift32imm (b : CodeBuf) (op : X64ShiftOp) (d : X64Reg) (imm : UInt8) [NoFixups b] : NoFixups (emitShift32imm b op d imm) := by x64_nofx emitShift32imm
instance nofx_emitRor32ri8 (b : CodeBuf) (d : X64Reg) (imm : UInt8) [NoFixups b] : NoFixups (emitRor32ri8 b d imm) := by x64_nofx emitRor32ri8
instance nofx_emitLea64Disp (b : CodeBuf) (d base : X64Reg) (disp : Int32) [NoFixups b] : NoFixups (emitLea64Disp b d base disp) := by x64_nofx emitLea64Disp
instance nofx_emitJmpRel8 (b : CodeBuf) (off : Int8) [NoFixups b] : NoFixups (emitJmpRel8 b off) := by x64_nofx emitJmpRel8
instance nofx_emitJmpRel32 (b : CodeBuf) (off : Int32) [NoFixups b] : NoFixups (emitJmpRel32 b off) := by x64_nofx emitJmpRel32
instance nofx_emitJccRel8 (b : CodeBuf) (cc : X64Cond) (off : Int8) [NoFixups b] : NoFixups (emitJccRel8 b cc off) := by x64_nofx emitJccRel8
instance nofx_emitJccRel32 (b : CodeBuf) (cc : X64Cond) (off : Int32) [NoFixups b] : NoFixups (emitJccRel32 b cc off) := by x64_nofx emitJccRel32
instance nofx_emitPush64 (b : CodeBuf) (r : X64Reg) [NoFixups b] : NoFixups (emitPush64 b r) := by x64_nofx emitPush64
instance nofx_emitPop64 (b : CodeBuf) (r : X64Reg) [NoFixups b] : NoFixups (emitPop64 b r) := by x64_nofx emitPop64
instance nofx_emitRet (b : CodeBuf) [NoFixups b] : NoFixups (emitRet b) := by x64_nofx emitRet
instance nofx_ite {c : Prop} [Decidable c] (a b : CodeBuf) [h1 : NoFixups a] [h2 : NoFixups b] :
    NoFixups (if c then a else b) := by split <;> assumption

end ShiftEmit

end Trjitt.Backend.X64CodeBuf
