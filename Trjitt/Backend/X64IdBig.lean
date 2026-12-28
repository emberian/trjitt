import Trjitt.Backend.X64DriverStubs

/-!
# Emitters that add at least five bytes

`Big b c`: at least five bytes were emitted from cursor `b` to cursor `c`. A branch or a call to a label
adds that many, and nothing emitted behind it takes them back. `X64IdPay` spends them on target ids.
-/

namespace Trjitt.Backend.X64DriverTotal
variable {policy : Trjitt.Backend.X64HostOracle.HostLayout → Trjitt.Sbpf.GuestMem → Prop}

open Trjitt.Sbpf Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder
open Trjitt.Backend Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64CodeBuf
open Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit Trjitt.Backend.X64ColdStepper
open Trjitt.Backend.X64SliceSim Trjitt.Backend.X64BranchSites Trjitt.Backend.X64LayoutProofs
open Trjitt.Backend.X64DriverWalk
open ZellicX86 (Byte)

set_option synthInstance.maxSize 4000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-! ## Five bytes -/

/-- At least five bytes were emitted between `b₀` and `b`. -/
class Big (b₀ b : CodeBuf) : Prop where
  le : b₀.bytes.size + 5 ≤ b.bytes.size

theorem Big.then {b₀ b c : CodeBuf} (h : Big b₀ b) (g : Grew b c) : Big b₀ c := ⟨Nat.le_trans h.le g.le⟩

theorem Big.of {b₀ b c : CodeBuf} (g : Grew b₀ b) (h : b.bytes.size + 5 ≤ c.bytes.size) : Big b₀ c :=
  ⟨by have := g.le; omega⟩

instance big_emitMov64rr {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMov64rr b dst src) := h.then (inferInstance : Grew b (emitMov64rr b dst src))
instance big_emitMov32rr {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMov32rr b dst src) := h.then (inferInstance : Grew b (emitMov32rr b dst src))
instance big_emitMov64ri {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt64) [h : Big b₀ b] :
    Big b₀ (emitMov64ri b dst imm) := h.then (inferInstance : Grew b (emitMov64ri b dst imm))
instance big_emitMov64ri32 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : Int32) [h : Big b₀ b] :
    Big b₀ (emitMov64ri32 b dst imm) := h.then (inferInstance : Grew b (emitMov64ri32 b dst imm))
instance big_emitMov32ri {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt32) [h : Big b₀ b] :
    Big b₀ (emitMov32ri b dst imm) := h.then (inferInstance : Grew b (emitMov32ri b dst imm))
instance big_emitMovsxd {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMovsxd b dst src) := h.then (inferInstance : Grew b (emitMovsxd b dst src))
instance big_emitMovzx8_64 {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMovzx8_64 b dst src) := h.then (inferInstance : Grew b (emitMovzx8_64 b dst src))
instance big_emitMovzx16_64 {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMovzx16_64 b dst src) := h.then (inferInstance : Grew b (emitMovzx16_64 b dst src))
instance big_emitMovsx8_64 {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMovsx8_64 b dst src) := h.then (inferInstance : Grew b (emitMovsx8_64 b dst src))
instance big_emitMovsx16_64 {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMovsx16_64 b dst src) := h.then (inferInstance : Grew b (emitMovsx16_64 b dst src))
instance big_emitSetcc8r {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (dst : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitSetcc8r b cc dst) := h.then (inferInstance : Grew b (emitSetcc8r b cc dst))
instance big_emitMov64rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitMov64rm b dst base disp) := h.then (inferInstance : Grew b (emitMov64rm b dst base disp))
instance big_emitMov32rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitMov32rm b dst base disp) := h.then (inferInstance : Grew b (emitMov32rm b dst base disp))
instance big_emitMovzx8rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitMovzx8rm b dst base disp) := h.then (inferInstance : Grew b (emitMovzx8rm b dst base disp))
instance big_emitMovzx16rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitMovzx16rm b dst base disp) := h.then (inferInstance : Grew b (emitMovzx16rm b dst base disp))
instance big_emitMov64rmSib {b₀ : CodeBuf} (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitMov64rmSib b dst base idx scaleLog2 disp) := h.then (inferInstance : Grew b (emitMov64rmSib b dst base idx scaleLog2 disp))
instance big_emitMov64mr {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMov64mr b base disp src) := h.then (inferInstance : Grew b (emitMov64mr b base disp src))
instance big_emitMov32mr {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMov32mr b base disp src) := h.then (inferInstance : Grew b (emitMov32mr b base disp src))
instance big_emitMov16mr {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMov16mr b base disp src) := h.then (inferInstance : Grew b (emitMov16mr b base disp src))
instance big_emitMov8mr {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMov8mr b base disp src) := h.then (inferInstance : Grew b (emitMov8mr b base disp src))
instance big_emitMov32mi {b₀ : CodeBuf} (b : CodeBuf) (base : X64Reg) (disp : Int32) (imm : UInt32) [h : Big b₀ b] :
    Big b₀ (emitMov32mi b base disp imm) := h.then (inferInstance : Grew b (emitMov32mi b base disp imm))
instance big_emitXor64rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitXor64rm b dst base disp) := h.then (inferInstance : Grew b (emitXor64rm b dst base disp))
instance big_emitAlu64rr {b₀ : CodeBuf} (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitAlu64rr b op dst src) := h.then (inferInstance : Grew b (emitAlu64rr b op dst src))
instance big_emitAlu32rr {b₀ : CodeBuf} (b : CodeBuf) (op : X64AluOp) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitAlu32rr b op dst src) := h.then (inferInstance : Grew b (emitAlu32rr b op dst src))
instance big_emitAlu64ri32 {b₀ : CodeBuf} (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) [h : Big b₀ b] :
    Big b₀ (emitAlu64ri32 b op dst imm) := h.then (inferInstance : Grew b (emitAlu64ri32 b op dst imm))
instance big_emitAlu32ri32 {b₀ : CodeBuf} (b : CodeBuf) (op : X64AluOp) (dst : X64Reg) (imm : Int32) [h : Big b₀ b] :
    Big b₀ (emitAlu32ri32 b op dst imm) := h.then (inferInstance : Grew b (emitAlu32ri32 b op dst imm))
instance big_emitAdc64rr {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitAdc64rr b dst src) := h.then (inferInstance : Grew b (emitAdc64rr b dst src))
instance big_emitSbb64rr {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitSbb64rr b dst src) := h.then (inferInstance : Grew b (emitSbb64rr b dst src))
instance big_emitAdc64ri8 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : Int8) [h : Big b₀ b] :
    Big b₀ (emitAdc64ri8 b dst imm) := h.then (inferInstance : Grew b (emitAdc64ri8 b dst imm))
instance big_emitSbb64ri8 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : Int8) [h : Big b₀ b] :
    Big b₀ (emitSbb64ri8 b dst imm) := h.then (inferInstance : Grew b (emitSbb64ri8 b dst imm))
instance big_emitCmovcc64rr {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitCmovcc64rr b cc dst src) := h.then (inferInstance : Grew b (emitCmovcc64rr b cc dst src))
instance big_emitTest64rr {b₀ : CodeBuf} (b : CodeBuf) (x y : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitTest64rr b x y) := h.then (inferInstance : Grew b (emitTest64rr b x y))
instance big_emitTest32rr {b₀ : CodeBuf} (b : CodeBuf) (x y : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitTest32rr b x y) := h.then (inferInstance : Grew b (emitTest32rr b x y))
instance big_emitTest64ri32 {b₀ : CodeBuf} (b : CodeBuf) (x : X64Reg) (imm : Int32) [h : Big b₀ b] :
    Big b₀ (emitTest64ri32 b x imm) := h.then (inferInstance : Grew b (emitTest64ri32 b x imm))
instance big_emitTest32ri32 {b₀ : CodeBuf} (b : CodeBuf) (x : X64Reg) (imm : UInt32) [h : Big b₀ b] :
    Big b₀ (emitTest32ri32 b x imm) := h.then (inferInstance : Grew b (emitTest32ri32 b x imm))
instance big_emitNeg64 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitNeg64 b dst) := h.then (inferInstance : Grew b (emitNeg64 b dst))
instance big_emitNeg32 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitNeg32 b dst) := h.then (inferInstance : Grew b (emitNeg32 b dst))
instance big_emitImul64rr {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitImul64rr b dst src) := h.then (inferInstance : Grew b (emitImul64rr b dst src))
instance big_emitImul32rr {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitImul32rr b dst src) := h.then (inferInstance : Grew b (emitImul32rr b dst src))
instance big_emitImul64rri32 {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) (imm : Int32) [h : Big b₀ b] :
    Big b₀ (emitImul64rri32 b dst src imm) := h.then (inferInstance : Grew b (emitImul64rri32 b dst src imm))
instance big_emitImul32rri32 {b₀ : CodeBuf} (b : CodeBuf) (dst src : X64Reg) (imm : Int32) [h : Big b₀ b] :
    Big b₀ (emitImul32rri32 b dst src imm) := h.then (inferInstance : Grew b (emitImul32rri32 b dst src imm))
instance big_emitMul64 {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMul64 b src) := h.then (inferInstance : Grew b (emitMul64 b src))
instance big_emitImul64Wide {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitImul64Wide b src) := h.then (inferInstance : Grew b (emitImul64Wide b src))
instance big_emitDiv64 {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitDiv64 b src) := h.then (inferInstance : Grew b (emitDiv64 b src))
instance big_emitIdiv64 {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitIdiv64 b src) := h.then (inferInstance : Grew b (emitIdiv64 b src))
instance big_emitDiv32 {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitDiv32 b src) := h.then (inferInstance : Grew b (emitDiv32 b src))
instance big_emitIdiv32 {b₀ : CodeBuf} (b : CodeBuf) (src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitIdiv32 b src) := h.then (inferInstance : Grew b (emitIdiv32 b src))
instance big_emitCqo {b₀ : CodeBuf} (b : CodeBuf) [h : Big b₀ b] :
    Big b₀ (emitCqo b ) := h.then (inferInstance : Grew b (emitCqo b ))
instance big_emitCdq {b₀ : CodeBuf} (b : CodeBuf) [h : Big b₀ b] :
    Big b₀ (emitCdq b ) := h.then (inferInstance : Grew b (emitCdq b ))
instance big_emitShift64cl {b₀ : CodeBuf} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitShift64cl b op dst) := h.then (inferInstance : Grew b (emitShift64cl b op dst))
instance big_emitShift32cl {b₀ : CodeBuf} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitShift32cl b op dst) := h.then (inferInstance : Grew b (emitShift32cl b op dst))
instance big_emitShift64imm {b₀ : CodeBuf} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) [h : Big b₀ b] :
    Big b₀ (emitShift64imm b op dst imm) := h.then (inferInstance : Grew b (emitShift64imm b op dst imm))
instance big_emitShift32imm {b₀ : CodeBuf} (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) [h : Big b₀ b] :
    Big b₀ (emitShift32imm b op dst imm) := h.then (inferInstance : Grew b (emitShift32imm b op dst imm))
instance big_emitRor64ri8 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt8) [h : Big b₀ b] :
    Big b₀ (emitRor64ri8 b dst imm) := h.then (inferInstance : Grew b (emitRor64ri8 b dst imm))
instance big_emitRor32ri8 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt8) [h : Big b₀ b] :
    Big b₀ (emitRor32ri8 b dst imm) := h.then (inferInstance : Grew b (emitRor32ri8 b dst imm))
instance big_emitRor16imm {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : UInt8) [h : Big b₀ b] :
    Big b₀ (emitRor16imm b dst imm) := h.then (inferInstance : Grew b (emitRor16imm b dst imm))
instance big_emitBswap64 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitBswap64 b dst) := h.then (inferInstance : Grew b (emitBswap64 b dst))
instance big_emitBswap32 {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitBswap32 b dst) := h.then (inferInstance : Grew b (emitBswap32 b dst))
instance big_emitLeaRipRel {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitLeaRipRel b dst disp) := h.then (inferInstance : Grew b (emitLeaRipRel b dst disp))
instance big_emitLea64Disp {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitLea64Disp b dst base disp) := h.then (inferInstance : Grew b (emitLea64Disp b dst base disp))
instance big_emitLea64Sib {b₀ : CodeBuf} (b : CodeBuf) (dst base idx : X64Reg) (scaleLog2 : Fin 4) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitLea64Sib b dst base idx scaleLog2 disp) := h.then (inferInstance : Grew b (emitLea64Sib b dst base idx scaleLog2 disp))
instance big_emitJmpRel8 {b₀ : CodeBuf} (b : CodeBuf) (off : Int8) [h : Big b₀ b] :
    Big b₀ (emitJmpRel8 b off) := h.then (inferInstance : Grew b (emitJmpRel8 b off))
instance big_emitJmpRel32 {b₀ : CodeBuf} (b : CodeBuf) (off : Int32) [h : Big b₀ b] :
    Big b₀ (emitJmpRel32 b off) := h.then (inferInstance : Grew b (emitJmpRel32 b off))
instance big_emitJmpReg {b₀ : CodeBuf} (b : CodeBuf) (tgt : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitJmpReg b tgt) := h.then (inferInstance : Grew b (emitJmpReg b tgt))
instance big_emitJccRel8 {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (off : Int8) [h : Big b₀ b] :
    Big b₀ (emitJccRel8 b cc off) := h.then (inferInstance : Grew b (emitJccRel8 b cc off))
instance big_emitJccRel32 {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (off : Int32) [h : Big b₀ b] :
    Big b₀ (emitJccRel32 b cc off) := h.then (inferInstance : Grew b (emitJccRel32 b cc off))
instance big_emitPush64 {b₀ : CodeBuf} (b : CodeBuf) (r : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitPush64 b r) := h.then (inferInstance : Grew b (emitPush64 b r))
instance big_emitPop64 {b₀ : CodeBuf} (b : CodeBuf) (r : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitPop64 b r) := h.then (inferInstance : Grew b (emitPop64 b r))
instance big_emitCallRel32 {b₀ : CodeBuf} (b : CodeBuf) (off : Int32) [h : Big b₀ b] :
    Big b₀ (emitCallRel32 b off) := h.then (inferInstance : Grew b (emitCallRel32 b off))
instance big_emitCallReg {b₀ : CodeBuf} (b : CodeBuf) (tgt : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitCallReg b tgt) := h.then (inferInstance : Grew b (emitCallReg b tgt))
instance big_emitRet {b₀ : CodeBuf} (b : CodeBuf) [h : Big b₀ b] :
    Big b₀ (emitRet b ) := h.then (inferInstance : Grew b (emitRet b ))
instance big_emitNop {b₀ : CodeBuf} (b : CodeBuf) [h : Big b₀ b] :
    Big b₀ (emitNop b ) := h.then (inferInstance : Grew b (emitNop b ))
instance big_emitU8 {b₀ : CodeBuf} (b : CodeBuf) (v : UInt8) [h : Big b₀ b] :
    Big b₀ (b.emitU8 v) := h.then (inferInstance : Grew b (b.emitU8 v))
instance big_emitU16LE {b₀ : CodeBuf} (b : CodeBuf) (v : UInt16) [h : Big b₀ b] :
    Big b₀ (b.emitU16LE v) := h.then (inferInstance : Grew b (b.emitU16LE v))
instance big_emitU32LE {b₀ : CodeBuf} (b : CodeBuf) (v : UInt32) [h : Big b₀ b] :
    Big b₀ (b.emitU32LE v) := h.then (inferInstance : Grew b (b.emitU32LE v))
instance big_emitByteArray {b₀ : CodeBuf} (b : CodeBuf) (ba : ByteArray) [h : Big b₀ b] :
    Big b₀ (b.emitByteArray ba) := h.then (inferInstance : Grew b (b.emitByteArray ba))
instance big_markPc {b₀ : CodeBuf} (b : CodeBuf) (pc : Nat) [h : Big b₀ b] :
    Big b₀ (b.markPc pc) := h.then (inferInstance : Grew b (b.markPc pc))
instance big_emitRel32Fixup_fixed {b₀ : CodeBuf} (b : CodeBuf) (id : UInt32) [h : Big b₀ b] :
    Big b₀ (b.emitRel32Fixup id fixupKindRel32) := h.then (inferInstance : Grew b (b.emitRel32Fixup id fixupKindRel32))
instance big_emitPcTableFixup {b₀ : CodeBuf} (b : CodeBuf) (id : UInt32) [h : Big b₀ b] :
    Big b₀ (emitPcTableFixup b id) := h.then (inferInstance : Grew b (emitPcTableFixup b id))
instance big_emitBackEdge {b₀ : CodeBuf} (b : CodeBuf) (cc : Option X64Cond) (target : UInt32) [h : Big b₀ b] :
    Big b₀ (emitBackEdge b cc target) := h.then (inferInstance : Grew b (emitBackEdge b cc target))
instance big_emitLocalBranch {b₀ : CodeBuf} (b : CodeBuf) (cc : Option X64Cond) (tid target : UInt32) [h : Big b₀ b] :
    Big b₀ (emitLocalBranch b cc tid target) := h.then (inferInstance : Grew b (emitLocalBranch b cc tid target))
instance big_emitLeaRipFixup {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (id : UInt32) [h : Big b₀ b] :
    Big b₀ (emitLeaRipFixup b dst id) := h.then (inferInstance : Grew b (emitLeaRipFixup b dst id))
instance big_emitAdd64rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitAdd64rm b dst base disp) := h.then (inferInstance : Grew b (emitAdd64rm b dst base disp))
instance big_emitCmp64rm {b₀ : CodeBuf} (b : CodeBuf) (dst base : X64Reg) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitCmp64rm b dst base disp) := h.then (inferInstance : Grew b (emitCmp64rm b dst base disp))
instance big_emitImm64Compact {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (v : UInt64) [h : Big b₀ b] :
    Big b₀ (emitImm64Compact b dst v) := h.then (inferInstance : Grew b (emitImm64Compact b dst v))
instance big_emitSext32Compact {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (imm : Int32) [h : Big b₀ b] :
    Big b₀ (emitSext32Compact b dst imm) := h.then (inferInstance : Grew b (emitSext32Compact b dst imm))
instance big_emitLoadGuestReg {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (r : Reg) [h : Big b₀ b] :
    Big b₀ (emitLoadGuestReg b dst r) := h.then (inferInstance : Grew b (emitLoadGuestReg b dst r))
instance big_emitMemLoadWidth {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (dst base : X64Reg) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitMemLoadWidth b w dst base disp) := h.then (inferInstance : Grew b (emitMemLoadWidth b w dst base disp))
instance big_emitMemStoreWidth {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (base : X64Reg) (disp : Int32) (src : X64Reg) [h : Big b₀ b] :
    Big b₀ (emitMemStoreWidth b w base disp src) := h.then (inferInstance : Grew b (emitMemStoreWidth b w base disp src))
instance big_resolveGuestSrc {b₀ : CodeBuf} (b : CodeBuf) (r : Reg) (scratch : X64Reg) [h : Big b₀ b] :
    Big b₀ (resolveGuestSrc b r scratch).1 := h.then (inferInstance : Grew b (resolveGuestSrc b r scratch).1)
instance big_emitX64FastFrameLoad {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (dst : Reg) (off : Int16) [h : Big b₀ b] :
    Big b₀ (emitX64FastFrameLoad b w dst off) := h.then (inferInstance : Grew b (emitX64FastFrameLoad b w dst off))
instance big_emitX64FastFrameStoreReg {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (src : Reg) (off : Int16) [h : Big b₀ b] :
    Big b₀ (emitX64FastFrameStoreReg b w src off) := h.then (inferInstance : Grew b (emitX64FastFrameStoreReg b w src off))
instance big_emitX64FastFrameStoreImm {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (off : Int16) (imm : Int32) [h : Big b₀ b] :
    Big b₀ (emitX64FastFrameStoreImm b w off imm) := h.then (inferInstance : Grew b (emitX64FastFrameStoreImm b w off imm))
instance big_emitX64FastWinLoad {b₀ : CodeBuf} (b : CodeBuf) (ws : UInt8) (w : MemWidth) (dst : Reg) (delta : UInt16) [h : Big b₀ b] :
    Big b₀ (emitX64FastWinLoad b ws w dst delta) := h.then (inferInstance : Grew b (emitX64FastWinLoad b ws w dst delta))
instance big_emitX64FastWinStoreReg {b₀ : CodeBuf} (b : CodeBuf) (ws : UInt8) (w : MemWidth) (src : Reg) (delta : UInt16) [h : Big b₀ b] :
    Big b₀ (emitX64FastWinStoreReg b ws w src delta) := h.then (inferInstance : Grew b (emitX64FastWinStoreReg b ws w src delta))
instance big_emitX64FastWinStoreImm {b₀ : CodeBuf} (b : CodeBuf) (ws : UInt8) (w : MemWidth) (delta : UInt16) (imm : Int32) [h : Big b₀ b] :
    Big b₀ (emitX64FastWinStoreImm b ws w delta imm) := h.then (inferInstance : Grew b (emitX64FastWinStoreImm b ws w delta imm))
instance big_emitX64WinStart {b₀ : CodeBuf} (b : CodeBuf) (wReg : X64Reg) (baseReg : Reg) (minOff : Int32) [h : Big b₀ b] :
    Big b₀ (emitX64WinStart b wReg baseReg minOff) := h.then (inferInstance : Grew b (emitX64WinStart b wReg baseReg minOff))
instance big_emitX64ConstUdiv64Plan {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (plan : Trjitt.Emit.ConstDiv.Udiv64Magic) [h : Big b₀ b] :
    Big b₀ (emitX64ConstUdiv64Plan b dst plan) := h.then (inferInstance : Grew b (emitX64ConstUdiv64Plan b dst plan))
instance big_emitX64ConstUmod64Plan {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (d : UInt64) (plan : Trjitt.Emit.ConstDiv.Udiv64Magic) [h : Big b₀ b] :
    Big b₀ (emitX64ConstUmod64Plan b dst d plan) := h.then (inferInstance : Grew b (emitX64ConstUmod64Plan b dst d plan))
instance big_emitX64ConstUdiv32Plan {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (plan : Trjitt.Emit.ConstDiv.Udiv32Magic) [h : Big b₀ b] :
    Big b₀ (emitX64ConstUdiv32Plan b dst plan) := h.then (inferInstance : Grew b (emitX64ConstUdiv32Plan b dst plan))
instance big_emitX64ConstUmod32Plan {b₀ : CodeBuf} (b : CodeBuf) (dst : X64Reg) (d : UInt32) (plan : Trjitt.Emit.ConstDiv.Udiv32Magic) [h : Big b₀ b] :
    Big b₀ (emitX64ConstUmod32Plan b dst d plan) := h.then (inferInstance : Grew b (emitX64ConstUmod32Plan b dst d plan))
instance big_emitX64Lddw {b₀ : CodeBuf} (b : CodeBuf) (dst : Reg) (imm : UInt64) [h : Big b₀ b] :
    Big b₀ (emitX64Lddw b dst imm) := h.then (inferInstance : Grew b (emitX64Lddw b dst imm))
instance big_emitX64Endian {b₀ : CodeBuf} (b : CodeBuf) (kind : EndianKind) (dst : Reg) [h : Big b₀ b] :
    Big b₀ (emitX64Endian b kind dst) := h.then (inferInstance : Grew b (emitX64Endian b kind dst))
instance big_emitX64Alu64ImmPure {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp) (dst : X64Reg) (imm : Int32) [h : Big b₀ b] :
    Big b₀ ((emitX64Alu64ImmPure ver b op dst imm).1) := h.then (inferInstance : Grew b ((emitX64Alu64ImmPure ver b op dst imm).1))
instance big_emitX64Alu64RegPure {b₀ : CodeBuf} (b : CodeBuf) (op : AluOp) (dst src : X64Reg) [h : Big b₀ b] :
    Big b₀ ((emitX64Alu64RegPure b op dst src).1) := h.then (inferInstance : Grew b ((emitX64Alu64RegPure b op dst src).1))
instance big_emitX64Cmp64Imm {b₀ : CodeBuf} (b : CodeBuf) (cond : JmpCond) (lhs : Reg) (imm : Int32) [h : Big b₀ b] :
    Big b₀ (emitX64Cmp64Imm b cond lhs imm) := h.then (inferInstance : Grew b (emitX64Cmp64Imm b cond lhs imm))
instance big_emitX64Cmp64Reg {b₀ : CodeBuf} (b : CodeBuf) (cond : JmpCond) (lhs rhs : Reg) [h : Big b₀ b] :
    Big b₀ (emitX64Cmp64Reg b cond lhs rhs) := h.then (inferInstance : Grew b (emitX64Cmp64Reg b cond lhs rhs))
instance big_emitX64Cmp32Imm {b₀ : CodeBuf} (b : CodeBuf) (cond : JmpCond) (lhs : Reg) (imm : Int32) [h : Big b₀ b] :
    Big b₀ (emitX64Cmp32Imm b cond lhs imm) := h.then (inferInstance : Grew b (emitX64Cmp32Imm b cond lhs imm))
instance big_emitX64Cmp32Reg {b₀ : CodeBuf} (b : CodeBuf) (cond : JmpCond) (lhs rhs : Reg) [h : Big b₀ b] :
    Big b₀ (emitX64Cmp32Reg b cond lhs rhs) := h.then (inferInstance : Grew b (emitX64Cmp32Reg b cond lhs rhs))
instance big_emitX64PubkeyEqCmp {b₀ : CodeBuf} (b : CodeBuf) (wa wb : UInt8) (da db : UInt16) [h : Big b₀ b] :
    Big b₀ (emitX64PubkeyEqCmp b wa wb da db) := h.then (inferInstance : Grew b (emitX64PubkeyEqCmp b wa wb da db))
instance big_emitX64MacroCuRefund {b₀ : CodeBuf} (b : CodeBuf) (tmp : X64Reg) (cc : X64Cond) (ct ca : UInt8) [h : Big b₀ b] :
    Big b₀ (emitX64MacroCuRefund b tmp cc ct ca) := h.then (inferInstance : Grew b (emitX64MacroCuRefund b tmp cc ct ca))
instance big_reloadWindows {b₀ : CodeBuf} (b : CodeBuf) (c0 c1 s0 s1 : Bool) [h : Big b₀ b] :
    Big b₀ (reloadWindows b c0 c1 s0 s1) := h.then (inferInstance : Grew b (reloadWindows b c0 c1 s0 s1))
instance big_emitAdd64rmSib {b₀ : CodeBuf} (b : CodeBuf) (dst base idx : X64Reg) (sc : Fin 4) (disp : Int32) [h : Big b₀ b] :
    Big b₀ (emitAdd64rmSib b dst base idx sc disp) := h.then (inferInstance : Grew b (emitAdd64rmSib b dst base idx sc disp))
instance big_emitX64SubSpanChunks {b₀ : CodeBuf} (chunks : List Int32) (b : CodeBuf) (miss : UInt32) [h : Big b₀ b] :
    Big b₀ (emitX64SubSpanChunks b chunks miss) := h.then (inferInstance : Grew b (emitX64SubSpanChunks b chunks miss))
instance big_emitX64AddSpanChunks {b₀ : CodeBuf} (chunks : List Int32) (b : CodeBuf) [h : Big b₀ b] :
    Big b₀ (emitX64AddSpanChunks b chunks) := h.then (inferInstance : Grew b (emitX64AddSpanChunks b chunks))
instance big_emitX64IndexedWinGuard {b₀ : CodeBuf} (b : CodeBuf) (g : WindowGuardPlan) (t : Int32) (miss : UInt32) (ic sp : Bool) [h : Big b₀ b] :
    Big b₀ (emitX64IndexedWinGuard b g t miss ic sp) := h.then (inferInstance : Grew b (emitX64IndexedWinGuard b g t miss ic sp))
instance big_emitX64Alu64Imm {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg) (imm : Int32) (z o : UInt32) [h : Big b₀ b] :
    Big b₀ (emitX64Alu64Imm ver b op dst imm z o).1 := h.then (inferInstance : Grew b (emitX64Alu64Imm ver b op dst imm z o).1)
instance big_emitX64Alu64Reg {b₀ : CodeBuf} (b : CodeBuf) (op : AluOp) (dst src : Reg) (z o : UInt32) [h : Big b₀ b] :
    Big b₀ (emitX64Alu64Reg b op dst src z o).1 := h.then (inferInstance : Grew b (emitX64Alu64Reg b op dst src z o).1)
instance big_emitX64Alu32Imm {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg) (imm : Int32) (z o : UInt32) [h : Big b₀ b] :
    Big b₀ (emitX64Alu32Imm ver b op dst imm z o).1 := h.then (inferInstance : Grew b (emitX64Alu32Imm ver b op dst imm z o).1)
instance big_emitX64Alu32Reg {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp) (dst src : Reg) (z o : UInt32) [h : Big b₀ b] :
    Big b₀ (emitX64Alu32Reg ver b op dst src z o).1 := h.then (inferInstance : Grew b (emitX64Alu32Reg ver b op dst src z o).1)
instance big_emitX64Alu64ImmToBuf {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg) (imm : Int32) (z o : UInt32) (s0 s1 : Bool) [h : Big b₀ b] :
    Big b₀ (emitX64Alu64ImmToBuf ver b op dst imm z o s0 s1) := h.then (inferInstance : Grew b (emitX64Alu64ImmToBuf ver b op dst imm z o s0 s1))
instance big_emitX64Alu64RegToBuf {b₀ : CodeBuf} (b : CodeBuf) (op : AluOp) (dst src : Reg) (z o : UInt32) (s0 s1 : Bool) [h : Big b₀ b] :
    Big b₀ (emitX64Alu64RegToBuf b op dst src z o s0 s1) := h.then (inferInstance : Grew b (emitX64Alu64RegToBuf b op dst src z o s0 s1))
instance big_emitX64Alu32ImmToBuf {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp) (dst : Reg) (imm : Int32) (z o : UInt32) (s0 s1 : Bool) [h : Big b₀ b] :
    Big b₀ (emitX64Alu32ImmToBuf ver b op dst imm z o s0 s1) := h.then (inferInstance : Grew b (emitX64Alu32ImmToBuf ver b op dst imm z o s0 s1))
instance big_emitX64Alu32RegToBuf {b₀ : CodeBuf} (ver : Version) (b : CodeBuf) (op : AluOp) (dst src : Reg) (z o : UInt32) (s0 s1 : Bool) [h : Big b₀ b] :
    Big b₀ (emitX64Alu32RegToBuf ver b op dst src z o s0 s1) := h.then (inferInstance : Grew b (emitX64Alu32RegToBuf ver b op dst src z o s0 s1))
instance big_emitCheckedLoadPtr {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (src : Reg) (disp : Int32) (t f : UInt32) [h : Big b₀ b] :
    Big b₀ (emitCheckedLoadPtr b w src disp t f) := h.then (inferInstance : Grew b (emitCheckedLoadPtr b w src disp t f))
instance big_emitX64SlowLoad {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (dst src : Reg) (off : Int16) (t f : UInt32) [h : Big b₀ b] :
    Big b₀ (emitX64SlowLoad b w dst src off t f) := h.then (inferInstance : Grew b (emitX64SlowLoad b w dst src off t f))
instance big_emitX64SlowStoreReg {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (dst src : Reg) (off : Int16) (t f : UInt32) [h : Big b₀ b] :
    Big b₀ (emitX64SlowStoreReg b w dst src off t f) := h.then (inferInstance : Grew b (emitX64SlowStoreReg b w dst src off t f))
instance big_emitX64SlowStoreImm {b₀ : CodeBuf} (b : CodeBuf) (w : MemWidth) (dst : Reg) (off : Int16) (imm : Int32) (t f : UInt32) [h : Big b₀ b] :
    Big b₀ (emitX64SlowStoreImm b w dst off imm t f) := h.then (inferInstance : Grew b (emitX64SlowStoreImm b w dst off imm t f))
instance big_emitX64MacroStraightLine {b₀ : CodeBuf} (b : CodeBuf) (kind : MacroKind) (ct ca : UInt8) (r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) [h : Big b₀ b] :
    Big b₀ (emitX64MacroStraightLine b kind ct ca r0 r1 r2 r3 a0 a1).1 := h.then (inferInstance : Grew b (emitX64MacroStraightLine b kind ct ca r0 r1 r2 r3 a0 a1).1)
instance big_emitX64MacroStraightLineToBuf {b₀ : CodeBuf} (b : CodeBuf) (kind : MacroKind) (ct ca : UInt8) (r0 r1 r2 r3 : UInt8) (a0 a1 : UInt32) (s0 s1 : Bool) [h : Big b₀ b] :
    Big b₀ (emitX64MacroStraightLineToBuf b kind ct ca r0 r1 r2 r3 a0 a1 s0 s1) := h.then (inferInstance : Grew b (emitX64MacroStraightLineToBuf b kind ct ca r0 r1 r2 r3 a0 a1 s0 s1))
instance big_emitDeoptTransfer {b₀ : CodeBuf} (b : CodeBuf) (pc : UInt32) (refund : Int) (short wide : UInt32) [h : Big b₀ b] :
    Big b₀ (emitDeoptTransfer b pc refund short wide) := h.then (inferInstance : Grew b (emitDeoptTransfer b pc refund short wide))
instance big_emitX64ExitPopRet {b₀ : CodeBuf} (n : Nat) (step : Int32) (b : CodeBuf) [h : Big b₀ b] :
    Big b₀ (emitX64ExitPopRet n step b) := h.then (inferInstance : Grew b (emitX64ExitPopRet n step b))
instance big_emitX64CalleePrologue {b₀ : CodeBuf} (n : Nat) (ver : Version) (cfg : AgaveConfig) (fault : UInt32) (b : CodeBuf) [h : Big b₀ b] :
    Big b₀ (emitX64CalleePrologue n ver cfg fault b) := h.then (inferInstance : Grew b (emitX64CalleePrologue n ver cfg fault b))
instance big_emitX64CalleeFrame {b₀ : CodeBuf} (n : Nat) (step : Int32) (b : CodeBuf) [h : Big b₀ b] :
    Big b₀ (emitX64CalleeFrame n step b) := h.then (inferInstance : Grew b (emitX64CalleeFrame n step b))
instance big_emitBranchWithOptionalRefund {b₀ : CodeBuf} (b : CodeBuf) (cc : Option X64Cond) (tid : UInt32) (refund : Nat) (target : UInt32) [h : Big b₀ b] :
    Big b₀ (emitBranchWithOptionalRefund b cc tid refund target) := h.then (inferInstance : Grew b (emitBranchWithOptionalRefund b cc tid refund target))
instance big_emitSsePubkey {b₀ : CodeBuf} (b : CodeBuf) (wa wb : UInt8) (da db : UInt16) [h : Big b₀ b] :
    Big b₀ (emitSsePubkey b wa wb da db) := h.then (inferInstance : Grew b (emitSsePubkey b wa wb da db))
instance big_emitX64FusedAndTest {b₀ : CodeBuf} (b : CodeBuf) (is32 isImm : Bool) (cond : JmpCond) (dst src : Reg) (aluImm cmpImm : Int32) [h : Big b₀ b] :
    Big b₀ (emitX64FusedAndTest b is32 isImm cond dst src aluImm cmpImm) := h.then (inferInstance : Grew b (emitX64FusedAndTest b is32 isImm cond dst src aluImm cmpImm))

theorem fix_big (b b1 : CodeBuf) (t : UInt32) (k : UInt8) (h : b.bytes.size + 1 ≤ b1.bytes.size) :
    b.bytes.size + 5 ≤ (b1.emitRel32Fixup t k).bytes.size := by rw [emitRel32Fixup_size]; omega

instance big_call {b₀ : CodeBuf} (b : CodeBuf) (t : UInt32) [g : Grew b₀ b] : Big b₀ (emitCallFixup b t) :=
  .of g (fix_big b (b.emitU8 0xE8) t _ (by show _ ≤ (b.bytes.push _).size; rw [ByteArray.size_push]; omega))
instance big_jmp {b₀ : CodeBuf} (b : CodeBuf) (t : UInt32) [g : Grew b₀ b] : Big b₀ (emitJmpFixup b t) :=
  .of g (fix_big b (b.emitU8 0xE9) t _ (by show _ ≤ (b.bytes.push _).size; rw [ByteArray.size_push]; omega))
instance big_jcc {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (t : UInt32) [g : Grew b₀ b] :
    Big b₀ (emitJccFixup b cc t) :=
  .of g (fix_big b ((b.emitU8 0x0F).emitU8 _) t _ (by
    show _ ≤ ((b.bytes.push _).push _).size; rw [ByteArray.size_push, ByteArray.size_push]; omega))
instance big_jmpRelax {b₀ : CodeBuf} (b : CodeBuf) (t : UInt32) [g : Grew b₀ b] : Big b₀ (emitJmpRelaxFixup b t) :=
  .of g (by rw [emitJmpRelaxFixup_size]; omega)
instance big_jccRelax {b₀ : CodeBuf} (b : CodeBuf) (cc : X64Cond) (t : UInt32) [g : Grew b₀ b] :
    Big b₀ (emitJccRelaxFixup b cc t) := .of g (by rw [emitJccRelaxFixup_size]; omega)
theorem pushMovq_size (x : ByteArray) (opc xmm : UInt8) (gpr : X64Reg) : (pushMovq x opc xmm gpr).size = x.size + 5 := by
  unfold pushMovq; simp only [ByteArray.size_push]
instance big_movqTo {b₀ : CodeBuf} (b : CodeBuf) (x : UInt8) (r : X64Reg) [g : Grew b₀ b] :
    Big b₀ (emitMovqXmmFromGpr b x r) := .of g (by
  rcases b with ⟨bs, _, _⟩; show bs.size + 5 ≤ (pushMovq bs _ _ _).size; rw [pushMovq_size]; omega)
instance big_movqFrom {b₀ : CodeBuf} (b : CodeBuf) (r : X64Reg) (x : UInt8) [g : Grew b₀ b] :
    Big b₀ (emitMovqGprFromXmm b r x) := .of g (by
  rcases b with ⟨bs, _, _⟩; show bs.size + 5 ≤ (pushMovq bs _ _ _).size; rw [pushMovq_size]; omega)
instance big_ite {b₀ x y : CodeBuf} {c : Prop} [Decidable c] [h1 : Big b₀ x] [h2 : Big b₀ y] :
    Big b₀ (if c then x else y) := by split <;> assumption


end Trjitt.Backend.X64DriverTotal
