import Trjitt.Backend.X64ExtFastProofs

/-!
# The bytes of the load translation helper

`loadHelper_eq`: the emitter writes `loadHelperBytes`. `loadHelperCode_of_at`: where those bytes are
loaded, every instruction of the helper is in place, block by block. The proofs about what the
instructions do are in `X64LoadHelperProofs`.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64StoreFault

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64StoreFaultLayout

/-! ## 1. Bytes and placement -/

/-- The bytes the load helper appends when the stack-gap check is off; the argument is
    `ver.lowerRodataVaddr`. -/
def loadHelperBytes : Bool → List UInt8
  | true => [
    0x41, 0x53, 0x48, 0x85, 0xC9, 0x74, 0x0E, 0x4C, 0x8D, 0x59, 0xFF, 0x49, 0x01, 0xC3, 0x73, 0x05,
    0x41, 0x5B, 0x31, 0xC0, 0xC3, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48,
    0x83, 0xF8, 0x02, 0x58, 0x75, 0x32, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B,
    0x9B, 0x80, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x18, 0x4C, 0x39, 0xD8, 0x77, 0x13, 0x4C,
    0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x5B, 0x78, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4, 0x08, 0x41,
    0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48, 0x83, 0xF8,
    0x04, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xA0,
    0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16, 0x4C, 0x8B, 0x5C,
    0x24, 0x28, 0x4D, 0x8B, 0x9B, 0x98, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4, 0x08,
    0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48, 0x83,
    0xF8, 0x03, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B,
    0x90, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16, 0x4C, 0x8B,
    0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0x88, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4,
    0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48,
    0x85, 0xC0, 0x58, 0x75, 0x2F, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x5B,
    0x70, 0x49, 0x29, 0xCB, 0x72, 0x18, 0x4C, 0x39, 0xD8, 0x77, 0x13, 0x4C, 0x8B, 0x5C, 0x24, 0x28,
    0x4D, 0x8B, 0x5B, 0x68, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4, 0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C,
    0x8B, 0x5C, 0x24, 0x20, 0x41, 0x52, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x4C, 0x8B, 0x5C, 0x24,
    0x40, 0x4D, 0x8B, 0xA3, 0x10, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xE4, 0x0F, 0x84, 0x95, 0x00, 0x00,
    0x00, 0x4D, 0x8B, 0x9B, 0x08, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xDB, 0x0F, 0x84, 0x85, 0x00, 0x00,
    0x00, 0x45, 0x31, 0xED, 0x4D, 0x39, 0xE5, 0x0F, 0x83, 0x2E, 0x00, 0x00, 0x00, 0x4D, 0x89, 0xE6,
    0x4D, 0x29, 0xEE, 0x49, 0xC1, 0xEE, 0x01, 0x4D, 0x01, 0xEE, 0x4D, 0x89, 0xF2, 0x49, 0xC1, 0xE2,
    0x05, 0x4D, 0x01, 0xDA, 0x4D, 0x8B, 0x12, 0x4C, 0x39, 0xD0, 0x4D, 0x0F, 0x42, 0xE6, 0x4D, 0x8D,
    0x76, 0x01, 0x4D, 0x0F, 0x43, 0xEE, 0xE9, 0xC9, 0xFF, 0xFF, 0xFF, 0x4D, 0x85, 0xED, 0x0F, 0x84,
    0x42, 0x00, 0x00, 0x00, 0x49, 0x83, 0xED, 0x01, 0x49, 0xC1, 0xE5, 0x05, 0x4D, 0x01, 0xEB, 0x49,
    0x89, 0xC4, 0x4D, 0x8B, 0x2B, 0x4D, 0x29, 0xEC, 0x0F, 0x82, 0x28, 0x00, 0x00, 0x00, 0x4D, 0x8B,
    0x6B, 0x08, 0x49, 0x29, 0xCD, 0x0F, 0x82, 0x1B, 0x00, 0x00, 0x00, 0x4D, 0x39, 0xEC, 0x0F, 0x87,
    0x12, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x43, 0x10, 0x4C, 0x01, 0xE0, 0x41, 0x5E, 0x41, 0x5D, 0x41,
    0x5C, 0x41, 0x5A, 0x41, 0x5B, 0xC3, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B,
    0x31, 0xC0, 0xC3]
  | false => [
    0x41, 0x53, 0x48, 0x85, 0xC9, 0x74, 0x0E, 0x4C, 0x8D, 0x59, 0xFF, 0x49, 0x01, 0xC3, 0x73, 0x05,
    0x41, 0x5B, 0x31, 0xC0, 0xC3, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48,
    0x83, 0xF8, 0x02, 0x58, 0x75, 0x32, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B,
    0x9B, 0x80, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x18, 0x4C, 0x39, 0xD8, 0x77, 0x13, 0x4C,
    0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x5B, 0x78, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4, 0x08, 0x41,
    0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48, 0x83, 0xF8,
    0x04, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0xA0,
    0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16, 0x4C, 0x8B, 0x5C,
    0x24, 0x28, 0x4D, 0x8B, 0x9B, 0x98, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4, 0x08,
    0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x48, 0xC1, 0xE8, 0x20, 0x48, 0x83,
    0xF8, 0x03, 0x58, 0x75, 0x35, 0x50, 0x89, 0xC0, 0x4C, 0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B,
    0x90, 0x00, 0x00, 0x00, 0x49, 0x29, 0xCB, 0x72, 0x1B, 0x4C, 0x39, 0xD8, 0x77, 0x16, 0x4C, 0x8B,
    0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x9B, 0x88, 0x00, 0x00, 0x00, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4,
    0x08, 0x41, 0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x50, 0x4C, 0x8B, 0x5C, 0x24, 0x28,
    0x4D, 0x8B, 0x9B, 0xA8, 0x00, 0x00, 0x00, 0x4C, 0x29, 0xD8, 0x72, 0x26, 0x4C, 0x8B, 0x5C, 0x24,
    0x28, 0x4D, 0x8B, 0x5B, 0x70, 0x49, 0x29, 0xCB, 0x72, 0x18, 0x4C, 0x39, 0xD8, 0x77, 0x13, 0x4C,
    0x8B, 0x5C, 0x24, 0x28, 0x4D, 0x8B, 0x5B, 0x68, 0x4C, 0x01, 0xD8, 0x48, 0x83, 0xC4, 0x08, 0x41,
    0x5B, 0xC3, 0x58, 0x4C, 0x8B, 0x5C, 0x24, 0x20, 0x41, 0x52, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56,
    0x4C, 0x8B, 0x5C, 0x24, 0x40, 0x4D, 0x8B, 0xA3, 0x10, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xE4, 0x0F,
    0x84, 0x95, 0x00, 0x00, 0x00, 0x4D, 0x8B, 0x9B, 0x08, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xDB, 0x0F,
    0x84, 0x85, 0x00, 0x00, 0x00, 0x45, 0x31, 0xED, 0x4D, 0x39, 0xE5, 0x0F, 0x83, 0x2E, 0x00, 0x00,
    0x00, 0x4D, 0x89, 0xE6, 0x4D, 0x29, 0xEE, 0x49, 0xC1, 0xEE, 0x01, 0x4D, 0x01, 0xEE, 0x4D, 0x89,
    0xF2, 0x49, 0xC1, 0xE2, 0x05, 0x4D, 0x01, 0xDA, 0x4D, 0x8B, 0x12, 0x4C, 0x39, 0xD0, 0x4D, 0x0F,
    0x42, 0xE6, 0x4D, 0x8D, 0x76, 0x01, 0x4D, 0x0F, 0x43, 0xEE, 0xE9, 0xC9, 0xFF, 0xFF, 0xFF, 0x4D,
    0x85, 0xED, 0x0F, 0x84, 0x42, 0x00, 0x00, 0x00, 0x49, 0x83, 0xED, 0x01, 0x49, 0xC1, 0xE5, 0x05,
    0x4D, 0x01, 0xEB, 0x49, 0x89, 0xC4, 0x4D, 0x8B, 0x2B, 0x4D, 0x29, 0xEC, 0x0F, 0x82, 0x28, 0x00,
    0x00, 0x00, 0x4D, 0x8B, 0x6B, 0x08, 0x49, 0x29, 0xCD, 0x0F, 0x82, 0x1B, 0x00, 0x00, 0x00, 0x4D,
    0x39, 0xEC, 0x0F, 0x87, 0x12, 0x00, 0x00, 0x00, 0x49, 0x8B, 0x43, 0x10, 0x4C, 0x01, 0xE0, 0x41,
    0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B, 0xC3, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C,
    0x41, 0x5A, 0x41, 0x5B, 0x31, 0xC0, 0xC3]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The load helper as a buffer triple: `loadHelperBytes` appended, no fixup, `pcOffs`
    unchanged. -/
theorem loadHelper_eq (ver : Version) (cfg : AgaveConfig) (b : CodeBuf)
    (hgap : cfg.enableStackFrameGaps = false) :
    emitX64TranslateHelper ver cfg false b none =
      ⟨CodeBuf.pushBytes b.bytes (loadHelperBytes ver.lowerRodataVaddr), b.pcOffs,
        b.fixupData⟩ := by
  cases hv : ver.lowerRodataVaddr <;> (
    unfold emitX64TranslateHelper
    simp only [hv,
      emitPush64_eq, emitPop64_eq, emitTest64rr_eq, emitJccRel8_eq, emitJccRel32_eq,
      emitJmpRel32_eq, emitLea64Disp_eq, emitAlu64rr_eq, emitAlu32rr_eq, emitAlu64ri32_eq,
      emitAlu32ri32_eq, emitRet_eq, emitMov64rm_eq, emitMov32rm_eq, emitMov64rr_eq,
      emitMov32rr_eq, emitShift64imm_eq, emitCmovcc64rr_eq,
      CodeBuf.withBytes, pushBytes_pushBytes, CodeBuf.pushBytes_size, Nat.add_assoc,
      set!_pushBytes, patchRel32At_pushBytes, natCast_add_sub, evalMapBytes, evalAppendBytes,
      evalSetBytes, evalLengthBytes, evalSetLE32, Nat.reduceAdd, hgap, Bool.false_and,
      Bool.false_eq_true, eq_self, ↓reduceIte, (by decide : ((2 : Int32) == 0) = false),
      (by decide : ((4 : Int32) == 0) = false), (by decide : ((3 : Int32) == 0) = false),
      (by decide : ((0 : Int32) == 0) = true)]
    rfl)

#trjitt_verify_axioms loadHelper_eq

/-- The load helper sits at offset `off` of the image `buf`. It has no relocated field. -/
def LoadHelperAt (lower : Bool) (buf : ByteArray) (off : Nat) : Prop :=
  CodeBuf.SliceAt buf off (loadHelperBytes lower)

theorem LoadHelperAt.of_emittedAt {ver : Version} {cfg : AgaveConfig} {b : CodeBuf}
    {buf : ByteArray} {off : Nat} (hgap : cfg.enableStackFrameGaps = false)
    (h : EmittedAt b (emitX64TranslateHelper ver cfg false b none) buf off) :
    LoadHelperAt ver.lowerRodataVaddr buf off :=
  sliceAt_of_emittedAt (by rw [loadHelper_eq ver cfg b hgap]) h

/-- The two parts of the code at the `translateLoad` label: the fast path, then the helper. -/
def LoadTargetAt (lower : Bool) (buf : ByteArray) (off : Nat) : Prop :=
  ExtFastAt false buf off ∧ LoadHelperAt lower buf (off + (extFastBytes false).length)

theorem sliceAt_append {buf : ByteArray} {off : Nat} {xs ys : List UInt8}
    (h : CodeBuf.SliceAt buf off (xs ++ ys)) :
    CodeBuf.SliceAt buf off xs ∧ CodeBuf.SliceAt buf (off + xs.length) ys := by
  obtain ⟨hb, hg⟩ := h
  rw [List.length_append] at hb
  refine ⟨⟨by omega, fun i hi => ?_⟩, ⟨by omega, fun i hi => ?_⟩⟩
  · rw [hg i (by rw [List.length_append]; omega), List.getElem_append_left hi]
  · rw [Nat.add_assoc, hg (xs.length + i) (by rw [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    simp

/-- What the driver emits after marking `translateLoad`. -/
def emitLoadTarget (ver : Version) (cfg : AgaveConfig) (b : CodeBuf) : CodeBuf :=
  emitX64TranslateHelper ver cfg false (emitX64ExtFast false b (frameOffCtx + 16)) none

theorem emitLoadTarget_eq (ver : Version) (cfg : AgaveConfig) (b : CodeBuf)
    (hgap : cfg.enableStackFrameGaps = false) :
    emitLoadTarget ver cfg b =
      ⟨CodeBuf.pushBytes b.bytes (extFastBytes false ++ loadHelperBytes ver.lowerRodataVaddr),
        b.pcOffs, b.fixupData⟩ := by
  unfold emitLoadTarget
  rw [loadHelper_eq ver cfg _ hgap,
    show emitX64ExtFast false b (frameOffCtx + 16) = _ from extFast_eq false b]
  simp only [pushBytes_pushBytes]

/-- Placement from the emission's bytes in any image, the relaxed one included. -/
theorem LoadTargetAt.of_emittedAt {ver : Version} {cfg : AgaveConfig} {b : CodeBuf}
    {buf : ByteArray} {off : Nat} (hgap : cfg.enableStackFrameGaps = false)
    (h : EmittedAt b (emitLoadTarget ver cfg b) buf off) :
    LoadTargetAt ver.lowerRodataVaddr buf off :=
  sliceAt_append (sliceAt_of_emittedAt (by rw [emitLoadTarget_eq ver cfg b hgap]) h)

/-- Placement in the unrelaxed image. -/
theorem LoadTargetAt.of_applyX64Rel32Fixups {ver : Version} {cfg : AgaveConfig} {b cb : CodeBuf}
    {off : Nat} (targetOffs : Array UInt32) (pcTableId : UInt32)
    (hgap : cfg.enableStackFrameGaps = false)
    (hem : EmittedAt b (emitLoadTarget ver cfg b) cb.bytes off)
    (hdisj : ∀ f ∈ cb.fixups.toList, f.1.toNat + 4 ≤ off ∨
      off + (extFastBytes false ++ loadHelperBytes ver.lowerRodataVaddr).length ≤ f.1.toNat) :
    LoadTargetAt ver.lowerRodataVaddr (applyX64Rel32Fixups cb targetOffs pcTableId) off :=
  sliceAt_append (sliceAt_applyX64Rel32Fixups_disjoint cb targetOffs pcTableId off _
    (sliceAt_of_emittedAt (by rw [emitLoadTarget_eq ver cfg b hgap]) hem) hdisj)

/-- The code of the label emitted into an empty buffer and resolved. -/
theorem loadTargetAt_standalone (ver : Version) (cfg : AgaveConfig)
    (hgap : cfg.enableStackFrameGaps = false) :
    LoadTargetAt ver.lowerRodataVaddr
      (applyX64Rel32Fixups (emitLoadTarget ver cfg {}) #[] 0) 0 := by
  refine LoadTargetAt.of_applyX64Rel32Fixups (b := {}) #[] 0 hgap
    (EmittedAt.of_isPrefix (Nat.zero_le _) (CodeBuf.IsPrefix.refl _)) ?_
  intro f hf
  have hemp : (emitLoadTarget ver cfg {}).fixups = #[] := by
    rw [emitLoadTarget_eq ver cfg {} hgap]
    exact (by decide : ({} : CodeBuf).fixups = #[])
  rw [hemp] at hf
  simp at hf

#trjitt_verify_axioms loadTargetAt_standalone
#trjitt_verify_axioms LoadTargetAt.of_emittedAt
#trjitt_verify_axioms LoadTargetAt.of_applyX64Rel32Fixups

/-- The test of `rax` against region tag `t`: `cmp rax, t`, or `test rax, rax` for tag 0. -/
def TagP (P : Nat → List Byte → Prop) (k t k' : Nat) : Prop :=
  (∃ imm : Int32, P k (alu64ri32 .cmp rax imm) ∧ k + (alu64ri32 .cmp rax imm).length = k' ∧
    imm.toBitVec.signExtend 64 = BitVec.ofNat 64 t) ∨
  (t = 0 ∧ P k (Trjitt.Emit.X64Encoder.test64rr rax rax) ∧ k + 3 = k')

theorem TagP.imp {P Q : Nat → List Byte → Prop} {k t k' : Nat} (h : ∀ k bs, P k bs → Q k bs) :
    TagP P k t k' → TagP Q k t k'
  | .inl ⟨imm, c, r⟩ => .inl ⟨imm, h _ _ c, r⟩
  | .inr ⟨h0, c, r⟩ => .inr ⟨h0, h _ _ c, r⟩

/-- The bounds test and the two outcomes of a region attempt, from the offset in `rax` with the
    address on the stack: `a` is the first instruction, `u` the subtraction of the width, `v` the
    addition of the host pointer, `v + 10` the miss landing. -/
structure TailCode (P : Nat → List Byte → Prop) (a u v : Nat) (ptrOff lenOff : Int32) : Prop where
  ctx1 : P a (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 40)
  len  : P (a + 5) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 lenOff)
  sub  : P u (alu64rr .sub r11 rcx)
  jb   : JccP P (u + 3) .b (u + 5) (v + 10)
  cmpb : P (u + 5) (alu64rr .cmp rax r11)
  ja   : JccP P (u + 8) .a (u + 10) (v + 10)
  ctx2 : P (u + 10) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 40)
  ptr  : P (u + 15) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 ptrOff)
  add  : P v (alu64rr .add rax r11)
  drop : P (v + 3) (alu64ri32 .add rsp 8)
  pop2 : P (v + 7) (Trjitt.Emit.X64Encoder.pop64 r11)
  ret  : P (v + 9) Trjitt.Emit.X64Encoder.ret
  pop3 : P (v + 10) (Trjitt.Emit.X64Encoder.pop64 rax)
  ctx3 : P (v + 11) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 32)

theorem TailCode.imp {P Q : Nat → List Byte → Prop} {a u v : Nat} {ptrOff lenOff : Int32}
    (hi : ∀ k bs, P k bs → Q k bs) (c : TailCode P a u v ptrOff lenOff) :
    TailCode Q a u v ptrOff lenOff := by
  cases c
  constructor <;> first | (apply hi; assumption) | (apply JccP.imp hi; assumption)

/-- One region attempt by tag `t` at `k0`; the instruction after the tag test is at `p`. -/
structure LRegionCode (P : Nat → List Byte → Prop) (k0 p u v t : Nat) (ptrOff lenOff : Int32) :
    Prop where
  push1 : P k0 (Trjitt.Emit.X64Encoder.push64 rax)
  shr   : P (k0 + 1) (Trjitt.Emit.X64Encoder.shift64imm .shr rax 32)
  tag   : TagP P (k0 + 5) t p
  pop1  : P p (Trjitt.Emit.X64Encoder.pop64 rax)
  jne   : JccP P (p + 1) .ne (p + 3) (v + 16)
  push2 : P (p + 3) (Trjitt.Emit.X64Encoder.push64 rax)
  zext  : P (p + 4) (Trjitt.Emit.X64Encoder.mov32rr rax rax)
  tail  : TailCode P (p + 6) u v ptrOff lenOff

theorem LRegionCode.imp {P Q : Nat → List Byte → Prop} {k0 p u v t : Nat} {ptrOff lenOff : Int32}
    (hi : ∀ k bs, P k bs → Q k bs) (c : LRegionCode P k0 p u v t ptrOff lenOff) :
    LRegionCode Q k0 p u v t ptrOff lenOff := by
  cases c
  constructor <;> first
    | (apply hi; assumption) | (apply JccP.imp hi; assumption)
    | (apply TagP.imp hi; assumption) | (apply TailCode.imp hi; assumption)

/-- The attempt on `rodata` at the address `ctx.rodata_vaddr`. -/
structure RodataCode (P : Nat → List Byte → Prop) (k0 u v : Nat) : Prop where
  push : P k0 (Trjitt.Emit.X64Encoder.push64 rax)
  ctx0 : P (k0 + 1) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 40)
  base : P (k0 + 6) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 0xA8)
  sub0 : P (k0 + 13) (alu64rr .sub rax r11)
  jb0  : JccP P (k0 + 16) .b (k0 + 18) (v + 10)
  tail : TailCode P (k0 + 18) u v 0x68 0x70

theorem RodataCode.imp {P Q : Nat → List Byte → Prop} {k0 u v : Nat}
    (hi : ∀ k bs, P k bs → Q k bs) (c : RodataCode P k0 u v) : RodataCode Q k0 u v := by
  cases c
  constructor <;> first
    | (apply hi; assumption) | (apply JccP.imp hi; assumption) | (apply TailCode.imp hi; assumption)

/-- The table part of the load helper, at `K`. -/
structure LExtCode (P : Nat → List Byte → Prop) (K : Nat) : Prop where
  push10   : P K (Trjitt.Emit.X64Encoder.push64 r10)
  push12   : P (K + 2) (Trjitt.Emit.X64Encoder.push64 r12)
  push13   : P (K + 4) (Trjitt.Emit.X64Encoder.push64 r13)
  push14   : P (K + 6) (Trjitt.Emit.X64Encoder.push64 r14)
  ctx      : P (K + 8) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp 64)
  count    : P (K + 13) (Trjitt.Emit.X64Encoder.mov64rm r12 r11 0x110)
  test_cnt : P (K + 20) (Trjitt.Emit.X64Encoder.test64rr r12 r12)
  je_cnt   : JccP P (K + 23) .e (K + 29) (K + 178)
  ptr      : P (K + 29) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 0x108)
  test_ptr : P (K + 36) (Trjitt.Emit.X64Encoder.test64rr r11 r11)
  je_ptr   : JccP P (K + 39) .e (K + 45) (K + 178)
  zero_lo  : P (K + 45) (alu32rr .xor r13 r13)
  loop     : LoopCode P (K + 48) (K + 57) (K + 103)
  test_lo  : P (K + 103) (Trjitt.Emit.X64Encoder.test64rr r13 r13)
  je_lo    : JccP P (K + 106) .e (K + 112) (K + 178)
  dec      : P (K + 112) (alu64ri32 .sub r13 1)
  shl_ix   : P (K + 116) (Trjitt.Emit.X64Encoder.shift64imm .shl r13 5)
  add_ix   : P (K + 120) (alu64rr .add r11 r13)
  mov_off  : P (K + 123) (Trjitt.Emit.X64Encoder.mov64rr r12 rax)
  load_vm  : P (K + 126) (Trjitt.Emit.X64Encoder.mov64rm r13 r11 0)
  sub_off  : P (K + 129) (alu64rr .sub r12 r13)
  jb_low   : JccP P (K + 132) .b (K + 138) (K + 178)
  load_ln  : P (K + 138) (Trjitt.Emit.X64Encoder.mov64rm r13 r11 8)
  sub_ln   : P (K + 142) (alu64rr .sub r13 rcx)
  jb_ln    : JccP P (K + 145) .b (K + 151) (K + 178)
  cmp_off  : P (K + 151) (alu64rr .cmp r12 r13)
  ja_off   : JccP P (K + 154) .a (K + 160) (K + 178)
  load_hp  : P (K + 160) (Trjitt.Emit.X64Encoder.mov64rm rax r11 16)
  add_hp   : P (K + 164) (alu64rr .add rax r12)
  hpop14   : P (K + 167) (Trjitt.Emit.X64Encoder.pop64 r14)
  hpop13   : P (K + 169) (Trjitt.Emit.X64Encoder.pop64 r13)
  hpop12   : P (K + 171) (Trjitt.Emit.X64Encoder.pop64 r12)
  hpop10   : P (K + 173) (Trjitt.Emit.X64Encoder.pop64 r10)
  hpop11   : P (K + 175) (Trjitt.Emit.X64Encoder.pop64 r11)
  hret     : P (K + 177) Trjitt.Emit.X64Encoder.ret
  fpop14   : P (K + 178) (Trjitt.Emit.X64Encoder.pop64 r14)
  fpop13   : P (K + 180) (Trjitt.Emit.X64Encoder.pop64 r13)
  fpop12   : P (K + 182) (Trjitt.Emit.X64Encoder.pop64 r12)
  fpop10   : P (K + 184) (Trjitt.Emit.X64Encoder.pop64 r10)
  fpop11   : P (K + 186) (Trjitt.Emit.X64Encoder.pop64 r11)
  fxor     : P (K + 188) (alu32rr .xor rax rax)
  fret     : P (K + 190) Trjitt.Emit.X64Encoder.ret

theorem LExtCode.imp {P Q : Nat → List Byte → Prop} {K : Nat}
    (hi : ∀ k bs, P k bs → Q k bs) (c : LExtCode P K) : LExtCode Q K := by
  cases c
  constructor <;> first
    | (apply hi; assumption) | (apply JccP.imp hi; assumption) | (apply LoopCode.imp hi; assumption)

/-- Offset of the table part. -/
def loadExtOff (lower : Bool) : Nat := if lower then 276 else 280

/-- The load helper, block by block. -/
structure LoadHelperCode (P : Nat → List Byte → Prop) (lower : Bool) : Prop where
  wrap  : WrapCode P
  stack : LRegionCode P 26 35 53 72 2 0x78 0x80
  input : LRegionCode P 88 97 115 137 4 0x98 0xA0
  heap  : LRegionCode P 153 162 180 202 3 0x88 0x90
  ro0   : lower = true → LRegionCode P 218 226 241 260 0 0x68 0x70
  roV   : lower = false → RodataCode P 218 245 264
  ext   : LExtCode P (loadExtOff lower)

theorem LoadHelperCode.imp {P Q : Nat → List Byte → Prop} {lower : Bool}
    (hi : ∀ k bs, P k bs → Q k bs) (c : LoadHelperCode P lower) : LoadHelperCode Q lower :=
  ⟨c.wrap.imp hi, c.stack.imp hi, c.input.imp hi, c.heap.imp hi, fun h => (c.ro0 h).imp hi,
    fun h => (c.roV h).imp hi, c.ext.imp hi⟩

/-- The wrap guard and the regions both versions share. -/
theorem loadHelperCode_shared {feat : Features} {s : State} {env : HostEnv} {off : Nat}
    {lower : Bool}
    (P : ∀ (k : Nat) (enc : List Byte),
      ((loadHelperBytes lower).drop k).take enc.length = enc.map byteToU8 →
      k + enc.length ≤ (loadHelperBytes lower).length → InsnAt feat s env off k enc) :
    WrapCode (InsnAt feat s env off) ∧
    LRegionCode (InsnAt feat s env off) 26 35 53 72 2 0x78 0x80 ∧
    LRegionCode (InsnAt feat s env off) 88 97 115 137 4 0x98 0xA0 ∧
    LRegionCode (InsnAt feat s env off) 153 162 180 202 3 0x88 0x90 := by
  cases lower <;> exact
    ⟨by constructor <;> exact P _ _ (by decide +kernel) (by decide +kernel),
     { push1 := P _ _ (by decide +kernel) (by decide +kernel)
       shr := P _ _ (by decide +kernel) (by decide +kernel)
       pop1 := P _ _ (by decide +kernel) (by decide +kernel)
       push2 := P _ _ (by decide +kernel) (by decide +kernel)
       zext := P _ _ (by decide +kernel) (by decide +kernel)
       tag := .inl ⟨2, (P _ _ (by decide +kernel) (by decide +kernel)), by decide +kernel, by decide +kernel⟩
       jne := jcc8P 50 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
       tail := by exact
         { ctx1 := P _ _ (by decide +kernel) (by decide +kernel)
           len := P _ _ (by decide +kernel) (by decide +kernel)
           sub := P _ _ (by decide +kernel) (by decide +kernel)
           cmpb := P _ _ (by decide +kernel) (by decide +kernel)
           ctx2 := P _ _ (by decide +kernel) (by decide +kernel)
           ptr := P _ _ (by decide +kernel) (by decide +kernel)
           add := P _ _ (by decide +kernel) (by decide +kernel)
           drop := P _ _ (by decide +kernel) (by decide +kernel)
           pop2 := P _ _ (by decide +kernel) (by decide +kernel)
           ret := P _ _ (by decide +kernel) (by decide +kernel)
           pop3 := P _ _ (by decide +kernel) (by decide +kernel)
           ctx3 := P _ _ (by decide +kernel) (by decide +kernel)
           jb := jcc8P 24 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
           ja := jcc8P 19 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) } },
     { push1 := P _ _ (by decide +kernel) (by decide +kernel)
       shr := P _ _ (by decide +kernel) (by decide +kernel)
       pop1 := P _ _ (by decide +kernel) (by decide +kernel)
       push2 := P _ _ (by decide +kernel) (by decide +kernel)
       zext := P _ _ (by decide +kernel) (by decide +kernel)
       tag := .inl ⟨4, (P _ _ (by decide +kernel) (by decide +kernel)), by decide +kernel, by decide +kernel⟩
       jne := jcc8P 53 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
       tail := by exact
         { ctx1 := P _ _ (by decide +kernel) (by decide +kernel)
           len := P _ _ (by decide +kernel) (by decide +kernel)
           sub := P _ _ (by decide +kernel) (by decide +kernel)
           cmpb := P _ _ (by decide +kernel) (by decide +kernel)
           ctx2 := P _ _ (by decide +kernel) (by decide +kernel)
           ptr := P _ _ (by decide +kernel) (by decide +kernel)
           add := P _ _ (by decide +kernel) (by decide +kernel)
           drop := P _ _ (by decide +kernel) (by decide +kernel)
           pop2 := P _ _ (by decide +kernel) (by decide +kernel)
           ret := P _ _ (by decide +kernel) (by decide +kernel)
           pop3 := P _ _ (by decide +kernel) (by decide +kernel)
           ctx3 := P _ _ (by decide +kernel) (by decide +kernel)
           jb := jcc8P 27 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
           ja := jcc8P 22 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) } },
     { push1 := P _ _ (by decide +kernel) (by decide +kernel)
       shr := P _ _ (by decide +kernel) (by decide +kernel)
       pop1 := P _ _ (by decide +kernel) (by decide +kernel)
       push2 := P _ _ (by decide +kernel) (by decide +kernel)
       zext := P _ _ (by decide +kernel) (by decide +kernel)
       tag := .inl ⟨3, (P _ _ (by decide +kernel) (by decide +kernel)), by decide +kernel, by decide +kernel⟩
       jne := jcc8P 53 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
       tail := by exact
         { ctx1 := P _ _ (by decide +kernel) (by decide +kernel)
           len := P _ _ (by decide +kernel) (by decide +kernel)
           sub := P _ _ (by decide +kernel) (by decide +kernel)
           cmpb := P _ _ (by decide +kernel) (by decide +kernel)
           ctx2 := P _ _ (by decide +kernel) (by decide +kernel)
           ptr := P _ _ (by decide +kernel) (by decide +kernel)
           add := P _ _ (by decide +kernel) (by decide +kernel)
           drop := P _ _ (by decide +kernel) (by decide +kernel)
           pop2 := P _ _ (by decide +kernel) (by decide +kernel)
           ret := P _ _ (by decide +kernel) (by decide +kernel)
           pop3 := P _ _ (by decide +kernel) (by decide +kernel)
           ctx3 := P _ _ (by decide +kernel) (by decide +kernel)
           jb := jcc8P 27 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
           ja := jcc8P 22 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) } }⟩

/-- Every instruction of the load helper is in place where its bytes are loaded. -/
theorem loadHelperCode_of_at {feat : Features} {s : State} {env : HostEnv} {buf : ByteArray}
    {off : Nat} {lower : Bool} (hload : CodeBuf.LoadedX64 feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (h : LoadHelperAt lower buf off) :
    LoadHelperCode (InsnAt feat s env off) lower := by
  have P := insnAt_of_sliceAt hload hlen h
  obtain ⟨h1, h2, h3, h4⟩ := loadHelperCode_shared P
  cases lower
  · refine ⟨h1, h2, h3, h4, fun h => (by cases h), fun _ => ?_, ?_⟩
    · exact
        { push := P _ _ (by decide +kernel) (by decide +kernel)
          ctx0 := P _ _ (by decide +kernel) (by decide +kernel)
          base := P _ _ (by decide +kernel) (by decide +kernel)
          sub0 := P _ _ (by decide +kernel) (by decide +kernel)
          jb0 := jcc8P 38 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          tail := by exact
            { ctx1 := P _ _ (by decide +kernel) (by decide +kernel)
              len := P _ _ (by decide +kernel) (by decide +kernel)
              sub := P _ _ (by decide +kernel) (by decide +kernel)
              cmpb := P _ _ (by decide +kernel) (by decide +kernel)
              ctx2 := P _ _ (by decide +kernel) (by decide +kernel)
              ptr := P _ _ (by decide +kernel) (by decide +kernel)
              add := P _ _ (by decide +kernel) (by decide +kernel)
              drop := P _ _ (by decide +kernel) (by decide +kernel)
              pop2 := P _ _ (by decide +kernel) (by decide +kernel)
              ret := P _ _ (by decide +kernel) (by decide +kernel)
              pop3 := P _ _ (by decide +kernel) (by decide +kernel)
              ctx3 := P _ _ (by decide +kernel) (by decide +kernel)
              jb := jcc8P 24 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              ja := jcc8P 19 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) } }
    · exact
        { push10 := P _ _ (by decide +kernel) (by decide +kernel)
          push12 := P _ _ (by decide +kernel) (by decide +kernel)
          push13 := P _ _ (by decide +kernel) (by decide +kernel)
          push14 := P _ _ (by decide +kernel) (by decide +kernel)
          ctx := P _ _ (by decide +kernel) (by decide +kernel)
          count := P _ _ (by decide +kernel) (by decide +kernel)
          test_cnt := P _ _ (by decide +kernel) (by decide +kernel)
          ptr := P _ _ (by decide +kernel) (by decide +kernel)
          test_ptr := P _ _ (by decide +kernel) (by decide +kernel)
          zero_lo := P _ _ (by decide +kernel) (by decide +kernel)
          test_lo := P _ _ (by decide +kernel) (by decide +kernel)
          dec := P _ _ (by decide +kernel) (by decide +kernel)
          shl_ix := P _ _ (by decide +kernel) (by decide +kernel)
          add_ix := P _ _ (by decide +kernel) (by decide +kernel)
          mov_off := P _ _ (by decide +kernel) (by decide +kernel)
          load_vm := P _ _ (by decide +kernel) (by decide +kernel)
          sub_off := P _ _ (by decide +kernel) (by decide +kernel)
          load_ln := P _ _ (by decide +kernel) (by decide +kernel)
          sub_ln := P _ _ (by decide +kernel) (by decide +kernel)
          cmp_off := P _ _ (by decide +kernel) (by decide +kernel)
          load_hp := P _ _ (by decide +kernel) (by decide +kernel)
          add_hp := P _ _ (by decide +kernel) (by decide +kernel)
          hpop14 := P _ _ (by decide +kernel) (by decide +kernel)
          hpop13 := P _ _ (by decide +kernel) (by decide +kernel)
          hpop12 := P _ _ (by decide +kernel) (by decide +kernel)
          hpop10 := P _ _ (by decide +kernel) (by decide +kernel)
          hpop11 := P _ _ (by decide +kernel) (by decide +kernel)
          hret := P _ _ (by decide +kernel) (by decide +kernel)
          fpop14 := P _ _ (by decide +kernel) (by decide +kernel)
          fpop13 := P _ _ (by decide +kernel) (by decide +kernel)
          fpop12 := P _ _ (by decide +kernel) (by decide +kernel)
          fpop10 := P _ _ (by decide +kernel) (by decide +kernel)
          fpop11 := P _ _ (by decide +kernel) (by decide +kernel)
          fxor := P _ _ (by decide +kernel) (by decide +kernel)
          fret := P _ _ (by decide +kernel) (by decide +kernel)
          je_cnt := jcc32P 149 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          je_ptr := jcc32P 133 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          je_lo := jcc32P 66 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          jb_low := jcc32P 40 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          jb_ln := jcc32P 27 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          ja_off := jcc32P 18 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          loop := by exact
            { cmp_lh := P _ _ (by decide +kernel) (by decide +kernel)
              mov_mid := P _ _ (by decide +kernel) (by decide +kernel)
              sub_mid := P _ _ (by decide +kernel) (by decide +kernel)
              shr_mid := P _ _ (by decide +kernel) (by decide +kernel)
              add_mid := P _ _ (by decide +kernel) (by decide +kernel)
              mov_ix := P _ _ (by decide +kernel) (by decide +kernel)
              shl_ix := P _ _ (by decide +kernel) (by decide +kernel)
              add_ix := P _ _ (by decide +kernel) (by decide +kernel)
              load_vm := P _ _ (by decide +kernel) (by decide +kernel)
              cmp_vm := P _ _ (by decide +kernel) (by decide +kernel)
              cmovb := P _ _ (by decide +kernel) (by decide +kernel)
              lea_inc := P _ _ (by decide +kernel) (by decide +kernel)
              cmovae := P _ _ (by decide +kernel) (by decide +kernel)
              jae := jcc32P 46 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              jmp := jmp32P (-55) (P _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel) } }
  · refine ⟨h1, h2, h3, h4, fun _ => ?_, fun h => (by cases h), ?_⟩
    · exact
        { push1 := P _ _ (by decide +kernel) (by decide +kernel)
          shr := P _ _ (by decide +kernel) (by decide +kernel)
          pop1 := P _ _ (by decide +kernel) (by decide +kernel)
          push2 := P _ _ (by decide +kernel) (by decide +kernel)
          zext := P _ _ (by decide +kernel) (by decide +kernel)
          tag := .inr ⟨rfl, (P _ _ (by decide +kernel) (by decide +kernel)), rfl⟩
          jne := jcc8P 47 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          tail := by exact
            { ctx1 := P _ _ (by decide +kernel) (by decide +kernel)
              len := P _ _ (by decide +kernel) (by decide +kernel)
              sub := P _ _ (by decide +kernel) (by decide +kernel)
              cmpb := P _ _ (by decide +kernel) (by decide +kernel)
              ctx2 := P _ _ (by decide +kernel) (by decide +kernel)
              ptr := P _ _ (by decide +kernel) (by decide +kernel)
              add := P _ _ (by decide +kernel) (by decide +kernel)
              drop := P _ _ (by decide +kernel) (by decide +kernel)
              pop2 := P _ _ (by decide +kernel) (by decide +kernel)
              ret := P _ _ (by decide +kernel) (by decide +kernel)
              pop3 := P _ _ (by decide +kernel) (by decide +kernel)
              ctx3 := P _ _ (by decide +kernel) (by decide +kernel)
              jb := jcc8P 24 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              ja := jcc8P 19 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) } }
    · exact
        { push10 := P _ _ (by decide +kernel) (by decide +kernel)
          push12 := P _ _ (by decide +kernel) (by decide +kernel)
          push13 := P _ _ (by decide +kernel) (by decide +kernel)
          push14 := P _ _ (by decide +kernel) (by decide +kernel)
          ctx := P _ _ (by decide +kernel) (by decide +kernel)
          count := P _ _ (by decide +kernel) (by decide +kernel)
          test_cnt := P _ _ (by decide +kernel) (by decide +kernel)
          ptr := P _ _ (by decide +kernel) (by decide +kernel)
          test_ptr := P _ _ (by decide +kernel) (by decide +kernel)
          zero_lo := P _ _ (by decide +kernel) (by decide +kernel)
          test_lo := P _ _ (by decide +kernel) (by decide +kernel)
          dec := P _ _ (by decide +kernel) (by decide +kernel)
          shl_ix := P _ _ (by decide +kernel) (by decide +kernel)
          add_ix := P _ _ (by decide +kernel) (by decide +kernel)
          mov_off := P _ _ (by decide +kernel) (by decide +kernel)
          load_vm := P _ _ (by decide +kernel) (by decide +kernel)
          sub_off := P _ _ (by decide +kernel) (by decide +kernel)
          load_ln := P _ _ (by decide +kernel) (by decide +kernel)
          sub_ln := P _ _ (by decide +kernel) (by decide +kernel)
          cmp_off := P _ _ (by decide +kernel) (by decide +kernel)
          load_hp := P _ _ (by decide +kernel) (by decide +kernel)
          add_hp := P _ _ (by decide +kernel) (by decide +kernel)
          hpop14 := P _ _ (by decide +kernel) (by decide +kernel)
          hpop13 := P _ _ (by decide +kernel) (by decide +kernel)
          hpop12 := P _ _ (by decide +kernel) (by decide +kernel)
          hpop10 := P _ _ (by decide +kernel) (by decide +kernel)
          hpop11 := P _ _ (by decide +kernel) (by decide +kernel)
          hret := P _ _ (by decide +kernel) (by decide +kernel)
          fpop14 := P _ _ (by decide +kernel) (by decide +kernel)
          fpop13 := P _ _ (by decide +kernel) (by decide +kernel)
          fpop12 := P _ _ (by decide +kernel) (by decide +kernel)
          fpop10 := P _ _ (by decide +kernel) (by decide +kernel)
          fpop11 := P _ _ (by decide +kernel) (by decide +kernel)
          fxor := P _ _ (by decide +kernel) (by decide +kernel)
          fret := P _ _ (by decide +kernel) (by decide +kernel)
          je_cnt := jcc32P 149 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          je_ptr := jcc32P 133 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          je_lo := jcc32P 66 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          jb_low := jcc32P 40 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          jb_ln := jcc32P 27 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          ja_off := jcc32P 18 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          loop := by exact
            { cmp_lh := P _ _ (by decide +kernel) (by decide +kernel)
              mov_mid := P _ _ (by decide +kernel) (by decide +kernel)
              sub_mid := P _ _ (by decide +kernel) (by decide +kernel)
              shr_mid := P _ _ (by decide +kernel) (by decide +kernel)
              add_mid := P _ _ (by decide +kernel) (by decide +kernel)
              mov_ix := P _ _ (by decide +kernel) (by decide +kernel)
              shl_ix := P _ _ (by decide +kernel) (by decide +kernel)
              add_ix := P _ _ (by decide +kernel) (by decide +kernel)
              load_vm := P _ _ (by decide +kernel) (by decide +kernel)
              cmp_vm := P _ _ (by decide +kernel) (by decide +kernel)
              cmovb := P _ _ (by decide +kernel) (by decide +kernel)
              lea_inc := P _ _ (by decide +kernel) (by decide +kernel)
              cmovae := P _ _ (by decide +kernel) (by decide +kernel)
              jae := jcc32P 46 (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              jmp := jmp32P (-55) (P _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel) } }

#trjitt_verify_axioms loadHelperCode_of_at

end Trjitt.Backend.X64StoreFault
