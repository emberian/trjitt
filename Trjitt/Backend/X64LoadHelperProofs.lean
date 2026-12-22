import Trjitt.Backend.X64ExtFastProofs
import Trjitt.Backend.X64LoadGuest

/-!
# The load translation helper

`emitX64TranslateHelper ver cfg false b none` translates a guest load address in `rax` (width in
`rcx`) to a host pointer, or returns `rax = 0`. It has the wrap guard of the store helper, tries
the stack, input and heap regions against their load views, then `rodata` (by region tag when the
version lowers `rodata` to address 0, by subtracting `ctx.rodata_vaddr` otherwise), then searches
the ext-region table without a permission test.

* Section 1: the bytes and their placement (`loadHelper_eq`, `LoadHelperAt`).
* Sections 2 to 4: the paths through one region attempt, the `rodata` block and the table.
* Section 5: `load_helper`, the helper on every load, by what the guest regions hold.
* Section 6: `load_target_translate`, the `translateLoad` label (fast path, then helper), and
  `store_prefix`, the fast path in front of the store helper.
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
  rw [loadHelper_eq ver cfg _ hgap, extFast_eq]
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

/-! ## 2. One region attempt -/

theorem sext_i32_0xA8 : (0xA8 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0xA8 := by
  decide +kernel

/-- Lengths and displacement values of a `TailCode` at `a`, `u`, `v` whose pointer and length
    fields are at context offsets `dp` and `dl`. -/
structure TailParams (a u v : Nat) (ptrOff lenOff : Int32) (dp dl : Nat) : Prop where
  len_k   : a + 5 + (Trjitt.Emit.X64Encoder.mov64rm r11 r11 lenOff).length = u
  ptr_k   : u + 15 + (Trjitt.Emit.X64Encoder.mov64rm r11 r11 ptrOff).length = v
  len_val : lenOff.toBitVec.signExtend 64 = BitVec.ofNat 64 dl
  ptr_val : ptrOff.toBitVec.signExtend 64 = BitVec.ofNat 64 dp
  len_fit : dl + 8 ≤ 0x118
  ptr_fit : dp + 8 ≤ 0x118

/-- A region attempt returned `res`: `rsp` was `stack.base + (o + 8)` with the saved `r11` on
    top. -/
def RegRet (X : Act) (o : Nat) (g : Gprs) (vec : VecRegs) (v11 res : BitVec 64) (s' : State) :
    Prop :=
  ∃ mem' cf' zf',
    Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
      ⟨rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (o + 16)),
        ((g.set rax res).set r11 v11).set rsp (Addr.add X.stack.base (o + 24)),
        mem', vec, cf', zf'⟩ ∧
    MemFrame X.W X.s0.proc.mm.mem mem'

/-- The return slot of a region attempt. -/
structure RetSlot (feat : Features) (X : Act) (o : Nat) : Prop where
  fit   : o + 24 ≤ X.stack.len
  keep  : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add X.stack.base (o + 16)) i)
  canon : Addr.canonical feat.la57
    (rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (o + 16))) = true

section Region

variable {prof : Profile} {X : Act} {s : State} {e : Addr} {ctx : Addr} {o : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool} {a u v : Nat}
  {ptrOff lenOff : Int32} {dp dl : Nat} {v11 : BitVec 64}

/-- The miss landing: the address and the context pointer are back in `rax` and `r11`. -/
theorem tail_land (F : RegionFrame prof.feat X ctx o)
    (C : TailCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) a u v ptrOff lenOff)
    (hsp : g.get rsp = Addr.add X.stack.base (o + 8)) (hr11 : g.get r11 = ctx)
    {x y : BitVec 64}
    (h : Run X s ⟨Addr.add e (v + 10),
      ((g.set rsp (Addr.add X.stack.base o)).set rax x).set r11 y, mem, vec, cf, zf⟩ o
      [g.get rax, v11]) :
    ExecReach prof s (fun s' => ∃ mem' cf' zf',
      Run X s' ⟨Addr.add e (v + 16), g, mem', vec, cf', zf'⟩ (o + 8) [v11]) := by
  have hX := F.act
  have hin := F.slotIn
  kit_norm at h
  refine ExecReach.of_steps (n := 2) ?_
  kstep (Run.pop hX h rax (v + 11) C.pop3) => s1 h1
  refine (Run.load64 h1 r11 rsp 32 (v + 16) X.stack (o + 40) ctx C.ctx3 hX.read (by omega)
    (ea_off (o := o + 8) (d := 32) rfl sext_i32_32) ((h1.kept64 F.slotK).trans F.slot)).mono ?_
  intro s2 h2
  kit_norm at h2
  refine ⟨_, _, _, h2.congr_g ?_⟩
  rw [← hsp, ← hr11]
  kit_gext rfl

/-- The bounds test of an offset `x` against the length field `wl`, and its outcomes: the return
    of `x + wp`, or the instruction after the block with every register as before it. -/
theorem tail_run (P : TailParams a u v ptrOff lenOff dp dl) (F : RegionFrame prof.feat X ctx o)
    (R : RetSlot prof.feat X o)
    (C : TailCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) a u v ptrOff lenOff)
    (hsp : g.get rsp = Addr.add X.stack.base (o + 8)) (hr11 : g.get r11 = ctx)
    {wl wp : BitVec 64} (hwl : rd64 X.s0.proc.mm.mem (Addr.add ctx dl) = wl)
    (hwp : rd64 X.s0.proc.mm.mem (Addr.add ctx dp) = wp) {x y : BitVec 64}
    (h : Run X s ⟨Addr.add e a,
      ((g.set rsp (Addr.add X.stack.base o)).set rax x).set r11 y, mem, vec, cf, zf⟩ o
      [g.get rax, v11]) :
    ExecReach prof s (fun s' =>
      (((g.get rcx).toNat ≤ wl.toNat ∧ x.toNat ≤ (wl - g.get rcx).toNat) ∧
        RegRet X o g vec v11 (x + wp) s') ∨
      (¬ ((g.get rcx).toNat ≤ wl.toNat ∧ x.toNat ≤ (wl - g.get rcx).toNat) ∧
        ∃ mem' cf' zf',
          Run X s' ⟨Addr.add e (v + 16), g, mem', vec, cf', zf'⟩ (o + 8) [v11])) := by
  have hX := F.act
  have hin := F.slotIn
  have hland : Addr.canonical prof.feat.la57 (Addr.add e (v + 10)) = true :=
    C.pop3.canon (by decide +kernel)
  have hpre : ExecSteps prof 3 s (fun s' => Run X s' ⟨Addr.add e (u + 3),
      ((g.set rsp (Addr.add X.stack.base o)).set rax x).set r11 (wl - g.get rcx), mem, vec,
      decide (wl.toNat < (g.get rcx).toNat), wl == g.get rcx⟩ o [g.get rax, v11]) := by
    kit_norm at h
    kstep (Run.load64 h r11 rsp 40 (a + 5) X.stack (o + 40) ctx C.ctx1 hX.read (by omega)
      (ea_off rfl sext_i32_40) ((h.kept64 F.slotK).trans F.slot)) => s1 h1
    kstep (Run.load64 h1 r11 r11 lenOff u ⟨ctx, 0x118⟩ dl wl C.len F.ctxR P.len_fit
      (ea_base rfl P.len_val) ((h1.kept64 (F.ctxK dl 8 P.len_fit)).trans hwl) P.len_k) => s2 h2
    refine (Run.reg h2 (K.sub64rr h2.is r11 rcx (u + 3) (h2.code C.sub)) (by kit_rsp)).mono ?_
    intro s3 h3
    kit_norm_goal
    exact h3
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  intro s3 h3
  by_cases hb : wl.toNat < (g.get rcx).toNat
  · refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_taken h3 C.jb rfl (cc_b_t (decide_eq_true hb)) hland)) ?_
    intro s4 h4
    exact (tail_land F C hsp hr11 h4).mono fun s' h' =>
      Or.inr ⟨fun hc => absurd hc.1 (Nat.not_le_of_lt hb), h'⟩
  have hpre2 : ExecSteps prof 2 s3 (fun s' => Run X s' ⟨Addr.add e (u + 8),
      ((g.set rsp (Addr.add X.stack.base o)).set rax x).set r11 (wl - g.get rcx), mem, vec,
      decide (x.toNat < (wl - g.get rcx).toNat), x == wl - g.get rcx⟩ o [g.get rax, v11]) := by
    kit_norm at h3
    kstep (Run.jcc_fall h3 C.jb rfl (cc_b_f (decide_eq_false hb))) => s4 h4
    refine (Run.reg h4 (K.cmp64rr h4.is rax r11 (u + 8) (h4.code C.cmpb)) rfl).mono ?_
    intro s5 h5
    kit_norm_goal
    exact h5
  refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
  intro s5 h5
  by_cases ha : (wl - g.get rcx).toNat < x.toNat
  · have hcf : decide (x.toNat < (wl - g.get rcx).toNat) = false := decide_eq_false (by omega)
    have hzf : (x == wl - g.get rcx) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      rw [← heq] at ha
      exact Nat.lt_irrefl _ ha
    refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_taken h5 C.ja rfl (cc_a_t hcf hzf) hland)) ?_
    intro s6 h6
    exact (tail_land F C hsp hr11 h6).mono fun s' h' =>
      Or.inr ⟨fun hc => absurd hc.2 (Nat.not_le_of_lt ha), h'⟩
  have hbe : decide (x.toNat < (wl - g.get rcx).toNat) = true ∨ (x == wl - g.get rcx) = true := by
    by_cases hlt : x.toNat < (wl - g.get rcx).toNat
    · exact Or.inl (decide_eq_true hlt)
    · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by omega)))
  refine ExecReach.of_steps (n := 7) ?_
  kit_norm at h5
  kstep (Run.jcc_fall h5 C.ja rfl (cc_a_f hbe)) => s6 h6
  kstep (Run.load64 h6 r11 rsp 40 (u + 15) X.stack (o + 40) ctx C.ctx2 hX.read (by omega)
    (ea_off rfl sext_i32_40) ((h6.kept64 F.slotK).trans F.slot)) => s7 h7
  kstep (Run.load64 h7 r11 r11 ptrOff v ⟨ctx, 0x118⟩ dp wp C.ptr F.ctxR P.ptr_fit
    (ea_base rfl P.ptr_val) ((h7.kept64 (F.ctxK dp 8 P.ptr_fit)).trans hwp) P.ptr_k) => s8 h8
  kreg h8 (K.add64rr h8.is rax r11 (v + 3) (h8.code C.add)) => s9 h9
  kstepx (Run.drop h9 (v + 7) C.drop) => s10 h10
  kstep (Run.pop hX h10 r11 (v + 9) C.pop2) => s11 h11
  refine (Run.ret hX h11 C.ret R.fit R.keep R.canon).mono ?_
  rintro s12 ⟨h12, hf⟩
  kit_norm at h12
  exact Or.inl ⟨⟨by omega, by omega⟩, _, _, _, by kit_norm_goal; exact h12, hf⟩

/-- The tag test of a region attempt. -/
theorem tag_step {k t k' : Nat} {vs : List (BitVec 64)}
    (C : TagP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k t k')
    (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o vs) :
    ExecSteps prof 1 s (fun s' => ∃ cf',
      Run X s' ⟨Addr.add e k', g, mem, vec, cf', g.get rax == BitVec.ofNat 64 t⟩ o vs) := by
  rcases C with ⟨imm, c, hk, hv⟩ | ⟨h0, c, hk⟩
  · refine (Run.reg h (K.cmp64ri h.is rax imm k' (h.code c) hk) rfl).mono ?_
    intro s1 h1
    rw [hv] at h1
    exact ⟨_, h1⟩
  · subst h0
    refine (Run.reg h (K.test64rr h.is rax rax k' (h.code c) hk) rfl).mono ?_
    intro s1 h1
    rw [BitVec.and_self] at h1
    exact ⟨_, h1⟩

/-- One region attempt: the return of `wp` plus the low 32 bits of the address when the tag and
    the bounds match, otherwise the next block with every register as before. -/
theorem lregion_run {k0 p t : Nat} (P : TailParams (p + 6) u v ptrOff lenOff dp dl)
    (F : RegionFrame prof.feat X ctx o) (R : RetSlot prof.feat X o)
    (C : LRegionCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0 p u v t ptrOff lenOff)
    (hr11 : g.get r11 = ctx)
    {wl wp : BitVec 64} (hwl : rd64 X.s0.proc.mm.mem (Addr.add ctx dl) = wl)
    (hwp : rd64 X.s0.proc.mm.mem (Addr.add ctx dp) = wp)
    (hnext : Addr.canonical prof.feat.la57 (Addr.add e (v + 16)) = true)
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (o + 8) [v11]) :
    ExecReach prof s (fun s' =>
      ((g.get rax >>> 32 = BitVec.ofNat 64 t ∧ (g.get rcx).toNat ≤ wl.toNat ∧
          (((g.get rax).setWidth 32).setWidth 64).toNat ≤ (wl - g.get rcx).toNat) ∧
        RegRet X o g vec v11 (((g.get rax).setWidth 32).setWidth 64 + wp) s') ∨
      (¬ (g.get rax >>> 32 = BitVec.ofNat 64 t ∧ (g.get rcx).toNat ≤ wl.toNat ∧
          (((g.get rax).setWidth 32).setWidth 64).toNat ≤ (wl - g.get rcx).toNat) ∧
        ∃ mem' cf' zf',
          Run X s' ⟨Addr.add e (v + 16), g, mem', vec, cf', zf'⟩ (o + 8) [v11])) := by
  have hX := F.act
  have hsp := h.sp
  dsimp only at hsp
  have hpre : ExecSteps prof 4 s (fun s' => ∃ mem' cf', Run X s' ⟨Addr.add e (p + 1), g,
      mem', vec, cf', g.get rax >>> 32 == BitVec.ofNat 64 t⟩ (o + 8) [v11]) := by
    kstep (Run.push hX h rax (k0 + 1) C.push1 F.pushW) => s1 h1
    kregx h1 (K.shift64imm h1.is .shr rax 32 (k0 + 5) (h1.code C.shr)) => s2 h2
    refine ExecSteps.step (tag_step C.tag h2) ?_
    rintro s3 ⟨cf3, h3⟩
    kit_norm at h3
    rw [evalShr32] at h3
    refine (Run.pop hX h3 rax (p + 1) C.pop1).mono ?_
    intro s4 h4
    kit_norm at h4
    exact ⟨_, _, by kit_norm_goal; exact h4.congr_g (by kit_gext hsp)⟩
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  rintro s4 ⟨m4, cf4, h4⟩
  by_cases htag : g.get rax >>> 32 = BitVec.ofNat 64 t
  · have hpre2 : ExecSteps prof 3 s4 (fun s' => ∃ mem' cf' zf', Run X s' ⟨Addr.add e (p + 6),
        ((g.set rsp (Addr.add X.stack.base o)).set rax (((g.get rax).setWidth 32).setWidth 64)).set
          r11 (g.get r11), mem', vec, cf', zf'⟩ o [g.get rax, v11]) := by
      kstep (Run.jcc_fall h4 C.jne rfl (cc_ne_f (beq_iff_eq.mpr htag))) => s5 h5
      kstep (Run.push hX h5 rax (p + 4) C.push2 F.pushW) => s6 h6
      refine (Run.reg h6 (K.mov32rr h6.is rax rax (p + 6) (h6.code C.zext)) (by kit_rsp)).mono ?_
      intro s7 h7
      kit_norm at h7
      exact ⟨_, _, _, by kit_norm_goal; exact h7⟩
    refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
    rintro s7 ⟨m7, cf7, zf7, h7⟩
    refine (tail_run P F R C.tail hsp hr11 hwl hwp h7).mono ?_
    rintro s' (⟨hb, hr⟩ | ⟨hb, hr⟩)
    · exact Or.inl ⟨⟨htag, hb⟩, hr⟩
    · exact Or.inr ⟨fun hc => hb hc.2, hr⟩
  · refine (ExecReach.of_steps
      (Run.jcc_taken h4 C.jne rfl (cc_ne_t (beq_eq_false_iff_ne.mpr htag)) hnext)).mono ?_
    intro s5 h5
    exact Or.inr ⟨fun hc => htag hc.1, _, _, _, h5⟩

/-- The attempt on `rodata` at `ctx.rodata_vaddr = rv`. -/
theorem rodata_run {k0 : Nat} (P : TailParams (k0 + 18) u v 0x68 0x70 0x68 0x70)
    (F : RegionFrame prof.feat X ctx o) (R : RetSlot prof.feat X o)
    (C : RodataCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0 u v)
    (hr11 : g.get r11 = ctx)
    {rv wl wp : BitVec 64} (hrv : rd64 X.s0.proc.mm.mem (Addr.add ctx 0xA8) = rv)
    (hwl : rd64 X.s0.proc.mm.mem (Addr.add ctx 0x70) = wl)
    (hwp : rd64 X.s0.proc.mm.mem (Addr.add ctx 0x68) = wp)
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (o + 8) [v11]) :
    ExecReach prof s (fun s' =>
      ((rv.toNat ≤ (g.get rax).toNat ∧ (g.get rcx).toNat ≤ wl.toNat ∧
          (g.get rax - rv).toNat ≤ (wl - g.get rcx).toNat) ∧
        RegRet X o g vec v11 (g.get rax - rv + wp) s') ∨
      (¬ (rv.toNat ≤ (g.get rax).toNat ∧ (g.get rcx).toNat ≤ wl.toNat ∧
          (g.get rax - rv).toNat ≤ (wl - g.get rcx).toNat) ∧
        ∃ mem' cf' zf',
          Run X s' ⟨Addr.add e (v + 16), g, mem', vec, cf', zf'⟩ (o + 8) [v11])) := by
  have hX := F.act
  have hin := F.slotIn
  have hsp := h.sp
  dsimp only at hsp
  have hpre : ExecSteps prof 4 s (fun s' => ∃ mem' zf', Run X s' ⟨Addr.add e (k0 + 16),
      ((g.set rsp (Addr.add X.stack.base o)).set rax (g.get rax - rv)).set r11 rv, mem', vec,
      decide ((g.get rax).toNat < rv.toNat), zf'⟩ o [g.get rax, v11]) := by
    kstep (Run.push hX h rax (k0 + 1) C.push F.pushW) => s1 h1
    kstep (Run.load64 h1 r11 rsp 40 (k0 + 6) X.stack (o + 40) ctx C.ctx0 hX.read (by omega)
      (ea_off rfl sext_i32_40) ((h1.kept64 F.slotK).trans F.slot)) => s2 h2
    kstep (Run.load64 h2 r11 r11 0xA8 (k0 + 13) ⟨ctx, 0x118⟩ 0xA8 rv C.base F.ctxR
      (show 0xA8 + 8 ≤ 0x118 by decide) (ea_base rfl sext_i32_0xA8)
      ((h2.kept64 (F.ctxK 0xA8 8 (by decide))).trans hrv)) => s3 h3
    refine (Run.reg h3 (K.sub64rr h3.is rax r11 (k0 + 16) (h3.code C.sub0)) (by kit_rsp)).mono ?_
    intro s4 h4
    kit_norm at h4
    exact ⟨_, _, by kit_norm_goal; exact h4⟩
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  rintro s4 ⟨m4, zf4, h4⟩
  by_cases hb : (g.get rax).toNat < rv.toNat
  · refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_taken h4 C.jb0 rfl (cc_b_t (decide_eq_true hb))
        (C.tail.pop3.canon (by decide +kernel)))) ?_
    intro s5 h5
    exact (tail_land F C.tail hsp hr11 h5).mono fun s' h' =>
      Or.inr ⟨fun hc => absurd hc.1 (Nat.not_le_of_lt hb), h'⟩
  · refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_fall h4 C.jb0 rfl (cc_b_f (decide_eq_false hb)))) ?_
    intro s5 h5
    refine (tail_run P F R C.tail hsp hr11 hwl hwp h5).mono ?_
    rintro s' (⟨hb', hr⟩ | ⟨hb', hr⟩)
    · exact Or.inl ⟨⟨by omega, hb'⟩, hr⟩
    · exact Or.inr ⟨fun hc => hb' hc.2, hr⟩

end Region

#trjitt_verify_axioms lregion_run
#trjitt_verify_axioms rodata_run

/-! ## 3. The table -/

section Ext

variable {prof : Profile} {X : Act} {s : State} {e : Addr} {ctx : Addr} {lo n : Nat} {tab : Addr}
  {ext : Nat → ExtEntry} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
  {k0 : Nat}

theorem ExtFrame.table (F : ExtFrame prof.feat X ctx lo n tab ext) :
    TabFrame prof.feat X n tab ext :=
  ⟨F.tabCanon, F.tabR, F.tabK, F.entries⟩

/-- The fail return. -/
theorem lext_fail (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : LExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    {r10v r11v r12v r13v r14v v11 : BitVec 64}
    (h : Run X s ⟨Addr.add e (k0 + 178),
      searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v r13v r14v, mem, vec, cf, zf⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, v11]) :
    ExecReach prof s (ExtExit X lo g vec v11 0) := by
  have hX := F.act
  have hin := F.slotIn
  dsimp only [searchRegs] at h
  refine ExecReach.of_steps (n := 7) ?_
  kstep (Run.pop hX h r14 (k0 + 180) C.fpop14) => s1 h1
  kstep (Run.pop hX h1 r13 (k0 + 182) C.fpop13) => s2 h2
  kstep (Run.pop hX h2 r12 (k0 + 184) C.fpop12) => s3 h3
  kstep (Run.pop hX h3 r10 (k0 + 186) C.fpop10) => s4 h4
  kstep (Run.pop hX h4 r11 (k0 + 188) C.fpop11) => s5 h5
  kreg h5 (K.xor32rr h5.is rax rax (k0 + 190) (h5.code C.fxor)) => s6 h6
  rw [xor_self_zext] at h6
  refine (Run.ret hX h6 C.fret (by omega) F.retK F.retCanon).mono ?_
  rintro s7 ⟨h7, hf⟩
  kit_norm at h7
  exact ⟨_, _, _, by kit_norm_goal; exact h7, hf⟩

/-- The hit return: `r11` points at entry `i` and `r12` is the offset in it. -/
theorem lext_hit (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : LExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    {r10v r12v r13v r14v v11 : BitVec 64} {i : Nat} (hi : i < n)
    (h : Run X s ⟨Addr.add e (k0 + 160),
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i)) r12v r13v r14v,
      mem, vec, cf, zf⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11]) :
    ExecReach prof s (ExtExit X lo g vec v11 ((ext i).hostPtr + r12v)) := by
  have hX := F.act
  have hin := F.slotIn
  dsimp only [searchRegs] at h
  refine ExecReach.of_steps (n := 8) ?_
  kstep (Run.load64 h rax r11 16 (k0 + 164) ⟨tab, 32 * n⟩ (32 * i + 16) (ext i).hostPtr C.load_hp
    F.tabR (show 32 * i + 16 + 8 ≤ 32 * n by omega)
    (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_16) (F.table.load_ptr h hi)) => s1 h1
  kreg h1 (K.add64rr h1.is rax r12 (k0 + 167) (h1.code C.add_hp)) => s2 h2
  kstep (Run.pop hX h2 r14 (k0 + 169) C.hpop14) => s3 h3
  kstep (Run.pop hX h3 r13 (k0 + 171) C.hpop13) => s4 h4
  kstep (Run.pop hX h4 r12 (k0 + 173) C.hpop12) => s5 h5
  kstep (Run.pop hX h5 r10 (k0 + 175) C.hpop10) => s6 h6
  kstep (Run.pop hX h6 r11 (k0 + 177) C.hpop11) => s7 h7
  refine (Run.ret hX h7 C.hret (by omega) F.retK F.retCanon).mono ?_
  rintro s8 ⟨h8, hf⟩
  kit_norm at h8
  exact ⟨_, _, _, by kit_norm_goal; exact h8, hf⟩

/-- Entering the table part: with no entries the helper fails, otherwise control is at the head
    of the search with `lo = 0` and `hi = n`. -/
theorem lext_enter (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : LExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0) {v11 : BitVec 64}
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (lo + 32) [v11]) :
    ExecReach prof s (fun s' =>
      (n = 0 ∧ ExtExit X lo g vec v11 0 s') ∨
      (n ≠ 0 ∧ ∃ r14v mem' cf' zf',
        Run X s' ⟨Addr.add e (k0 + 48),
          searchRegs g (Addr.add X.stack.base lo) (g.get r10) tab (BitVec.ofNat 64 n)
            (BitVec.ofNat 64 0) r14v,
          mem', vec, cf', zf'⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, v11])) := by
  have hX := F.act
  have hin := F.slotIn
  have hn := table_bound F.tabCanon
  have hpre : ExecSteps prof 7 s (fun s' => ∃ mem', Run X s' ⟨Addr.add e (k0 + 23),
      searchRegs g (Addr.add X.stack.base lo) (g.get r10) ctx (BitVec.ofNat 64 n) (g.get r13)
        (g.get r14),
      mem', vec, false, BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
    kstep (Run.push hX h r10 (k0 + 2) C.push10 (F.pushW (lo + 24) (by omega) (by omega))) => s1 h1
    kstep (Run.push hX h1 r12 (k0 + 4) C.push12 (F.pushW (lo + 16) (by omega) (by omega))) => s2 h2
    kstep (Run.push hX h2 r13 (k0 + 6) C.push13 (F.pushW (lo + 8) (by omega) (by omega))) => s3 h3
    kstep (Run.push hX h3 r14 (k0 + 8) C.push14 (F.pushW lo (by omega) (by omega))) => s4 h4
    kstep (Run.load64 h4 r11 rsp 64 (k0 + 13) X.stack (lo + 64) ctx C.ctx hX.read (by omega)
      (ea_off rfl sext_i32_64) ((h4.kept64 F.slotK).trans F.slot)) => s5 h5
    kstep (Run.load64 h5 r12 r11 0x110 (k0 + 20) ⟨ctx, 0x118⟩ 0x110 (BitVec.ofNat 64 n) C.count
      F.ctxR (show 0x110 + 8 ≤ 0x118 by decide) (ea_base rfl sext_i32_0x110)
      ((h5.kept64 (F.ctxK 0x110 8 (by decide))).trans F.count)) => s6 h6
    refine (Run.reg h6 (K.test64rr h6.is r12 r12 (k0 + 23) (h6.code C.test_cnt)) rfl).mono ?_
    intro s7 h7
    exact ⟨_, by dsimp only [searchRegs]; kit_norm_goal; exact h7⟩
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  rintro s7 ⟨m7, h7⟩
  by_cases hn0 : n = 0
  · have hz : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0) = true := by subst hn0; rfl
    refine ExecReach.trans (ExecReach.of_steps (Run.jcc_taken h7 C.je_cnt rfl (cc_e_t hz)
      (C.fpop14.canon (by decide +kernel)))) ?_
    intro s8 h8
    exact (lext_fail F C h8).mono fun s' hs => Or.inl ⟨hn0, hs⟩
  · have hz := ofNat_and_self_ne hn0 (by omega)
    have htz := and_self_ne (F.tab_ne hn0)
    dsimp only [searchRegs] at h7
    refine ExecReach.of_steps (n := 5) ?_
    kstep (Run.jcc_fall h7 C.je_cnt rfl (cc_e_f hz)) => s8 h8
    kstep (Run.load64 h8 r11 r11 0x108 (k0 + 36) ⟨ctx, 0x118⟩ 0x108 tab C.ptr F.ctxR
      (show 0x108 + 8 ≤ 0x118 by decide) (ea_base rfl sext_i32_0x108)
      ((h8.kept64 (F.ctxK 0x108 8 (by decide))).trans F.ptr)) => s9 h9
    kreg h9 (K.test64rr h9.is r11 r11 (k0 + 39) (h9.code C.test_ptr)) => s10 h10
    kstep (Run.jcc_fall h10 C.je_ptr rfl (cc_e_f htz)) => s11 h11
    refine (Run.reg h11 (K.xor32rr h11.is r13 r13 (k0 + 48) (h11.code C.zero_lo))
      (by kit_rsp)).mono ?_
    intro s12 h12
    kit_norm at h12
    rw [xor_self_zext] at h12
    exact Or.inr ⟨hn0, _, _, _, _, by dsimp only [searchRegs]; kit_norm_goal; exact h12⟩

/-- The table part of the load helper: the host address in the entry that holds the access, or
    `0` when no entry does. -/
theorem lext_run (F : ExtFrame prof.feat X ctx lo n tab ext)
    (C : LExtCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k0)
    (hmono : ∀ i j, i ≤ j → j < n → (ext i).vmAddr.toNat ≤ (ext j).vmAddr.toNat) {v11 : BitVec 64}
    (h : Run X s ⟨Addr.add e k0, g, mem, vec, cf, zf⟩ (lo + 32) [v11]) :
    ExecReach prof s (fun s' =>
      (∃ i, i < n ∧ InEntry g (ext i) ∧
        ExtExit X lo g vec v11 ((ext i).hostPtr + (g.get rax - (ext i).vmAddr)) s') ∨
      ((∀ i, i < n → (∀ j, i < j → j < n → (g.get rax).toNat < (ext j).vmAddr.toNat) →
          ¬ InEntry g (ext i)) ∧ ExtExit X lo g vec v11 0 s')) := by
  have hn := table_bound F.tabCanon
  have hfail : Addr.canonical prof.feat.la57 (Addr.add e (k0 + 178)) = true :=
    C.fpop14.canon (by decide +kernel)
  refine ExecReach.trans (lext_enter F C h) ?_
  rintro s1 (⟨hn0, hx⟩ | ⟨hn0, r14v, m1, cf1, zf1, h1⟩)
  · exact ExecReach.refl (Or.inr ⟨fun i hi => absurd hi (by omega), hx⟩)
  refine ExecReach.trans (table_loop F.table C.loop (C.test_lo.canon (by decide +kernel)) hmono
    n 0 n (by omega) (Nat.zero_le _) (Nat.le_refl _) (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun j hj hjn => absurd hjn (by omega)) s1 _ _ m1 _ _ h1) ?_
  rintro s2 ⟨c, r10v, r12v, r14v', cf2, zf2, hcn, hbelow, habove, h2⟩
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst hc0
    dsimp only [searchRegs] at h2
    refine ExecReach.trans (ExecReach.of_steps
      (Run.reg h2 (K.test64rr h2.is r13 r13 (k0 + 106) (h2.code C.test_lo)) rfl)) ?_
    intro s3 h3
    refine ExecReach.trans (ExecReach.of_steps (Run.jcc_taken h3 C.je_lo rfl
      (cc_e_t (show (BitVec.ofNat 64 0 &&& BitVec.ofNat 64 0 == 0) = true from rfl)) hfail)) ?_
    intro s4 h4
    refine (lext_fail F C h4).mono fun s' hs => Or.inr ⟨fun i hi _ hin => ?_, hs⟩
    have := habove i (Nat.zero_le _) hi
    have := hin.1
    omega
  obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := ⟨c - 1, by omega⟩
  have hi : i < n := by omega
  have hle : (ext i).vmAddr.toNat ≤ (g.get rax).toNat := hbelow i (Nat.lt_succ_self i)
  have huniq : ¬ InEntry g (ext i) → ∀ j, j < n →
      (∀ q, j < q → q < n → (g.get rax).toNat < (ext q).vmAddr.toNat) → ¬ InEntry g (ext j) := by
    intro hno j hj hlast hin
    rcases Nat.lt_trichotomy j i with hlt | heq | hgt
    · have := hlast i hlt hi; omega
    · subst heq; exact hno hin
    · have := habove j (by omega) hj
      have := hin.1
      omega
  have hz := ofNat_and_self_ne (x := i + 1) (by omega) (by omega)
  have hpre : ExecSteps prof 11 s2 (fun s' => Run X s' ⟨Addr.add e (k0 + 145),
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i))
        (g.get rax - (ext i).vmAddr) ((ext i).len - g.get rcx) r14v', m1, vec,
      decide ((ext i).len.toNat < (g.get rcx).toNat), (ext i).len == g.get rcx⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
    dsimp only [searchRegs] at h2
    kit_norm at hle
    kreg h2 (K.test64rr h2.is r13 r13 (k0 + 106) (h2.code C.test_lo)) => s3 h3
    kstep (Run.jcc_fall h3 C.je_lo rfl (cc_e_f hz)) => s4 h4
    kreg h4 (K.sub64ri h4.is r13 1 (k0 + 116) (h4.code C.dec)) => s5 h5
    rw [sext_i32_1, ofNat_sub_ofNat (by omega) (by omega), show i + 1 - 1 = i by omega] at h5
    kregx h5 (K.shift64imm h5.is .shl r13 5 (k0 + 120) (h5.code C.shl_ix)) => s6 h6
    rw [evalShl5, ofNat_shl5] at h6
    kreg h6 (K.add64rr h6.is r11 r13 (k0 + 123) (h6.code C.add_ix)) => s7 h7
    kreg h7 (K.mov64rr h7.is r12 rax (k0 + 126) (h7.code C.mov_off)) => s8 h8
    kstep (Run.load64 h8 r13 r11 0 (k0 + 129) ⟨tab, 32 * n⟩ (32 * i) (ext i).vmAddr C.load_vm F.tabR
      (show 32 * i + 8 ≤ 32 * n by omega) (ea_tab' tab _) (F.table.load_vm h8 hi)) => s9 h9
    kreg h9 (K.sub64rr h9.is r12 r13 (k0 + 132) (h9.code C.sub_off)) => s10 h10
    kstep (Run.jcc_fall h10 C.jb_low rfl (cc_b_f (decide_eq_false (by omega)))) => s11 h11
    kstep (Run.load64 h11 r13 r11 8 (k0 + 142) ⟨tab, 32 * n⟩ (32 * i + 8) (ext i).len C.load_ln
      F.tabR (show 32 * i + 8 + 8 ≤ 32 * n by omega) (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_8)
      (F.table.load_len h11 hi)) => s12 h12
    refine (Run.reg h12 (K.sub64rr h12.is r13 rcx (k0 + 145) (h12.code C.sub_ln))
      (by kit_rsp)).mono ?_
    intro s13 h13
    dsimp only [searchRegs]
    kit_norm_goal
    exact h13
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  intro s3 h3
  by_cases hb : (ext i).len.toNat < (g.get rcx).toNat
  · refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_taken h3 C.jb_ln rfl (cc_b_t (decide_eq_true hb)) hfail)) ?_
    intro s4 h4
    exact (lext_fail F C h4).mono fun s' hs =>
      Or.inr ⟨huniq (fun hin => absurd hin.2.1 (Nat.not_le_of_lt hb)), hs⟩
  have hpre2 : ExecSteps prof 2 s3 (fun s' => Run X s' ⟨Addr.add e (k0 + 154),
      searchRegs g (Addr.add X.stack.base lo) r10v (Addr.add tab (32 * i))
        (g.get rax - (ext i).vmAddr) ((ext i).len - g.get rcx) r14v', m1, vec,
      decide ((g.get rax - (ext i).vmAddr).toNat < ((ext i).len - g.get rcx).toNat),
      g.get rax - (ext i).vmAddr == (ext i).len - g.get rcx⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, v11]) := by
    dsimp only [searchRegs] at h3
    kstep (Run.jcc_fall h3 C.jb_ln rfl (cc_b_f (decide_eq_false hb))) => s4 h4
    exact (Run.reg h4 (K.cmp64rr h4.is r12 r13 (k0 + 154) (h4.code C.cmp_off)) rfl).mono
      fun s5 h5 => h5
  refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
  intro s5 h5
  by_cases ha : ((ext i).len - g.get rcx).toNat < (g.get rax - (ext i).vmAddr).toNat
  · have hcf : decide ((g.get rax - (ext i).vmAddr).toNat <
        ((ext i).len - g.get rcx).toNat) = false := decide_eq_false (by omega)
    have hzf : (g.get rax - (ext i).vmAddr == (ext i).len - g.get rcx) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      rw [heq] at ha
      exact Nat.lt_irrefl _ ha
    refine ExecReach.trans (ExecReach.of_steps
      (Run.jcc_taken h5 C.ja_off rfl (cc_a_t hcf hzf) hfail)) ?_
    intro s6 h6
    exact (lext_fail F C h6).mono fun s' hs =>
      Or.inr ⟨huniq (fun hin => absurd hin.2.2 (Nat.not_le_of_lt ha)), hs⟩
  · have hbe : decide ((g.get rax - (ext i).vmAddr).toNat <
        ((ext i).len - g.get rcx).toNat) = true ∨
        (g.get rax - (ext i).vmAddr == (ext i).len - g.get rcx) = true := by
      by_cases hlt : (g.get rax - (ext i).vmAddr).toNat < ((ext i).len - g.get rcx).toNat
      · exact Or.inl (decide_eq_true hlt)
      · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by omega)))
    refine ExecReach.trans (ExecReach.of_steps (Run.jcc_fall h5 C.ja_off rfl (cc_a_f hbe))) ?_
    intro s6 h6
    exact (lext_hit F C hi h6).mono fun s' hs =>
      Or.inl ⟨i, hi, ⟨hle, by omega, by omega⟩, hs⟩

end Ext

#trjitt_verify_axioms lext_run

/-! ## 4. The surroundings of a load -/

/-- The tag and bounds test of a region attempt, in arithmetic. -/
theorem tag_bounds_iff {va : BitVec 64} {t width size : Nat} (hsz : size ≤ 2 ^ 32)
    (hw : width < 2 ^ 32) (ht : t < 2 ^ 32) :
    (va >>> 32 = BitVec.ofNat 64 t ∧
      (BitVec.ofNat 64 width).toNat ≤ (BitVec.ofNat 64 size).toNat ∧
      ((va.setWidth 32).setWidth 64).toNat ≤
        (BitVec.ofNat 64 size - BitVec.ofNat 64 width).toNat) ↔
    va.toNat / 2 ^ 32 = t ∧ va.toNat % 2 ^ 32 + width ≤ size := by
  have hva := va.isLt
  have htag : va >>> 32 = BitVec.ofNat 64 t ↔ va.toNat / 2 ^ 32 = t := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at this
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      omega
  rw [htag, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth]
  omega

theorem low32_eq (va : BitVec 64) :
    (va.setWidth 32).setWidth 64 = BitVec.ofNat 64 (va.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

open X64StoreFaultGuest (Within) in
/-- What the load helper's result is, by where the access lies. -/
def LoadOut (L : HostLayout) (m : GuestMem) (addr : UInt64) (width : Nat) (res : BitVec 64) :
    Prop :=
  (∃ rid, Within (getRegion m rid) addr width ∧
    res = L.flatPtr rid + BitVec.ofNat 64 (addr.toNat - (getRegion m rid).vaddr.toNat)) ∨
  (∃ i, i < m.extRegions.size ∧ (L.ext i).vmAddr.toNat ≤ addr.toNat ∧
    addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat ∧
    res = (L.ext i).hostPtr + (addr.toBitVec - (L.ext i).vmAddr)) ∨
  (res = 0 ∧ (∀ rid, ¬ Within (getRegion m rid) addr width) ∧
    ∀ i, i < m.extRegions.size → ¬ ((L.ext i).vmAddr.toNat ≤ addr.toNat ∧
      addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat))

section Guest

variable {ver : Version} {feat : Features} {cfg : AgaveConfig} {env : HostEnv} {L : HostLayout}
  {m : GuestMem} {s : State} {addr : UInt64} {width : Nat}

/-- The native test of a flat region with a tag, against its load view. -/
theorem flat_load_iff (hm : GuestMapped ver feat env L m s) {rid : MemRegionId}
    (hrid : rid ≠ .rodata) (hw1 : 1 ≤ width) (hw2 : width < 2 ^ 32) :
    (addr.toBitVec >>> 32 = BitVec.ofNat 64 (X64StoreFaultGuest.flatTag rid) ∧
      (BitVec.ofNat 64 width).toNat ≤
        (BitVec.ofNat 64 (getRegion m rid).data.size).toNat ∧
      ((addr.toBitVec.setWidth 32).setWidth 64).toNat ≤
        (BitVec.ofNat 64 (getRegion m rid).data.size - BitVec.ofNat 64 width).toNat) ↔
    X64StoreFaultGuest.Within (getRegion m rid) addr width := by
  rw [X64StoreFaultGuest.flat_within_iff hm hrid hw1,
    tag_bounds_iff (hm.flat_size rid hrid) hw2 (by cases rid <;> decide)]
  exact Iff.rfl

/-- The result of a tag hit is the host address of the access. -/
theorem flat_load_res (hm : GuestMapped ver feat env L m s) {rid : MemRegionId}
    (hrid : rid ≠ .rodata) (hw1 : 1 ≤ width)
    (hin : X64StoreFaultGuest.Within (getRegion m rid) addr width) :
    (addr.toBitVec.setWidth 32).setWidth 64 + L.flatPtr rid =
      L.flatPtr rid + BitVec.ofNat 64 (addr.toNat - (getRegion m rid).vaddr.toNat) := by
  rw [X64StoreFaultGuest.flat_within_off hm hrid hw1 hin, low32_eq, BitVec.add_comm]
  rfl

theorem loadTranslated_flat (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {rid : MemRegionId} {w : MemWidth}
    (hin : X64StoreFaultGuest.Within (getRegion m rid) addr w.bytes.toNat) :
    LoadTranslated ver feat cfg env L m w addr
      (L.flatPtr rid + BitVec.ofNat 64 (addr.toNat - (getRegion m rid).vaddr.toNat)) s := by
  have hg := X64StoreFaultGuest.load_flat hm hcfg hin
  have hb := hin.2
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  refine ⟨hm, fun h => (by rw [hg] at h; cases h), fun v h => ?_⟩
  rw [hg] at h
  obtain rfl := Option.some.inj h
  refine ⟨span_add_ne_zero (hm.owned_canon _ (.flat rid))
      (hm.owned_nonnull _ (.flat rid) (by show (getRegion m rid).data.size ≠ 0; omega))
      (by show _ ≤ (getRegion m rid).data.size; omega),
    subspan_perm (hm.owned_read _ (.flat rid)) hb, ?_⟩
  refine zellicX86_ofBytesLE_eq_readRegionBytes _ w _ _ (by simp [readBytes, byteAddrs]) ?_
  intro k hk
  simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
  have := hm.flat_sync rid (addr.toNat - (getRegion m rid).vaddr.toNat + k) (by omega)
  rw [← addr_add_add] at this
  exact this

/-- With no growable entry the guest region is as long as its host entry. -/
theorem fixed_len (hm : GuestMapped ver feat env L m s) (hfix : L.Fixed m) {i : Nat}
    (hi : i < m.extRegions.size) : (L.ext i).len.toNat = (m.extRegions[i]!).data.size :=
  (hm.ext_rel i hi).len_eq (hfix i hi)

theorem loadTranslated_ext (hm : GuestMapped ver feat env L m s)
    (hcfg : cfg.enableStackFrameGaps = false) {i : Nat}
    (hi : i < m.extRegions.size) {w : MemWidth} (hle : (L.ext i).vmAddr.toNat ≤ addr.toNat)
    (hb : addr.toNat - (L.ext i).vmAddr.toNat + w.bytes.toNat ≤ (L.ext i).len.toNat) :
    LoadTranslated ver feat cfg env L m w addr
      ((L.ext i).hostPtr + (addr.toBitVec - (L.ext i).vmAddr)) s := by
  have hvm := ext_vm hm hi
  have hlen := (hm.ext_rel i hi).len_le
  have hin : X64StoreFaultGuest.Within (m.extRegions[i]!) addr w.bytes.toNat :=
    ⟨by omega, by omega⟩
  have hg := X64StoreFaultGuest.load_ext hm hcfg hi hin
  have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
  rw [toBitVec_sub_eq hle]
  refine ⟨hm, fun h => (by rw [hg] at h; cases h), fun v h => ?_⟩
  rw [hg, ← hvm] at h
  obtain rfl := Option.some.inj h
  refine ⟨span_add_ne_zero (hm.owned_canon _ (.ext i hi))
      (hm.owned_nonnull _ (.ext i hi) (by show (L.ext i).len.toNat ≠ 0; omega))
      (by show _ ≤ (L.ext i).len.toNat; omega),
    subspan_perm (hm.owned_read _ (.ext i hi)) hb, ?_⟩
  refine zellicX86_ofBytesLE_eq_readRegionBytes _ w _ _ (by simp [readBytes, byteAddrs]) ?_
  intro k hk
  simp only [readBytes, byteAddrs, List.getElem_map, List.getElem_range]
  have := (hm.ext_rel i hi).synced (addr.toNat - (L.ext i).vmAddr.toNat + k) (by omega)
  rw [← addr_add_add] at this
  exact this

theorem loadTranslated_of_out (hm : GuestMapped ver feat env L m s) (hfix : L.Fixed m)
    (hcfg : cfg.enableStackFrameGaps = false) {w : MemWidth} {res : BitVec 64}
    (h : LoadOut L m addr w.bytes.toNat res) :
    LoadTranslated ver feat cfg env L m w addr res s := by
  rcases h with ⟨rid, hin, rfl⟩ | ⟨i, hi, hle, hb, rfl⟩ | ⟨rfl, hflat, hext⟩
  · exact loadTranslated_flat hm hcfg hin
  · exact loadTranslated_ext hm hcfg hi hle hb
  · have hg : m.loadWithCfg cfg w addr = none :=
      X64StoreFaultGuest.load_none hcfg hflat fun i hi hin => by
        refine hext i hi ⟨?_, ?_⟩
        · rw [ext_vm hm hi]; exact hin.1
        · rw [ext_vm hm hi, fixed_len hm hfix hi]; exact hin.2
    exact ⟨hm, fun _ => rfl, fun v h => by rw [hg] at h; cases h⟩

end Guest

#trjitt_verify_axioms flat_load_iff
#trjitt_verify_axioms loadTranslated_of_out

/-! ## 5. The load helper -/

theorem tailParams_stack : TailParams 41 53 72 0x78 0x80 0x78 0x80 := by
  constructor <;> decide +kernel
theorem tailParams_input : TailParams 103 115 137 0x98 0xA0 0x98 0xA0 := by
  constructor <;> decide +kernel
theorem tailParams_heap : TailParams 168 180 202 0x88 0x90 0x88 0x90 := by
  constructor <;> decide +kernel
theorem tailParams_ro0 : TailParams 232 241 260 0x68 0x70 0x68 0x70 := by
  constructor <;> decide +kernel
theorem tailParams_roV : TailParams 236 245 264 0x68 0x70 0x68 0x70 := by
  constructor <;> decide +kernel

/-- The load helper, from its first byte, on every address and width: it returns, and its result
    is the host address of the access in the region or table entry that holds it, or `0`. -/
theorem load_helper (prof : Profile) (ver : Version) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (s : State) (off hi width : Nat) (addr : UInt64)
    (hE : Entry prof.feat env s hi width)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hC : LoadHelperCode (InsnAt prof.feat s env off) ver.lowerRodataVaddr)
    (hm : GuestMapped ver prof.feat env L m s) :
    ExecReach prof s (fun s' => ∃ res, Exit env hi s res s' ∧ LoadOut L m addr width res) := by
  obtain ⟨lo, rfl⟩ : ∃ lo, hi = lo + 40 := ⟨hi - 40, by have := hE.room; omega⟩
  have henv := hE.env
  have htop := hE.top
  have hw1 := hE.wpos
  have hw2 := hE.wlt
  have hrcx : s.cpu.gpr.get rcx = BitVec.ofNat 64 width := hE.rcx
  have hvn : (s.cpu.gpr.get rax).toNat = addr.toNat := by rw [hrax]; rfl
  by_cases hwrap : 2 ^ 64 ≤ addr.toNat + (width - 1)
  · refine (ExecReach.of_steps (wrap_guard prof env s off _ width hE hrip hC.wrap
      (by rw [hvn]; exact hwrap))).mono fun s' hx => ⟨0, hx, Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)⟩
    · intro rid hin
      have := X64StoreFaultGuest.within_nowrap hin (by
        by_cases hr : rid = .rodata
        · subst hr; exact hm.rodata_nowrap
        · have h1 := hm.flat_size rid hr
          have h2 := X64StoreFaultGuest.flatBase_toNat rid
          have h3 : X64StoreFaultGuest.flatTag rid ≤ 4 := by cases rid <;> decide
          rw [hm.flat_vaddr rid hr, h2]
          omega) hw1
      omega
    · rintro i hi ⟨h1, h2⟩
      have := (L.ext i).len.isLt
      have h3 := (hm.ext_rel i hi).len_le
      have h4 := hm.ext_nowrap i hi
      rw [ext_vm hm hi] at h1 h2
      omega
  have C := hC.imp (codeK_of_insnAt (hi := lo + 40) henv (by omega))
  have F : RegionFrame prof.feat ⟨s, StackBelow env (lo + 40), env.stack⟩ env.ctx (lo + 24) :=
    regionFrame_of_entry (lo := lo + 24) hE
  have R : RetSlot prof.feat ⟨s, StackBelow env (lo + 40), env.stack⟩ (lo + 24) :=
    { fit := show lo + 24 + 24 ≤ env.stack.len by omega
      keep := stackBelow_above henv (Nat.le_refl (lo + 40))
        (show lo + 40 + 8 ≤ env.stack.len by omega)
      canon := hE.ret }
  have fin : ∀ {s' : State} {res res' : BitVec 64}, res = res' →
      RegRet ⟨s, StackBelow env (lo + 40), env.stack⟩ (lo + 24)
        ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx) s.cpu.vec
        (s.cpu.gpr.get r11) res s' → Exit env (lo + 40) s res' s' := by
    rintro s' res _ rfl h
    exact exit_of_region_hit (lo := lo + 24) h
  -- a region by tag
  have tagged : ∀ (rid : MemRegionId), rid ≠ .rodata →
      ((s.cpu.gpr.get rax >>> 32 = BitVec.ofNat 64 (X64StoreFaultGuest.flatTag rid) ∧
        (s.cpu.gpr.get rcx).toNat ≤ (BitVec.ofNat 64 (getRegion m rid).data.size).toNat ∧
        (((s.cpu.gpr.get rax).setWidth 32).setWidth 64).toNat ≤
          (BitVec.ofNat 64 (getRegion m rid).data.size - s.cpu.gpr.get rcx).toNat) ↔
      X64StoreFaultGuest.Within (getRegion m rid) addr width) := by
    intro rid hr
    rw [hrax, hrcx]
    exact flat_load_iff hm hr hw1 hw2
  have hit : ∀ (rid : MemRegionId), rid ≠ .rodata →
      X64StoreFaultGuest.Within (getRegion m rid) addr width → ∀ s',
      RegRet ⟨s, StackBelow env (lo + 40), env.stack⟩ (lo + 24)
        ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx) s.cpu.vec
        (s.cpu.gpr.get r11)
        (((s.cpu.gpr.get rax).setWidth 32).setWidth 64 + L.flatPtr rid) s' →
      ∃ res, Exit env (lo + 40) s res s' ∧ LoadOut L m addr width res := by
    intro rid hr hin s' h
    exact ⟨_, fin (by rw [hrax]; exact flat_load_res hm hr hw1 hin) h, Or.inl ⟨rid, hin, rfl⟩⟩
  -- the table, once every flat region missed
  have table : ∀ (s1 : State) (m1 : ZellicX86.Memory) (c1 z1 : Bool),
      (∀ rid, ¬ X64StoreFaultGuest.Within (getRegion m rid) addr width) →
      Run ⟨s, StackBelow env (lo + 40), env.stack⟩ s1
        ⟨Addr.add (Addr.add env.code.base off) (loadExtOff ver.lowerRodataVaddr),
          (s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11 env.ctx,
          m1, s.cpu.vec, c1, z1⟩ (lo + 32) [s.cpu.gpr.get r11] →
      ExecReach prof s1 (fun s' =>
        ∃ res, Exit env (lo + 40) s res s' ∧ LoadOut L m addr width res) := by
    intro s1 m1 c1 z1 hflat h1
    have hG : ∀ i, InEntry ((s.cpu.gpr.set rsp (Addr.add env.stack.base (lo + 32))).set r11
        env.ctx) (L.ext i) ↔ ((L.ext i).vmAddr.toNat ≤ addr.toNat ∧
          addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat) := by
      intro i
      show ((L.ext i).vmAddr.toNat ≤ (s.cpu.gpr.get rax).toNat ∧
        (s.cpu.gpr.get rcx).toNat ≤ (L.ext i).len.toNat ∧
        (s.cpu.gpr.get rax - (L.ext i).vmAddr).toNat ≤
          ((L.ext i).len - s.cpu.gpr.get rcx).toNat) ↔ _
      rw [hvn, hrax, hrcx]
      exact and_congr_right fun hle => ext_inbounds_iff hw2 hle
    refine (lext_run (extFrame_of_entry hE hm) C.ext (ext_mono hm) h1).mono ?_
    rintro s' (⟨i, hi, hin, hx⟩ | ⟨hno, hx⟩)
    · obtain ⟨h2, h3⟩ := (hG i).mp hin
      refine ⟨_, exit_of_extExit hx, Or.inr (Or.inl ⟨i, hi, h2, h3, ?_⟩)⟩
      show (L.ext i).hostPtr + (s.cpu.gpr.get rax - (L.ext i).vmAddr) = _
      rw [hrax]
    · refine ⟨0, exit_of_extExit hx, Or.inr (Or.inr ⟨rfl, hflat, fun i hi hin => ?_⟩)⟩
      refine hno i hi (fun j hij hj => ?_) ((hG i).mpr hin)
      show (s.cpu.gpr.get rax).toNat < _
      rw [hvn]
      have hlen := (hm.ext_rel i hi).len_le
      have hvi := ext_vm hm hi
      have hvj := ext_vm hm hj
      have := hm.ext_sorted i j hij hj
      omega
  refine ExecReach.trans (ExecReach.of_steps (prologue (lo := lo + 24) hE hrip C.wrap
    (by rw [hvn]; omega))) ?_
  rintro s1 ⟨m1, c1, z1, h1⟩
  refine ExecReach.trans (lregion_run tailParams_stack F R C.stack rfl (hm.flat_len .stack)
    (hm.flat_ptr .stack) (C.input.push1.canon (by decide +kernel)) h1) ?_
  rintro s2 (⟨hb, hr⟩ | ⟨hb2, m2, c2, z2, h2⟩)
  · exact ExecReach.refl (hit .stack (by decide) ((tagged .stack (by decide)).mp hb) s2 hr)
  refine ExecReach.trans (lregion_run tailParams_input F R C.input rfl (hm.flat_len .input)
    (hm.flat_ptr .input) (C.heap.push1.canon (by decide +kernel)) h2) ?_
  rintro s3 (⟨hb, hr⟩ | ⟨hb3, m3, c3, z3, h3⟩)
  · exact ExecReach.refl (hit .input (by decide) ((tagged .input (by decide)).mp hb) s3 hr)
  have hro : Addr.canonical prof.feat.la57 (Addr.add (Addr.add env.code.base off) 218) = true := by
    cases hv : ver.lowerRodataVaddr with
    | true => exact (C.ro0 hv).push1.canon (by decide +kernel)
    | false => exact (C.roV hv).push.canon (by decide +kernel)
  refine ExecReach.trans (lregion_run tailParams_heap F R C.heap rfl (hm.flat_len .heap)
    (hm.flat_ptr .heap) hro h3) ?_
  rintro s4 (⟨hb, hr⟩ | ⟨hb4, m4, c4, z4, h4⟩)
  · exact ExecReach.refl (hit .heap (by decide) ((tagged .heap (by decide)).mp hb) s4 hr)
  have hmiss : ¬ X64StoreFaultGuest.Within (getRegion m .rodata) addr width →
      ∀ rid, ¬ X64StoreFaultGuest.Within (getRegion m rid) addr width := by
    intro h rid
    cases rid with
    | rodata => exact h
    | stack => exact fun hin => hb2 ((tagged .stack (by decide)).mpr hin)
    | input => exact fun hin => hb3 ((tagged .input (by decide)).mpr hin)
    | heap => exact fun hin => hb4 ((tagged .heap (by decide)).mpr hin)
  have hrosz := hm.rodata_size
  have hrov := hm.rodata_vaddr
  cases hv : ver.lowerRodataVaddr with
  | true =>
    rw [hv] at hrov
    simp only [↓reduceIte] at hrov
    have hv0 : m.rodata.vaddr.toNat = 0 := by rw [hrov]; rfl
    have hiff : (s.cpu.gpr.get rax >>> 32 = BitVec.ofNat 64 0 ∧
        (s.cpu.gpr.get rcx).toNat ≤ (BitVec.ofNat 64 (getRegion m .rodata).data.size).toNat ∧
        (((s.cpu.gpr.get rax).setWidth 32).setWidth 64).toNat ≤
          (BitVec.ofNat 64 (getRegion m .rodata).data.size - s.cpu.gpr.get rcx).toNat) ↔
        X64StoreFaultGuest.Within (getRegion m .rodata) addr width := by
      rw [hrax, hrcx, tag_bounds_iff (size := (getRegion m .rodata).data.size) hrosz hw2
        (by decide)]
      show (addr.toNat / 2 ^ 32 = 0 ∧ addr.toNat % 2 ^ 32 + width ≤ m.rodata.data.size) ↔
        (m.rodata.vaddr.toNat ≤ addr.toNat ∧
          addr.toNat - m.rodata.vaddr.toNat + width ≤ m.rodata.data.size)
      omega
    have hK : loadExtOff ver.lowerRodataVaddr = 276 := by rw [hv]; rfl
    refine ExecReach.trans (lregion_run tailParams_ro0 F R (C.ro0 hv) rfl (hm.flat_len .rodata)
      (hm.flat_ptr .rodata)
      (by have := C.ext.push10.canon (by decide +kernel); rwa [hK] at this) h4) ?_
    rintro s5 (⟨hb, hr⟩ | ⟨hb5, m5, c5, z5, h5⟩)
    · have hin := hiff.mp hb
      refine ExecReach.refl ⟨_, fin ?_ hr, Or.inl ⟨.rodata, hin, rfl⟩⟩
      have h1 : addr.toNat - m.rodata.vaddr.toNat + width ≤ m.rodata.data.size := hin.2
      show ((s.cpu.gpr.get rax).setWidth 32).setWidth 64 + _ = _ + BitVec.ofNat 64
        (addr.toNat - m.rodata.vaddr.toNat)
      rw [low32_eq, hvn, BitVec.add_comm,
        show addr.toNat % 2 ^ 32 = addr.toNat - m.rodata.vaddr.toNat by omega]
    · exact table s5 m5 c5 z5 (hmiss fun hin => hb5 (hiff.mpr hin)) (by rw [hK]; exact h5)
  | false =>
    rw [hv] at hrov
    simp only [Bool.false_eq_true, ↓reduceIte] at hrov
    have hle_iff : (m.rodata.vaddr.toBitVec.toNat ≤ (s.cpu.gpr.get rax).toNat ∧
        (s.cpu.gpr.get rcx).toNat ≤ (BitVec.ofNat 64 (getRegion m .rodata).data.size).toNat ∧
        (s.cpu.gpr.get rax - m.rodata.vaddr.toBitVec).toNat ≤
          (BitVec.ofNat 64 (getRegion m .rodata).data.size - s.cpu.gpr.get rcx).toNat) ↔
        X64StoreFaultGuest.Within (getRegion m .rodata) addr width := by
      have hsz : (BitVec.ofNat 64 (getRegion m .rodata).data.size).toNat = m.rodata.data.size := by
        show (BitVec.ofNat 64 m.rodata.data.size).toNat = _
        rw [BitVec.toNat_ofNat]; omega
      rw [hvn, hrax, hrcx]
      refine and_congr_right fun hle => ?_
      have := ext_inbounds_iff (va := addr.toBitVec) (vm := m.rodata.vaddr.toBitVec)
        (len := BitVec.ofNat 64 (getRegion m .rodata).data.size) hw2 hle
      rw [hsz] at this ⊢
      exact this
    have hK : loadExtOff ver.lowerRodataVaddr = 280 := by rw [hv]; rfl
    refine ExecReach.trans (rodata_run tailParams_roV F R (C.roV hv) rfl hrov
      (hm.flat_len .rodata) (hm.flat_ptr .rodata) h4) ?_
    rintro s5 (⟨hb, hr⟩ | ⟨hb5, m5, c5, z5, h5⟩)
    · have hin := hle_iff.mp hb
      refine ExecReach.refl ⟨_, fin ?_ hr, Or.inl ⟨.rodata, hin, rfl⟩⟩
      show s.cpu.gpr.get rax - m.rodata.vaddr.toBitVec + _ = _ + BitVec.ofNat 64
        (addr.toNat - m.rodata.vaddr.toNat)
      rw [hrax, toBitVec_sub_eq (show m.rodata.vaddr.toBitVec.toNat ≤ addr.toNat from hin.1),
        BitVec.add_comm]
      rfl
    · exact table s5 m5 c5 z5 (hmiss fun hin => hb5 (hle_iff.mpr hin)) (by rw [hK]; exact h5)

#trjitt_verify_axioms load_helper

/-! ## 6. The helper labels -/

/-- **The `translateLoad` label.** Entered with the guest address in `rax` and the width in
    `rcx`, the fast path and the load helper return the translation of the guest load, write
    nothing at or above `rsp`, and keep the vector registers. -/
theorem load_target_translate (prof : Profile) (ver : Version) (cfg : AgaveConfig)
    (env : HostEnv) (L : HostLayout) (m : GuestMem) (s : State) (buf : ByteArray) (off hi : Nat)
    (w : MemWidth) (addr : UInt64)
    (hcfg : cfg.enableStackFrameGaps = false)
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base buf) (hlen : buf.size ≤ env.code.len)
    (hat : LoadTargetAt ver.lowerRodataVaddr buf off)
    (hE : Entry prof.feat env s hi w.bytes.toNat)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hm : GuestMapped ver prof.feat env L m s) (hfix : L.Fixed m) :
    ExecReach prof s (fun s' => ∃ res, (∀ top, Returned prof.feat env hi top s res s') ∧
      s'.cpu.vec = s.cpu.vec ∧
      (∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
        s'.proc.mm.mem.check feat pk acc a = s.proc.mm.mem.check feat pk acc a) ∧
      LoadTranslated ver prof.feat cfg env L m w addr res s') := by
  have hhi : hi ≤ env.stack.len := by have := hE.top; omega
  have done : ∀ {s' : State} {res : BitVec 64}, FastExit env hi s res s' →
      LoadOut L m addr w.bytes.toNat res →
      ∃ res, (∀ top, Returned prof.feat env hi top s res s') ∧
        s'.cpu.vec = s.cpu.vec ∧
        (∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
          s'.proc.mm.mem.check feat pk acc a = s.proc.mm.mem.check feat pk acc a) ∧
        LoadTranslated ver prof.feat cfg env L m w addr res s' := by
    intro s' res hx hout
    obtain ⟨hpk, hf⟩ := hx.frame
    exact ⟨res, hx.returned hE, hx.vec, hf.check,
      loadTranslated_of_out (mapped_of_frame hm hE.env hhi hpk hf) hfix hcfg hout⟩
  refine ExecReach.trans (ext_fast_loaded prof ver env L m s buf off hi _ addr false hload hlen
    hat.1 hE hrip hrax hm) ?_
  rintro s1 (⟨i, hi', hle, hb, _, hx⟩ | ⟨hfall, hE1, hm1⟩)
  · exact ExecReach.refl (done hx (Or.inr (Or.inl ⟨i, hi', hle, hb, rfl⟩)))
  · refine (load_helper prof ver env L m s1 _ hi _ addr hE1 hfall.rip
      (by rw [hfall.gpr]; exact hrax)
      (loadHelperCode_of_at (hfall.loaded hE hlen hload) hlen hat.2) hm1).mono ?_
    rintro s' ⟨res, hx, hout⟩
    exact done (hfall.exit hE hx) hout

#trjitt_verify_axioms load_target_translate

/-- **The fast path in front of the store helper.** It either returns the translation of the
    guest store, or reaches the store helper's first byte with the store helper's precondition;
    `FastFall.exit` and `FastExit.returned` then carry a return of the helper back to `s`. -/
theorem store_prefix (prof : Profile) (ver : Version) (cfg : AgaveConfig)
    (env : HostEnv) (L : HostLayout) (m : GuestMem) (s : State) (buf : ByteArray) (off hi : Nat)
    (w : MemWidth) (addr v : UInt64)
    (hcfg : cfg.enableStackFrameGaps = false)
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base buf) (hlen : buf.size ≤ env.code.len)
    (hat : ExtFastAt true buf off)
    (hE : Entry prof.feat env s hi w.bytes.toNat)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hm : GuestMapped ver prof.feat env L m s) :
    ExecReach prof s (fun s' =>
      (∃ res, (∀ top, Returned prof.feat env hi top s res s') ∧ s'.cpu.vec = s.cpu.vec ∧
        StoreTranslated ver prof.feat cfg env L L m w addr v res s s') ∨
      (FastFall env hi (off + (extFastBytes true).length) s s' ∧
        Entry prof.feat env s' hi w.bytes.toNat ∧ GuestMapped ver prof.feat env L m s' ∧
        CodeBuf.LoadedX64 prof.feat s' env.code.base buf ∧ s'.cpu.pkru = s.cpu.pkru ∧
        (∀ (feat : Features) (pk : BitVec 32) (acc : Access) (a : Addr),
        s'.proc.mm.mem.check feat pk acc a = s.proc.mm.mem.check feat pk acc a))) := by
  have hhi : hi ≤ env.stack.len := by have := hE.top; omega
  refine (ext_fast_loaded prof ver env L m s buf off hi _ addr true hload hlen hat hE hrip hrax
    hm).mono ?_
  rintro s' (⟨i, hi', hle, hb, hfl, hx⟩ | ⟨hfall, hE1, hm1⟩)
  · obtain ⟨hpk, hf⟩ := hx.frame
    have hm' := mapped_of_frame hm hE.env hhi hpk hf
    have henv' := envOk_of_frame hE.env hpk hf
    have hvm := ext_vm hm hi'
    have hlen' := (hm.ext_rel i hi').len_le
    have hpos := X64StoreFaultGuest.memWidth_bytes_pos w
    have hin : X64StoreFaultGuest.Within (m.extRegions[i]!) addr w.bytes.toNat :=
      ⟨by omega, by omega⟩
    have hguest : m.storeWithCfg cfg w addr v = some (writeExtRegionBytes m i
        (addr.toNat - (L.ext i).vmAddr.toNat) w v) := by
      rw [X64StoreFaultGuest.store_ext hm hcfg hi' v hin,
        ((hm.ext_rel i hi').writable_iff).mpr (Or.inl (hfl rfl)), hvm]
      rfl
    refine Or.inl ⟨_, hx.returned hE, hx.vec, rfl,
      fun h => h.frame hpk hf.check (fun _ => rfl) rfl, ?_⟩
    rw [toBitVec_sub_eq hle]
    refine ⟨henv', hm', fun h => ?_, fun m' h => ?_⟩
    · rw [hguest] at h; cases h
    · rw [hguest] at h
      obtain rfl := Option.some.inj h
      refine ⟨span_add_ne_zero (hm.owned_canon _ (.ext i hi'))
          (hm.owned_nonnull _ (.ext i hi') (by show (L.ext i).len.toNat ≠ 0; omega))
          (by show _ ≤ (L.ext i).len.toNat; omega),
        subspan_perm ((hm'.ext_rel i hi').write (hfl rfl)) hb,
        ⟨_, _, .ext i hi', rfl, hb⟩, ?_⟩
      intro s'' hmem hpk'
      exact X64StoreFaultGuest.guestMapped_store_ext hm' henv' hi' v hb hmem hpk'
  · exact Or.inr ⟨hfall, hE1, hm1, hfall.loaded hE hlen hload, hfall.pkru, hfall.frame.check⟩

#trjitt_verify_axioms store_prefix

end Trjitt.Backend.X64StoreFault
