import Trjitt.Backend.X64TranslateSpec
import Trjitt.Backend.X64IndexedWinGuard

/-!
# The ext-region fast path in front of the translation helpers

`emitX64ExtFast writable b 24` stands in front of the load and the store translation helper. It
first tries the ext-region entry that the guess table behind the native context names for the
page of the access, then searches the sorted table and writes what it finds to the guess table. A
guess is any 32-bit value: it is compared with the entry count, and the entry with the access. An
access that lies inside one entry returns its host address. Everything else falls through into
the helper with every register as at entry.

* Section 1: the bytes and their placement (`extFast_eq`, `ExtFastAt`, `extFastCode_of_at`).
* Section 2: one-step lemmas the store-helper kit lacks, and jumps of either width.
* Section 3: the table search loop, shared with the load helper (`table_loop`).
* Sections 4 and 5: the paths of the fast path, and `ext_fast`, their composition.
-/

set_option linter.unusedSimpArgs false

namespace Trjitt.Backend.X64StoreFault

open ZellicX86 ZellicX86.Decode
open Trjitt.Sbpf Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.MemAndCallSim Trjitt.Tactics.FrameSpec
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
open Trjitt.Backend.X64IsaLemmas Trjitt.Backend.X64HostOracle Trjitt.Backend.X64XmmProofs
open Trjitt.Backend.X64CodeBuf Trjitt.Backend.X64EmitOps Trjitt.Backend.X64Emit
open Trjitt.Backend.X64Proofs Trjitt.Backend.X64StoreFaultLayout Trjitt.Backend.IndexedWinGuard

/-! ## 1. Bytes and placement -/

theorem emitJmpRel8_eq (b : CodeBuf) (off : Int8) :
    emitJmpRel8 b off =
      ⟨CodeBuf.pushBytes b.bytes ((jmpRel8 off).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitJmpRel8_bytes b off) (by cases b; rfl) (by cases b; rfl)

theorem emitCmp64rm_eq (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    emitCmp64rm b dst base disp =
      ⟨CodeBuf.pushBytes b.bytes ((cmp64rm dst base disp).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitCmp64rm_bytes b dst base disp) (by cases b; rfl) (by cases b; rfl)

theorem emitAdd64rm_eq (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    emitAdd64rm b dst base disp =
      ⟨CodeBuf.pushBytes b.bytes ((add64rm dst base disp).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitAdd64rm_bytes b dst base disp) (by cases b; rfl) (by cases b; rfl)

theorem emitSub64rm_bytes (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    (emitSub64rm b dst base disp).bytes =
      CodeBuf.pushBytes b.bytes ((sub64rm dst base disp).map byteToU8) := by
  simp only [emitSub64rm, sub64rm, pushMemRM_eq, ← pushByteList_eq_pushBytes,
             pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitSub64rm_eq (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    emitSub64rm b dst base disp =
      ⟨CodeBuf.pushBytes b.bytes ((sub64rm dst base disp).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitSub64rm_bytes b dst base disp) (by cases b; rfl) (by cases b; rfl)

theorem emitMovzx16rm_bytes' (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    (emitMovzx16rm b dst base disp).bytes =
      CodeBuf.pushBytes b.bytes ((Trjitt.Emit.X64Encoder.movzx16rm dst base disp).map byteToU8) := by
  simp only [emitMovzx16rm, Trjitt.Emit.X64Encoder.movzx16rm, pushMemRM_eq, pushRexOpt_eq,
             ← pushByteList_eq_pushBytes, pushByteList_append, pushByteList, byteToU8]; rfl

theorem emitMovzx16rm_eq (b : CodeBuf) (dst base : X64Reg) (disp : Int32) :
    emitMovzx16rm b dst base disp =
      ⟨CodeBuf.pushBytes b.bytes ((Trjitt.Emit.X64Encoder.movzx16rm dst base disp).map byteToU8),
       b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitMovzx16rm_bytes' b dst base disp) (by cases b; rfl) (by cases b; rfl)

theorem emitRor32ri8_eq (b : CodeBuf) (dst : X64Reg) (imm : UInt8) :
    emitRor32ri8 b dst imm =
      ⟨CodeBuf.pushBytes b.bytes ((ror32ri8 dst imm).map byteToU8), b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitRor32ri8_bytes b dst imm) (by cases b; rfl) (by cases b; rfl)

theorem emitShift32imm_eq (b : CodeBuf) (op : X64ShiftOp) (dst : X64Reg) (imm : UInt8) :
    emitShift32imm b op dst imm =
      ⟨CodeBuf.pushBytes b.bytes ((Trjitt.Emit.X64Encoder.shift32imm op dst imm).map byteToU8),
       b.pcOffs, b.fixupData⟩ :=
  mk_of_bytes (emitShift32imm_bytes b op dst imm) (by cases b; rfl) (by cases b; rfl)

theorem patchRel8At_pushBytes (buf : ByteArray) (L : List UInt8) (j t : Nat) :
    patchRel8At (CodeBuf.pushBytes buf L) (buf.size + j) (buf.size + t) =
      CodeBuf.pushBytes buf
        (L.set (j + 1) (Int8.ofInt ((t : Int) - ((j + 2 : Nat) : Int))).toUInt8) := by
  have hd : ((buf.size + t : Nat) : Int) - ((buf.size + j + 2 : Nat) : Int) =
      (t : Int) - ((j + 2 : Nat) : Int) := by omega
  unfold patchRel8At
  rw [hd, Nat.add_assoc, set!_pushBytes]

/-- The two places the fast path reads the context pointer from, as offsets from `rsp`: after its
    first push and after all five. In front of the window resolver (`q`) the frame is one word
    deeper, for the window register the probe saved. -/
def ctxDisp1 (q : Bool) : Int32 := if q then 48 else 40

def ctxDisp2 (q : Bool) : Int32 := if q then 72 else 64

/-- Offset of the context slot from `rsp` after the five pushes. -/
def ctxSlot (q : Bool) : Nat := if q then 72 else 64

theorem ctxSlot_ge (q : Bool) : 64 ≤ ctxSlot q ∧ ctxSlot q ≤ 72 := by cases q <;> decide

/-- The bytes `emitX64ExtFast writable b` appends, in front of a translation helper or, with `q`, of
    the window resolver. -/
def extFastBytes (w : Bool) (q : Bool := false) : List UInt8 :=
  let d1 : UInt8 := if q then 0x30 else 0x28
  let d2 : UInt8 := if q then 0x48 else 0x40
  match w with
  | true => [
    0x41, 0x53, 0x41, 0x52, 0x4C, 0x8B, 0x5C, 0x24, d1, 0x49, 0x89, 0xC2, 0x49, 0xC1, 0xEA, 0x0B,
    0x41, 0x81, 0xE2, 0xFC, 0x07, 0x00, 0x00, 0x4D, 0x01, 0xDA, 0x45, 0x0F, 0xB7, 0x92, 0x18, 0x01,
    0x00, 0x00, 0x4D, 0x3B, 0x93, 0x10, 0x01, 0x00, 0x00, 0x73, 0x38, 0x49, 0xC1, 0xE2, 0x05, 0x4D,
    0x03, 0x93, 0x08, 0x01, 0x00, 0x00, 0x49, 0x89, 0xC3, 0x4D, 0x2B, 0x1A, 0x72, 0x25, 0x49, 0x01,
    0xCB, 0x72, 0x20, 0x4D, 0x3B, 0x5A, 0x08, 0x77, 0x1A, 0x45, 0x8B, 0x5A, 0x18, 0x41, 0x83, 0xE3,
    0x03, 0x41, 0x83, 0xFB, 0x01, 0x75, 0x0C, 0x49, 0x2B, 0x02, 0x49, 0x03, 0x42, 0x10, 0x41, 0x5A,
    0x41, 0x5B, 0xC3, 0x4C, 0x8B, 0x5C, 0x24, d1, 0x49, 0x89, 0xC2, 0x49, 0xC1, 0xEA, 0x0B, 0x41,
    0x81, 0xE2, 0xFC, 0x07, 0x00, 0x00, 0x4D, 0x01, 0xDA, 0x45, 0x0F, 0xB7, 0x92, 0x1A, 0x01, 0x00,
    0x00, 0x4D, 0x3B, 0x93, 0x10, 0x01, 0x00, 0x00, 0x73, 0x5D, 0x49, 0xC1, 0xE2, 0x05, 0x4D, 0x03,
    0x93, 0x08, 0x01, 0x00, 0x00, 0x49, 0x89, 0xC3, 0x4D, 0x2B, 0x1A, 0x72, 0x4A, 0x49, 0x01, 0xCB,
    0x72, 0x45, 0x4D, 0x3B, 0x5A, 0x08, 0x77, 0x3F, 0x45, 0x8B, 0x5A, 0x18, 0x41, 0x83, 0xE3, 0x03,
    0x41, 0x83, 0xFB, 0x01, 0x75, 0x31, 0x49, 0x89, 0xC3, 0x49, 0x2B, 0x02, 0x49, 0x03, 0x42, 0x10,
    0x49, 0xC1, 0xEB, 0x0B, 0x41, 0x81, 0xE3, 0xFC, 0x07, 0x00, 0x00, 0x4C, 0x03, 0x5C, 0x24, d1,
    0x45, 0x8B, 0x93, 0x18, 0x01, 0x00, 0x00, 0x41, 0xC1, 0xCA, 0x10, 0x45, 0x89, 0x93, 0x18, 0x01,
    0x00, 0x00, 0x41, 0x5A, 0x41, 0x5B, 0xC3, 0x4C, 0x8B, 0x5C, 0x24, d1, 0x4D, 0x8B, 0x9B, 0x10,
    0x01, 0x00, 0x00, 0x4D, 0x85, 0xDB, 0x0F, 0x84, 0xEF, 0x00, 0x00, 0x00, 0x4C, 0x8B, 0x5C, 0x24,
    d1, 0x4D, 0x8B, 0x9B, 0x08, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xDB, 0x0F, 0x84, 0xDA, 0x00, 0x00,
    0x00, 0x49, 0x3B, 0x03, 0x0F, 0x82, 0xD1, 0x00, 0x00, 0x00, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56,
    0x4C, 0x8B, 0x64, 0x24, d2, 0x4D, 0x8B, 0xA4, 0x24, 0x10, 0x01, 0x00, 0x00, 0x45, 0x31, 0xED,
    0x4D, 0x39, 0xE5, 0x73, 0x2B, 0x4D, 0x89, 0xE6, 0x4D, 0x29, 0xEE, 0x49, 0xC1, 0xEE, 0x01, 0x4D,
    0x01, 0xEE, 0x4D, 0x89, 0xF2, 0x49, 0xC1, 0xE2, 0x05, 0x4D, 0x01, 0xDA, 0x4D, 0x8B, 0x12, 0x4C,
    0x39, 0xD0, 0x4D, 0x0F, 0x42, 0xE6, 0x4D, 0x8D, 0x76, 0x01, 0x4D, 0x0F, 0x43, 0xEE, 0xEB, 0xD0,
    0x4D, 0x85, 0xED, 0x0F, 0x84, 0x7C, 0x00, 0x00, 0x00, 0x49, 0x83, 0xED, 0x01, 0x4D, 0x89, 0xEC,
    0x49, 0xC1, 0xE5, 0x05, 0x4D, 0x01, 0xDD, 0x49, 0x89, 0xC2, 0x4D, 0x8B, 0x75, 0x00, 0x4D, 0x29,
    0xF2, 0x72, 0x62, 0x4D, 0x8B, 0x75, 0x08, 0x49, 0x29, 0xCE, 0x72, 0x59, 0x4D, 0x39, 0xF2, 0x77,
    0x54, 0x49, 0x81, 0xFC, 0x00, 0x00, 0x01, 0x00, 0x73, 0x2B, 0x4C, 0x8B, 0x5C, 0x24, d2, 0x49,
    0x89, 0xC6, 0x49, 0xC1, 0xEE, 0x0B, 0x41, 0x81, 0xE6, 0xFC, 0x07, 0x00, 0x00, 0x4D, 0x01, 0xDE,
    0x45, 0x8B, 0x9E, 0x18, 0x01, 0x00, 0x00, 0x41, 0xC1, 0xE3, 0x10, 0x45, 0x09, 0xE3, 0x45, 0x89,
    0x9E, 0x18, 0x01, 0x00, 0x00, 0x45, 0x8B, 0x75, 0x18, 0x41, 0x83, 0xE6, 0x03, 0x41, 0x83, 0xFE,
    0x01, 0x75, 0x12, 0x49, 0x8B, 0x45, 0x10, 0x4C, 0x01, 0xD0, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C,
    0x41, 0x5A, 0x41, 0x5B, 0xC3, 0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B]
  | false => [
    0x41, 0x53, 0x41, 0x52, 0x4C, 0x8B, 0x5C, 0x24, d1, 0x49, 0x89, 0xC2, 0x49, 0xC1, 0xEA, 0x0B,
    0x41, 0x81, 0xE2, 0xFC, 0x07, 0x00, 0x00, 0x4D, 0x01, 0xDA, 0x45, 0x0F, 0xB7, 0x92, 0x18, 0x01,
    0x00, 0x00, 0x4D, 0x3B, 0x93, 0x10, 0x01, 0x00, 0x00, 0x73, 0x2A, 0x49, 0xC1, 0xE2, 0x05, 0x4D,
    0x03, 0x93, 0x08, 0x01, 0x00, 0x00, 0x49, 0x89, 0xC3, 0x4D, 0x2B, 0x1A, 0x72, 0x17, 0x49, 0x01,
    0xCB, 0x72, 0x12, 0x4D, 0x3B, 0x5A, 0x08, 0x77, 0x0C, 0x49, 0x2B, 0x02, 0x49, 0x03, 0x42, 0x10,
    0x41, 0x5A, 0x41, 0x5B, 0xC3, 0x4C, 0x8B, 0x5C, 0x24, d1, 0x49, 0x89, 0xC2, 0x49, 0xC1, 0xEA,
    0x0B, 0x41, 0x81, 0xE2, 0xFC, 0x07, 0x00, 0x00, 0x4D, 0x01, 0xDA, 0x45, 0x0F, 0xB7, 0x92, 0x1A,
    0x01, 0x00, 0x00, 0x4D, 0x3B, 0x93, 0x10, 0x01, 0x00, 0x00, 0x73, 0x4F, 0x49, 0xC1, 0xE2, 0x05,
    0x4D, 0x03, 0x93, 0x08, 0x01, 0x00, 0x00, 0x49, 0x89, 0xC3, 0x4D, 0x2B, 0x1A, 0x72, 0x3C, 0x49,
    0x01, 0xCB, 0x72, 0x37, 0x4D, 0x3B, 0x5A, 0x08, 0x77, 0x31, 0x49, 0x89, 0xC3, 0x49, 0x2B, 0x02,
    0x49, 0x03, 0x42, 0x10, 0x49, 0xC1, 0xEB, 0x0B, 0x41, 0x81, 0xE3, 0xFC, 0x07, 0x00, 0x00, 0x4C,
    0x03, 0x5C, 0x24, d1, 0x45, 0x8B, 0x93, 0x18, 0x01, 0x00, 0x00, 0x41, 0xC1, 0xCA, 0x10, 0x45,
    0x89, 0x93, 0x18, 0x01, 0x00, 0x00, 0x41, 0x5A, 0x41, 0x5B, 0xC3, 0x4C, 0x8B, 0x5C, 0x24, d1,
    0x4D, 0x8B, 0x9B, 0x10, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xDB, 0x0F, 0x84, 0xE1, 0x00, 0x00, 0x00,
    0x4C, 0x8B, 0x5C, 0x24, d1, 0x4D, 0x8B, 0x9B, 0x08, 0x01, 0x00, 0x00, 0x4D, 0x85, 0xDB, 0x0F,
    0x84, 0xCC, 0x00, 0x00, 0x00, 0x49, 0x3B, 0x03, 0x0F, 0x82, 0xC3, 0x00, 0x00, 0x00, 0x41, 0x54,
    0x41, 0x55, 0x41, 0x56, 0x4C, 0x8B, 0x64, 0x24, d2, 0x4D, 0x8B, 0xA4, 0x24, 0x10, 0x01, 0x00,
    0x00, 0x45, 0x31, 0xED, 0x4D, 0x39, 0xE5, 0x73, 0x2B, 0x4D, 0x89, 0xE6, 0x4D, 0x29, 0xEE, 0x49,
    0xC1, 0xEE, 0x01, 0x4D, 0x01, 0xEE, 0x4D, 0x89, 0xF2, 0x49, 0xC1, 0xE2, 0x05, 0x4D, 0x01, 0xDA,
    0x4D, 0x8B, 0x12, 0x4C, 0x39, 0xD0, 0x4D, 0x0F, 0x42, 0xE6, 0x4D, 0x8D, 0x76, 0x01, 0x4D, 0x0F,
    0x43, 0xEE, 0xEB, 0xD0, 0x4D, 0x85, 0xED, 0x0F, 0x84, 0x6E, 0x00, 0x00, 0x00, 0x49, 0x83, 0xED,
    0x01, 0x4D, 0x89, 0xEC, 0x49, 0xC1, 0xE5, 0x05, 0x4D, 0x01, 0xDD, 0x49, 0x89, 0xC2, 0x4D, 0x8B,
    0x75, 0x00, 0x4D, 0x29, 0xF2, 0x72, 0x54, 0x4D, 0x8B, 0x75, 0x08, 0x49, 0x29, 0xCE, 0x72, 0x4B,
    0x4D, 0x39, 0xF2, 0x77, 0x46, 0x49, 0x81, 0xFC, 0x00, 0x00, 0x01, 0x00, 0x73, 0x2B, 0x4C, 0x8B,
    0x5C, 0x24, d2, 0x49, 0x89, 0xC6, 0x49, 0xC1, 0xEE, 0x0B, 0x41, 0x81, 0xE6, 0xFC, 0x07, 0x00,
    0x00, 0x4D, 0x01, 0xDE, 0x45, 0x8B, 0x9E, 0x18, 0x01, 0x00, 0x00, 0x41, 0xC1, 0xE3, 0x10, 0x45,
    0x09, 0xE3, 0x45, 0x89, 0x9E, 0x18, 0x01, 0x00, 0x00, 0x49, 0x8B, 0x45, 0x10, 0x4C, 0x01, 0xD0,
    0x41, 0x5E, 0x41, 0x5D, 0x41, 0x5C, 0x41, 0x5A, 0x41, 0x5B, 0xC3, 0x41, 0x5E, 0x41, 0x5D, 0x41,
    0x5C, 0x41, 0x5A, 0x41, 0x5B]

/-- Offset of the return for a primary (`row0`) guess that serves the access. -/
def guessTail (w : Bool) : Nat := if w then 87 else 73

/-- Offset of the secondary (`row1`) guess check. -/
def way1Off (w : Bool) : Nat := if w then 99 else 85

/-- Offset of the swap-and-return tail for a secondary (`row1`) guess hit. -/
def guessTail1 (w : Bool) : Nat := if w then 182 else 154

/-- Offset of the search, behind both guess checks. -/
def slowOff (w : Bool) : Nat := if w then 231 else 203

/-- Offset of the hit return after a search; what precedes it depends on the permission tests. -/
def extFastTail (w : Bool) : Nat := if w then 467 else 425

theorem extFastBytes_length (w q : Bool) : (extFastBytes w q).length = extFastTail w + 28 := by
  cases w <;> cases q <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The fast path as a buffer triple: `extFastBytes` appended, no fixup, `pcOffs` unchanged. -/
theorem extFast_eq (w : Bool) (b : CodeBuf) (q : Bool := false) :
    emitX64ExtFast w b (if q then frameOffCtx + 24 else frameOffCtx + 16) =
      ⟨CodeBuf.pushBytes b.bytes (extFastBytes w q), b.pcOffs, b.fixupData⟩ := by
  cases w <;> cases q <;> (
    unfold emitX64ExtFast emitGuessSlot
    simp only [
      emitPush64_eq, emitPop64_eq, emitTest64rr_eq, emitJccRel8_eq, emitJccRel32_eq,
      emitJmpRel32_eq, emitJmpRel8_eq, emitCmp64rm_eq, emitAdd64rm_eq, emitSub64rm_eq, emitLea64Disp_eq, emitAlu64rr_eq,
      emitAlu32rr_eq, emitAlu64ri32_eq, emitAlu32ri32_eq, emitRet_eq, emitMov64rm_eq,
      emitMov32rm_eq, emitMovzx16rm_eq, emitMov32mr_eq, emitMov64rr_eq, emitShift64imm_eq,
      emitShift32imm_eq, emitRor32ri8_eq, emitCmovcc64rr_eq,
      CodeBuf.withBytes, pushBytes_pushBytes, CodeBuf.pushBytes_size, Nat.add_assoc,
      patchRel8At_pushBytes, patchRel32At_pushBytes, evalMapBytes, evalAppendBytes, evalSetBytes,
      evalLengthBytes, evalSetLE32, Nat.reduceAdd, Bool.false_eq_true, ↓reduceIte]
    rfl)

#trjitt_verify_axioms extFast_eq

/-- The fast path sits at offset `off` of the image `buf`. It has no relocated field, so these
    are the emitted bytes themselves. -/
def ExtFastAt (w : Bool) (buf : ByteArray) (off : Nat) (q : Bool := false) : Prop :=
  CodeBuf.SliceAt buf off (extFastBytes w q)

/-- The bytes an emission appended, wherever the emission sits. -/
theorem sliceAt_of_emittedAt {b b' : CodeBuf} {buf : ByteArray} {off : Nat} {bs : List UInt8}
    (heq : b'.bytes = CodeBuf.pushBytes b.bytes bs) (h : EmittedAt b b' buf off) :
    CodeBuf.SliceAt buf off bs := by
  obtain ⟨_, hbnd, hget⟩ := h
  have hsz : b'.bytes.size - b.bytes.size = bs.length := by
    rw [heq, CodeBuf.pushBytes_size]; omega
  rw [hsz] at hbnd hget
  refine ⟨hbnd, fun i hi => ?_⟩
  rw [hget i hi, heq]
  exact (CodeBuf.sliceAt_pushBytes b.bytes bs).2 i hi

/-- Placement from the emission's bytes in any image, the relaxed one included. -/
theorem ExtFastAt.of_emittedAt {w : Bool} {b : CodeBuf} {buf : ByteArray} {off : Nat}
    (h : EmittedAt b (emitX64ExtFast w b (frameOffCtx + 16)) buf off) : ExtFastAt w buf off :=
  sliceAt_of_emittedAt (congrArg CodeBuf.bytes (extFast_eq w b)) h

/-- The same in front of the window resolver. -/
theorem ExtFastAt.of_emittedAt_win {w : Bool} {b : CodeBuf} {buf : ByteArray} {off : Nat}
    (h : EmittedAt b (emitX64ExtFast w b (frameOffCtx + 24)) buf off) : ExtFastAt w buf off true :=
  sliceAt_of_emittedAt (congrArg CodeBuf.bytes (extFast_eq w b true)) h

/-- Placement in the unrelaxed image: the pre-fixup buffer `cb` holds the emission at `off` and
    no fixup slot of `cb` meets it. -/
theorem ExtFastAt.of_applyX64Rel32Fixups {w : Bool} {b cb : CodeBuf} {off : Nat}
    (targetOffs : Array UInt32) (pcTableId : UInt32)
    (hem : EmittedAt b (emitX64ExtFast w b (frameOffCtx + 16)) cb.bytes off)
    (hdisj : ∀ f ∈ cb.fixups.toList,
      f.1.toNat + 4 ≤ off ∨ off + (extFastBytes w).length ≤ f.1.toNat) :
    ExtFastAt w (applyX64Rel32Fixups cb targetOffs pcTableId) off :=
  sliceAt_applyX64Rel32Fixups_disjoint cb targetOffs pcTableId off _
    (ExtFastAt.of_emittedAt hem) hdisj

/-- An instruction found in a placed byte list. -/
theorem insnAt_of_sliceAt {feat : Features} {s : State} {env : HostEnv} {buf : ByteArray}
    {off : Nat} {bs : List UInt8} (hload : CodeBuf.LoadedX64 feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (h : CodeBuf.SliceAt buf off bs) (k : Nat) (enc : List Byte)
    (henc : (bs.drop k).take enc.length = enc.map byteToU8) (hk : k + enc.length ≤ bs.length) :
    InsnAt feat s env off k enc := by
  have hb := h.1
  refine ⟨?_, by omega⟩
  intro i hi
  have hi' : i < ((bs.drop k).take enc.length).length := by
    rw [henc, List.length_map]; exact hi
  have hel : bs[k + i] = byteToU8 enc[i] := by
    have h1 := List.getElem_of_eq henc hi'
    rw [List.getElem_take, List.getElem_drop, List.getElem_map] at h1
    exact h1
  obtain ⟨hcan, hchk, hrd⟩ := hload (off + k + i) (by omega)
  rw [addr_add_add, addr_add_add, ← Nat.add_assoc]
  refine ⟨hcan, hchk, ?_⟩
  rw [hrd, Nat.add_assoc, h.2 (k + i) (by omega), hel, byteToU8_toBitVec]

#trjitt_verify_axioms ExtFastAt.of_emittedAt
#trjitt_verify_axioms ExtFastAt.of_applyX64Rel32Fixups
#trjitt_verify_axioms insnAt_of_sliceAt

/-- A conditional jump at `k`, of either width, that falls through to `kf` and jumps to `kt`. -/
def JccP (P : Nat → List Byte → Prop) (k : Nat) (cc : X64Cond) (kf kt : Nat) : Prop :=
  (∃ off : Int8, P k (jccRel8 cc off) ∧ k + 2 = kf ∧
    BitVec.ofNat 64 kf + off.toBitVec.signExtend 64 = BitVec.ofNat 64 kt) ∨
  (∃ off : Int32, P k (jccRel32 cc off) ∧ k + 6 = kf ∧
    BitVec.ofNat 64 kf + off.toBitVec.signExtend 64 = BitVec.ofNat 64 kt)

/-- An unconditional jump at `k`, of either width, to `kt`. -/
def JmpP (P : Nat → List Byte → Prop) (k kt : Nat) : Prop :=
  (∃ off : Int8, P k (jmpRel8 off) ∧
    BitVec.ofNat 64 (k + 2) + off.toBitVec.signExtend 64 = BitVec.ofNat 64 kt) ∨
  (∃ off : Int32, P k (jmpRel32 off) ∧
    BitVec.ofNat 64 (k + 5) + off.toBitVec.signExtend 64 = BitVec.ofNat 64 kt)

theorem JccP.imp {P Q : Nat → List Byte → Prop} {k : Nat} {cc : X64Cond} {kf kt : Nat}
    (h : ∀ k bs, P k bs → Q k bs) : JccP P k cc kf kt → JccP Q k cc kf kt
  | .inl ⟨off, c, r⟩ => .inl ⟨off, h _ _ c, r⟩
  | .inr ⟨off, c, r⟩ => .inr ⟨off, h _ _ c, r⟩

theorem JmpP.imp {P Q : Nat → List Byte → Prop} {k kt : Nat}
    (h : ∀ k bs, P k bs → Q k bs) : JmpP P k kt → JmpP Q k kt
  | .inl ⟨off, c, r⟩ => .inl ⟨off, h _ _ c, r⟩
  | .inr ⟨off, c, r⟩ => .inr ⟨off, h _ _ c, r⟩

/-- The table search loop: head at `h`, body at `b`, first instruction after the loop at `d`.
    `r13 = lo`, `r12 = hi`, `r14 = mid`, `r11` is the table. -/
structure LoopCode (P : Nat → List Byte → Prop) (h b d : Nat) : Prop where
  cmp_lh  : P h (alu64rr .cmp r13 r12)
  jae     : JccP P (h + 3) .ae b d
  mov_mid : P b (Trjitt.Emit.X64Encoder.mov64rr r14 r12)
  sub_mid : P (b + 3) (alu64rr .sub r14 r13)
  shr_mid : P (b + 6) (Trjitt.Emit.X64Encoder.shift64imm .shr r14 1)
  add_mid : P (b + 10) (alu64rr .add r14 r13)
  mov_ix  : P (b + 13) (Trjitt.Emit.X64Encoder.mov64rr r10 r14)
  shl_ix  : P (b + 16) (Trjitt.Emit.X64Encoder.shift64imm .shl r10 5)
  add_ix  : P (b + 20) (alu64rr .add r10 r11)
  load_vm : P (b + 23) (Trjitt.Emit.X64Encoder.mov64rm r10 r10 0)
  cmp_vm  : P (b + 26) (alu64rr .cmp rax r10)
  cmovb   : P (b + 29) (cmovcc64rr .b r12 r14)
  lea_inc : P (b + 33) (lea64Disp r14 r14 1)
  cmovae  : P (b + 37) (cmovcc64rr .ae r13 r14)
  jmp     : JmpP P (b + 41) h

theorem LoopCode.imp {P Q : Nat → List Byte → Prop} {h b d : Nat} (hi : ∀ k bs, P k bs → Q k bs)
    (c : LoopCode P h b d) : LoopCode Q h b d := by
  cases c
  constructor <;> first
    | (apply hi; assumption)
    | (apply JccP.imp hi; assumption)
    | (apply JmpP.imp hi; assumption)

/-- The bounds test of the entry at `r13`: falls through to `k + 26` when
    `[rax, rax + rcx)` lies inside it, with `r10 = rax - vm_addr`, else jumps to `kt`. -/
structure CheckCode (P : Nat → List Byte → Prop) (k kt : Nat) : Prop where
  mov_off : P k (Trjitt.Emit.X64Encoder.mov64rr r10 rax)
  load_vm : P (k + 3) (Trjitt.Emit.X64Encoder.mov64rm r14 r13 0)
  sub_off : P (k + 7) (alu64rr .sub r10 r14)
  jb_low  : JccP P (k + 10) .b (k + 12) kt
  load_ln : P (k + 12) (Trjitt.Emit.X64Encoder.mov64rm r14 r13 8)
  sub_ln  : P (k + 16) (alu64rr .sub r14 rcx)
  jb_ln   : JccP P (k + 19) .b (k + 21) kt
  cmp_off : P (k + 21) (alu64rr .cmp r10 r14)
  ja_off  : JccP P (k + 24) .a (k + 26) kt

theorem CheckCode.imp {P Q : Nat → List Byte → Prop} {k kt : Nat} (hi : ∀ k bs, P k bs → Q k bs)
    (c : CheckCode P k kt) : CheckCode Q k kt := by
  cases c
  constructor <;> first | (apply hi; assumption) | (apply JccP.imp hi; assumption)

/-- `dst := ctx + 4 * page`, with the address in `rax`: 17 bytes. -/
structure SlotCode (P : Nat → List Byte → Prop) (k : Nat) (dst ctx : X64Reg) : Prop where
  mov_a  : P k (Trjitt.Emit.X64Encoder.mov64rr dst rax)
  shr_a  : P (k + 3) (Trjitt.Emit.X64Encoder.shift64imm .shr dst 11)
  and_a  : P (k + 7) (alu32ri32 .and dst 0x7FC)
  add_a  : P (k + 14) (alu64rr .add dst ctx)

theorem SlotCode.imp {P Q : Nat → List Byte → Prop} {k : Nat} {dst ctx : X64Reg}
    (hi : ∀ k bs, P k bs → Q k bs) (c : SlotCode P k dst ctx) : SlotCode Q k dst ctx :=
  ⟨hi _ _ c.1, hi _ _ c.2, hi _ _ c.3, hi _ _ c.4⟩

/-- One 16-bit guess-way probe starting at `k0`, reading `disp` (`0x118` or `0x11A`),
    falling through to `k0 + (if w then 83 else 69)` on hit or jumping to `kt` on miss. -/
structure GuessWayCode (P : Nat → List Byte → Prop) (w q : Bool) (k0 : Nat) (disp : Int32) (kt : Nat) : Prop where
  ctx0  : P k0 (Trjitt.Emit.X64Encoder.mov64rm r11 rsp (ctxDisp1 q))
  slot  : SlotCode P (k0 + 5) r10 r11
  guess : P (k0 + 22) (Trjitt.Emit.X64Encoder.movzx16rm r10 r10 disp)
  cmp_g : P (k0 + 30) (cmp64rm r10 r11 0x110)
  jae_g : JccP P (k0 + 37) .ae (k0 + 39) kt
  shl_g : P (k0 + 39) (Trjitt.Emit.X64Encoder.shift64imm .shl r10 5)
  add_g : P (k0 + 43) (add64rm r10 r11 0x108)
  mov_g : P (k0 + 50) (Trjitt.Emit.X64Encoder.mov64rr r11 rax)
  sub_g : P (k0 + 53) (sub64rm r11 r10 0)
  jb_g  : JccP P (k0 + 56) .b (k0 + 58) kt
  end_g : P (k0 + 58) (alu64rr .add r11 rcx)
  jc_g  : JccP P (k0 + 61) .b (k0 + 63) kt
  len_g : P (k0 + 63) (cmp64rm r11 r10 8)
  ja_g  : JccP P (k0 + 67) .a (k0 + 69) kt
  fl_g  : w = true → P (k0 + 69) (Trjitt.Emit.X64Encoder.mov32rm r11 r10 24)
  and_g : w = true → P (k0 + 73) (alu32ri32 .and r11 3)
  one_g : w = true → P (k0 + 77) (alu32ri32 .cmp r11 1)
  jne_g : w = true → JccP P (k0 + 81) .ne (k0 + 83) kt

theorem GuessWayCode.imp {P Q : Nat → List Byte → Prop} {w q : Bool} {k0 : Nat} {disp : Int32} {kt : Nat}
    (hi : ∀ k bs, P k bs → Q k bs) (c : GuessWayCode P w q k0 disp kt) : GuessWayCode Q w q k0 disp kt := by
  cases c
  constructor <;> first
    | (apply hi; assumption)
    | (apply JccP.imp hi; assumption)
    | (apply SlotCode.imp hi; assumption)
    | (intro hw; apply hi; solve_by_elim)
    | (intro hw; apply JccP.imp hi; solve_by_elim)

/-- Both 16-bit guess ways (`row0` at `+0x118`, `row1` at `+0x11A` with rotate-swap on hit). -/
structure GuessCode (P : Nat → List Byte → Prop) (w : Bool) (q : Bool) : Prop where
  push11   : P 0 (Trjitt.Emit.X64Encoder.push64 r11)
  push10   : P 2 (Trjitt.Emit.X64Encoder.push64 r10)
  way0     : GuessWayCode P w q 4 0x118 (way1Off w)
  rsub0    : P (guessTail w) (sub64rm rax r10 0)
  radd0    : P (guessTail w + 3) (add64rm rax r10 16)
  rpop10_0 : P (guessTail w + 7) (Trjitt.Emit.X64Encoder.pop64 r10)
  rpop11_0 : P (guessTail w + 9) (Trjitt.Emit.X64Encoder.pop64 r11)
  rret0    : P (guessTail w + 11) Trjitt.Emit.X64Encoder.ret
  way1     : GuessWayCode P w q (way1Off w) 0x11A (slowOff w)
  sv_va1   : P (guessTail1 w) (Trjitt.Emit.X64Encoder.mov64rr r11 rax)
  rsub1    : P (guessTail1 w + 3) (sub64rm rax r10 0)
  radd1    : P (guessTail1 w + 6) (add64rm rax r10 16)
  shr_s1   : P (guessTail1 w + 10) (Trjitt.Emit.X64Encoder.shift64imm .shr r11 11)
  and_s1   : P (guessTail1 w + 14) (alu32ri32 .and r11 0x7FC)
  ctx_s1   : P (guessTail1 w + 21) (add64rm r11 rsp (ctxDisp1 q))
  ld_w1    : P (guessTail1 w + 26) (Trjitt.Emit.X64Encoder.mov32rm r10 r11 0x118)
  ror_w1   : P (guessTail1 w + 33) (ror32ri8 r10 16)
  st_w1    : P (guessTail1 w + 37) (Trjitt.Emit.X64Encoder.mov32mr r11 0x118 r10)
  rpop10_1 : P (guessTail1 w + 44) (Trjitt.Emit.X64Encoder.pop64 r10)
  rpop11_1 : P (guessTail1 w + 46) (Trjitt.Emit.X64Encoder.pop64 r11)
  rret1    : P (guessTail1 w + 48) Trjitt.Emit.X64Encoder.ret

theorem GuessCode.imp {P Q : Nat → List Byte → Prop} {w q : Bool} (hi : ∀ k bs, P k bs → Q k bs)
    (c : GuessCode P w q) : GuessCode Q w q := by
  cases c
  constructor <;> first
    | (apply hi; assumption)
    | (apply GuessWayCode.imp hi; assumption)

/-- Every instruction of the fast path, at its offset. The search starts at `slowOff w`, its hit
    return at `extFastTail w`, the two restore entries of the fall-through at `+ 18` and `+ 24`. -/
structure ExtFastCode (P : Nat → List Byte → Prop) (w : Bool) (q : Bool := false) : Prop where
  front    : GuessCode P w q
  ctx1     : P (slowOff w) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp (ctxDisp1 q))
  count1   : P (slowOff w + 5) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 0x110)
  test_cnt : P (slowOff w + 12) (Trjitt.Emit.X64Encoder.test64rr r11 r11)
  je_cnt   : JccP P (slowOff w + 15) .e (slowOff w + 21) (extFastTail w + 24)
  ctx2     : P (slowOff w + 21) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp (ctxDisp1 q))
  ptr      : P (slowOff w + 26) (Trjitt.Emit.X64Encoder.mov64rm r11 r11 0x108)
  test_ptr : P (slowOff w + 33) (Trjitt.Emit.X64Encoder.test64rr r11 r11)
  je_ptr   : JccP P (slowOff w + 36) .e (slowOff w + 42) (extFastTail w + 24)
  cmp_low  : P (slowOff w + 42) (cmp64rm rax r11 0)
  jb_low   : JccP P (slowOff w + 45) .b (slowOff w + 51) (extFastTail w + 24)
  push12   : P (slowOff w + 51) (Trjitt.Emit.X64Encoder.push64 r12)
  push13   : P (slowOff w + 53) (Trjitt.Emit.X64Encoder.push64 r13)
  push14   : P (slowOff w + 55) (Trjitt.Emit.X64Encoder.push64 r14)
  ctx3     : P (slowOff w + 57) (Trjitt.Emit.X64Encoder.mov64rm r12 rsp (ctxDisp2 q))
  count2   : P (slowOff w + 62) (Trjitt.Emit.X64Encoder.mov64rm r12 r12 0x110)
  zero_lo  : P (slowOff w + 70) (alu32rr .xor r13 r13)
  loop     : LoopCode P (slowOff w + 73) (slowOff w + 78) (slowOff w + 121)
  test_lo  : P (slowOff w + 121) (Trjitt.Emit.X64Encoder.test64rr r13 r13)
  je_lo    : JccP P (slowOff w + 124) .e (slowOff w + 130) (extFastTail w + 18)
  dec      : P (slowOff w + 130) (alu64ri32 .sub r13 1)
  mov_ix   : P (slowOff w + 134) (Trjitt.Emit.X64Encoder.mov64rr r12 r13)
  shl_ix   : P (slowOff w + 137) (Trjitt.Emit.X64Encoder.shift64imm .shl r13 5)
  add_ix   : P (slowOff w + 141) (alu64rr .add r13 r11)
  check2   : CheckCode P (slowOff w + 144) (extFastTail w + 18)
  cmp_64k  : P (slowOff w + 170) (alu64ri32 .cmp r12 0x10000)
  jae_64k  : JccP P (slowOff w + 177) .ae (slowOff w + 179) (slowOff w + 222)
  ctx4     : P (slowOff w + 179) (Trjitt.Emit.X64Encoder.mov64rm r11 rsp (ctxDisp2 q))
  slot2    : SlotCode P (slowOff w + 184) r14 r11
  ld_old   : P (slowOff w + 201) (Trjitt.Emit.X64Encoder.mov32rm r11 r14 0x118)
  shl_old  : P (slowOff w + 208) (Trjitt.Emit.X64Encoder.shift32imm .shl r11 16)
  or_new   : P (slowOff w + 212) (alu32rr .or r11 r12)
  remember : P (slowOff w + 215) (Trjitt.Emit.X64Encoder.mov32mr r14 0x118 r11)
  load_fl  : w = true → P (slowOff w + 222) (Trjitt.Emit.X64Encoder.mov32rm r14 r13 24)
  and3     : w = true → P (slowOff w + 226) (alu32ri32 .and r14 3)
  cmp1     : w = true → P (slowOff w + 230) (alu32ri32 .cmp r14 1)
  jne_fl   : w = true → JccP P (slowOff w + 234) .ne (extFastTail w) (extFastTail w + 18)
  load_hp  : P (extFastTail w) (Trjitt.Emit.X64Encoder.mov64rm rax r13 16)
  add_hp   : P (extFastTail w + 4) (alu64rr .add rax r10)
  hpop14   : P (extFastTail w + 7) (Trjitt.Emit.X64Encoder.pop64 r14)
  hpop13   : P (extFastTail w + 9) (Trjitt.Emit.X64Encoder.pop64 r13)
  hpop12   : P (extFastTail w + 11) (Trjitt.Emit.X64Encoder.pop64 r12)
  hpop10   : P (extFastTail w + 13) (Trjitt.Emit.X64Encoder.pop64 r10)
  hpop11   : P (extFastTail w + 15) (Trjitt.Emit.X64Encoder.pop64 r11)
  hret     : P (extFastTail w + 17) Trjitt.Emit.X64Encoder.ret
  fpop14   : P (extFastTail w + 18) (Trjitt.Emit.X64Encoder.pop64 r14)
  fpop13   : P (extFastTail w + 20) (Trjitt.Emit.X64Encoder.pop64 r13)
  fpop12   : P (extFastTail w + 22) (Trjitt.Emit.X64Encoder.pop64 r12)
  fpop10   : P (extFastTail w + 24) (Trjitt.Emit.X64Encoder.pop64 r10)
  fpop11   : P (extFastTail w + 26) (Trjitt.Emit.X64Encoder.pop64 r11)

theorem ExtFastCode.imp {P Q : Nat → List Byte → Prop} {w q : Bool} (hi : ∀ k bs, P k bs → Q k bs)
    (c : ExtFastCode P w q) : ExtFastCode Q w q := by
  cases c
  constructor <;> first
    | (apply hi; assumption)
    | (apply JccP.imp hi; assumption)
    | (apply JmpP.imp hi; assumption)
    | (apply CheckCode.imp hi; assumption)
    | (apply SlotCode.imp hi; assumption)
    | (apply GuessCode.imp hi; assumption)
    | (apply LoopCode.imp hi; assumption)
    | (intro hw; apply hi; solve_by_elim)
    | (intro hw; apply JccP.imp hi; solve_by_elim)

/-- Bytes of a jump in a list: opcode bytes, resolved displacement. -/
theorem jcc8P {P : Nat → List Byte → Prop} {k : Nat} {cc : X64Cond} {kf kt : Nat} (off : Int8)
    (c : P k (jccRel8 cc off)) (hf : k + 2 = kf)
    (ht : BitVec.ofNat 64 kf + off.toBitVec.signExtend 64 = BitVec.ofNat 64 kt) :
    JccP P k cc kf kt := .inl ⟨off, c, hf, ht⟩

theorem jcc32P {P : Nat → List Byte → Prop} {k : Nat} {cc : X64Cond} {kf kt : Nat} (off : Int32)
    (c : P k (jccRel32 cc off)) (hf : k + 6 = kf)
    (ht : BitVec.ofNat 64 kf + off.toBitVec.signExtend 64 = BitVec.ofNat 64 kt) :
    JccP P k cc kf kt := .inr ⟨off, c, hf, ht⟩

theorem jmp8P {P : Nat → List Byte → Prop} {k kt : Nat} (off : Int8) (c : P k (jmpRel8 off))
    (ht : BitVec.ofNat 64 (k + 2) + off.toBitVec.signExtend 64 = BitVec.ofNat 64 kt) :
    JmpP P k kt := .inl ⟨off, c, ht⟩

theorem jmp32P {P : Nat → List Byte → Prop} {k kt : Nat} (off : Int32) (c : P k (jmpRel32 off))
    (ht : BitVec.ofNat 64 (k + 5) + off.toBitVec.signExtend 64 = BitVec.ofNat 64 kt) :
    JmpP P k kt := .inr ⟨off, c, ht⟩

/-- Every instruction of the fast path is in place where its bytes are loaded. -/
theorem extFastCode_of_at {feat : Features} {s : State} {env : HostEnv} {buf : ByteArray}
    {off : Nat} {w q : Bool} (hload : CodeBuf.LoadedX64 feat s env.code.base buf)
    (hlen : buf.size ≤ env.code.len) (h : ExtFastAt w buf off q) :
    ExtFastCode (InsnAt feat s env off) w q := by
  have P := insnAt_of_sliceAt hload hlen h
  cases w
  · cases q <;> exact
    { front := by exact
        { push11 := P _ _ (by decide +kernel) (by decide +kernel)
          push10 := P _ _ (by decide +kernel) (by decide +kernel)
          way0 := by exact
            { ctx0 := P _ _ (by decide +kernel) (by decide +kernel)
              slot := ⟨P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel)⟩
              guess := P _ _ (by decide +kernel) (by decide +kernel)
              cmp_g := P _ _ (by decide +kernel) (by decide +kernel)
              jae_g := jcc8P (42) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              shl_g := P _ _ (by decide +kernel) (by decide +kernel)
              add_g := P _ _ (by decide +kernel) (by decide +kernel)
              mov_g := P _ _ (by decide +kernel) (by decide +kernel)
              sub_g := P _ _ (by decide +kernel) (by decide +kernel)
              jb_g := jcc8P (23) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              end_g := P _ _ (by decide +kernel) (by decide +kernel)
              jc_g := jcc8P (18) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              len_g := P _ _ (by decide +kernel) (by decide +kernel)
              ja_g := jcc8P (12) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              fl_g := fun h => by cases h
              and_g := fun h => by cases h
              one_g := fun h => by cases h
              jne_g := fun h => by cases h }
          rsub0 := P _ _ (by decide +kernel) (by decide +kernel)
          radd0 := P _ _ (by decide +kernel) (by decide +kernel)
          rpop10_0 := P _ _ (by decide +kernel) (by decide +kernel)
          rpop11_0 := P _ _ (by decide +kernel) (by decide +kernel)
          rret0 := P _ _ (by decide +kernel) (by decide +kernel)
          way1 := by exact
            { ctx0 := P _ _ (by decide +kernel) (by decide +kernel)
              slot := ⟨P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel)⟩
              guess := P _ _ (by decide +kernel) (by decide +kernel)
              cmp_g := P _ _ (by decide +kernel) (by decide +kernel)
              jae_g := jcc8P (79) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              shl_g := P _ _ (by decide +kernel) (by decide +kernel)
              add_g := P _ _ (by decide +kernel) (by decide +kernel)
              mov_g := P _ _ (by decide +kernel) (by decide +kernel)
              sub_g := P _ _ (by decide +kernel) (by decide +kernel)
              jb_g := jcc8P (60) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              end_g := P _ _ (by decide +kernel) (by decide +kernel)
              jc_g := jcc8P (55) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              len_g := P _ _ (by decide +kernel) (by decide +kernel)
              ja_g := jcc8P (49) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              fl_g := fun h => by cases h
              and_g := fun h => by cases h
              one_g := fun h => by cases h
              jne_g := fun h => by cases h }
          sv_va1 := P _ _ (by decide +kernel) (by decide +kernel)
          rsub1 := P _ _ (by decide +kernel) (by decide +kernel)
          radd1 := P _ _ (by decide +kernel) (by decide +kernel)
          shr_s1 := P _ _ (by decide +kernel) (by decide +kernel)
          and_s1 := P _ _ (by decide +kernel) (by decide +kernel)
          ctx_s1 := P _ _ (by decide +kernel) (by decide +kernel)
          ld_w1 := P _ _ (by decide +kernel) (by decide +kernel)
          ror_w1 := P _ _ (by decide +kernel) (by decide +kernel)
          st_w1 := P _ _ (by decide +kernel) (by decide +kernel)
          rpop10_1 := P _ _ (by decide +kernel) (by decide +kernel)
          rpop11_1 := P _ _ (by decide +kernel) (by decide +kernel)
          rret1 := P _ _ (by decide +kernel) (by decide +kernel) }
      ctx1 := P _ _ (by decide +kernel) (by decide +kernel)
      count1 := P _ _ (by decide +kernel) (by decide +kernel)
      test_cnt := P _ _ (by decide +kernel) (by decide +kernel)
      je_cnt := jcc32P (225) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      ctx2 := P _ _ (by decide +kernel) (by decide +kernel)
      ptr := P _ _ (by decide +kernel) (by decide +kernel)
      test_ptr := P _ _ (by decide +kernel) (by decide +kernel)
      je_ptr := jcc32P (204) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      cmp_low := P _ _ (by decide +kernel) (by decide +kernel)
      jb_low := jcc32P (195) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      push12 := P _ _ (by decide +kernel) (by decide +kernel)
      push13 := P _ _ (by decide +kernel) (by decide +kernel)
      push14 := P _ _ (by decide +kernel) (by decide +kernel)
      ctx3 := P _ _ (by decide +kernel) (by decide +kernel)
      count2 := P _ _ (by decide +kernel) (by decide +kernel)
      zero_lo := P _ _ (by decide +kernel) (by decide +kernel)
      loop := by exact
        { cmp_lh := P _ _ (by decide +kernel) (by decide +kernel)
          jae := jcc8P (43) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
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
          jmp := jmp8P (-48) (P _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel) }
      test_lo := P _ _ (by decide +kernel) (by decide +kernel)
      je_lo := jcc32P (110) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      dec := P _ _ (by decide +kernel) (by decide +kernel)
      mov_ix := P _ _ (by decide +kernel) (by decide +kernel)
      shl_ix := P _ _ (by decide +kernel) (by decide +kernel)
      add_ix := P _ _ (by decide +kernel) (by decide +kernel)
      check2 := by exact
        { mov_off := P _ _ (by decide +kernel) (by decide +kernel)
          load_vm := P _ _ (by decide +kernel) (by decide +kernel)
          sub_off := P _ _ (by decide +kernel) (by decide +kernel)
          jb_low := jcc8P (84) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          load_ln := P _ _ (by decide +kernel) (by decide +kernel)
          sub_ln := P _ _ (by decide +kernel) (by decide +kernel)
          jb_ln := jcc8P (75) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          cmp_off := P _ _ (by decide +kernel) (by decide +kernel)
          ja_off := jcc8P (70) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) }
      cmp_64k := P _ _ (by decide +kernel) (by decide +kernel)
      jae_64k := jcc8P (43) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      ctx4 := P _ _ (by decide +kernel) (by decide +kernel)
      slot2 := ⟨P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel)⟩
      ld_old := P _ _ (by decide +kernel) (by decide +kernel)
      shl_old := P _ _ (by decide +kernel) (by decide +kernel)
      or_new := P _ _ (by decide +kernel) (by decide +kernel)
      remember := P _ _ (by decide +kernel) (by decide +kernel)
      load_fl := fun h => by cases h
      and3 := fun h => by cases h
      cmp1 := fun h => by cases h
      jne_fl := fun h => by cases h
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
      fpop11 := P _ _ (by decide +kernel) (by decide +kernel) }
  · cases q <;> exact
    { front := by exact
        { push11 := P _ _ (by decide +kernel) (by decide +kernel)
          push10 := P _ _ (by decide +kernel) (by decide +kernel)
          way0 := by exact
            { ctx0 := P _ _ (by decide +kernel) (by decide +kernel)
              slot := ⟨P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel)⟩
              guess := P _ _ (by decide +kernel) (by decide +kernel)
              cmp_g := P _ _ (by decide +kernel) (by decide +kernel)
              jae_g := jcc8P (56) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              shl_g := P _ _ (by decide +kernel) (by decide +kernel)
              add_g := P _ _ (by decide +kernel) (by decide +kernel)
              mov_g := P _ _ (by decide +kernel) (by decide +kernel)
              sub_g := P _ _ (by decide +kernel) (by decide +kernel)
              jb_g := jcc8P (37) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              end_g := P _ _ (by decide +kernel) (by decide +kernel)
              jc_g := jcc8P (32) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              len_g := P _ _ (by decide +kernel) (by decide +kernel)
              ja_g := jcc8P (26) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              fl_g := fun _ => P _ _ (by decide +kernel) (by decide +kernel)
              and_g := fun _ => P _ _ (by decide +kernel) (by decide +kernel)
              one_g := fun _ => P _ _ (by decide +kernel) (by decide +kernel)
              jne_g := fun _ => jcc8P (12) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) }
          rsub0 := P _ _ (by decide +kernel) (by decide +kernel)
          radd0 := P _ _ (by decide +kernel) (by decide +kernel)
          rpop10_0 := P _ _ (by decide +kernel) (by decide +kernel)
          rpop11_0 := P _ _ (by decide +kernel) (by decide +kernel)
          rret0 := P _ _ (by decide +kernel) (by decide +kernel)
          way1 := by exact
            { ctx0 := P _ _ (by decide +kernel) (by decide +kernel)
              slot := ⟨P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel)⟩
              guess := P _ _ (by decide +kernel) (by decide +kernel)
              cmp_g := P _ _ (by decide +kernel) (by decide +kernel)
              jae_g := jcc8P (93) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              shl_g := P _ _ (by decide +kernel) (by decide +kernel)
              add_g := P _ _ (by decide +kernel) (by decide +kernel)
              mov_g := P _ _ (by decide +kernel) (by decide +kernel)
              sub_g := P _ _ (by decide +kernel) (by decide +kernel)
              jb_g := jcc8P (74) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              end_g := P _ _ (by decide +kernel) (by decide +kernel)
              jc_g := jcc8P (69) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              len_g := P _ _ (by decide +kernel) (by decide +kernel)
              ja_g := jcc8P (63) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
              fl_g := fun _ => P _ _ (by decide +kernel) (by decide +kernel)
              and_g := fun _ => P _ _ (by decide +kernel) (by decide +kernel)
              one_g := fun _ => P _ _ (by decide +kernel) (by decide +kernel)
              jne_g := fun _ => jcc8P (49) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) }
          sv_va1 := P _ _ (by decide +kernel) (by decide +kernel)
          rsub1 := P _ _ (by decide +kernel) (by decide +kernel)
          radd1 := P _ _ (by decide +kernel) (by decide +kernel)
          shr_s1 := P _ _ (by decide +kernel) (by decide +kernel)
          and_s1 := P _ _ (by decide +kernel) (by decide +kernel)
          ctx_s1 := P _ _ (by decide +kernel) (by decide +kernel)
          ld_w1 := P _ _ (by decide +kernel) (by decide +kernel)
          ror_w1 := P _ _ (by decide +kernel) (by decide +kernel)
          st_w1 := P _ _ (by decide +kernel) (by decide +kernel)
          rpop10_1 := P _ _ (by decide +kernel) (by decide +kernel)
          rpop11_1 := P _ _ (by decide +kernel) (by decide +kernel)
          rret1 := P _ _ (by decide +kernel) (by decide +kernel) }
      ctx1 := P _ _ (by decide +kernel) (by decide +kernel)
      count1 := P _ _ (by decide +kernel) (by decide +kernel)
      test_cnt := P _ _ (by decide +kernel) (by decide +kernel)
      je_cnt := jcc32P (239) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      ctx2 := P _ _ (by decide +kernel) (by decide +kernel)
      ptr := P _ _ (by decide +kernel) (by decide +kernel)
      test_ptr := P _ _ (by decide +kernel) (by decide +kernel)
      je_ptr := jcc32P (218) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      cmp_low := P _ _ (by decide +kernel) (by decide +kernel)
      jb_low := jcc32P (209) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      push12 := P _ _ (by decide +kernel) (by decide +kernel)
      push13 := P _ _ (by decide +kernel) (by decide +kernel)
      push14 := P _ _ (by decide +kernel) (by decide +kernel)
      ctx3 := P _ _ (by decide +kernel) (by decide +kernel)
      count2 := P _ _ (by decide +kernel) (by decide +kernel)
      zero_lo := P _ _ (by decide +kernel) (by decide +kernel)
      loop := by exact
        { cmp_lh := P _ _ (by decide +kernel) (by decide +kernel)
          jae := jcc8P (43) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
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
          jmp := jmp8P (-48) (P _ _ (by decide +kernel) (by decide +kernel)) (by decide +kernel) }
      test_lo := P _ _ (by decide +kernel) (by decide +kernel)
      je_lo := jcc32P (124) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      dec := P _ _ (by decide +kernel) (by decide +kernel)
      mov_ix := P _ _ (by decide +kernel) (by decide +kernel)
      shl_ix := P _ _ (by decide +kernel) (by decide +kernel)
      add_ix := P _ _ (by decide +kernel) (by decide +kernel)
      check2 := by exact
        { mov_off := P _ _ (by decide +kernel) (by decide +kernel)
          load_vm := P _ _ (by decide +kernel) (by decide +kernel)
          sub_off := P _ _ (by decide +kernel) (by decide +kernel)
          jb_low := jcc8P (98) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          load_ln := P _ _ (by decide +kernel) (by decide +kernel)
          sub_ln := P _ _ (by decide +kernel) (by decide +kernel)
          jb_ln := jcc8P (89) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
          cmp_off := P _ _ (by decide +kernel) (by decide +kernel)
          ja_off := jcc8P (84) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel) }
      cmp_64k := P _ _ (by decide +kernel) (by decide +kernel)
      jae_64k := jcc8P (43) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
      ctx4 := P _ _ (by decide +kernel) (by decide +kernel)
      slot2 := ⟨P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel), P _ _ (by decide +kernel) (by decide +kernel)⟩
      ld_old := P _ _ (by decide +kernel) (by decide +kernel)
      shl_old := P _ _ (by decide +kernel) (by decide +kernel)
      or_new := P _ _ (by decide +kernel) (by decide +kernel)
      remember := P _ _ (by decide +kernel) (by decide +kernel)
      load_fl := fun _ => P _ _ (by decide +kernel) (by decide +kernel)
      and3 := fun _ => P _ _ (by decide +kernel) (by decide +kernel)
      cmp1 := fun _ => P _ _ (by decide +kernel) (by decide +kernel)
      jne_fl := fun _ => jcc8P (18) (P _ _ (by decide +kernel) (by decide +kernel)) rfl (by decide +kernel)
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
      fpop11 := P _ _ (by decide +kernel) (by decide +kernel) }

#trjitt_verify_axioms extFastCode_of_at

/-! ## 2. Steps -/

private theorem checkAccess_rip_rf_fast (feat : Features) (s : State) (sp : HostSpan)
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

/-- `SUB r64, [base + disp]` decodes. -/
theorem decode_sub64rm (feat : Features) (fetch : Nat → Option Byte) (dst base : X64Reg) (disp : Int32)
    (hf : FetchMatches fetch (Trjitt.Backend.X64EmitOps.sub64rm dst base disp)) :
    Decode.decode feat fetch =
      .ok ⟨.sub, 64,
           [.reg ⟨64, dst.val, false⟩,
            .mem ⟨none, some base.val, none, 1, Decode.sext 32 64 disp.toUInt32.toNat, false, false, 64⟩],
           (Trjitt.Backend.X64EmitOps.sub64rm dst base disp).length, none, false, none, false, 0⟩ := by
  have hlen := encodeMemRM_len_le dst.val base disp
  have hmlen : (Trjitt.Backend.X64EmitOps.sub64rm dst base disp).length =
      2 + (encodeMemRM dst.val base disp).length := by
    simp [Trjitt.Backend.X64EmitOps.sub64rm]; omega
  have hb0 := hf 0 (by omega); have hb1 := hf 1 (by omega)
  simp only [Trjitt.Backend.X64EmitOps.sub64rm, List.cons_append, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hb1
  have hrm_f : ∀ i (hi : i < (encodeMemRM dst.val base disp).length),
      fetch (2 + i) = some (encodeMemRM dst.val base disp)[i] := by
    intro i hi; have h2 := hf (i + 2) (by omega)
    simpa [Trjitt.Backend.X64EmitOps.sub64rm, Nat.add_comm] using h2
  have hb2 := hrm_f 0 (by omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  have ⟨hrm, hreg⟩ := decodeRM_encodeMemRM fetch { rex := (rexByte true (dst.val ≥ 8) false (base.val ≥ 8)).toNat }
    2 dst.val base disp rfl rfl (by simp [pfx_x_rexByte]) (by simp [pfx_b_rexByte]) (by omega) hrm_f
  trjitt_x86_decode
  simp [hreg, hmlen, reg_recombine_prop]

namespace K

variable {prof : Profile} {pk : BitVec 32} {df : Bool} {s : State} {e : Addr} {k : Nat}
  {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}

/-- `JMP rel8`. -/
theorem jmp8 (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (off : Int8) (k' kt : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (jmpRel8 off))
    (hkt : Addr.add e k' + off.toBitVec.signExtend 64 = Addr.add e kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true)
    (hk : k + 2 = k' := by rfl) :
    ExecSteps prof 1 s (fun s' => Is pk df s' ⟨Addr.add e kt, g, mem, vec, cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_jmpRel8 prof.feat f off) ?_
  have hsext : BitVec.ofNat 64 (Decode.sext 8 64 off.toUInt8.toNat) = off.toBitVec.signExtend 64 :=
    decode_sext8_64_toNat off.toBitVec
  have hnext : Addr.add s.cpu.rip 2 = Addr.add e k' := rip_step hrip hk
  have hcan' : Addr.canonical prof.feat.la57
      (Addr.add s.cpu.rip 2 + off.toBitVec.signExtend 64) = true := by
    rw [hnext, hkt]; exact hcan
  trjitt_x86_req
  simp only [hsext, hcan', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨?_, rfl, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp only [hsext]
  rw [← hkt, ← hnext]

/-- `CMP r64, [base + disp]`. -/
theorem cmp64rm (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (a base : X64Reg)
    (disp : Int32) (k' : Nat) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Backend.X64EmitOps.cmp64rm a base disp))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 8 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hk : k + (Trjitt.Backend.X64EmitOps.cmp64rm a base disp).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g, mem, vec,
        decide ((g.get a).toNat < (rd64 mem (Addr.add sp.base off)).toNat),
        g.get a == rd64 mem (Addr.add sp.base off)⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_cmp64rm prof.feat f a base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.cmp, alu, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      checkAccess_rip_rf_fast prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, rfl, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [Rflags.arith, borrowSub, Bool.toNat, rd64]
  · simp only [Rflags.arith, setWidth_64_self, bitvec_sub_zero_bool, rd64]
    exact bitvec_sub_eq_zero_iff _ _

/-- `ADD r64, [base + disp]`. The zero flag after it tells whether the sum is 0. -/
theorem add64rm_zf (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst base : X64Reg)
    (disp : Int32) (k' : Nat) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Backend.X64EmitOps.add64rm dst base disp))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 8 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hk : k + (Trjitt.Backend.X64EmitOps.add64rm dst base disp).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => ∃ cf', Is pk df s'
      ⟨Addr.add e k', g.set dst (g.get dst + rd64 mem (Addr.add sp.base off)), mem, vec,
        cf',
        g.get dst + rd64 mem (Addr.add sp.base off) == 0⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_add64rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.add, alu, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      checkAccess_rip_rf_fast prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, _, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [rd64]
  · simp [Rflags.arith, rd64]

/-- `ADD r64, [base + disp]`. The flags after it are not tracked. -/
theorem add64rm_at (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst base : X64Reg)
    (disp : Int32) (k' : Nat) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Backend.X64EmitOps.add64rm dst base disp))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 8 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hk : k + (Trjitt.Backend.X64EmitOps.add64rm dst base disp).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨Addr.add e k', g.set dst (g.get dst + rd64 mem (Addr.add sp.base off)), mem, vec,
        cf', zf'⟩) :=
  (add64rm_zf h dst base disp k' sp off hc hperm hin hea hk).mono fun _ ⟨_, h⟩ => ⟨_, _, h⟩

/-- `SUB r64, [base + disp]`. -/
theorem sub64rm (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst base : X64Reg)
    (disp : Int32) (k' : Nat) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Backend.X64EmitOps.sub64rm dst base disp))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 8 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hk : k + (Trjitt.Backend.X64EmitOps.sub64rm dst base disp).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k', g.set dst (g.get dst - rd64 mem (Addr.add sp.base off)), mem, vec,
        decide ((g.get dst).toNat < (rd64 mem (Addr.add sp.base off)).toNat),
        g.get dst == rd64 mem (Addr.add sp.base off)⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_sub64rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.sub, alu, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (64 / 8 : Nat) = 8 by decide,
      checkAccess_rip_rf_fast prof.feat s sp .read _ off 8 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, ?_, ?_, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  · simp [rd64]
  · simp [Rflags.arith, borrowSub, Bool.toNat, rd64]
  · simp only [Rflags.arith, setWidth_64_self, bitvec_sub_zero_bool, rd64]
    exact bitvec_sub_eq_zero_iff _ _

theorem is_of_stateAt_fast {pk : BitVec 32} {df : Bool} {s s' : State} {rip rip' : Addr}
    {g g' : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
    (h : Is pk df s ⟨rip, g, mem, vec, cf, zf⟩) (hs : StateAt s s' rip' g') :
    ∃ cf' zf', Is pk df s' ⟨rip', g', mem, vec, cf', zf'⟩ :=
  ⟨s'.cpu.rflags.cf, s'.cpu.rflags.zf, hs.rip_eq, hs.gprs_eq,
    (congrArg (fun p => p.mm.mem) hs.proc_eq).trans h.mem, hs.vec_eq.trans h.vec,
    rfl, rfl, hs.tf_false, hs.ac_eq.trans h.ac, hs.df_eq.trans h.df,
    hs.pkru_eq.trans h.pkru, (congrArg (fun t => t.shstk) hs.thread_eq).trans h.shstk⟩

/-- `MOVZX r32, word [base + disp]`. -/
theorem movzx16rm (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst base : X64Reg)
    (disp : Int32) (k' : Nat) (sp : HostSpan) (off : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.movzx16rm dst base disp))
    (hperm : X86SpanPerm prof.feat s sp .read) (hin : off + 2 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hk : k + (Trjitt.Emit.X64Encoder.movzx16rm dst base disp).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Is pk df s'
      ⟨Addr.add e k',
        g.set dst ((ofBytesLE 16 (readBytes mem (Addr.add sp.base off) 2)).setWidth 64), mem, vec,
        cf, zf⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_movzx16rm prof.feat f dst base disp) ?_
  have hsext := decode_sext32_64_toNat disp.toUInt32
  have heq : disp.toUInt32.toBitVec = disp.toBitVec := rfl
  dsimp only [exec, Sem.movzx, readOp, memRef, effOffset, Prog.read]
  trjitt_x86_req
  have haddr : s.cpu.gpr.get base + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 disp.toUInt32.toNat) = Addr.add sp.base off := by
    simpa [hsext, heq] using hea
  rw [haddr, show (16 / 8 : Nat) = 2 by decide,
      checkAccess_rip_rf_fast prof.feat s sp .read _ off 2 _ false hac hperm hin]
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl, htf, hac, rfl, rfl, hss⟩⟩
  simp

/-- `ROR r32, imm8` (flags untracked). -/
theorem ror32ri8_at (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg)
    (imm : UInt8) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (ror32ri8 dst imm))
    (hk : k + (ror32ri8 dst imm).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨Addr.add e k',
        g.set dst ((((g.get dst).setWidth 32).rotateRight (imm.toNat % 32)).setWidth 64), mem, vec,
        cf', zf'⟩) := by
  refine (step_ror32ri8 prof s dst imm h.tf (by rw [h.rip]; exact hc)).mono fun s' hs => ?_
  have h' := is_of_stateAt_fast h hs
  rwa [rip_step h.rip hk, h.gpr] at h'

/-- `SHL r32, imm8` (flags untracked). -/
theorem shl32imm_at (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst : X64Reg)
    (imm : UInt8) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (Trjitt.Emit.X64Encoder.shift32imm .shl dst imm))
    (hk : k + (Trjitt.Emit.X64Encoder.shift32imm .shl dst imm).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨Addr.add e k',
        g.set dst ((evalX64Shift .shl ((g.get dst).setWidth 32) (imm.toNat % 32)).setWidth 64), mem,
        vec, cf', zf'⟩) := by
  refine (Trjitt.Backend.IndexedWinGuard.step_shift32imm_ac prof s .shl dst imm h.tf h.ac
    (by rw [h.rip]; exact hc)).mono fun s' hs => ?_
  have h' := is_of_stateAt_fast h hs.base
  rwa [rip_step h.rip hk, h.gpr] at h'

/-- `OR r32, r32` (flags untracked). -/
theorem or32rr_at (h : Is pk df s ⟨Addr.add e k, g, mem, vec, cf, zf⟩) (dst src : X64Reg) (k' : Nat)
    (hc : BytesAt prof.feat s (Addr.add e k) (alu32rr .or dst src))
    (hk : k + (alu32rr .or dst src).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => ∃ cf' zf', Is pk df s'
      ⟨Addr.add e k',
        g.set dst (((g.get dst).setWidth 32 ||| (g.get src).setWidth 32).setWidth 64), mem, vec,
        cf', zf'⟩) := by
  kit_open h
  rw [← hrip] at hc
  refine ExecSteps.one_of_bytesAt htf hc (fun f => decode_alu32rr prof.feat f .or dst src) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_, rfl, _, _, ⟨rip_step hrip hk, ?_, rfl, rfl, rfl, rfl, by simp [Rflags.arith, htf],
    by simp [Rflags.arith, hac], by simp [Rflags.arith], rfl, hss⟩⟩
  simp

end K

#trjitt_verify_axioms K.jmp8
#trjitt_verify_axioms K.cmp64rm
#trjitt_verify_axioms K.add64rm_zf
#trjitt_verify_axioms K.add64rm_at
#trjitt_verify_axioms K.sub64rm

section Steps

variable {prof : Profile} {X : Act} {s : State} {e : Addr} {k : Nat} {g : Gprs}
  {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool} {o : Nat} {vs : List (BitVec 64)}

theorem Run.jcc_fall (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o vs) {cc : X64Cond}
    {kf kt : Nat} (c : JccP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k cc kf kt)
    (hcc : ccTracked cc = true) (hnt : ccVal cc cf zf = false) :
    ExecSteps prof 1 s (fun s' => Run X s' ⟨Addr.add e kf, g, mem, vec, cf, zf⟩ o vs) := by
  rcases c with ⟨off, c, hk, _⟩ | ⟨off, c, hk, _⟩
  · exact Run.reg h (K.jcc8_fall h.is cc off kf (h.code c) hcc hnt hk) rfl
  · exact Run.reg h (K.jcc32_fall h.is cc off kf (h.code c) hcc hnt hk) rfl

theorem Run.jcc_taken (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o vs) {cc : X64Cond}
    {kf kt : Nat} (c : JccP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k cc kf kt)
    (hcc : ccTracked cc = true) (ht : ccVal cc cf zf = true)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true) :
    ExecSteps prof 1 s (fun s' => Run X s' ⟨Addr.add e kt, g, mem, vec, cf, zf⟩ o vs) := by
  rcases c with ⟨off, c, hk, hd⟩ | ⟨off, c, hk, hd⟩
  · exact Run.reg h (K.jcc8_taken h.is cc off kf kt (h.code c) hcc ht (tgt_abs _ _ _ _ hd) hcan hk)
      rfl
  · exact Run.reg h (K.jcc32_taken h.is cc off kf kt (h.code c) hcc ht (tgt_abs _ _ _ _ hd) hcan hk)
      rfl

theorem Run.jmp_to (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o vs) {kt : Nat}
    (c : JmpP (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true) :
    ExecSteps prof 1 s (fun s' => Run X s' ⟨Addr.add e kt, g, mem, vec, cf, zf⟩ o vs) := by
  rcases c with ⟨off, c, hd⟩ | ⟨off, c, hd⟩
  · exact Run.reg h (K.jmp8 h.is off (k + 2) kt (h.code c) (tgt_abs _ _ _ _ hd) hcan) rfl
  · exact Run.reg h (K.jmp32 h.is off (k + 5) kt (h.code c) (tgt_abs _ _ _ _ hd) hcan) rfl

/-- `MOV [base + disp], r32` to a writable place away from the pushed words. -/
theorem Run.store32 (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o vs) (base : X64Reg)
    (disp : Int32) (src : X64Reg) (k' : Nat) (sp : HostSpan) (off : Nat)
    (c : CodeK prof.feat X (Addr.add e k) (Trjitt.Emit.X64Encoder.mov32mr base disp src))
    (hperm : X86SpanPerm prof.feat X.s0 sp .write) (hin : off + 4 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hW : ∀ i, i < 4 → X.W (Addr.add (Addr.add sp.base off) i))
    (hsep : ∀ i, i < vs.length →
      Sep (Addr.add X.stack.base (o + 8 * i)) 8 (Addr.add sp.base off) 4)
    (hk : k + (Trjitt.Emit.X64Encoder.mov32mr base disp src).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Run X s'
      ⟨Addr.add e k', g, wr32 mem (Addr.add sp.base off) ((g.get src).setWidth 32), vec, cf, zf⟩
      o vs) := by
  refine (K.mov32mr h.is base disp src k' sp off (h.code c) (h.perm hperm) hin hea hk).mono
    fun s' hs => ⟨hs, h.frame.wr32 _ _ hW, h.sp, h.fit, fun i hi => ?_⟩
  exact (rd64_wr32_other h.frame.noalias (hsep i hi)).trans (h.words i hi)

/-- `MOVZX r32, word [base + disp]` in a `Run`. -/
theorem Run.load16 (h : Run X s ⟨Addr.add e k, g, mem, vec, cf, zf⟩ o vs) (dst base : X64Reg)
    (disp : Int32) (k' : Nat) (sp : HostSpan) (off : Nat) (v : BitVec 16)
    (c : CodeK prof.feat X (Addr.add e k) (Trjitt.Emit.X64Encoder.movzx16rm dst base disp))
    (hperm : X86SpanPerm prof.feat X.s0 sp .read) (hin : off + 2 ≤ sp.len)
    (hea : g.get base + disp.toBitVec.signExtend 64 = Addr.add sp.base off)
    (hv : ofBytesLE 16 (readBytes mem (Addr.add sp.base off) 2) = v)
    (hrsp : dst ≠ rsp := by decide)
    (hk : k + (Trjitt.Emit.X64Encoder.movzx16rm dst base disp).length = k' := by kit_k) :
    ExecSteps prof 1 s (fun s' => Run X s'
      ⟨Addr.add e k', g.set dst (v.setWidth 64), mem, vec, cf, zf⟩ o vs) :=
  h.reg (hv ▸ K.movzx16rm h.is dst base disp k' sp off (h.code c) (h.perm hperm) hin hea hk)
    (gprs_get_set_ne _ hrsp _)

end Steps

#trjitt_verify_axioms Run.jcc_fall
#trjitt_verify_axioms Run.jcc_taken
#trjitt_verify_axioms Run.jmp_to
#trjitt_verify_axioms Run.store32
#trjitt_verify_axioms Run.load16

theorem sext_i32_0x118 : (0x118 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0x118 := by
  decide +kernel

theorem sext_i32_0x11A : (0x11A : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0x11A := by
  decide +kernel

theorem sext_i32_0x10000 : (0x10000 : Int32).toBitVec.signExtend 64 = BitVec.ofNat 64 0x10000 := by
  decide +kernel

theorem zext16_ofNat (x : BitVec 16) : x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

theorem evalShr11 (x : BitVec 64) : evalX64Shift .shr x ((11 : UInt8).toNat % 64) = x >>> 11 := rfl

theorem zext_ofNat (x : BitVec 32) : x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- Whatever the address, its word of the guess table is one of the 512. -/
theorem guess_slot (a : BitVec 64) : ∃ j, j < 512 ∧
    ((a >>> 11).setWidth 32 &&& (0x7FC : Int32).toBitVec).setWidth 64 = BitVec.ofNat 64 (4 * j) := by
  rw [show (0x7FC : Int32).toBitVec = 0x7FC#32 by decide +kernel]
  generalize (a >>> 11).setWidth 32 = x
  have h3 : (x &&& 0x7FC#32) &&& 3#32 = 0#32 := by
    rw [BitVec.and_assoc, show 0x7FC#32 &&& 3#32 = 0#32 by decide, BitVec.and_zero]
  have h4 : (x &&& 0x7FC#32).toNat % 4 = 0 := by
    have h := congrArg BitVec.toNat h3
    rw [BitVec.toNat_and] at h
    rw [← Nat.and_two_pow_sub_one_eq_mod _ 2]
    exact h
  have hle : (x &&& 0x7FC#32).toNat ≤ 0x7FC := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  refine ⟨(x &&& 0x7FC#32).toNat / 4, by omega, ?_⟩
  rw [zext_ofNat]
  congr 1
  omega

theorem ofNat_add_tab (tab : Addr) (x : Nat) : BitVec.ofNat 64 x + tab = Addr.add tab x :=
  BitVec.add_comm _ _

/-! ## 3. The table search -/

/-- The ext-region table: `n` entries `ext i` in a readable span at `tab` that is not
    written. -/
structure TabFrame (feat : Features) (X : Act) (n : Nat) (tab : Addr) (ext : Nat → ExtEntry) :
    Prop where
  canon   : (⟨tab, 32 * n⟩ : HostSpan).canonicalLa48
  read    : X86SpanPerm feat X.s0 ⟨tab, 32 * n⟩ .read
  keep    : ∀ off k, off + k ≤ 32 * n → ∀ i, i < k → ¬ X.W (Addr.add (Addr.add tab off) i)
  entries : ∀ i, i < n → (ext i).At X.s0.proc.mm.mem (Addr.add tab (32 * i))

section Search

variable {prof : Profile} {X : Act} {s : State} {e : Addr} {o n : Nat} {tab : Addr}
  {ext : Nat → ExtEntry} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
  {h b d : Nat} {vs : List (BitVec 64)}

theorem TabFrame.load_vm (F : TabFrame prof.feat X n tab ext) {σ : St}
    (hr : Run X s σ o vs) {i : Nat} (hi : i < n) :
    rd64 σ.mem (Addr.add tab (32 * i)) = (ext i).vmAddr :=
  (hr.kept64 (F.keep (32 * i) 8 (by omega))).trans (F.entries i hi).1

theorem TabFrame.load_len (F : TabFrame prof.feat X n tab ext) {σ : St}
    (hr : Run X s σ o vs) {i : Nat} (hi : i < n) :
    rd64 σ.mem (Addr.add tab (32 * i + 8)) = (ext i).len :=
  (hr.kept64 (F.keep (32 * i + 8) 8 (by omega))).trans
    (by have := (F.entries i hi).2.1; rwa [addr_add_add] at this)

theorem TabFrame.load_ptr (F : TabFrame prof.feat X n tab ext) {σ : St}
    (hr : Run X s σ o vs) {i : Nat} (hi : i < n) :
    rd64 σ.mem (Addr.add tab (32 * i + 16)) = (ext i).hostPtr :=
  (hr.kept64 (F.keep (32 * i + 16) 8 (by omega))).trans
    (by have := (F.entries i hi).2.2.1; rwa [addr_add_add] at this)

theorem TabFrame.load_flags (F : TabFrame prof.feat X n tab ext) {σ : St}
    (hr : Run X s σ o vs) {i : Nat} (hi : i < n) :
    rd32 σ.mem (Addr.add tab (32 * i + 24)) = (ext i).flags :=
  (hr.kept32 (F.keep (32 * i + 24) 4 (by omega))).trans
    (by have := (F.entries i hi).2.2.2; rwa [addr_add_add] at this)

/-- One iteration with `lo = a < hi = c`: the midpoint entry's `vm_addr` is compared with the
    address and one of the two bounds moves. -/
theorem table_loop_body (F : TabFrame prof.feat X n tab ext)
    (C : LoopCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) h b d)
    {a c : Nat} (hac : a < c) (hcn : c ≤ n)
    {s0 : State} {sp r10v r14v : BitVec 64} {m0 : ZellicX86.Memory} {c0 z0 : Bool}
    (hr : Run X s0 ⟨Addr.add e h,
      searchRegs g sp r10v tab (BitVec.ofNat 64 c) (BitVec.ofNat 64 a) r14v,
      m0, vec, c0, z0⟩ o vs) :
    ExecSteps prof 15 s0 (fun s' => ∃ r10v' r14v' cf' zf',
      ((g.get rax).toNat < (ext ((c - a) / 2 + a)).vmAddr.toNat →
        Run X s' ⟨Addr.add e h,
          searchRegs g sp r10v' tab (BitVec.ofNat 64 ((c - a) / 2 + a)) (BitVec.ofNat 64 a) r14v',
          m0, vec, cf', zf'⟩ o vs) ∧
      (¬ (g.get rax).toNat < (ext ((c - a) / 2 + a)).vmAddr.toNat →
        Run X s' ⟨Addr.add e h,
          searchRegs g sp r10v' tab (BitVec.ofNat 64 c) (BitVec.ofNat 64 ((c - a) / 2 + a + 1))
            r14v',
          m0, vec, cf', zf'⟩ o vs)) := by
  have hn := table_bound F.canon
  have hmid : (c - a) / 2 + a < n := by omega
  dsimp only [searchRegs] at hr
  have hcf : decide ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 c).toNat) = true := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    exact decide_eq_true (by omega)
  kreg hr (K.cmp64rr hr.is r13 r12 (h + 3) (hr.code C.cmp_lh)) => s1 h1
  kstep (Run.jcc_fall h1 C.jae rfl (cc_ae_f hcf)) => s2 h2
  kreg h2 (K.mov64rr h2.is r14 r12 (b + 3) (h2.code C.mov_mid)) => s3 h3
  kreg h3 (K.sub64rr h3.is r14 r13 (b + 6) (h3.code C.sub_mid)) => s4 h4
  kregx h4 (K.shift64imm h4.is .shr r14 1 (b + 10) (h4.code C.shr_mid)) => s5 h5
  kreg h5 (K.add64rr h5.is r14 r13 (b + 13) (h5.code C.add_mid)) => s6 h6
  rw [evalShr1, ofNat_sub_ofNat (Nat.le_of_lt hac) (by omega), ofNat_shr1 (by omega),
    ← BitVec.ofNat_add] at h6
  kreg h6 (K.mov64rr h6.is r10 r14 (b + 16) (h6.code C.mov_ix)) => s7 h7
  kregx h7 (K.shift64imm h7.is .shl r10 5 (b + 20) (h7.code C.shl_ix)) => s8 h8
  kreg h8 (K.add64rr h8.is r10 r11 (b + 23) (h8.code C.add_ix)) => s9 h9
  rw [evalShl5, ofNat_shl5] at h9
  kstep (Run.load64 h9 r10 r10 0 (b + 26) ⟨tab, 32 * n⟩ (32 * ((c - a) / 2 + a))
    (ext ((c - a) / 2 + a)).vmAddr C.load_vm F.read
    (show 32 * ((c - a) / 2 + a) + 8 ≤ 32 * n by omega) (ea_tab tab _) (F.load_vm h9 hmid)) =>
    s10 h10
  kreg h10 (K.cmp64rr h10.is rax r10 (b + 29) (h10.code C.cmp_vm)) => s11 h11
  have hloop : Addr.canonical prof.feat.la57 (Addr.add e h) = true :=
    C.cmp_lh.canon (by decide +kernel)
  by_cases hlt : (g.get rax).toNat < (ext ((c - a) / 2 + a)).vmAddr.toNat
  · have hc : decide (g.rax.toNat < (ext ((c - a) / 2 + a)).vmAddr.toNat) = true :=
      decide_eq_true hlt
    kreg h11 (K.cmov64_t h11.is .b r12 r14 (b + 33) (h11.code C.cmovb) rfl (cc_b_t hc)) => s12 h12
    kreg h12 (K.lea64 h12.is r14 r14 1 (b + 37) (h12.code C.lea_inc)) => s13 h13
    kreg h13 (K.cmov64_f h13.is .ae r13 r14 (b + 41) (h13.code C.cmovae) rfl (cc_ae_f hc)) =>
      s14 h14
    refine (Run.jmp_to h14 C.jmp hloop).mono ?_
    intro s15 h15
    exact ⟨_, _, _, _, fun _ => by dsimp only [searchRegs]; exact h15, fun hn' => absurd hlt hn'⟩
  · have hc : decide (g.rax.toNat < (ext ((c - a) / 2 + a)).vmAddr.toNat) = false :=
      decide_eq_false hlt
    kreg h11 (K.cmov64_f h11.is .b r12 r14 (b + 33) (h11.code C.cmovb) rfl (cc_b_f hc)) => s12 h12
    kreg h12 (K.lea64 h12.is r14 r14 1 (b + 37) (h12.code C.lea_inc)) => s13 h13
    rw [sext_i32_1, ← BitVec.ofNat_add] at h13
    kreg h13 (K.cmov64_t h13.is .ae r13 r14 (b + 41) (h13.code C.cmovae) rfl (cc_ae_t hc)) =>
      s14 h14
    refine (Run.jmp_to h14 C.jmp hloop).mono ?_
    intro s15 h15
    exact ⟨_, _, _, _, fun hl => absurd hl hlt, fun _ => by dsimp only [searchRegs]; exact h15⟩

/-- The search over a table whose `vm_addr`s ascend: from bounds that bracket the answer it
    leaves the loop with `r13 = c`, the number of entries whose `vm_addr` is at most the
    address. -/
theorem table_loop (F : TabFrame prof.feat X n tab ext)
    (C : LoopCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) h b d)
    (hdone : Addr.canonical prof.feat.la57 (Addr.add e d) = true)
    (hmono : ∀ i j, i ≤ j → j < n → (ext i).vmAddr.toNat ≤ (ext j).vmAddr.toNat)
    {sp : BitVec 64} :
    ∀ (f a c : Nat), c - a ≤ f → a ≤ c → c ≤ n →
      (∀ j, j < a → (ext j).vmAddr.toNat ≤ (g.get rax).toNat) →
      (∀ j, c ≤ j → j < n → (g.get rax).toNat < (ext j).vmAddr.toNat) →
      ∀ (s0 : State) (r10v r14v : BitVec 64) (m0 : ZellicX86.Memory) (c0 z0 : Bool),
        Run X s0 ⟨Addr.add e h,
          searchRegs g sp r10v tab (BitVec.ofNat 64 c) (BitVec.ofNat 64 a) r14v,
          m0, vec, c0, z0⟩ o vs →
        ExecReach prof s0 (fun s' => ∃ q r10v' r12v' r14v' cf' zf',
          q ≤ n ∧ (∀ j, j < q → (ext j).vmAddr.toNat ≤ (g.get rax).toNat) ∧
          (∀ j, q ≤ j → j < n → (g.get rax).toNat < (ext j).vmAddr.toNat) ∧
          Run X s' ⟨Addr.add e d,
            searchRegs g sp r10v' tab r12v' (BitVec.ofNat 64 q) r14v',
            m0, vec, cf', zf'⟩ o vs) := by
  intro f
  induction f with
  | zero =>
    intro a c hf hac hcn hlo hhi s0 r10v r14v m0 c0 z0 hr
    obtain rfl : a = c := by omega
    dsimp only [searchRegs] at hr
    refine ExecReach.of_steps (n := 2) ?_
    kreg hr (K.cmp64rr hr.is r13 r12 (h + 3) (hr.code C.cmp_lh)) => s1 h1
    refine (Run.jcc_taken h1 C.jae rfl (cc_ae_t (decide_eq_false (Nat.lt_irrefl _))) hdone).mono ?_
    intro s2 h2
    exact ⟨a, _, _, _, _, _, hcn, hlo, hhi, by dsimp only [searchRegs]; exact h2⟩
  | succ f ih =>
    intro a c hf hac hcn hlo hhi s0 r10v r14v m0 c0 z0 hr
    by_cases hEq : a = c
    · exact ih a c (by omega) hac hcn hlo hhi s0 r10v r14v m0 c0 z0 hr
    · refine ExecReach.trans (ExecReach.of_steps (table_loop_body F C (by omega) hcn hr)) ?_
      rintro s1 ⟨r10v', r14v', cf', zf', hL, hR⟩
      by_cases hcmp : (g.get rax).toNat < (ext ((c - a) / 2 + a)).vmAddr.toNat
      · refine ih a ((c - a) / 2 + a) (by omega) (by omega) (by omega) hlo ?_ s1 _ _ m0 _ _
          (hL hcmp)
        intro j hj hjn
        exact Nat.lt_of_lt_of_le hcmp (hmono _ j hj hjn)
      · refine ih ((c - a) / 2 + a + 1) c (by omega) (by omega) hcn ?_ hhi s1 _ _ m0 _ _
          (hR hcmp)
        intro j hj
        exact Nat.le_trans (hmono j _ (by omega) (by omega)) (Nat.le_of_not_lt hcmp)

end Search

#trjitt_verify_axioms table_loop

/-! ## 4. The paths of the fast path -/

/-- What the fast path needs of its surroundings, entered with `rsp = stack.base + (lo + 40)`:
    the word at `stack.base + (lo + ctxSlot q)` is the context pointer, the return address is at
    `stack.base + (lo + 40)`, the context holds the table pointer and the entry count, and only
    the native stack below the entry `rsp` and the guess table at `ctx + 0x118` may be written. -/
structure FastFrame (feat : Features) (X : Act) (ctx : Addr) (lo n : Nat) (tab : Addr)
    (ext : Nat → ExtEntry) (q : Bool) : Prop where
  act      : ActOk feat X
  ctxR     : X86SpanPerm feat X.s0 ⟨ctx, 0x918⟩ .read
  ctxW     : X86SpanPerm feat X.s0 ⟨ctx, 0x918⟩ .write
  ctxK     : ∀ off k, off + k ≤ 0x118 → ∀ i, i < k → ¬ X.W (Addr.add (Addr.add ctx off) i)
  guessW   : ∀ j, j < 512 → ∀ i, i < 4 → X.W (Addr.add (Addr.add ctx (4 * j + 0x118)) i)
  guessSep : ∀ j, j < 512 → ∀ o, o + 8 ≤ X.stack.len →
               Sep (Addr.add X.stack.base o) 8 (Addr.add ctx (4 * j + 0x118)) 4
  slot     : rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (lo + ctxSlot q)) = ctx
  slotK    : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add X.stack.base (lo + ctxSlot q)) i)
  slotIn   : lo + ctxSlot q + 8 ≤ X.stack.len
  pushW    : ∀ o, lo ≤ o → o + 8 ≤ lo + 40 →
               ∀ i, i < 8 → X.W (Addr.add (Addr.add X.stack.base o) i)
  retK     : ∀ i, i < 8 → ¬ X.W (Addr.add (Addr.add X.stack.base (lo + 40)) i)
  retCanon : Addr.canonical feat.la57
               (rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (lo + 40))) = true
  count    : rd64 X.s0.proc.mm.mem (Addr.add ctx 0x110) = BitVec.ofNat 64 n
  ptr      : rd64 X.s0.proc.mm.mem (Addr.add ctx 0x108) = tab
  table    : TabFrame feat X n tab ext

theorem ea_ctx1 (q : Bool) {g : Gprs} {b : Addr} {lo : Nat}
    (h : g.get rsp = Addr.add b (lo + 24)) :
    g.get rsp + (ctxDisp1 q).toBitVec.signExtend 64 = Addr.add b (lo + ctxSlot q) := by
  cases q
  · exact ea_off (sp := ⟨b, 0⟩) (d := 40) h (by decide +kernel)
  · exact ea_off (sp := ⟨b, 0⟩) (d := 48) h (by decide +kernel)

theorem ea_ctx2 (q : Bool) {g : Gprs} {b : Addr} {lo : Nat} (h : g.get rsp = Addr.add b lo) :
    g.get rsp + (ctxDisp2 q).toBitVec.signExtend 64 = Addr.add b (lo + ctxSlot q) := by
  cases q
  · exact ea_off (sp := ⟨b, 0⟩) (d := 64) h (by decide +kernel)
  · exact ea_off (sp := ⟨b, 0⟩) (d := 72) h (by decide +kernel)

/-- `[rax, rax + rcx)` lies inside entry `x`, in the arithmetic of the bounds test. -/
def InEntry (g : Gprs) (x : ExtEntry) : Prop :=
  x.vmAddr.toNat ≤ (g.get rax).toNat ∧ (g.get rcx).toNat ≤ x.len.toNat ∧
  (g.get rax - x.vmAddr).toNat ≤ (x.len - g.get rcx).toNat

/-- The fast path is done with the access: every register is as at entry and control is at the
    first byte after it. -/
def FastMiss (X : Act) (e : Addr) (lo : Nat) (w : Bool) (g : Gprs) (vec : VecRegs) (s' : State) :
    Prop :=
  ∃ mem' cf' zf',
    Run X s' ⟨Addr.add e (extFastTail w + 28), g, mem', vec, cf', zf'⟩ (lo + 40) []

/-- The fast path returned the host address of the access in entry `i`. -/
def FastRet (X : Act) (lo n : Nat) (ext : Nat → ExtEntry) (w : Bool) (g : Gprs) (vec : VecRegs)
    (s' : State) : Prop :=
  ∃ i mem' cf' zf', i < n ∧ InEntry g (ext i) ∧ (w = true → (ext i).flags &&& 3 = 1) ∧
    Is X.s0.cpu.pkru X.s0.cpu.rflags.df s'
      ⟨rd64 X.s0.proc.mm.mem (Addr.add X.stack.base (lo + 40)),
        (g.set rax ((ext i).hostPtr + (g.get rax - (ext i).vmAddr))).set rsp
          (Addr.add X.stack.base (lo + 48)),
        mem', vec, cf', zf'⟩ ∧
    MemFrame X.W X.s0.proc.mm.mem mem'

section Fast

variable {prof : Profile} {X : Act} {s : State} {e : Addr} {ctx : Addr} {lo n : Nat} {tab : Addr}
  {ext : Nat → ExtEntry} {g : Gprs} {mem : ZellicX86.Memory} {vec : VecRegs} {cf zf : Bool}
  {w q : Bool}

/-- The last two pops of the fall-through restore `r10` and `r11`. -/
theorem fast_out2 (F : FastFrame prof.feat X ctx lo n tab ext q)
    (C : ExtFastCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w q) {r10v r11v : BitVec 64}
    (hsp : g.get rsp = Addr.add X.stack.base (lo + 40))
    (h : Run X s ⟨Addr.add e (extFastTail w + 24),
      ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 r10v).set r11 r11v, mem, vec, cf, zf⟩
      (lo + 24) [g.get r10, g.get r11]) :
    ExecReach prof s (FastMiss X e lo w g vec) := by
  refine ExecReach.of_steps (n := 2) ?_
  kstep (Run.pop F.act h r10 (extFastTail w + 26) C.fpop10) => s1 h1
  refine (Run.pop F.act h1 r11 (extFastTail w + 28) C.fpop11).mono ?_
  intro s2 h2
  kit_norm at h2
  exact ⟨_, _, _, h2.congr_g (by kit_gext hsp)⟩

/-- The five pops of the fall-through restore every register. -/
theorem fast_out5 (F : FastFrame prof.feat X ctx lo n tab ext q)
    (C : ExtFastCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w q)
    {r10v r11v r12v r13v r14v : BitVec 64}
    (hsp : g.get rsp = Addr.add X.stack.base (lo + 40))
    (h : Run X s ⟨Addr.add e (extFastTail w + 18),
      searchRegs g (Addr.add X.stack.base lo) r10v r11v r12v r13v r14v, mem, vec, cf, zf⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, g.get r11]) :
    ExecReach prof s (FastMiss X e lo w g vec) := by
  have hX := F.act
  dsimp only [searchRegs] at h
  refine ExecReach.of_steps (n := 5) ?_
  kstep (Run.pop hX h r14 (extFastTail w + 20) C.fpop14) => s1 h1
  kstep (Run.pop hX h1 r13 (extFastTail w + 22) C.fpop13) => s2 h2
  kstep (Run.pop hX h2 r12 (extFastTail w + 24) C.fpop12) => s3 h3
  kstep (Run.pop hX h3 r10 (extFastTail w + 26) C.fpop10) => s4 h4
  refine (Run.pop hX h4 r11 (extFastTail w + 28) C.fpop11).mono ?_
  intro s5 h5
  kit_norm at h5
  exact ⟨_, _, _, h5.congr_g (by kit_gext hsp)⟩

/-- The return for a primary (`row0`) guess that serves the access. -/
theorem guess_ret0 (F : FastFrame prof.feat X ctx lo n tab ext q)
    (C : GuessCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w q)
    {i : Nat} (hi : i < n) (hb : InEntry g (ext i)) (hfl : w = true → (ext i).flags &&& 3 = 1)
    {r11v : BitVec 64}
    (h : Run X s ⟨Addr.add e (guessTail w),
      ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 (Addr.add tab (32 * i))).set r11 r11v,
      mem, vec, cf, zf⟩ (lo + 24) [g.get r10, g.get r11]) :
    ExecReach prof s (FastRet X lo n ext w g vec) := by
  have hX := F.act
  have hin := F.slotIn
  have hq := ctxSlot_ge q
  kit_norm at h
  refine ExecReach.of_steps (n := 5) ?_
  have k1 := K.sub64rm h.is rax r10 0 (guessTail w + 3) ⟨tab, 32 * n⟩ (32 * i) (h.code C.rsub0)
    (h.perm F.table.read) (show 32 * i + 8 ≤ 32 * n by omega) (ea_tab' tab _)
  have v1 := F.table.load_vm h hi
  dsimp only at v1 k1
  rw [v1] at k1
  kreg h k1 => s1 h1
  have k2 := K.add64rm_at h1.is rax r10 16 (guessTail w + 7) ⟨tab, 32 * n⟩ (32 * i + 16)
    (h1.code C.radd0) (h1.perm F.table.read) (show 32 * i + 16 + 8 ≤ 32 * n by omega)
    (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_16)
  have v2 := F.table.load_ptr h1 hi
  dsimp only at v2 k2
  rw [v2] at k2
  kregx h1 k2 => s2 h2
  rw [BitVec.add_comm (_ - _) _] at h2
  kstep (Run.pop hX h2 r10 (guessTail w + 9) C.rpop10_0) => s3 h3
  kstep (Run.pop hX h3 r11 (guessTail w + 11) C.rpop11_0) => s4 h4
  refine (Run.ret hX h4 C.rret0 (by omega) F.retK F.retCanon).mono ?_
  rintro s5 ⟨h5, hf⟩
  kit_norm at h5
  exact ⟨i, _, _, _, hi, hb, hfl, by kit_norm_goal; exact h5, hf⟩

/-- The swap-and-return for a secondary (`row1`) guess that serves the access. -/
theorem guess_ret1 (F : FastFrame prof.feat X ctx lo n tab ext q)
    (C : GuessCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w q)
    {i : Nat} (hi : i < n) (hb : InEntry g (ext i)) (hfl : w = true → (ext i).flags &&& 3 = 1)
    {r11v : BitVec 64}
    (h : Run X s ⟨Addr.add e (guessTail1 w),
      ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 (Addr.add tab (32 * i))).set r11 r11v,
      mem, vec, cf, zf⟩ (lo + 24) [g.get r10, g.get r11]) :
    ExecReach prof s (FastRet X lo n ext w g vec) := by
  have hX := F.act
  have hin := F.slotIn
  have hq := ctxSlot_ge q
  obtain ⟨j, hj, hslot⟩ := guess_slot (g.get rax)
  kit_norm at hslot
  kit_norm at h
  refine ExecReach.of_steps (n := 12) ?_
  kreg h (K.mov64rr h.is r11 rax (guessTail1 w + 3) (h.code C.sv_va1) rfl) => s1 h1
  have k2 := K.sub64rm h1.is rax r10 0 (guessTail1 w + 6) ⟨tab, 32 * n⟩ (32 * i) (h1.code C.rsub1)
    (h1.perm F.table.read) (show 32 * i + 8 ≤ 32 * n by omega) (ea_tab' tab _) (by cases w <;> decide +kernel)
  have v2 := F.table.load_vm h1 hi
  dsimp only at v2 k2
  rw [v2] at k2
  kreg h1 k2 => s2 h2
  have k3 := K.add64rm_at h2.is rax r10 16 (guessTail1 w + 10) ⟨tab, 32 * n⟩ (32 * i + 16)
    (h2.code C.radd1) (h2.perm F.table.read) (show 32 * i + 16 + 8 ≤ 32 * n by omega)
    (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_16) (by cases w <;> decide +kernel)
  have v3 := F.table.load_ptr h2 hi
  dsimp only at v3 k3
  rw [v3] at k3
  kregx h2 k3 => s3 h3
  rw [BitVec.add_comm (_ - _) _] at h3
  kregx h3 (K.shift64imm h3.is .shr r11 11 (guessTail1 w + 14) (h3.code C.shr_s1) (by cases w <;> decide +kernel)) => s4 h4
  rw [evalShr11] at h4
  kreg h4 (K.and32ri h4.is r11 0x7FC (guessTail1 w + 21) (h4.code C.and_s1) (by cases w <;> decide +kernel)) => s5 h5
  rw [hslot] at h5
  have k6 := K.add64rm_at h5.is r11 rsp (ctxDisp1 q) (guessTail1 w + 26) X.stack (lo + ctxSlot q)
    (h5.code C.ctx_s1) (h5.perm hX.read) (by omega) (ea_ctx1 q rfl)
    (by cases q <;> cases w <;> decide +kernel)
  have v6 := (h5.kept64 F.slotK).trans F.slot
  dsimp only at v6 k6
  rw [v6] at k6
  kregx h5 k6 => s6 h6
  rw [ofNat_add_tab] at h6
  kstep (Run.load32 h6 r10 r11 0x118 (guessTail1 w + 33) ⟨ctx, 0x918⟩ (4 * j + 0x118) _ C.ld_w1
    F.ctxR (show 4 * j + 0x118 + 4 ≤ 0x918 by omega) (ea_off (sp := ⟨ctx, 0x918⟩) rfl sext_i32_0x118)
    rfl (by cases w <;> decide +kernel)) => s7 h7
  kregx h7 (K.ror32ri8_at h7.is r10 16 (guessTail1 w + 37) (h7.code C.ror_w1) (by cases w <;> decide +kernel)) => s8 h8
  kstep (Run.store32 h8 r11 0x118 r10 (guessTail1 w + 44) ⟨ctx, 0x918⟩ (4 * j + 0x118) C.st_w1
    F.ctxW (show 4 * j + 0x118 + 4 ≤ 0x918 by omega) (ea_off (sp := ⟨ctx, 0x918⟩) rfl sext_i32_0x118)
    (F.guessW j hj)
    (fun idx hidx => F.guessSep j hj _ (by
      simp only [List.length_cons, List.length_nil] at hidx; omega))
    (by cases w <;> decide +kernel)) => s9 h9
  kstep (Run.pop hX h9 r10 (guessTail1 w + 46) C.rpop10_1 (by decide) (by cases w <;> decide +kernel)) => s10 h10
  kstep (Run.pop hX h10 r11 (guessTail1 w + 48) C.rpop11_1 (by decide) (by cases w <;> decide +kernel)) => s11 h11
  refine (Run.ret hX h11 C.rret1 (by omega) F.retK F.retCanon).mono ?_
  rintro s12 ⟨h12, hf⟩
  kit_norm at h12
  exact ⟨i, _, _, _, hi, hb, hfl, by kit_norm_goal; exact h12, hf⟩

/-- One 16-bit guess-way check starting at `k0`: either lands at `k0 + (if w then 83 else 69)` with
    a valid entry `i < n` in `r10`, or jumps to `kt`. -/
theorem guess_way (F : FastFrame prof.feat X ctx lo n tab ext q)
    {k0 kt dOff : Nat} {disp : Int32} {r10v r11v : BitVec 64}
    (G : GuessWayCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w q k0 disp kt)
    (hd_sext : disp.toBitVec.signExtend 64 = BitVec.ofNat 64 dOff)
    (hd_in : dOff = 0x118 ∨ dOff = 0x11A)
    (hcx_len : k0 + (Trjitt.Emit.X64Encoder.mov64rm r11 rsp (ctxDisp1 q)).length = k0 + 5)
    (hg_len : (k0 + 22) + (Trjitt.Emit.X64Encoder.movzx16rm r10 r10 disp).length = k0 + 30)
    (hkt : Addr.canonical prof.feat.la57 (Addr.add e kt) = true)
    (h : Run X s ⟨Addr.add e k0,
      ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 r10v).set r11 r11v,
      mem, vec, cf, zf⟩ (lo + 24) [g.get r10, g.get r11]) :
    ExecReach prof s (fun s' =>
      (∃ i r11v' cf' zf', i < n ∧ InEntry g (ext i) ∧ (w = true → (ext i).flags &&& 3 = 1) ∧
        Run X s' ⟨Addr.add e (k0 + (if w then 83 else 69)),
          ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 (Addr.add tab (32 * i))).set r11 r11v',
          mem, vec, cf', zf'⟩ (lo + 24) [g.get r10, g.get r11]) ∨
      ∃ r10v' r11v' cf' zf', Run X s' ⟨Addr.add e kt,
        ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 r10v').set r11 r11v', mem, vec,
        cf', zf'⟩ (lo + 24) [g.get r10, g.get r11]) := by
  have hX := F.act
  have hin := F.slotIn
  have hq := ctxSlot_ge q
  have hn := table_bound F.table.canon
  obtain ⟨j, hj, hslot⟩ := guess_slot (g.get rax)
  kit_norm at hslot
  have hpre : ExecSteps prof 7 s (fun s' => ∃ i zf', i < 2 ^ 32 ∧ Run X s' ⟨Addr.add e (k0 + 37),
      ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 (BitVec.ofNat 64 i)).set r11 ctx,
      mem, vec, decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 n).toNat), zf'⟩ (lo + 24)
      [g.get r10, g.get r11]) := by
    kit_norm at h
    kstep (Run.load64 h r11 rsp (ctxDisp1 q) (k0 + 5) X.stack (lo + ctxSlot q) ctx G.ctx0 hX.read (by omega)
      (ea_ctx1 q rfl) ((h.kept64 F.slotK).trans F.slot) hcx_len) => s3 h3
    kreg h3 (K.mov64rr h3.is r10 rax (k0 + 8) (h3.code G.slot.mov_a) (by show (k0 + 5) + 3 = k0 + 8; omega)) => s4 h4
    kregx h4 (K.shift64imm h4.is .shr r10 11 (k0 + 12) (h4.code G.slot.shr_a) (by show (k0 + 8) + 4 = k0 + 12; omega)) => s5 h5
    rw [evalShr11] at h5
    kreg h5 (K.and32ri h5.is r10 0x7FC (k0 + 19) (h5.code G.slot.and_a) (by show (k0 + 12) + 7 = k0 + 19; omega)) => s6 h6
    rw [hslot] at h6
    kreg h6 (K.add64rr h6.is r10 r11 (k0 + 22) (h6.code G.slot.add_a) (by show (k0 + 19) + 3 = k0 + 22; omega)) => s7 h7
    rw [ofNat_add_tab] at h7
    kstep (Run.load16 h7 r10 r10 disp (k0 + 30) ⟨ctx, 0x918⟩ (4 * j + dOff) _ G.guess F.ctxR
      (show 4 * j + dOff + 2 ≤ 0x918 by rcases hd_in with rfl | rfl <;> omega)
      (ea_off (sp := ⟨ctx, 0x918⟩) rfl hd_sext) rfl (by decide) hg_len) => s8 h8
    rw [zext16_ofNat] at h8
    have k9 := K.cmp64rm h8.is r10 r11 0x110 (k0 + 37) ⟨ctx, 0x918⟩ 0x110 (h8.code G.cmp_g)
      (h8.perm F.ctxR) (show 0x110 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x110)
      (by show (k0 + 30) + 7 = k0 + 37; omega)
    have v9 := (h8.kept64 (F.ctxK 0x110 8 (by decide))).trans F.count
    dsimp only at v9 k9
    rw [v9] at k9
    refine (Run.reg h8 k9 rfl).mono ?_
    intro s9 h9
    exact ⟨_, _, Nat.lt_trans (show _ < 2 ^ 16 from BitVec.isLt _) (by decide), by kit_norm_goal; exact h9⟩
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  rintro s1 ⟨i, zf1, hi32, h1⟩
  by_cases hlt : i < n
  case neg =>
    have hcf : decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 n).toNat) = false := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      exact decide_eq_false (by omega)
    refine (ExecReach.of_steps (Run.jcc_taken h1 G.jae_g rfl (cc_ae_t hcf) hkt)).mono ?_
    intro s2 h2
    exact Or.inr ⟨_, _, _, _, h2⟩
  have hcf : decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 n).toNat) = true := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    exact decide_eq_true (by omega)
  have hpre2 : ExecSteps prof 5 s1 (fun s' => Run X s' ⟨Addr.add e (k0 + 56),
      ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 (Addr.add tab (32 * i))).set r11
        (g.get rax - (ext i).vmAddr), mem, vec,
      decide ((g.get rax).toNat < (ext i).vmAddr.toNat), g.get rax == (ext i).vmAddr⟩ (lo + 24)
      [g.get r10, g.get r11]) := by
    kit_norm at h1
    kstep (Run.jcc_fall h1 G.jae_g rfl (cc_ae_f hcf)) => s2 h2
    kregx h2 (K.shift64imm h2.is .shl r10 5 (k0 + 43) (h2.code G.shl_g) (by show (k0 + 39) + 4 = k0 + 43; omega)) => s3 h3
    rw [evalShl5, ofNat_shl5] at h3
    have k4 := K.add64rm_at h3.is r10 r11 0x108 (k0 + 50) ⟨ctx, 0x918⟩ 0x108 (h3.code G.add_g)
      (h3.perm F.ctxR) (show 0x108 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x108)
      (by show (k0 + 43) + 7 = k0 + 50; omega)
    have v4 := (h3.kept64 (F.ctxK 0x108 8 (by decide))).trans F.ptr
    dsimp only at v4 k4
    rw [v4] at k4
    kregx h3 k4 => s4 h4
    rw [ofNat_add_tab] at h4
    kreg h4 (K.mov64rr h4.is r11 rax (k0 + 53) (h4.code G.mov_g) (by show (k0 + 50) + 3 = k0 + 53; omega)) => s5 h5
    have k6 := K.sub64rm h5.is r11 r10 0 (k0 + 56) ⟨tab, 32 * n⟩ (32 * i) (h5.code G.sub_g)
      (h5.perm F.table.read) (show 32 * i + 8 ≤ 32 * n by omega) (ea_tab' tab _)
      (by show (k0 + 53) + 3 = k0 + 56; omega)
    have v6 := F.table.load_vm h5 hlt
    dsimp only at v6 k6
    rw [v6] at k6
    refine (Run.reg h5 k6 (by kit_rsp)).mono ?_
    intro s6 h6
    kit_norm at h6
    kit_norm_goal
    exact h6
  refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
  intro s6 h6
  by_cases c1 : (g.get rax).toNat < (ext i).vmAddr.toNat
  · refine (ExecReach.of_steps
      (Run.jcc_taken h6 G.jb_g rfl (cc_b_t (decide_eq_true c1)) hkt)).mono ?_
    intro s7 h7
    exact Or.inr ⟨_, _, _, _, h7⟩
  have hpre3 : ExecSteps prof 2 s6 (fun s' => ∃ zf', Run X s' ⟨Addr.add e (k0 + 61),
      ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 (Addr.add tab (32 * i))).set r11
        (g.get rax - (ext i).vmAddr + g.get rcx), mem, vec,
      decide (2 ^ 64 ≤ (g.get rax - (ext i).vmAddr).toNat + (g.get rcx).toNat), zf'⟩ (lo + 24)
      [g.get r10, g.get r11]) := by
    kstep (Run.jcc_fall h6 G.jb_g rfl (cc_b_f (decide_eq_false c1))) => s7 h7
    refine (Run.reg h7 (K.add64rr h7.is r11 rcx (k0 + 61) (h7.code G.end_g) (by show (k0 + 58) + 3 = k0 + 61; omega)) (by kit_rsp)).mono ?_
    intro s8 h8
    kit_norm at h8
    exact ⟨_, by kit_norm_goal; exact h8⟩
  refine ExecReach.trans (ExecReach.of_steps hpre3) ?_
  rintro s8 ⟨zf8, h8⟩
  by_cases c2 : 2 ^ 64 ≤ (g.get rax - (ext i).vmAddr).toNat + (g.get rcx).toNat
  · refine (ExecReach.of_steps
      (Run.jcc_taken h8 G.jc_g rfl (cc_b_t (decide_eq_true c2)) hkt)).mono ?_
    intro s9 h9
    exact Or.inr ⟨_, _, _, _, h9⟩
  have hsum : (g.get rax - (ext i).vmAddr + g.get rcx).toNat =
      (g.get rax - (ext i).vmAddr).toNat + (g.get rcx).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have hpre4 : ExecSteps prof 2 s8 (fun s' => Run X s' ⟨Addr.add e (k0 + 67),
      ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 (Addr.add tab (32 * i))).set r11
        (g.get rax - (ext i).vmAddr + g.get rcx), mem, vec,
      decide ((g.get rax - (ext i).vmAddr + g.get rcx).toNat < (ext i).len.toNat),
      g.get rax - (ext i).vmAddr + g.get rcx == (ext i).len⟩ (lo + 24)
      [g.get r10, g.get r11]) := by
    kstep (Run.jcc_fall h8 G.jc_g rfl (cc_b_f (decide_eq_false c2))) => s9 h9
    have k10 := K.cmp64rm h9.is r11 r10 8 (k0 + 67) ⟨tab, 32 * n⟩ (32 * i + 8) (h9.code G.len_g)
      (h9.perm F.table.read) (show 32 * i + 8 + 8 ≤ 32 * n by omega)
      (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_8) (by show (k0 + 63) + 4 = k0 + 67; omega)
    have v10 := F.table.load_len h9 hlt
    dsimp only at v10 k10
    rw [v10] at k10
    refine (Run.reg h9 k10 rfl).mono ?_
    intro s10 h10
    kit_norm at h10
    kit_norm_goal
    exact h10
  refine ExecReach.trans (ExecReach.of_steps hpre4) ?_
  intro s10 h10
  by_cases c3 : (ext i).len.toNat < (g.get rax - (ext i).vmAddr + g.get rcx).toNat
  · have hc : decide ((g.get rax - (ext i).vmAddr + g.get rcx).toNat < (ext i).len.toNat) = false :=
      decide_eq_false (by omega)
    have hz : (g.get rax - (ext i).vmAddr + g.get rcx == (ext i).len) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      rw [heq] at c3
      exact Nat.lt_irrefl _ c3
    refine (ExecReach.of_steps (Run.jcc_taken h10 G.ja_g rfl (cc_a_t hc hz) hkt)).mono ?_
    intro s11 h11
    exact Or.inr ⟨_, _, _, _, h11⟩
  have hbe : decide ((g.get rax - (ext i).vmAddr + g.get rcx).toNat < (ext i).len.toNat) = true ∨
      (g.get rax - (ext i).vmAddr + g.get rcx == (ext i).len) = true := by
    by_cases hl : (g.get rax - (ext i).vmAddr + g.get rcx).toNat < (ext i).len.toNat
    · exact Or.inl (decide_eq_true hl)
    · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by omega)))
  have hb : InEntry g (ext i) := by
    have hle : (g.get rcx).toNat ≤ (ext i).len.toNat := by omega
    refine ⟨by omega, hle, ?_⟩
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
    omega
  refine ExecReach.trans (ExecReach.of_steps (Run.jcc_fall h10 G.ja_g rfl (cc_a_f hbe))) ?_
  intro s11 h11
  cases w with
  | false => exact ExecReach.refl (Or.inl ⟨i, _, _, _, hlt, hb, (fun h => by cases h), h11⟩)
  | true =>
    have hpre5 : ExecSteps prof 3 s11 (fun s' => ∃ r11v' cf', Run X s' ⟨Addr.add e (k0 + 81),
        ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 (Addr.add tab (32 * i))).set r11
          r11v', mem, vec, cf', (ext i).flags &&& 3 == 1⟩ (lo + 24) [g.get r10, g.get r11]) := by
      kit_norm at h11
      kstep (Run.load32 h11 r11 r10 24 (k0 + 73) ⟨tab, 32 * n⟩ (32 * i + 24) (ext i).flags (G.fl_g rfl)
        F.table.read (show 32 * i + 24 + 4 ≤ 32 * n by omega)
        (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_24) (F.table.load_flags h11 hlt)
        (by show (k0 + 69) + 4 = k0 + 73; omega)) => s12 h12
      kreg h12 (K.and32ri h12.is r11 3 (k0 + 77) (h12.code (G.and_g rfl)) (by show (k0 + 73) + 4 = k0 + 77; omega)) => s13 h13
      simp only [zext_trunc32, i32_bv_3] at h13
      refine (Run.reg h13 (K.cmp32ri h13.is r11 1 (k0 + 81) (h13.code (G.one_g rfl)) (by show (k0 + 77) + 4 = k0 + 81; omega)) rfl).mono ?_
      intro s14 h14
      kit_norm at h14
      simp only [zext_trunc32, i32_bv_1] at h14
      exact ⟨_, _, by kit_norm_goal; exact h14⟩
    refine ExecReach.trans (ExecReach.of_steps hpre5) ?_
    rintro s14 ⟨r11', cf14, h14⟩
    by_cases hf : (ext i).flags &&& 3 = 1
    · refine (ExecReach.of_steps
        (Run.jcc_fall h14 (G.jne_g rfl) rfl (cc_ne_f (beq_iff_eq.mpr hf)))).mono ?_
      intro s15 h15
      exact Or.inl ⟨i, _, _, _, hlt, hb, fun _ => hf, h15⟩
    · refine (ExecReach.of_steps (Run.jcc_taken h14 (G.jne_g rfl) rfl
        (cc_ne_t (beq_eq_false_iff_ne.mpr hf)) hkt)).mono ?_
      intro s15 h15
      exact Or.inr ⟨_, _, _, _, h15⟩

/-- Both packed 16-bit guesses (`row0`, then `row1` with rotate-swap on hit): when either names an
    entry that holds the access (and a store may use), the access is resolved; otherwise control
    is at `slowOff w`. -/
theorem fast_guess (F : FastFrame prof.feat X ctx lo n tab ext q)
    (C : ExtFastCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w q)
    (h : Run X s ⟨Addr.add e 0, g, mem, vec, cf, zf⟩ (lo + 40) []) :
    ExecReach prof s (fun s' => FastRet X lo n ext w g vec s' ∨
      ∃ r10v r11v mem' cf' zf', Run X s' ⟨Addr.add e (slowOff w),
        ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 r10v).set r11 r11v, mem', vec,
        cf', zf'⟩ (lo + 24) [g.get r10, g.get r11]) := by
  have hX := F.act
  have G := C.front
  have hin := F.slotIn
  have hq := ctxSlot_ge q
  have hway1 : Addr.canonical prof.feat.la57 (Addr.add e (way1Off w)) = true :=
    G.way1.ctx0.canon (by cases q <;> decide +kernel)
  have hslow : Addr.canonical prof.feat.la57 (Addr.add e (slowOff w)) = true :=
    C.ctx1.canon (by cases q <;> decide +kernel)
  have hpushes : ExecSteps prof 2 s (fun s' => ∃ m1, Run X s' ⟨Addr.add e 4,
      ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 (g.get r10)).set r11 (g.get r11),
      m1, vec, cf, zf⟩ (lo + 24) [g.get r10, g.get r11]) := by
    kstep (Run.push hX h r11 2 G.push11 (F.pushW (lo + 32) (by omega) (by omega))) => s1 h1
    refine (Run.push hX h1 r10 4 G.push10 (F.pushW (lo + 24) (by omega) (by omega))).mono ?_
    intro s2 h2
    exact ⟨_, h2.congr_g (by cases g; rfl)⟩
  refine ExecReach.trans (ExecReach.of_steps hpushes) ?_
  rintro s2 ⟨m1, h2⟩
  refine ExecReach.trans (guess_way F G.way0 sext_i32_0x118 (.inl rfl)
    (by cases q <;> decide +kernel) (by decide +kernel) hway1 h2) ?_
  rintro s3 (⟨i, r11v', cf', zf', hi, hb, hfl, hhit0⟩ | ⟨r10v', r11v', cf', zf', hmiss0⟩)
  · have hgt0 : 4 + (if w then 83 else 69) = guessTail w := by cases w <;> rfl
    rw [hgt0] at hhit0
    exact (guess_ret0 F G hi hb hfl hhit0).mono fun _ h => Or.inl h
  · refine ExecReach.trans (guess_way F G.way1 sext_i32_0x11A (.inr rfl)
      (by cases q <;> cases w <;> decide +kernel) (by cases w <;> decide +kernel) hslow hmiss0) ?_
    rintro s4 (⟨i, r11v'', cf'', zf'', hi, hb, hfl, hhit1⟩ | ⟨r10v'', r11v'', cf'', zf'', hmiss1⟩)
    · have hgt1 : way1Off w + (if w then 83 else 69) = guessTail1 w := by cases w <;> rfl
      rw [hgt1] at hhit1
      exact (guess_ret1 F G hi hb hfl hhit1).mono fun _ h => Or.inl h
    · exact ExecReach.refl (Or.inr ⟨_, _, _, _, _, hmiss1⟩)

/-- From the search's first instruction to its pushes: with no table, or an address below its first
    entry, control is at the last two pops. -/
theorem fast_enter (F : FastFrame prof.feat X ctx lo n tab ext q)
    (C : ExtFastCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w q) {r10v r11v : BitVec 64}
    (h : Run X s ⟨Addr.add e (slowOff w),
      ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 r10v).set r11 r11v, mem, vec, cf, zf⟩
      (lo + 24) [g.get r10, g.get r11]) :
    ExecReach prof s (fun s' =>
      (∃ r11v' cf' zf', Run X s' ⟨Addr.add e (extFastTail w + 24),
        ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 r10v).set r11 r11v', mem, vec,
        cf', zf'⟩ (lo + 24) [g.get r10, g.get r11]) ∨
      (n ≠ 0 ∧ ∃ cf' zf', Run X s' ⟨Addr.add e (slowOff w + 51),
        ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 r10v).set r11 tab, mem, vec,
        cf', zf'⟩ (lo + 24) [g.get r10, g.get r11])) := by
  have hX := F.act
  have hin := F.slotIn
  have hq := ctxSlot_ge q
  have hn := table_bound F.table.canon
  have hout : Addr.canonical prof.feat.la57 (Addr.add e (extFastTail w + 24)) = true :=
    C.fpop10.canon (by decide +kernel)
  have hpre : ExecSteps prof 3 s (fun s' => Run X s' ⟨Addr.add e (slowOff w + 15),
      ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 r10v).set r11 (BitVec.ofNat 64 n),
      mem, vec, false, BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0⟩ (lo + 24)
      [g.get r10, g.get r11]) := by
    kit_norm at h
    kstep (Run.load64 h r11 rsp (ctxDisp1 q) (slowOff w + 5) X.stack (lo + ctxSlot q) ctx C.ctx1 hX.read
      (by omega) (ea_ctx1 q rfl) ((h.kept64 F.slotK).trans F.slot)
      (by cases q <;> cases w <;> decide +kernel)) => s2 h2
    kstep (Run.load64 h2 r11 r11 0x110 (slowOff w + 12) ⟨ctx, 0x918⟩ 0x110 (BitVec.ofNat 64 n) C.count1
      F.ctxR (show 0x110 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x110)
      ((h2.kept64 (F.ctxK 0x110 8 (by decide))).trans F.count)) => s3 h3
    refine (Run.reg h3 (K.test64rr h3.is r11 r11 (slowOff w + 15) (h3.code C.test_cnt)) rfl).mono ?_
    intro s4 h4
    kit_norm at h4
    kit_norm_goal
    exact h4
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  intro s4 h4
  by_cases hn0 : n = 0
  · have hz : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 n == 0) = true := by subst hn0; rfl
    refine (ExecReach.of_steps (Run.jcc_taken h4 C.je_cnt rfl (cc_e_t hz) hout)).mono ?_
    intro s5 h5
    exact Or.inl ⟨_, _, _, h5⟩
  have hz := ofNat_and_self_ne hn0 (by omega)
  have hpre2 : ExecSteps prof 4 s4 (fun s' => Run X s' ⟨Addr.add e (slowOff w + 36),
      ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 r10v).set r11 tab, mem, vec,
      false, tab &&& tab == 0⟩ (lo + 24) [g.get r10, g.get r11]) := by
    kit_norm at h4
    kstep (Run.jcc_fall h4 C.je_cnt rfl (cc_e_f hz)) => s5 h5
    kstep (Run.load64 h5 r11 rsp (ctxDisp1 q) (slowOff w + 26) X.stack (lo + ctxSlot q) ctx C.ctx2 hX.read
      (by omega) (ea_ctx1 q rfl) ((h5.kept64 F.slotK).trans F.slot)
      (by cases q <;> cases w <;> decide +kernel)) => s6 h6
    kstep (Run.load64 h6 r11 r11 0x108 (slowOff w + 33) ⟨ctx, 0x918⟩ 0x108 tab C.ptr F.ctxR
      (show 0x108 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x108)
      ((h6.kept64 (F.ctxK 0x108 8 (by decide))).trans F.ptr)) => s7 h7
    refine (Run.reg h7 (K.test64rr h7.is r11 r11 (slowOff w + 36) (h7.code C.test_ptr)) rfl).mono ?_
    intro s8 h8
    kit_norm at h8
    kit_norm_goal
    exact h8
  refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
  intro s8 h8
  cases hz2 : (tab &&& tab == 0) with
  | true =>
    refine (ExecReach.of_steps (Run.jcc_taken h8 C.je_ptr rfl (cc_e_t hz2) hout)).mono ?_
    intro s9 h9
    exact Or.inl ⟨_, _, _, h9⟩
  | false =>
    have hpre3 : ExecSteps prof 2 s8 (fun s' => ∃ zf', Run X s' ⟨Addr.add e (slowOff w + 45),
        ((g.set rsp (Addr.add X.stack.base (lo + 24))).set r10 r10v).set r11 tab, mem, vec,
        decide ((g.get rax).toNat < (ext 0).vmAddr.toNat), zf'⟩ (lo + 24)
        [g.get r10, g.get r11]) := by
      kit_norm at h8
      kstep (Run.jcc_fall h8 C.je_ptr rfl (cc_e_f hz2)) => s9 h9
      have h10 := K.cmp64rm h9.is rax r11 0 (slowOff w + 45) ⟨tab, 32 * n⟩ (32 * 0) (h9.code C.cmp_low)
        (h9.perm F.table.read) (show 32 * 0 + 8 ≤ 32 * n by omega) (ea_base rfl sext_i32_0)
      have hv := F.table.load_vm h9 (i := 0) (by omega)
      dsimp only at hv
      rw [hv] at h10
      refine (Run.reg h9 h10 rfl).mono ?_
      intro s10 h10
      exact ⟨_, by kit_norm_goal; exact h10⟩
    refine ExecReach.trans (ExecReach.of_steps hpre3) ?_
    rintro s10 ⟨zf10, h10⟩
    cases hlow : decide ((g.get rax).toNat < (ext 0).vmAddr.toNat) with
    | true =>
      refine (ExecReach.of_steps (Run.jcc_taken h10 C.jb_low rfl (cc_b_t hlow) hout)).mono ?_
      intro s11 h11
      exact Or.inl ⟨_, _, _, h11⟩
    | false =>
      refine (ExecReach.of_steps (Run.jcc_fall h10 C.jb_low rfl (cc_b_f hlow))).mono ?_
      intro s11 h11
      exact Or.inr ⟨hn0, _, _, h11⟩

/-- The bounds test of the entry `i` that `r13` points at. -/
theorem fast_check (F : TabFrame prof.feat X n tab ext) {k kt o : Nat} {vs : List (BitVec 64)}
    (C : CheckCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) k kt)
    (hcan : Addr.canonical prof.feat.la57 (Addr.add e kt) = true) {i : Nat} (hi : i < n)
    {sp r10v r11v r12v r14v : BitVec 64}
    (h : Run X s ⟨Addr.add e k,
      searchRegs g sp r10v r11v r12v (Addr.add tab (32 * i)) r14v, mem, vec, cf, zf⟩ o vs) :
    ExecReach prof s (fun s' => ∃ r14v' cf' zf',
      (Run X s' ⟨Addr.add e kt,
        searchRegs g sp (g.get rax - (ext i).vmAddr) r11v r12v (Addr.add tab (32 * i)) r14v',
        mem, vec, cf', zf'⟩ o vs) ∨
      (InEntry g (ext i) ∧ Run X s' ⟨Addr.add e (k + 26),
        searchRegs g sp (g.get rax - (ext i).vmAddr) r11v r12v (Addr.add tab (32 * i)) r14v',
        mem, vec, cf', zf'⟩ o vs)) := by
  have hpre : ExecSteps prof 3 s (fun s' => Run X s' ⟨Addr.add e (k + 10),
      searchRegs g sp (g.get rax - (ext i).vmAddr) r11v r12v (Addr.add tab (32 * i))
        (ext i).vmAddr, mem, vec,
      decide ((g.get rax).toNat < (ext i).vmAddr.toNat), g.get rax == (ext i).vmAddr⟩ o vs) := by
    dsimp only [searchRegs] at h
    kreg h (K.mov64rr h.is r10 rax (k + 3) (h.code C.mov_off)) => s1 h1
    kstep (Run.load64 h1 r14 r13 0 (k + 7) ⟨tab, 32 * n⟩ (32 * i) (ext i).vmAddr C.load_vm F.read
      (show 32 * i + 8 ≤ 32 * n by omega) (ea_tab' tab _) (F.load_vm h1 hi)) => s2 h2
    refine (Run.reg h2 (K.sub64rr h2.is r10 r14 (k + 10) (h2.code C.sub_off)) (by kit_rsp)).mono ?_
    intro s3 h3
    dsimp only [searchRegs]
    kit_norm_goal
    exact h3
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  intro s3 h3
  by_cases h1 : (g.get rax).toNat < (ext i).vmAddr.toNat
  · refine (ExecReach.of_steps
      (Run.jcc_taken h3 C.jb_low rfl (cc_b_t (decide_eq_true h1)) hcan)).mono ?_
    intro s4 h4
    exact ⟨_, _, _, Or.inl h4⟩
  have hpre2 : ExecSteps prof 3 s3 (fun s' => Run X s' ⟨Addr.add e (k + 19),
      searchRegs g sp (g.get rax - (ext i).vmAddr) r11v r12v (Addr.add tab (32 * i))
        ((ext i).len - g.get rcx), mem, vec,
      decide ((ext i).len.toNat < (g.get rcx).toNat), (ext i).len == g.get rcx⟩ o vs) := by
    dsimp only [searchRegs] at h3
    kstep (Run.jcc_fall h3 C.jb_low rfl (cc_b_f (decide_eq_false h1))) => s4 h4
    kstep (Run.load64 h4 r14 r13 8 (k + 16) ⟨tab, 32 * n⟩ (32 * i + 8) (ext i).len C.load_ln F.read
      (show 32 * i + 8 + 8 ≤ 32 * n by omega) (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_8)
      (F.load_len h4 hi)) => s5 h5
    refine (Run.reg h5 (K.sub64rr h5.is r14 rcx (k + 19) (h5.code C.sub_ln)) (by kit_rsp)).mono ?_
    intro s6 h6
    dsimp only [searchRegs]
    kit_norm_goal
    exact h6
  refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
  intro s6 h6
  by_cases h2 : (ext i).len.toNat < (g.get rcx).toNat
  · refine (ExecReach.of_steps
      (Run.jcc_taken h6 C.jb_ln rfl (cc_b_t (decide_eq_true h2)) hcan)).mono ?_
    intro s7 h7
    exact ⟨_, _, _, Or.inl h7⟩
  have hpre3 : ExecSteps prof 2 s6 (fun s' => Run X s' ⟨Addr.add e (k + 24),
      searchRegs g sp (g.get rax - (ext i).vmAddr) r11v r12v (Addr.add tab (32 * i))
        ((ext i).len - g.get rcx), mem, vec,
      decide ((g.get rax - (ext i).vmAddr).toNat < ((ext i).len - g.get rcx).toNat),
      g.get rax - (ext i).vmAddr == (ext i).len - g.get rcx⟩ o vs) := by
    dsimp only [searchRegs] at h6
    kstep (Run.jcc_fall h6 C.jb_ln rfl (cc_b_f (decide_eq_false h2))) => s7 h7
    exact (Run.reg h7 (K.cmp64rr h7.is r10 r14 (k + 24) (h7.code C.cmp_off)) rfl).mono
      fun s8 h8 => h8
  refine ExecReach.trans (ExecReach.of_steps hpre3) ?_
  intro s8 h8
  by_cases h9 : ((ext i).len - g.get rcx).toNat < (g.get rax - (ext i).vmAddr).toNat
  · have hcf : decide ((g.get rax - (ext i).vmAddr).toNat <
        ((ext i).len - g.get rcx).toNat) = false := decide_eq_false (by omega)
    have hzf : (g.get rax - (ext i).vmAddr == (ext i).len - g.get rcx) = false := by
      apply beq_eq_false_iff_ne.mpr
      intro heq
      rw [heq] at h9
      exact Nat.lt_irrefl _ h9
    refine (ExecReach.of_steps (Run.jcc_taken h8 C.ja_off rfl (cc_a_t hcf hzf) hcan)).mono ?_
    intro s9 h9
    exact ⟨_, _, _, Or.inl h9⟩
  · have hbe : decide ((g.get rax - (ext i).vmAddr).toNat <
        ((ext i).len - g.get rcx).toNat) = true ∨
        (g.get rax - (ext i).vmAddr == (ext i).len - g.get rcx) = true := by
      by_cases hlt : (g.get rax - (ext i).vmAddr).toNat < ((ext i).len - g.get rcx).toNat
      · exact Or.inl (decide_eq_true hlt)
      · exact Or.inr (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by omega)))
    refine (ExecReach.of_steps (Run.jcc_fall h8 C.ja_off rfl (cc_a_f hbe))).mono ?_
    intro s10 h10
    exact ⟨_, _, _, Or.inr ⟨⟨by omega, by omega, by omega⟩, h10⟩⟩

/-- The table search and the bounds test of its candidate: control is at the restore sequence or,
    with the candidate's index shifted into the guess table (when `< 65536`), at the hit. -/
theorem fast_search (F : FastFrame prof.feat X ctx lo n tab ext q)
    (C : ExtFastCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w q)
    (hmono : ∀ i j, i ≤ j → j < n → (ext i).vmAddr.toNat ≤ (ext j).vmAddr.toNat)
    {v14 v13 v12 v10 v11 : BitVec 64} {r13v r14v r10v : BitVec 64}
    (h : Run X s ⟨Addr.add e (slowOff w + 70),
      searchRegs g (Addr.add X.stack.base lo) r10v tab (BitVec.ofNat 64 n) r13v r14v,
      mem, vec, cf, zf⟩ lo [v14, v13, v12, v10, v11]) :
    ExecReach prof s (fun s' =>
      (∃ r10v' r12v' r13v' r14v' mem' cf' zf',
        Run X s' ⟨Addr.add e (extFastTail w + 18),
          searchRegs g (Addr.add X.stack.base lo) r10v' tab r12v' r13v' r14v',
          mem', vec, cf', zf'⟩ lo [v14, v13, v12, v10, v11]) ∨
      (∃ i r11v' r12v' r14v' mem' cf' zf', i < n ∧ InEntry g (ext i) ∧ Run X s' ⟨Addr.add e (slowOff w + 222),
        searchRegs g (Addr.add X.stack.base lo) (g.get rax - (ext i).vmAddr) r11v' r12v'
          (Addr.add tab (32 * i)) r14v', mem', vec, cf', zf'⟩ lo [v14, v13, v12, v10, v11])) := by
  have hX := F.act
  have hin := F.slotIn
  have hq := ctxSlot_ge q
  have hn := table_bound F.table.canon
  have hout : Addr.canonical prof.feat.la57 (Addr.add e (extFastTail w + 18)) = true :=
    C.fpop14.canon (by decide +kernel)
  have hafter : Addr.canonical prof.feat.la57 (Addr.add e (slowOff w + 222)) = true := by
    cases w
    · exact C.load_hp.canon (by decide +kernel)
    · exact (C.load_fl rfl).canon (by decide +kernel)
  have hpre : ExecSteps prof 1 s (fun s' => ∃ cf' zf', Run X s' ⟨Addr.add e (slowOff w + 73),
      searchRegs g (Addr.add X.stack.base lo) r10v tab (BitVec.ofNat 64 n) (BitVec.ofNat 64 0)
        r14v, mem, vec, cf', zf'⟩ lo [v14, v13, v12, v10, v11]) := by
    dsimp only [searchRegs] at h
    refine (Run.reg h (K.xor32rr h.is r13 r13 (slowOff w + 73) (h.code C.zero_lo)) (by kit_rsp)).mono ?_
    intro s1 h1
    kit_norm at h1
    rw [xor_self_zext] at h1
    exact ⟨_, _, by dsimp only [searchRegs]; exact h1⟩
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  rintro s1 ⟨cf1, zf1, h1⟩
  refine ExecReach.trans (table_loop F.table C.loop (C.test_lo.canon (by decide +kernel)) hmono
    n 0 n (by omega) (Nat.zero_le _) (Nat.le_refl _) (fun j hj => absurd hj (Nat.not_lt_zero _))
    (fun j hj hjn => absurd hjn (by omega)) s1 _ _ mem _ _ h1) ?_
  rintro s2 ⟨c, r10', r12', r14', cf2, zf2, hcn, _, _, h2⟩
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · subst hc0
    dsimp only [searchRegs] at h2
    refine ExecReach.of_steps (n := 2) ?_
    kreg h2 (K.test64rr h2.is r13 r13 (slowOff w + 124) (h2.code C.test_lo)) => s3 h3
    refine (Run.jcc_taken h3 C.je_lo rfl
      (cc_e_t (show (BitVec.ofNat 64 0 &&& BitVec.ofNat 64 0 == 0) = true from rfl)) hout).mono ?_
    intro s4 h4
    exact Or.inl ⟨_, _, _, _, _, _, _, by dsimp only [searchRegs]; exact h4⟩
  obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := ⟨c - 1, by omega⟩
  have hi : i < n := by omega
  have hz := ofNat_and_self_ne (x := i + 1) (by omega) (by omega)
  have hpre2 : ExecSteps prof 6 s2 (fun s' => ∃ cf' zf', Run X s' ⟨Addr.add e (slowOff w + 144),
      searchRegs g (Addr.add X.stack.base lo) r10' tab (BitVec.ofNat 64 i)
        (Addr.add tab (32 * i)) r14', mem, vec, cf', zf'⟩ lo [v14, v13, v12, v10, v11]) := by
    dsimp only [searchRegs] at h2
    kreg h2 (K.test64rr h2.is r13 r13 (slowOff w + 124) (h2.code C.test_lo)) => s3 h3
    kstep (Run.jcc_fall h3 C.je_lo rfl (cc_e_f hz)) => s4 h4
    kreg h4 (K.sub64ri h4.is r13 1 (slowOff w + 134) (h4.code C.dec)) => s5 h5
    rw [sext_i32_1, ofNat_sub_ofNat (by omega) (by omega), show i + 1 - 1 = i by omega] at h5
    kreg h5 (K.mov64rr h5.is r12 r13 (slowOff w + 137) (h5.code C.mov_ix)) => s6 h6
    kregx h6 (K.shift64imm h6.is .shl r13 5 (slowOff w + 141) (h6.code C.shl_ix)) => s7 h7
    rw [evalShl5, ofNat_shl5] at h7
    refine (Run.reg h7 (K.add64rr h7.is r13 r11 (slowOff w + 144) (h7.code C.add_ix)) (by kit_rsp)).mono ?_
    intro s8 h8
    kit_norm at h8
    rw [ofNat_add_tab] at h8
    exact ⟨_, _, by dsimp only [searchRegs]; exact h8⟩
  refine ExecReach.trans (ExecReach.of_steps hpre2) ?_
  rintro s8 ⟨cf8, zf8, h8⟩
  refine ExecReach.trans (fast_check F.table C.check2 hout hi h8) ?_
  rintro s9 ⟨r14'', cf9, zf9, h9 | ⟨hb, h9⟩⟩
  · exact ExecReach.refl (Or.inl ⟨_, _, _, _, _, _, _, h9⟩)
  · have hcmp64 : ExecSteps prof 1 s9 (fun s' => ∃ zf', Run X s' ⟨Addr.add e (slowOff w + 177),
        searchRegs g (Addr.add X.stack.base lo) (g.get rax - (ext i).vmAddr) tab (BitVec.ofNat 64 i)
          (Addr.add tab (32 * i)) r14'', mem, vec,
        decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 0x10000).toNat), zf'⟩ lo
        [v14, v13, v12, v10, v11]) := by
      dsimp only [searchRegs] at h9
      have k9 := K.cmp64ri h9.is r12 0x10000 (slowOff w + 177) (h9.code C.cmp_64k)
        (by cases w <;> decide +kernel)
      rw [sext_i32_0x10000] at k9
      refine (Run.reg h9 k9 rfl).mono ?_
      intro s10 h10
      kit_norm at h10
      exact ⟨_, by dsimp only [searchRegs]; kit_norm_goal; exact h10⟩
    refine ExecReach.trans (ExecReach.of_steps hcmp64) ?_
    rintro s9a ⟨zf9a, h9a⟩
    by_cases h64k : i < 0x10000
    case neg =>
      have hcf64 : decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 0x10000).toNat) = false := by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        exact decide_eq_false (by omega)
      refine (ExecReach.of_steps (Run.jcc_taken h9a C.jae_64k rfl (cc_ae_t hcf64) hafter)).mono ?_
      intro s10 h10
      exact Or.inr ⟨i, _, _, _, _, _, _, hi, hb, h10⟩
    have hcf64 : decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 0x10000).toNat) = true := by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      exact decide_eq_true (by omega)
    obtain ⟨j, hj, hslot⟩ := guess_slot (g.get rax)
    kit_norm at hslot
    refine ExecReach.of_steps (n := 10) ?_
    dsimp only [searchRegs] at h9a
    have hfit := h9a.fit
    kstep (Run.jcc_fall h9a C.jae_64k rfl (cc_ae_f hcf64)) => s9b h9b
    kstep (Run.load64 h9b r11 rsp (ctxDisp2 q) (slowOff w + 184) X.stack (lo + ctxSlot q) ctx C.ctx4 hX.read
      (by omega) (ea_ctx2 q rfl) ((h9b.kept64 F.slotK).trans F.slot)
      (by cases q <;> cases w <;> decide +kernel)) => s10 h10
    kreg h10 (K.mov64rr h10.is r14 rax (slowOff w + 187) (h10.code C.slot2.mov_a)) => s11 h11
    kregx h11 (K.shift64imm h11.is .shr r14 11 (slowOff w + 191) (h11.code C.slot2.shr_a)) => s12 h12
    rw [evalShr11] at h12
    kreg h12 (K.and32ri h12.is r14 0x7FC (slowOff w + 198) (h12.code C.slot2.and_a)) => s13 h13
    rw [hslot] at h13
    kreg h13 (K.add64rr h13.is r14 r11 (slowOff w + 201) (h13.code C.slot2.add_a)) => s14 h14
    rw [ofNat_add_tab] at h14
    kstep (Run.load32 h14 r11 r14 0x118 (slowOff w + 208) ⟨ctx, 0x918⟩ (4 * j + 0x118) _ C.ld_old
      F.ctxR (show 4 * j + 0x118 + 4 ≤ 0x918 by omega) (ea_off (sp := ⟨ctx, 0x918⟩) rfl sext_i32_0x118)
      rfl) => s15 h15
    kregx h15 (K.shl32imm_at h15.is r11 16 (slowOff w + 212) (h15.code C.shl_old)) => s16 h16
    kregx h16 (K.or32rr_at h16.is r11 r12 (slowOff w + 215) (h16.code C.or_new)) => s17 h17
    refine (Run.store32 h17 r14 0x118 r11 (slowOff w + 222) ⟨ctx, 0x918⟩ (4 * j + 0x118) C.remember F.ctxW
      (show 4 * j + 0x118 + 4 ≤ 0x918 by omega) (ea_off (sp := ⟨ctx, 0x918⟩) rfl sext_i32_0x118)
      (F.guessW j hj)
      (fun q hq => F.guessSep j hj _ (by simp only [List.length_cons, List.length_nil] at hq; omega))).mono ?_
    intro s18 h18
    exact Or.inr ⟨i, _, _, _, _, _, _, hi, hb, by dsimp only [searchRegs]; exact h18⟩

/-- The hit return from its first instruction. -/
theorem fast_ret (F : FastFrame prof.feat X ctx lo n tab ext q)
    (C : ExtFastCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w q)
    {i : Nat} (hi : i < n) (hb : InEntry g (ext i)) (hfl : w = true → (ext i).flags &&& 3 = 1)
    {r11v r12v r14v : BitVec 64}
    (h : Run X s ⟨Addr.add e (extFastTail w),
      searchRegs g (Addr.add X.stack.base lo) (g.get rax - (ext i).vmAddr) r11v r12v
        (Addr.add tab (32 * i)) r14v, mem, vec, cf, zf⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, g.get r11]) :
    ExecReach prof s (FastRet X lo n ext w g vec) := by
  have hX := F.act
  have hin := F.slotIn
  have hq := ctxSlot_ge q
  dsimp only [searchRegs] at h
  refine ExecReach.of_steps (n := 8) ?_
  kstep (Run.load64 h rax r13 16 (extFastTail w + 4) ⟨tab, 32 * n⟩ (32 * i + 16) (ext i).hostPtr
    C.load_hp F.table.read (show 32 * i + 16 + 8 ≤ 32 * n by omega)
    (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_16) (F.table.load_ptr h hi)) => s1 h1
  kreg h1 (K.add64rr h1.is rax r10 (extFastTail w + 7) (h1.code C.add_hp)) => s2 h2
  kstep (Run.pop hX h2 r14 (extFastTail w + 9) C.hpop14) => s3 h3
  kstep (Run.pop hX h3 r13 (extFastTail w + 11) C.hpop13) => s4 h4
  kstep (Run.pop hX h4 r12 (extFastTail w + 13) C.hpop12) => s5 h5
  kstep (Run.pop hX h5 r10 (extFastTail w + 15) C.hpop10) => s6 h6
  kstep (Run.pop hX h6 r11 (extFastTail w + 17) C.hpop11) => s7 h7
  refine (Run.ret hX h7 C.hret (by omega) F.retK F.retCanon).mono ?_
  rintro s8 ⟨h8, hf⟩
  kit_norm at h8
  exact ⟨i, _, _, _, hi, hb, hfl, by kit_norm_goal; exact h8, hf⟩

/-- The hit: a store also needs `flags & 3 = 1`, else it goes to the restore sequence. -/
theorem fast_hit (F : FastFrame prof.feat X ctx lo n tab ext q)
    (C : ExtFastCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w q)
    (hsp : g.get rsp = Addr.add X.stack.base (lo + 40))
    {i : Nat} (hi : i < n) (hb : InEntry g (ext i)) {r11v r12v r14v : BitVec 64}
    (h : Run X s ⟨Addr.add e (slowOff w + 222),
      searchRegs g (Addr.add X.stack.base lo) (g.get rax - (ext i).vmAddr) r11v r12v
        (Addr.add tab (32 * i)) r14v, mem, vec, cf, zf⟩ lo
      [g.get r14, g.get r13, g.get r12, g.get r10, g.get r11]) :
    ExecReach prof s (fun s' => FastMiss X e lo w g vec s' ∨ FastRet X lo n ext w g vec s') := by
  cases w with
  | false => exact (fast_ret F C hi hb (fun h => by cases h) h).mono fun _ h => Or.inr h
  | true =>
    have hpre : ExecSteps prof 3 s (fun s' => ∃ r14v' cf', Run X s' ⟨Addr.add e (slowOff true + 234),
        searchRegs g (Addr.add X.stack.base lo) (g.get rax - (ext i).vmAddr) r11v r12v
          (Addr.add tab (32 * i)) r14v', mem, vec, cf', (ext i).flags &&& 3 == 1⟩ lo
        [g.get r14, g.get r13, g.get r12, g.get r10, g.get r11]) := by
      dsimp only [searchRegs] at h
      kstep (Run.load32 h r14 r13 24 (slowOff true + 226) ⟨tab, 32 * n⟩ (32 * i + 24) (ext i).flags (C.load_fl rfl)
        F.table.read (show 32 * i + 24 + 4 ≤ 32 * n by omega)
        (ea_off (sp := ⟨tab, 32 * n⟩) rfl sext_i32_24) (F.table.load_flags h hi)) => s1 h1
      kreg h1 (K.and32ri h1.is r14 3 (slowOff true + 230) (h1.code (C.and3 rfl))) => s2 h2
      simp only [zext_trunc32, i32_bv_3] at h2
      refine (Run.reg h2 (K.cmp32ri h2.is r14 1 (slowOff true + 234) (h2.code (C.cmp1 rfl))) rfl).mono ?_
      intro s3 h3
      kit_norm at h3
      simp only [zext_trunc32, i32_bv_1] at h3
      exact ⟨_, _, by dsimp only [searchRegs]; exact h3⟩
    refine ExecReach.trans (ExecReach.of_steps hpre) ?_
    rintro s3 ⟨r14', cf3, h3⟩
    by_cases hf : (ext i).flags &&& 3 = 1
    · refine ExecReach.trans (ExecReach.of_steps
        (Run.jcc_fall h3 (C.jne_fl rfl) rfl (cc_ne_f (beq_iff_eq.mpr hf)))) ?_
      intro s4 h4
      exact (fast_ret F C hi hb (fun _ => hf) h4).mono fun _ h => Or.inr h
    · refine ExecReach.trans (ExecReach.of_steps
        (Run.jcc_taken h3 (C.jne_fl rfl) rfl (cc_ne_t (beq_eq_false_iff_ne.mpr hf))
          (C.fpop14.canon (by decide +kernel)))) ?_
      intro s4 h4
      exact (fast_out5 F C hsp h4).mono fun _ h => Or.inl h

/-- The whole fast path, over its surroundings. -/
theorem fast_run (F : FastFrame prof.feat X ctx lo n tab ext q)
    (C : ExtFastCode (fun k bs => CodeK prof.feat X (Addr.add e k) bs) w q)
    (hmono : ∀ i j, i ≤ j → j < n → (ext i).vmAddr.toNat ≤ (ext j).vmAddr.toNat)
    (h : Run X s ⟨Addr.add e 0, g, mem, vec, cf, zf⟩ (lo + 40) []) :
    ExecReach prof s (fun s' => FastMiss X e lo w g vec s' ∨ FastRet X lo n ext w g vec s') := by
  have hX := F.act
  have hin := F.slotIn
  have hq := ctxSlot_ge q
  have hsp := h.sp
  dsimp only at hsp
  refine ExecReach.trans (fast_guess F C h) ?_
  rintro s0 (h0 | ⟨r10v, r11v, m1, cf0, zf0, h0⟩)
  · exact ExecReach.refl (Or.inr h0)
  refine ExecReach.trans (fast_enter F C h0) ?_
  rintro s1 (⟨r11v', cf1, zf1, h1⟩ | ⟨hn0, cf1, zf1, h1⟩)
  · exact (fast_out2 F C hsp h1).mono fun _ h => Or.inl h
  have hpre : ExecSteps prof 5 s1 (fun s' => ∃ mem', Run X s' ⟨Addr.add e (slowOff w + 70),
      searchRegs g (Addr.add X.stack.base lo) r10v tab (BitVec.ofNat 64 n) (g.get r13) (g.get r14),
      mem', vec, cf1, zf1⟩ lo [g.get r14, g.get r13, g.get r12, g.get r10, g.get r11]) := by
    kit_norm at h1
    kstep (Run.push hX h1 r12 (slowOff w + 53) C.push12 (F.pushW (lo + 16) (by omega) (by omega))) => s3 h3
    kstep (Run.push hX h3 r13 (slowOff w + 55) C.push13 (F.pushW (lo + 8) (by omega) (by omega))) => s4 h4
    kstep (Run.push hX h4 r14 (slowOff w + 57) C.push14 (F.pushW lo (by omega) (by omega))) => s5 h5
    kstep (Run.load64 h5 r12 rsp (ctxDisp2 q) (slowOff w + 62) X.stack (lo + ctxSlot q) ctx C.ctx3 hX.read
      (by omega) (ea_ctx2 q rfl) ((h5.kept64 F.slotK).trans F.slot)
      (by cases q <;> cases w <;> decide +kernel)) => s6 h6
    refine (Run.load64 h6 r12 r12 0x110 (slowOff w + 70) ⟨ctx, 0x918⟩ 0x110 (BitVec.ofNat 64 n) C.count2
      F.ctxR (show 0x110 + 8 ≤ 0x918 by decide) (ea_base rfl sext_i32_0x110)
      ((h6.kept64 (F.ctxK 0x110 8 (by decide))).trans F.count)).mono ?_
    intro s7 h7
    kit_norm at h7
    exact ⟨_, by dsimp only [searchRegs]; kit_norm_goal; exact h7⟩
  refine ExecReach.trans (ExecReach.of_steps hpre) ?_
  rintro s2 ⟨m2, h2⟩
  refine ExecReach.trans (fast_search F C hmono h2) ?_
  rintro s4 (⟨_, _, _, _, _, _, _, h4⟩ | ⟨i, _, _, _, _, _, _, hi, hb, h4⟩)
  · exact (fast_out5 F C hsp h4).mono fun _ h => Or.inl h
  · exact fast_hit F C hsp hi hb h4

end Fast

#trjitt_verify_axioms fast_run

/-! ## 5. The fast path from the helper label -/

/-- What the fast path may write: the native stack below the entry `rsp`, and the guess table at
    `ctx + 0x118`. -/
def FastW (env : HostEnv) (hi : Nat) (a : Addr) : Prop :=
  StackBelow env hi a ∨ (env.ctx.toNat + 0x118 ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0x918)

/-- `Exit` with the write set of the fast path. -/
def FastExit (env : HostEnv) (hi : Nat) (s : State) (res : BitVec 64) (s' : State) : Prop :=
  ∃ g' mem' cf' zf',
    Is s.cpu.pkru s.cpu.rflags.df s'
      ⟨rd64 s.proc.mm.mem (Addr.add env.stack.base hi), g', mem', s.cpu.vec, cf', zf'⟩ ∧
    g'.get rax = res ∧ g'.get rsp = Addr.add env.stack.base (hi + 8) ∧
    Keep [rax, rsp] s.cpu.gpr g' ∧
    MemFrame (FastW env hi) s.proc.mm.mem mem'

/-- The fast path fell through: control is at offset `off'` of the image with the registers of
    the entry state `s`, and memory differs only on `FastW`. -/
structure FastFall (env : HostEnv) (hi off' : Nat) (s s' : State) : Prop where
  rip   : s'.cpu.rip = Addr.add env.code.base off'
  gpr   : s'.cpu.gpr = s.cpu.gpr
  vec   : s'.cpu.vec = s.cpu.vec
  pkru  : s'.cpu.pkru = s.cpu.pkru
  tf    : s'.cpu.rflags.tf = false
  ac    : s'.cpu.rflags.ac = false
  df    : s'.cpu.rflags.df = s.cpu.rflags.df
  shstk : s'.thread.shstk = none
  frame : MemFrame (FastW env hi) s.proc.mm.mem s'.proc.mm.mem

/-- The entry conditions of the fast path: those of a translation helper (`Entry`), with the context
    pointer one word further up in front of the window resolver (`q`). -/
structure FastEntry (feat : Features) (env : HostEnv) (s : State) (hi width : Nat) (q : Bool) :
    Prop where
  tf    : s.cpu.rflags.tf = false
  ac    : s.cpu.rflags.ac = false
  df    : s.cpu.rflags.df = false
  shstk : s.thread.shstk = none
  rsp   : s.cpu.gpr.get rsp = Addr.add env.stack.base hi
  room  : 120 ≤ hi
  top   : hi + 72 ≤ env.stack.len
  ctx   : rd64 s.proc.mm.mem (Addr.add env.stack.base (hi + (if q then 32 else 24))) = env.ctx
  rcx   : s.cpu.gpr.get rcx = BitVec.ofNat 64 width
  wpos  : 1 ≤ width
  wlt   : width < 2 ^ 32
  ret   : Addr.canonical feat.la57 (rd64 s.proc.mm.mem (Addr.add env.stack.base hi)) = true
  env   : EnvOk feat env s

theorem Entry.fast {feat : Features} {env : HostEnv} {s : State} {hi width : Nat}
    (h : Entry feat env s hi width) : FastEntry feat env s hi width false :=
  ⟨h.tf, h.ac, h.df, h.shstk, h.rsp, h.room, h.top, h.ctx, h.rcx, h.wpos, h.wlt, h.ret, h.env⟩

theorem FastEntry.entry {feat : Features} {env : HostEnv} {s : State} {hi width : Nat}
    (h : FastEntry feat env s hi width false) : Entry feat env s hi width :=
  ⟨h.tf, h.ac, h.df, h.shstk, h.rsp, h.room, h.top, h.ctx, h.rcx, h.wpos, h.wlt, h.ret, h.env⟩

theorem envOk_of_frame {feat : Features} {env : HostEnv} {s s' : State} {W : Addr → Prop}
    (henv : EnvOk feat env s) (hpk : s'.cpu.pkru = s.cpu.pkru)
    (hf : MemFrame W s.proc.mm.mem s'.proc.mm.mem) : EnvOk feat env s' :=
  { ctx_canon := henv.ctx_canon
    stack_canon := henv.stack_canon
    code_canon := henv.code_canon
    ctx_stack := henv.ctx_stack
    ctx_code := henv.ctx_code
    stack_code := henv.stack_code
    ctx_read := spanPerm_frame hpk hf.check henv.ctx_read
    ctx_write := spanPerm_frame hpk hf.check henv.ctx_write
    stack_read := spanPerm_frame hpk hf.check henv.stack_read
    stack_write := spanPerm_frame hpk hf.check henv.stack_write
    noalias := hf.noalias }

section Wrap

variable {feat : Features} {ver : Version} {env : HostEnv} {L : HostLayout} {m : GuestMem}
  {s s1 s' : State} {hi width off' : Nat} {res : BitVec 64} {q : Bool}

/-- `FastW` misses the native stack from `rsp` up. -/
theorem fastW_above (henv : EnvOk feat env s) {o n : Nat} (ho : hi ≤ o)
    (hlen : o + n ≤ env.stack.len) :
    ∀ i, i < n → ¬ FastW env hi (Addr.add (Addr.add env.stack.base o) i) := by
  intro i hi'
  have hc := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hc
  dsimp only at hc
  rw [addr_add_add]
  have := span_add_toNat henv.stack_canon (i := o + i) (by omega)
  unfold FastW StackBelow
  omega

/-- `FastW` misses a span that is disjoint from the native stack and the context. -/
theorem fastW_other {sp : HostSpan} (hcan : sp.canonicalLa48) (hd : sp.disjoint env.stack)
    (hdc : sp.disjoint env.ctxSpan) {o n : Nat} (hhi : hi ≤ env.stack.len)
    (hlen : o + n ≤ sp.len) :
    ∀ i, i < n → ¬ FastW env hi (Addr.add (Addr.add sp.base o) i) := by
  intro i hi'
  rw [addr_add_add]
  have := span_add_toNat hcan (i := o + i) (by omega)
  unfold HostSpan.disjoint at hd hdc
  unfold HostEnv.ctxSpan at hdc
  dsimp only at hdc
  unfold FastW StackBelow
  omega

/-- `GuestMapped` does not read the guess table: whatever a lookup or the host writes there leaves the
    guest memory it describes alone. -/
theorem mappedBytes_not_guess {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver feat env L m s P) (henv : EnvOk feat env s) {a : Addr}
    (ha : MappedBytes env L m a) :
    ¬ (env.ctx.toNat + 0x118 ≤ a.toNat ∧ a.toNat < env.ctx.toNat + 0x918) := by
  have hcs := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  rcases ha with ⟨sp, hsp, h1, h2⟩ | h | h
  · obtain ⟨hc, _, _⟩ := hm.owned_sep sp hsp
    unfold HostSpan.disjoint HostEnv.ctxSpan at hc
    dsimp only at hc
    omega
  · omega
  · omega

theorem mapped_of_frame {P : HostLayout → GuestMem → Prop} (hm : GuestMapped ver feat env L m s P) (henv : EnvOk feat env s)
    (hhi : hi ≤ env.stack.len) (hpk : s'.cpu.pkru = s.cpu.pkru)
    (hf : MemFrame (FastW env hi) s.proc.mm.mem s'.proc.mm.mem) :
    GuestMapped ver feat env L m s' P := by
  refine hm.frame henv hpk hf.check (fun a ha => hf.read a ?_)
  have h1 := mappedBytes_not_guess hm henv ha
  have h3 := (mappedBytes_not_scratch hm henv ha).2.2
  unfold FastW StackBelow
  omega

/-- A fall-through leaves the helper's entry conditions in place. -/
theorem FastFall.entry (h : FastFall env hi off' s s') (hE : FastEntry feat env s hi width q) :
    FastEntry feat env s' hi width q := by
  have htop := hE.top
  have hk : ∀ o, hi ≤ o → o + 8 ≤ env.stack.len →
      rd64 s'.proc.mm.mem (Addr.add env.stack.base o) =
        rd64 s.proc.mm.mem (Addr.add env.stack.base o) :=
    fun o h1 h2 => h.frame.rd64 (fastW_above hE.env h1 h2)
  exact
    { tf := h.tf
      ac := h.ac
      df := h.df.trans hE.df
      shstk := h.shstk
      rsp := by rw [h.gpr]; exact hE.rsp
      room := hE.room
      top := hE.top
      ctx := (hk _ (by split <;> omega) (by split <;> omega)).trans hE.ctx
      rcx := by rw [h.gpr]; exact hE.rcx
      wpos := hE.wpos
      wlt := hE.wlt
      ret := by rw [hk _ (Nat.le_refl _) (by omega)]; exact hE.ret
      env := envOk_of_frame hE.env h.pkru h.frame }

theorem FastFall.mapped {P : HostLayout → GuestMem → Prop} (h : FastFall env hi off' s s') (hE : FastEntry feat env s hi width q)
    (hm : GuestMapped ver feat env L m s P) : GuestMapped ver feat env L m s' P :=
  mapped_of_frame hm hE.env (by have := hE.top; omega) h.pkru h.frame

/-- The code image is as it was: a loaded image stays loaded. -/
theorem FastFall.loaded (h : FastFall env hi off' s s') (hE : FastEntry feat env s hi width q)
    {buf : ByteArray} (hlen : buf.size ≤ env.code.len)
    (hload : CodeBuf.LoadedX64 feat s env.code.base buf) :
    CodeBuf.LoadedX64 feat s' env.code.base buf := by
  have henv := hE.env
  have htop := hE.top
  intro i hi'
  obtain ⟨h1, h2, h3⟩ := hload i hi'
  refine ⟨h1, by rw [h.pkru, h.frame.check]; exact h2, ?_⟩
  have := fastW_other (hi := hi) henv.code_canon (HostSpan.disjoint_symm henv.stack_code)
    (HostSpan.disjoint_symm henv.ctx_code) (o := i) (n := 1) (by omega) (by omega) 0 (by omega)
  rw [addr_add_zero] at this
  rw [h.frame.read _ this]
  exact h3

/-- A helper that returns after a fall-through returns to the fast path's caller. -/
theorem FastFall.exit (h : FastFall env hi off' s s1) (hE : FastEntry feat env s hi width q)
    (hx : Exit env hi s1 res s') : FastExit env hi s res s' := by
  have htop := hE.top
  obtain ⟨g', mem', cf', zf', his, hr, hsp, hk, hf⟩ := hx
  have hret : rd64 s1.proc.mm.mem (Addr.add env.stack.base hi) =
      rd64 s.proc.mm.mem (Addr.add env.stack.base hi) :=
    h.frame.rd64 (fastW_above hE.env (Nat.le_refl _) (by omega))
  rw [hret, h.vec, h.pkru, h.df] at his
  rw [h.gpr] at hk
  exact ⟨g', mem', cf', zf', his, hr, hsp, hk,
    h.frame.trans (hf.mono fun a ha => Or.inl ha)⟩

theorem FastExit.vec (hx : FastExit env hi s res s') : s'.cpu.vec = s.cpu.vec := by
  obtain ⟨g', mem', cf', zf', his, _⟩ := hx
  exact his.vec

theorem FastExit.frame (hx : FastExit env hi s res s') :
    s'.cpu.pkru = s.cpu.pkru ∧ MemFrame (FastW env hi) s.proc.mm.mem s'.proc.mm.mem := by
  obtain ⟨g', mem', cf', zf', his, _, _, _, hf⟩ := hx
  exact ⟨his.pkru, by rw [his.mem]; exact hf⟩

/-- The return meets the helper interface for any frame top `top`: nothing at or above the entry
    `rsp` is written, the window tables included. -/
theorem FastExit.returned (hx : FastExit env hi s res s') (hE : Entry feat env s hi width)
    (top : Nat) : Returned feat env hi top s res s' := by
  have henv := hE.env
  have htop := hE.top
  have hvec := hx.vec
  obtain ⟨hpk, hfr⟩ := hx.frame
  obtain ⟨g', mem', cf', zf', his, hr, hsp, hk, _⟩ := hx
  have hg : s'.cpu.gpr = g' := his.gpr
  have htr : env.tramp s'.proc.mm.mem = env.tramp s.proc.mm.mem := by
    refine hfr.rd64 fun i hi' => ?_
    have hc := henv.ctx_stack
    unfold HostSpan.disjoint HostEnv.ctxSpan at hc
    dsimp only at hc
    have e : (Addr.add env.ctx (0xB0 + i)).toNat = env.ctx.toNat + (0xB0 + i) :=
      span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (by show 0xB0 + i ≤ 0x918; omega)
    rw [addr_add_add]
    unfold FastW StackBelow
    omega
  exact
    { rip := his.rip
      rax := by rw [hg]; exact hr
      rsp := by rw [hg]; exact hsp
      keep := by rw [hg]; exact hk
      xmm5 := by unfold xmmLo; rw [hvec]
      xmm6 := by unfold xmmLo; rw [hvec]
      tf := his.tf
      ac := his.ac
      df := his.df.trans hE.df
      pkru := hpk
      shstk := his.shstk
      env_ok := envOk_of_frame henv hpk hfr
      tramp := fun h => ⟨by rw [htr]; exact h.ne, by rw [htr]; exact h.canon,
        by rw [htr]; exact h.out⟩
      regs := regsKept_of_read henv fun a h1 h2 => hfr.read a fun hb => by
        have hd := henv.ctx_stack
        unfold HostSpan.disjoint HostEnv.ctxSpan at hd
        unfold FastW StackBelow at hb
        dsimp only at hd
        omega
      code := fun i hi' => by
        have := fastW_other (hi := hi) henv.code_canon (HostSpan.disjoint_symm henv.stack_code)
          (HostSpan.disjoint_symm henv.ctx_code) (o := i) (n := 1) (by omega) (by omega) 0
          (by omega)
        rw [addr_add_zero] at this
        exact ⟨hfr.read _ this, fun feat pk acc => hfr.check feat pk acc _⟩
      frames := fun a h1 h2 _ => by
        refine hfr.read a ?_
        have hc := henv.ctx_stack
        unfold HostSpan.disjoint HostEnv.ctxSpan at hc
        dsimp only at hc
        unfold FastW StackBelow
        omega }

/-- The fast path writes to none of the fields before the guess table. -/
theorem ctx_kept (hhi : hi ≤ env.stack.len) (henv : EnvOk feat env s) (off k : Nat) (h : off + k ≤ 0x118) :
    ∀ i, i < k → ¬ FastW env hi (Addr.add (Addr.add env.ctx off) i) := by
  intro i hi'
  have hcs := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  rw [addr_add_add]
  have := span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (i := off + i)
    (by show off + i ≤ 0x918; omega)
  have e : (Addr.add env.ctx (off + i)).toNat = env.ctx.toNat + (off + i) := this
  unfold FastW StackBelow
  omega

/-- The region table of a mapped guest memory, which the fast path does not write. -/
theorem tabFrame_of_mapped {P : HostLayout → GuestMem → Prop} (hhi : hi ≤ env.stack.len) (hm : GuestMapped ver feat env L m s P) :
    TabFrame feat ⟨s, FastW env hi, env.stack⟩ L.count L.extPtr L.ext :=
  { canon := hm.owned_canon _ .table
    read := hm.owned_read _ .table
    keep := fun off k hk =>
      fastW_other (sp := ⟨L.extPtr, 32 * L.count⟩) (hm.owned_canon _ .table)
        (hm.owned_sep _ .table).2.1 (hm.owned_sep _ .table).1 (by omega) hk
    entries := hm.ext_at }

/-- The surroundings of the fast path entered at `rsp = stack.base + lo + 40` over a mapped
    guest memory. -/
theorem fastFrame_of_entry {P : HostLayout → GuestMem → Prop} {lo : Nat} (hE : FastEntry feat env s (lo + 40) width q)
    (hm : GuestMapped ver feat env L m s P) :
    FastFrame feat ⟨s, FastW env (lo + 40), env.stack⟩ env.ctx lo L.count
      L.extPtr L.ext q := by
  have henv := hE.env
  have htop := hE.top
  have hcs := henv.ctx_stack
  unfold HostSpan.disjoint HostEnv.ctxSpan at hcs
  dsimp only at hcs
  exact
    { act := ⟨henv.stack_canon, henv.stack_read, henv.stack_write⟩
      ctxR := henv.ctx_read
      ctxW := henv.ctx_write
      ctxK := ctx_kept (by omega) henv
      guessW := fun j hj i hi' => by
        rw [addr_add_add]
        have e : (Addr.add env.ctx (4 * j + 0x118 + i)).toNat = env.ctx.toNat + (4 * j + 0x118 + i) :=
          span_add_toNat (sp := env.ctxSpan) henv.ctx_canon (by show 4 * j + 0x118 + i ≤ 0x918; omega)
        exact Or.inr (by omega)
      guessSep := fun j hj o ho =>
        sep_spans (sp2 := env.ctxSpan) henv.stack_canon henv.ctx_canon
          (HostSpan.disjoint_symm henv.ctx_stack) ho (show 4 * j + 0x118 + 4 ≤ 0x918 by omega)
      slot := by have := hE.ctx; cases q <;> exact this
      slotK := fastW_above henv (by have := ctxSlot_ge q; omega)
        (show lo + ctxSlot q + 8 ≤ env.stack.len by have := ctxSlot_ge q; omega)
      slotIn := show lo + ctxSlot q + 8 ≤ env.stack.len by have := ctxSlot_ge q; omega
      pushW := fun o _ h2 i hi' => Or.inl (stackBelow_push henv (by omega) (by omega) i hi')
      retK := fastW_above henv (Nat.le_refl _) (show lo + 40 + 8 ≤ env.stack.len by omega)
      retCanon := hE.ret
      count := hm.ext_count
      ptr := hm.ext_ptr
      table := tabFrame_of_mapped (by omega) hm }

theorem codeK_fast (henv : EnvOk feat env s) (hhi : hi ≤ env.stack.len) {off : Nat} (k : Nat)
    (bs : List Byte) (h : InsnAt feat s env off k bs) :
    CodeK feat ⟨s, FastW env hi, env.stack⟩ (Addr.add (Addr.add env.code.base off) k) bs := by
  refine ⟨h.1, ?_⟩
  rw [addr_add_add]
  exact fastW_other henv.code_canon (HostSpan.disjoint_symm henv.stack_code)
    (HostSpan.disjoint_symm henv.ctx_code) hhi h.2

end Wrap

#trjitt_verify_axioms mappedBytes_not_guess
#trjitt_verify_axioms FastFall.entry
#trjitt_verify_axioms FastFall.exit
#trjitt_verify_axioms FastExit.returned

/-- **The ext-region fast path.** Entered as the helpers are, it either returns
    `host_ptr + (addr - vm_addr)` for a table entry that holds the access (and is writable and
    not copy-on-write when `writable`), or falls through to the byte after it with the helper's
    precondition intact. Nothing is assumed of the guess table. -/
theorem ext_fast {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] (prof : Profile) (ver : Version) (env : HostEnv) (L : HostLayout) (m : GuestMem)
    (s : State) (off hi width : Nat) (addr : UInt64) (writable : Bool) {q : Bool}
    (hE : FastEntry prof.feat env s hi width q)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hC : ExtFastCode (InsnAt prof.feat s env off) writable q)
    (hm : GuestMapped ver prof.feat env L m s P) :
    ExecReach prof s (fun s' =>
      (∃ i, i < L.count ∧ (L.ext i).vmAddr.toNat ≤ addr.toNat ∧
        addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat ∧
        (writable = true → (L.ext i).flags &&& 3 = 1) ∧
        FastExit env hi s ((L.ext i).hostPtr + (addr.toBitVec - (L.ext i).vmAddr)) s') ∨
      (FastFall env hi (off + (extFastBytes writable q).length) s s' ∧
        FastEntry prof.feat env s' hi width q ∧ GuestMapped ver prof.feat env L m s' P)) := by
  obtain ⟨lo, rfl⟩ : ∃ lo, hi = lo + 40 := ⟨hi - 40, by have := hE.room; omega⟩
  have henv := hE.env
  have htop := hE.top
  have hrcx := hE.rcx
  have F := fastFrame_of_entry hE hm
  have C := hC.imp (codeK_fast (hi := lo + 40) henv (by omega))
  have h0 := Run.start (W := FastW env (lo + 40)) (stack := env.stack) hE.tf hE.ac hE.shstk
    henv.noalias hrip hE.rsp (by omega)
  refine (fast_run F C (ext_mono hm) h0).mono ?_
  rintro s' (⟨mem', cf', zf', h⟩ | ⟨i, mem', cf', zf', hi, ⟨h1, h2⟩, hfl, his, hf⟩)
  · have hfall : FastFall env (lo + 40) (off + (extFastBytes writable q).length) s s' :=
      { rip := by rw [extFastBytes_length, ← addr_add_add]; exact h.is.rip
        gpr := h.is.gpr
        vec := h.is.vec
        pkru := h.is.pkru
        tf := h.is.tf
        ac := h.is.ac
        df := h.is.df
        shstk := h.is.shstk
        frame := by
          have hmem : s'.proc.mm.mem = mem' := h.is.mem
          rw [hmem]; exact h.frame }
    exact Or.inr ⟨hfall, hfall.entry hE, hfall.mapped hE hm⟩
  · rw [hrax] at h1 h2 his
    rw [hrcx] at h2
    refine Or.inl ⟨i, hi, h1, (ext_inbounds_iff hE.wlt h1).mp h2, hfl, _, _, _, _, his, rfl, rfl,
      ?_, hf⟩
    kit_keep

#trjitt_verify_axioms ext_fast

/-- `ext_fast` where the fast path's bytes are loaded. -/
theorem ext_fast_loaded {P : HostLayout → GuestMem → Prop} [X64HostOracle.ReadableTable P] (prof : Profile) (ver : Version) (env : HostEnv) (L : HostLayout)
    (m : GuestMem) (s : State) (buf : ByteArray) (off hi width : Nat) (addr : UInt64)
    (writable : Bool) {q : Bool}
    (hload : CodeBuf.LoadedX64 prof.feat s env.code.base buf) (hlen : buf.size ≤ env.code.len)
    (hat : ExtFastAt writable buf off q)
    (hE : FastEntry prof.feat env s hi width q)
    (hrip : s.cpu.rip = Addr.add env.code.base off)
    (hrax : s.cpu.gpr.get rax = addr.toBitVec)
    (hm : GuestMapped ver prof.feat env L m s P) :
    ExecReach prof s (fun s' =>
      (∃ i, i < L.count ∧ (L.ext i).vmAddr.toNat ≤ addr.toNat ∧
        addr.toNat - (L.ext i).vmAddr.toNat + width ≤ (L.ext i).len.toNat ∧
        (writable = true → (L.ext i).flags &&& 3 = 1) ∧
        FastExit env hi s ((L.ext i).hostPtr + (addr.toBitVec - (L.ext i).vmAddr)) s') ∨
      (FastFall env hi (off + (extFastBytes writable q).length) s s' ∧
        FastEntry prof.feat env s' hi width q ∧ GuestMapped ver prof.feat env L m s' P)) :=
  ext_fast prof ver env L m s off hi width addr writable hE hrip hrax
    (extFastCode_of_at hload hlen hat) hm

#trjitt_verify_axioms ext_fast_loaded

end Trjitt.Backend.X64StoreFault
