import Trjitt.Backend.CodeSep
import Trjitt.Backend.Arm64Fixups
import Trjitt.Backend.Arm64ProofBase

/-!
# Instruction words in a finished ARM64 image
-/

universe u v w

namespace Trjitt.Backend.CodeSep

open BitVec
open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.SvmSyscalls
open Trjitt.Tactics.LnsymSim
open Trjitt.Tactics.FrameSpec
open Trjitt.Emit.Arm64Encoder
open Trjitt.Emit.Arm64BranchFrames
open Trjitt.Backend
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.Arm64ProofBase
open Trjitt.Backend.TargetCfgSim

private theorem toUInt32_toNat_exact {n : Nat} (hn : n < 2 ^ 32) : n.toUInt32.toNat = n := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]

/-! ## Part 3: ARMv8-A `LNSym` Bridge (`Arm64WordsAt`) & 1-Line `applyArm64Fixups` Collapsers -/

section Arm64CodeSep

/-- Word-aligned persistent ARMv8-A instruction-sequence ownership at word offset `wOff`
    (`byte offset = 4 * wOff`) inside finalized code image `code`. -/
def Arm64WordsAt (code : ByteArray) (wOff : Nat) (words : List (BitVec 32)) : Prop :=
  CodeSliceAt code (4 * wOff) (CodeBuf.wordsToLEBytes words)

theorem wordsToLEBytes_append (u v : List (BitVec 32)) :
    CodeBuf.wordsToLEBytes (u ++ v) = CodeBuf.wordsToLEBytes u ++ CodeBuf.wordsToLEBytes v := by
  induction u with
  | nil => rfl
  | cons w rest ih => simp only [List.cons_append, CodeBuf.wordsToLEBytes, ih, List.append_assoc]

@[simp] theorem arm64WordsAt_nil (code : ByteArray) (wOff : Nat) :
    Arm64WordsAt code wOff [] ↔ 4 * wOff ≤ code.size := by
  simp [Arm64WordsAt, CodeBuf.wordsToLEBytes]

@[simp] theorem arm64WordsAt_singleton (code : ByteArray) (wOff : Nat) (w : BitVec 32) :
    Arm64WordsAt code wOff [w] ↔
      CodeSliceAt code (4 * wOff) (CodeBuf.u32LEBytes (UInt32.ofBitVec w)) := by
  simp [Arm64WordsAt, CodeBuf.wordsToLEBytes]

/-- **1-Line ARMv8-A Word-Sequence Splitting (`arm64WordsAt_append_iff`).** -/
@[simp] theorem arm64WordsAt_append_iff (code : ByteArray) (wOff : Nat)
    (u v : List (BitVec 32)) :
    Arm64WordsAt code wOff (u ++ v) ↔
      Arm64WordsAt code wOff u ∧ Arm64WordsAt code (wOff + u.length) v := by
  unfold Arm64WordsAt
  rw [wordsToLEBytes_append, codeSliceAt_append_iff, CodeBuf.wordsToLEBytes_length]
  have hmul : 4 * wOff + 4 * u.length = 4 * (wOff + u.length) := by omega
  rw [hmul]

@[simp] theorem arm64WordsAt_cons_iff (code : ByteArray) (wOff : Nat)
    (w : BitVec 32) (rest : List (BitVec 32)) :
    Arm64WordsAt code wOff (w :: rest) ↔
      Arm64WordsAt code wOff [w] ∧ Arm64WordsAt code (wOff + 1) rest := by
  have h : w :: rest = [w] ++ rest := rfl
  rw [h, arm64WordsAt_append_iff]; rfl

theorem arm64WordsAt_mono {code₁ code₂ : ByteArray} {wOff : Nat} {words : List (BitVec 32)}
    (hpre : CodeBuf.IsPrefix code₁ code₂) (h : Arm64WordsAt code₁ wOff words) :
    Arm64WordsAt code₂ wOff words := codeSliceAt_mono hpre h

/-- Direct bridge from `Arm64WordsAt` to `LnsymSim.ProgramLoadedAt`. -/
theorem programLoadedAt_of_arm64WordsAt {s : ArmState} {base : BitVec 64} {code : ByteArray}
    {wOff : Nat} {words : List (BitVec 32)}
    (hload : CodeBuf.LoadedArm64 s base code) (h : Arm64WordsAt code wOff words) :
    ProgramLoadedAt s (wordAddr base wOff) words :=
  CodeBuf.sliceAt_to_programLoadedAt hload h

/-- Direct bridge from `Arm64WordsAt` head word to `LNSym.fetch_inst`. -/
theorem fetch_inst_of_arm64WordsAt_head {s : ArmState} {base : BitVec 64} {code : ByteArray}
    {wOff : Nat} {w : BitVec 32} {rest : List (BitVec 32)}
    (hload : CodeBuf.LoadedArm64 s base code) (h : Arm64WordsAt code wOff (w :: rest)) :
    fetch_inst (wordAddr base wOff) s = some w := by
  have h0 := (programLoadedAt_of_arm64WordsAt hload h) 0 (by simp)
  simpa only [wordAddr_add, Nat.add_zero, List.getElem_cons_zero] using h0

/-- Direct indexed word fetch from `Arm64WordsAt`. -/
theorem fetch_inst_of_arm64WordsAt_nth {s : ArmState} {base : BitVec 64} {code : ByteArray}
    {wOff i : Nat} {words : List (BitVec 32)}
    (hload : CodeBuf.LoadedArm64 s base code) (h : Arm64WordsAt code wOff words)
    (hi : i < words.length) :
    fetch_inst (wordAddr base (wOff + i)) s = some words[i] := by
  have hfetch := (programLoadedAt_of_arm64WordsAt hload h) i hi
  rwa [wordAddr_add] at hfetch

private theorem emitArm64Words_fixups (b : CodeBuf) (words : List (BitVec 32)) :
    (b.emitArm64Words words).fixups = b.fixups := by
  induction words generalizing b with
  | nil => rfl
  | cons w ws ih => exact ih (b.emitArm64Word w)

/-- **1-Line ARMv8-A Pure-Span Linker Theorem (`arm64WordsAt_of_pure_span`).** -/
theorem arm64WordsAt_of_pure_span {b₀ b₁ cb : CodeBuf} {offs : Array UInt32}
    {wOff : Nat} {words : List (BitVec 32)}
    (hwf0 : CodeBufFixupsWf b₀) (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hs : Arm64WordsAt b₁.bytes wOff words) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff words :=
  applyArm64Fixups_sliceAt_of_pure_span offs hwf0 hfix hext (by omega) hs

theorem arm64WordsAt_of_emitArm64Words {b₀ cb : CodeBuf} {offs : Array UInt32}
    {wOff : Nat} {words : List (BitVec 32)}
    (hwf0 : CodeBufFixupsWf b₀)
    (hext : CodeBufExtends (b₀.emitArm64Words words) cb)
    (hsz0 : b₀.bytes.size = 4 * wOff) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff words :=
  arm64WordsAt_of_pure_span hwf0 (emitArm64Words_fixups b₀ words) hext hsz0
    (by unfold Arm64WordsAt; rw [← hsz0]; exact CodeBuf.sliceAt_emitArm64Words b₀ words)

theorem arm64WordsAt_of_emitArm64Word {b₀ cb : CodeBuf} {offs : Array UInt32}
    {wOff : Nat} {w : BitVec 32}
    (hwf0 : CodeBufFixupsWf b₀)
    (hext : CodeBufExtends (b₀.emitArm64Word w) cb)
    (hsz0 : b₀.bytes.size = 4 * wOff) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff [w] :=
  arm64WordsAt_of_emitArm64Words hwf0 hext hsz0

/-- Generic single-word patched-fixup recovery for `Arm64Emit.emitFixupWord`. -/
theorem arm64WordsAt_of_patched_fixup {b₀ cb : CodeBuf} {offs : Array UInt32}
    {placeholder : BitVec 32} {targetId : UInt32} {kind : UInt8} {wOff : Nat}
    (hext : CodeBufExtends (Arm64Emit.emitFixupWord b₀ placeholder targetId kind) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size < 2 ^ 32) (htgt : targetId.toNat < offs.size) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      [(Arm64Emit.patchArm64Word (UInt32.ofBitVec placeholder) kind (4 * wOff)
          offs[targetId.toNat]!.toNat).toBitVec] := by
  let b₁ := Arm64Emit.emitFixupWord b₀ placeholder targetId kind
  have hmemCb : (b₀.bytes.size.toUInt32, targetId, kind) ∈ cb.fixups.toList :=
    hext.mem_fixups (by simp [Arm64Emit.emitFixupWord, CodeBuf.emitArm64Word, CodeBuf.emitU32LE])
  have hpo : b₀.bytes.size.toUInt32.toNat = 4 * wOff := by rw [toUInt32_toNat_exact hsz32, hsz0]
  have hread1 : Sbpf.readU32LE b₁.bytes (4 * wOff) = UInt32.ofBitVec placeholder :=
    CodeBuf.readU32LE_of_sliceAt (by rw [← hsz0]; exact CodeBuf.sliceAt_emitU32LE _ (UInt32.ofBitVec placeholder))
  have hbound1 : 4 * wOff + 4 ≤ b₁.bytes.size := by
    have hsz1 : b₁.bytes.size = b₀.bytes.size + 4 := Arm64Emit.emitFixupWord_size b₀ placeholder targetId kind
    omega
  have hreadCb : Sbpf.readU32LE cb.bytes (4 * wOff) = UInt32.ofBitVec placeholder := by
    rw [hext.readU32LE_eq hbound1, hread1]
  have hhit := applyArm64Fixups_sliceAt_hit (offs := offs) hwfCb hmemCb htgt
  rw [hpo, hreadCb] at hhit
  rw [arm64WordsAt_singleton]; simpa using hhit

/-- **1-Line Patched `B imm26` Linker Theorem (`arm64WordsAt_of_patched_b`).** -/
theorem arm64WordsAt_of_patched_b {b₀ cb : CodeBuf} {offs : Array UInt32}
    {targetId : UInt32} {wOff tgtW : Nat}
    (hext : CodeBufExtends (Arm64Emit.emitBToTarget b₀ targetId) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size < 2 ^ 32) (htgt : targetId.toNat < offs.size)
    (htgtOff : offs[targetId.toNat]!.toNat = 4 * tgtW) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      [encodeB (BitVec.ofInt 26 ((tgtW : Int) - (wOff : Int)))] := by
  have h := arm64WordsAt_of_patched_fixup hext hwfCb hsz0 hsz32 htgt
  rwa [htgtOff, patchArm64Word_B_eq] at h

/-- **1-Line Patched `BL imm26` Linker Theorem (`arm64WordsAt_of_patched_bl`).** -/
theorem arm64WordsAt_of_patched_bl {b₀ cb : CodeBuf} {offs : Array UInt32}
    {targetId : UInt32} {wOff tgtW : Nat}
    (hext : CodeBufExtends (Arm64Emit.emitBlToTarget b₀ targetId) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size < 2 ^ 32) (htgt : targetId.toNat < offs.size)
    (htgtOff : offs[targetId.toNat]!.toNat = 4 * tgtW) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      [encodeBl (BitVec.ofInt 26 ((tgtW : Int) - (wOff : Int)))] := by
  have h := arm64WordsAt_of_patched_fixup hext hwfCb hsz0 hsz32 htgt
  rwa [htgtOff, patchArm64Word_Bl_eq] at h

private theorem arm64WordsAt_of_far_cond_b {b₀ cb : CodeBuf} {offs : Array UInt32}
    {skipWord : BitVec 32} {targetId : UInt32} {wOff tgtW : Nat}
    (hwf0 : CodeBufFixupsWf b₀)
    (hext : CodeBufExtends (Arm64Emit.emitBToTarget (b₀.emitArm64Word skipWord) targetId) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size + 4 < 2 ^ 32) (htgt : targetId.toNat < offs.size)
    (htgtOff : offs[targetId.toNat]!.toNat = 4 * tgtW) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      [skipWord, encodeB (BitVec.ofInt 26 ((tgtW : Int) - ((wOff + 1 : Nat) : Int)))] := by
  let b₁ := b₀.emitArm64Word skipWord
  have hsz1 : b₁.bytes.size = 4 * (wOff + 1) := by
    simp [b₁, Arm64Emit.emitArm64Word_size, hsz0]; omega
  have hsz1_32 : b₁.bytes.size < 2 ^ 32 := by rw [hsz1]; omega
  have hext1 : CodeBufExtends b₁ cb :=
    (CodeBufExtends.emitFixupWord b₁ _ targetId fixupB26 hsz1_32).trans hext
  exact (arm64WordsAt_cons_iff ..).mpr
    ⟨arm64WordsAt_of_emitArm64Word (offs := offs) hwf0 hext1 hsz0,
     arm64WordsAt_of_patched_b hext hwfCb hsz1 hsz1_32 htgt htgtOff⟩

/-- **1-Line Patched `B.cond` Linker Theorem (`arm64WordsAt_of_patched_bcond`):**
    Handles BOTH `near = true` (`1`-word `B.cond`) and `near = false` (`2`-word `B.!cond +2; B`)! -/
theorem arm64WordsAt_of_patched_bcond {b₀ cb : CodeBuf} {offs : Array UInt32}
    {cond : BitVec 4} {targetId : UInt32} {near : Bool} {wOff tgtW : Nat}
    (hwf0 : CodeBufFixupsWf b₀)
    (hext : CodeBufExtends (Arm64Emit.emitBcondToTarget b₀ cond targetId near) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size + 4 < 2 ^ 32) (htgt : targetId.toNat < offs.size)
    (htgtOff : offs[targetId.toNat]!.toNat = 4 * tgtW) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      (if near then
        [encodeBcond cond (BitVec.ofInt 19 ((tgtW : Int) - (wOff : Int)))]
      else
        [encodeBcond (cond ^^^ 1#4) 2#19,
         encodeB (BitVec.ofInt 26 ((tgtW : Int) - ((wOff + 1 : Nat) : Int)))]) := by
  cases near with
  | true =>
    simp only [Arm64Emit.emitBcondToTarget, ↓reduceIte] at hext ⊢
    have h := arm64WordsAt_of_patched_fixup hext hwfCb hsz0 (by omega) htgt
    rwa [htgtOff, patchArm64Word_Bcond_eq] at h
  | false =>
    simp only [Arm64Emit.emitBcondToTarget, Bool.false_eq_true, ↓reduceIte] at hext ⊢
    exact arm64WordsAt_of_far_cond_b hwf0 hext hwfCb hsz0 hsz32 htgt htgtOff

/-- **1-Line Patched `CBZ` Linker Theorem (`arm64WordsAt_of_patched_cbz`):**
    Handles BOTH `near = true` (`1`-word `CBZ`) and `near = false` (`2`-word `CBNZ +2; B`)! -/
theorem arm64WordsAt_of_patched_cbz {b₀ cb : CodeBuf} {offs : Array UInt32}
    {rt : BitVec 5} {targetId : UInt32} {near : Bool} {wOff tgtW : Nat}
    (hwf0 : CodeBufFixupsWf b₀)
    (hext : CodeBufExtends (Arm64Emit.emitCbzToTarget b₀ rt targetId near) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size + 4 < 2 ^ 32) (htgt : targetId.toNat < offs.size)
    (htgtOff : offs[targetId.toNat]!.toNat = 4 * tgtW) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      (if near then
        [encodeCbz64 rt (BitVec.ofInt 19 ((tgtW : Int) - (wOff : Int)))]
      else
        [encodeCbnz64 rt 2#19,
         encodeB (BitVec.ofInt 26 ((tgtW : Int) - ((wOff + 1 : Nat) : Int)))]) := by
  cases near with
  | true =>
    simp only [Arm64Emit.emitCbzToTarget, ↓reduceIte] at hext ⊢
    have h := arm64WordsAt_of_patched_fixup hext hwfCb hsz0 (by omega) htgt
    rwa [htgtOff, patchArm64Word_Cbz64_eq] at h
  | false =>
    simp only [Arm64Emit.emitCbzToTarget, Bool.false_eq_true, ↓reduceIte] at hext ⊢
    exact arm64WordsAt_of_far_cond_b hwf0 hext hwfCb hsz0 hsz32 htgt htgtOff

/-- **1-Line Patched `CBNZ` Linker Theorem (`arm64WordsAt_of_patched_cbnz`):**
    Handles BOTH `near = true` (`1`-word `CBNZ`) and `near = false` (`2`-word `CBZ +2; B`)! -/
theorem arm64WordsAt_of_patched_cbnz {b₀ cb : CodeBuf} {offs : Array UInt32}
    {rt : BitVec 5} {targetId : UInt32} {near : Bool} {wOff tgtW : Nat}
    (hwf0 : CodeBufFixupsWf b₀)
    (hext : CodeBufExtends (Arm64Emit.emitCbnzToTarget b₀ rt targetId near) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size + 4 < 2 ^ 32) (htgt : targetId.toNat < offs.size)
    (htgtOff : offs[targetId.toNat]!.toNat = 4 * tgtW) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      (if near then
        [encodeCbnz64 rt (BitVec.ofInt 19 ((tgtW : Int) - (wOff : Int)))]
      else
        [encodeCbz64 rt 2#19,
         encodeB (BitVec.ofInt 26 ((tgtW : Int) - ((wOff + 1 : Nat) : Int)))]) := by
  cases near with
  | true =>
    simp only [Arm64Emit.emitCbnzToTarget, ↓reduceIte] at hext ⊢
    have h := arm64WordsAt_of_patched_fixup hext hwfCb hsz0 (by omega) htgt
    rwa [htgtOff, patchArm64Word_Cbnz64_eq] at h
  | false =>
    simp only [Arm64Emit.emitCbnzToTarget, Bool.false_eq_true, ↓reduceIte] at hext ⊢
    exact arm64WordsAt_of_far_cond_b hwf0 hext hwfCb hsz0 hsz32 htgt htgtOff

/-- **1-Line Patched `ADR Xd, #simm21` Linker Theorem (`arm64WordsAt_of_patched_adr`).** -/
theorem arm64WordsAt_of_patched_adr {b₀ cb : CodeBuf} {offs : Array UInt32}
    {rd : BitVec 5} {targetId : UInt32} {wOff : Nat}
    (hext : CodeBufExtends (Arm64Emit.emitFixupWord b₀ (Arm64Emit.encodeAdr rd 0#21) targetId fixupAdr21) cb)
    (hwfCb : CodeBufFixupsWf cb) (hsz0 : b₀.bytes.size = 4 * wOff)
    (hsz32 : b₀.bytes.size < 2 ^ 32) (htgt : targetId.toNat < offs.size) :
    Arm64WordsAt (Arm64Emit.applyArm64Fixups cb offs) wOff
      [Arm64Emit.encodeAdr rd (BitVec.ofInt 21 ((offs[targetId.toNat]!.toNat : Int) - ((4 * wOff : Nat) : Int)))] := by
  have h := arm64WordsAt_of_patched_fixup hext hwfCb hsz0 hsz32 htgt
  rwa [patchArm64Word_Adr_eq] at h

end Arm64CodeSep

#trjitt_verify_axioms arm64WordsAt_nil
#trjitt_verify_axioms arm64WordsAt_singleton
#trjitt_verify_axioms arm64WordsAt_append_iff
#trjitt_verify_axioms arm64WordsAt_cons_iff
#trjitt_verify_axioms programLoadedAt_of_arm64WordsAt
#trjitt_verify_axioms fetch_inst_of_arm64WordsAt_head
#trjitt_verify_axioms fetch_inst_of_arm64WordsAt_nth
#trjitt_verify_axioms arm64WordsAt_of_pure_span
#trjitt_verify_axioms arm64WordsAt_of_emitArm64Words
#trjitt_verify_axioms arm64WordsAt_of_emitArm64Word
#trjitt_verify_axioms arm64WordsAt_of_patched_fixup
#trjitt_verify_axioms arm64WordsAt_of_patched_b
#trjitt_verify_axioms arm64WordsAt_of_patched_bl
#trjitt_verify_axioms arm64WordsAt_of_patched_bcond
#trjitt_verify_axioms arm64WordsAt_of_patched_cbz
#trjitt_verify_axioms arm64WordsAt_of_patched_cbnz
#trjitt_verify_axioms arm64WordsAt_of_patched_adr

end Trjitt.Backend.CodeSep
