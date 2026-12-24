import Trjitt.Backend.TargetCfgSim
import Trjitt.Backend.Arm64Emit

/-!
# The ARM64 emitter's fixups, as the shared patching algebra
-/

namespace Trjitt.Backend.TargetCfgSim

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend
open Trjitt.Tactics.FrameSpec
open Trjitt.Tactics.LnsymSim
open Trjitt.Emit.Arm64BranchFrames

theorem CodeBufFixupsWf.emitFixupWord {b : CodeBuf} (h : CodeBufFixupsWf b)
    (w : BitVec 32) (targetId : UInt32) (kind : UInt8) (hsize : b.bytes.size < 2 ^ 32) :
    CodeBufFixupsWf (Arm64Emit.emitFixupWord b w targetId kind) := by
  have hpo : b.bytes.size.toUInt32.toNat = b.bytes.size := TargetCfgSim.toUInt32_toNat_of_lt hsize
  have hsz : (Arm64Emit.emitFixupWord b w targetId kind).bytes.size = b.bytes.size + 4 :=
    Arm64Emit.emitFixupWord_size b w targetId kind
  exact h.of_pushFixup b.bytes.size.toUInt32 targetId kind
    (CodeBuf.toArray_pushFixup b.fixupData _ _ _) (by omega) (by omega)

theorem CodeBufExtends.emitFixupWord (b : CodeBuf) (w : BitVec 32) (targetId : UInt32) (kind : UInt8)
    (hsize : b.bytes.size < 2 ^ 32) :
    CodeBufExtends b (Arm64Emit.emitFixupWord b w targetId kind) :=
  CodeBufExtends.of_pushFixup (CodeBuf.isPrefix_emitU32LE _ (UInt32.ofBitVec w))
    b.bytes.size.toUInt32 targetId kind
    (CodeBuf.toArray_pushFixup b.fixupData _ _ _) (by rw [TargetCfgSim.toUInt32_toNat_of_lt hsize]; exact Nat.le_refl _)

/-! ### 1.3 Direct Bridges to `Arm64Emit.applyArm64Fixups` & `LNSym` Fetch -/

/-- Target resolver capturing `Arm64Emit.applyArm64Fixups` verbatim. -/
@[inline] def arm64FixupResolver (bufSize : Nat) (offs : Array UInt32)
    (orig : UInt32) (f : Fixup) : Option UInt32 :=
  let pos := f.1.toNat
  if pos + 4 ≤ bufSize && f.2.1.toNat < offs.size then
    some (Arm64Emit.patchArm64Word orig f.2.2 pos offs[f.2.1.toNat]!.toNat)
  else
    none

private theorem applyArm64Fixups_foldl_eq (bufSize : Nat) (offs : Array UInt32) :
    ∀ (fs : List Fixup) (acc : ByteArray), acc.size = bufSize →
      fs.foldl (fun bytes (f : Fixup) =>
        let pos := f.1.toNat
        if pos + 4 ≤ bytes.size && f.2.1.toNat < offs.size then
          let tgtOff := offs[f.2.1.toNat]!.toNat
          let orig := Sbpf.readU32LE bytes pos
          let patched := Arm64Emit.patchArm64Word orig f.2.2 pos tgtOff
          CodeBuf.patchU32LE bytes pos patched
        else bytes) acc =
      foldFixupsU32 (arm64FixupResolver bufSize offs) acc fs
  | [], acc, _ => rfl
  | f :: rest, acc, hsz => by
    dsimp only [List.foldl, foldFixupsU32, arm64FixupResolver]
    rw [hsz]
    by_cases hcond : (f.1.toNat + 4 ≤ bufSize && f.2.1.toNat < offs.size) = true
    · simp only [hcond, ↓reduceIte]
      exact applyArm64Fixups_foldl_eq bufSize offs rest _ (by rw [CodeBuf.patchU32LE_size, hsz])
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact applyArm64Fixups_foldl_eq bufSize offs rest acc hsz

/-- Production `Arm64Emit.applyArm64Fixups` is definitionally equal to `foldFixupsU32 arm64FixupResolver`. -/
theorem applyArm64Fixups_eq_foldFixupsU32 (buf : CodeBuf) (offs : Array UInt32) :
    Arm64Emit.applyArm64Fixups buf offs =
      foldFixupsU32 (arm64FixupResolver buf.bytes.size offs) buf.bytes buf.fixups.toList := by
  unfold Arm64Emit.applyArm64Fixups
  unfold CodeBuf.foldFixups
  rw [← Array.foldl_toList]
  exact applyArm64Fixups_foldl_eq buf.bytes.size offs buf.fixups.toList buf.bytes rfl

theorem applyArm64Fixups_sliceAt_disjoint (buf : CodeBuf) (offs : Array UInt32)
    (off : Nat) (slice : List UInt8)
    (hs : CodeBuf.SliceAt buf.bytes off slice)
    (hdisj : FixupDisjointFromSlice buf.fixups.toList off slice.length) :
    CodeBuf.SliceAt (Arm64Emit.applyArm64Fixups buf offs) off slice := by
  rw [applyArm64Fixups_eq_foldFixupsU32]
  exact foldFixupsU32_sliceAt_disjoint _ _ _ off slice hs hdisj

theorem applyArm64Fixups_sliceAt_of_pure_span {b₀ b₁ cb : CodeBuf} (offs : Array UInt32)
    (hwf0 : CodeBufFixupsWf b₀) (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ cb) {off : Nat} {slice : List UInt8}
    (hlo : b₀.bytes.size ≤ off) (hs : CodeBuf.SliceAt b₁.bytes off slice) :
    CodeBuf.SliceAt (Arm64Emit.applyArm64Fixups cb offs) off slice := by
  rw [applyArm64Fixups_eq_foldFixupsU32]
  exact foldFixupsU32_sliceAt_of_pure_span _ hwf0 hfix hext hlo hs

/-- **ARMv8-A `O(1)` Patched-Word Slice Recovery:**
    Every fixup `(patchOff, targetId, kind)` in a well-formed `CodeBuf` resolves to its exact
    `patchArm64Word` bytes in `applyArm64Fixups buf offs`. -/
theorem applyArm64Fixups_sliceAt_hit {buf : CodeBuf} {offs : Array UInt32}
    {patchOff targetId : UInt32} {kind : UInt8}
    (hwf : CodeBufFixupsWf buf)
    (hmem : (patchOff, targetId, kind) ∈ buf.fixups.toList)
    (htgt : targetId.toNat < offs.size) :
    CodeBuf.SliceAt (Arm64Emit.applyArm64Fixups buf offs) patchOff.toNat
      (CodeBuf.u32LEBytes (Arm64Emit.patchArm64Word
        (Sbpf.readU32LE buf.bytes patchOff.toNat) kind patchOff.toNat offs[targetId.toNat]!.toNat)) := by
  have hbound := hwf.inBounds (patchOff, targetId, kind) hmem
  rw [applyArm64Fixups_eq_foldFixupsU32]
  exact foldFixupsU32_sliceAt_hit _ buf.fixups.toList buf.bytes (patchOff, targetId, kind) _
    hwf.toDisjoint hmem hbound (by simp [arm64FixupResolver, hbound, htgt])

theorem applyArm64Fixups_readU32LE_hit {buf : CodeBuf} {offs : Array UInt32}
    {patchOff targetId : UInt32} {kind : UInt8}
    (hwf : CodeBufFixupsWf buf)
    (hmem : (patchOff, targetId, kind) ∈ buf.fixups.toList)
    (htgt : targetId.toNat < offs.size) :
    Sbpf.readU32LE (Arm64Emit.applyArm64Fixups buf offs) patchOff.toNat =
      Arm64Emit.patchArm64Word
        (Sbpf.readU32LE buf.bytes patchOff.toNat) kind patchOff.toNat offs[targetId.toNat]!.toNat :=
  CodeBuf.readU32LE_of_sliceAt (applyArm64Fixups_sliceAt_hit hwf hmem htgt)

/-- **ARMv8-A Direct `LNSym.fetch_inst` Patched-Branch Lookup (`applyArm64Fixups_fetch_inst_hit`):**
    Immediately yields `fetch_inst (wordAddr base wOff) s = some (patchArm64Word ...).toBitVec`
    directly on a `LoadedArm64` finalized image! -/
theorem applyArm64Fixups_fetch_inst_hit {s : ArmState} {base : BitVec 64}
    {buf : CodeBuf} {offs : Array UInt32}
    {patchOff targetId : UInt32} {kind : UInt8} {wOff : Nat}
    (hload : CodeBuf.LoadedArm64 s base (Arm64Emit.applyArm64Fixups buf offs))
    (hwf : CodeBufFixupsWf buf)
    (hmem : (patchOff, targetId, kind) ∈ buf.fixups.toList)
    (halign : patchOff.toNat = 4 * wOff)
    (htgt : targetId.toNat < offs.size) :
    fetch_inst (wordAddr base wOff) s =
      some (Arm64Emit.patchArm64Word
        (Sbpf.readU32LE buf.bytes (4 * wOff)) kind (4 * wOff) offs[targetId.toNat]!.toNat).toBitVec := by
  have hbound : 4 * wOff + 4 ≤ (Arm64Emit.applyArm64Fixups buf offs).size := by
    rw [Arm64Emit.applyArm64Fixups_size, ← halign]
    exact hwf.inBounds (patchOff, targetId, kind) hmem
  have hf := hload wOff hbound
  have hread := applyArm64Fixups_readU32LE_hit hwf hmem htgt
  rw [halign] at hread
  rw [wordAddr, hf, hread]

/-- **ARMv8-A Direct `ProgramLoadedAt` for Any Pure Multi-Word Span:**
    Directly lifts a fixup-free `emitArm64Words` span into `LnsymSim.ProgramLoadedAt` over
    `applyArm64Fixups cb offs`! -/
theorem applyArm64Fixups_programLoadedAt_of_pure_span {s : ArmState} {base : BitVec 64}
    {b₀ b₁ cb : CodeBuf} {offs : Array UInt32} {wOff : Nat} {ws : List (BitVec 32)}
    (hload : CodeBuf.LoadedArm64 s base (Arm64Emit.applyArm64Fixups cb offs))
    (hwf0 : CodeBufFixupsWf b₀)
    (hfix : b₁.fixups = b₀.fixups)
    (hext : CodeBufExtends b₁ cb)
    (hsz0 : b₀.bytes.size = 4 * wOff)
    (hs : CodeBuf.SliceAt b₁.bytes (4 * wOff) (CodeBuf.wordsToLEBytes ws)) :
    ProgramLoadedAt s (wordAddr base wOff) ws :=
  CodeBuf.sliceAt_to_programLoadedAt hload
    (applyArm64Fixups_sliceAt_of_pure_span offs hwf0 hfix hext (by omega) hs)

#trjitt_verify_axioms applyArm64Fixups_eq_foldFixupsU32
#trjitt_verify_axioms applyArm64Fixups_sliceAt_disjoint
#trjitt_verify_axioms applyArm64Fixups_sliceAt_of_pure_span
#trjitt_verify_axioms applyArm64Fixups_sliceAt_hit
#trjitt_verify_axioms applyArm64Fixups_readU32LE_hit
#trjitt_verify_axioms applyArm64Fixups_fetch_inst_hit
#trjitt_verify_axioms applyArm64Fixups_programLoadedAt_of_pure_span
#trjitt_verify_axioms CodeBufFixupsWf.emitFixupWord
#trjitt_verify_axioms CodeBufExtends.emitFixupWord

end Trjitt.Backend.TargetCfgSim
