import Trjitt.Backend.FastFinalize
import Trjitt.Backend.Arm64Emit

/-!
# The fast ARM64 finalizer, in place of the plain one in compiled code

The `@[csimp]` theorems act only in modules that import this one: every entry point that compiles for ARM64 does.
-/

namespace Trjitt.Backend.FastFinalize

open Trjitt.Sbpf Trjitt.Ir Trjitt.Tactics.FrameSpec Trjitt.Backend Trjitt.Backend.Arm64Emit

/-- Fast `applyArm64Fixups` executing 1 C `baReadU32LE` + 1 C `baWriteU32LE` per fixup. -/
def applyArm64FixupsFast (buf : CodeBuf) (targetByteOffs : Array UInt32) : ByteArray :=
  buf.foldFixups (init := buf.bytes) fun bytes (patchOff, targetId, kind) =>
    let pos := patchOff.toNat
    if pos + 4 ≤ bytes.size && targetId.toNat < targetByteOffs.size then
      let tgtOff := targetByteOffs[targetId.toNat]!.toNat
      let orig := FastByteSlab.baReadU32LE bytes pos
      let patched := Arm64Emit.patchArm64Word orig kind pos tgtOff
      FastByteSlab.baWriteU32LE bytes pos patched
    else
      bytes

private theorem baReadU32LE_eq_readU32LE (b : ByteArray) (pos : Nat) (h : pos + 4 ≤ b.size) :
    FastByteSlab.baReadU32LE b pos = Sbpf.readU32LE b pos := by
  unfold FastByteSlab.baReadU32LE Sbpf.readU32LE
  simp only [h, ↓reduceIte]

private theorem baWriteU32LE_eq_patchU32LE (b : ByteArray) (pos : Nat) (w : UInt32)
    (h : pos + 4 ≤ b.size) :
    FastByteSlab.baWriteU32LE b pos w = CodeBuf.patchU32LE b pos w := by
  rw [patchU32LE_eq_fast]
  unfold patchU32LEFast
  simp only [h, ↓reduceIte]

@[csimp] theorem applyArm64Fixups_eq_fast :
    @Arm64Emit.applyArm64Fixups = @applyArm64FixupsFast := by
  funext buf targetByteOffs
  unfold Arm64Emit.applyArm64Fixups applyArm64FixupsFast
  unfold CodeBuf.foldFixups
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hfold : ∀ (fs : List (UInt32 × UInt32 × UInt8)) (acc : ByteArray),
      fs.foldl (fun bytes (f : UInt32 × UInt32 × UInt8) =>
        let pos := f.1.toNat
        if pos + 4 ≤ bytes.size && f.2.1.toNat < targetByteOffs.size then
          let tgtOff := targetByteOffs[f.2.1.toNat]!.toNat
          let orig := Sbpf.readU32LE bytes pos
          let patched := Arm64Emit.patchArm64Word orig f.2.2 pos tgtOff
          CodeBuf.patchU32LE bytes pos patched
        else bytes) acc =
      fs.foldl (fun bytes (f : UInt32 × UInt32 × UInt8) =>
        let pos := f.1.toNat
        if pos + 4 ≤ bytes.size && f.2.1.toNat < targetByteOffs.size then
          let tgtOff := targetByteOffs[f.2.1.toNat]!.toNat
          let orig := FastByteSlab.baReadU32LE bytes pos
          let patched := Arm64Emit.patchArm64Word orig f.2.2 pos tgtOff
          FastByteSlab.baWriteU32LE bytes pos patched
        else bytes) acc := by
    intro fs
    induction fs with
    | nil => intro _; rfl
    | cons f rest ih =>
      intro acc
      simp only [List.foldl_cons]
      have hstep :
          (let pos := f.1.toNat
           if pos + 4 ≤ acc.size && f.2.1.toNat < targetByteOffs.size then
             let tgtOff := targetByteOffs[f.2.1.toNat]!.toNat
             let orig := Sbpf.readU32LE acc pos
             let patched := Arm64Emit.patchArm64Word orig f.2.2 pos tgtOff
             CodeBuf.patchU32LE acc pos patched
           else acc) =
          (let pos := f.1.toNat
           if pos + 4 ≤ acc.size && f.2.1.toNat < targetByteOffs.size then
             let tgtOff := targetByteOffs[f.2.1.toNat]!.toNat
             let orig := FastByteSlab.baReadU32LE acc pos
             let patched := Arm64Emit.patchArm64Word orig f.2.2 pos tgtOff
             FastByteSlab.baWriteU32LE acc pos patched
           else acc) := by
        dsimp only
        by_cases hc : (f.1.toNat + 4 ≤ acc.size && f.2.1.toNat < targetByteOffs.size) = true
        · simp only [hc, ↓reduceIte]
          have hle : f.1.toNat + 4 ≤ acc.size :=
            decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hc).1
          rw [baReadU32LE_eq_readU32LE acc f.1.toNat hle,
              baWriteU32LE_eq_patchU32LE acc f.1.toNat _ hle]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [hstep]
      exact ih _
  exact hfold buf.fixups.toList buf.bytes

/-- Fast `finalizeArm64CodeBuf` using `applyArm64FixupsFast`. -/
@[inline] def finalizeArm64CodeBufFast (buf : CodeBuf) (targetByteOffs : Array UInt32) : ByteArray :=
  applyArm64FixupsFast buf targetByteOffs

@[csimp] theorem finalizeArm64CodeBuf_eq_fast :
    @Arm64Emit.finalizeArm64CodeBuf = @finalizeArm64CodeBufFast := by
  funext buf offs
  unfold Arm64Emit.finalizeArm64CodeBuf finalizeArm64CodeBufFast
  rw [applyArm64Fixups_eq_fast]

/-- Fast `compileArm64` routing fixup finalization through `finalizeArm64CodeBufFast`. -/
def compileArm64Fast (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  let (buf, targetOffs) := Arm64Emit.compileArm64Full ir plan
  {
    code := finalizeArm64CodeBufFast buf targetOffs
    entryOffset := 0
    pcOffsets := buf.pcOffs
  }

@[csimp] theorem compileArm64_eq_fast :
    @Arm64Emit.compileArm64 = @compileArm64Fast := by
  funext ir plan
  unfold Arm64Emit.compileArm64 compileArm64Fast
  rw [finalizeArm64CodeBuf_eq_fast]

def compileArm64BytesFast (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  let (buf, offs) := compileArm64Body ir plan
  applyArm64FixupsFast buf offs

theorem compileArm64Bytes_eq_fast (ir : PackedIrProg) (plan : MachPlan) :
    (Arm64Emit.compileArm64 ir plan).code = compileArm64BytesFast ir plan := by
  rw [compileArm64_eq_fast]
  rfl

#trjitt_verify_axioms compileArm64Bytes_eq_fast
#trjitt_verify_axioms applyArm64Fixups_eq_fast
#trjitt_verify_axioms finalizeArm64CodeBuf_eq_fast
#trjitt_verify_axioms compileArm64_eq_fast

end Trjitt.Backend.FastFinalize
