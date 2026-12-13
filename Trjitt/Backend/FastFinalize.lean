import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.Tactics.FrameSpec
import Trjitt.Backend.Arm64Emit
import Trjitt.Backend.X64Emit

/-!
# Zero-Rebuild `@[csimp]` Fast Fixup Patching & Bulk `memcpy` Finalizer (`Trjitt.Backend.FastFinalize`)

Accelerates native machine-code finalization on both ARMv8-A and Zen 5 x86-64 without invalidating
upstream proof `.olean`s (`FrameSpec`, `Arm64Emit`, `X64Emit`, `Arm64Proofs`, `X64Proofs`):

1. **1-Instruction C `baWriteU32LE` Fixup Patching (`patchU32LE_eq_fast`):**
   - Replaces the 4× refcount/bounds-checked `ByteArray.set!` calls inside `CodeBuf.patchU32LE`
     with a single `FastByteSlab.baWriteU32LE` (`trjitt_ba_write_u32_le`) store on in-bounds writes.
   - Propagates via `@[csimp]` into `X64Emit.applyX64Rel32Fixups`, `Arm64Emit.applyArm64Fixups`,
     `Arm64Emit.finalizeArm64CodeBuf`, and `Arm64Emit.compileArm64`.
2. **Bulk C `memcpy` Slice Streaming (`appendSliceFast` + `appendSliceFast_eq_pushSliceLoop`):**
   - Replaces byte-by-byte `out := out.push (cb.bytes.get! cursor)` loops during x86-64 `rel8`
     branch relaxation with `ByteArray.copySlice cb.bytes cursor out out.size (limit - cursor) false`
     (`exact := false` preserves pre-allocated `ByteArray.emptyWithCapacity` capacity with zero
     per-chunk reallocations!).
   - Proves exact pure-kernel equality `appendSliceFast_eq_pushSliceLoop` against the reference
     byte-pushing loop (`0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`).
3. **Bulk-`memcpy` `finalizeX64CodeBufFast` & `compileX64Fast`:**
   - Complete drop-in accelerated Zen 5 finalizer & compiler entrypoint using `appendSliceFast`
     and `applyX64Rel32FixupsFast`.

Zero `sorry`, zero custom `axiom`, zero `bv_decide`, zero `native_decide`.
-/

namespace Trjitt.Backend.FastFinalize

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend
open Trjitt.Backend.Arm64Emit
open Trjitt.Backend.X64Emit

/-! ## 1. 1-Instruction C `baWriteU32LE` Replacement for `CodeBuf.patchU32LE` -/

private theorem u32_and_ff_toUInt8 (u : UInt32) : (u &&& 0xFF).toUInt8 = u.toUInt8 := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (u &&& 0xFF).toUInt8.toNat = u.toUInt8.toNat
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_and]
  have hff : (0xFF : UInt32).toNat = 2 ^ 8 - 1 := by decide
  rw [hff, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- Fast 1-instruction C-backed `CodeBuf.patchU32LE` (`trjitt_ba_write_u32_le` on in-bounds writes). -/
@[inline] def patchU32LEFast (buf : ByteArray) (patchPos : Nat) (w : UInt32) : ByteArray :=
  if patchPos + 4 ≤ buf.size then
    FastByteSlab.baWriteU32LE buf patchPos w
  else
    (((buf.set! patchPos w.toUInt8).set! (patchPos + 1) (w >>> 8).toUInt8).set!
      (patchPos + 2) (w >>> 16).toUInt8).set! (patchPos + 3) (w >>> 24).toUInt8

@[csimp] theorem patchU32LE_eq_fast : @CodeBuf.patchU32LE = @patchU32LEFast := by
  funext buf patchPos w
  unfold CodeBuf.patchU32LE patchU32LEFast FastByteSlab.baWriteU32LE
  by_cases h : patchPos + 4 ≤ buf.size
  · simp only [h, ↓reduceIte, u32_and_ff_toUInt8]
  · simp only [h, ↓reduceIte]

/-! ## 2. Accelerated `applyX64Rel32Fixups`, `applyArm64Fixups`, & `compileArm64` (`@[csimp]`) -/

/-- Fast `applyX64Rel32Fixups` executing 1 C `baWriteU32LE` store per fixup. -/
def applyX64Rel32FixupsFast (cb : CodeBuf) (targetOffs : Array UInt32)
    (pcTableTargetId : UInt32 := 0) : ByteArray :=
  let pcTableOff : Int :=
    if pcTableTargetId.toNat < targetOffs.size then (targetOffs[pcTableTargetId.toNat]!.toNat : Int) else 0
  cb.fixups.foldl (fun buf (patchOff, tgtId, kind) =>
    let tgtOff : Int :=
      if tgtId.toNat < targetOffs.size then (targetOffs[tgtId.toNat]!.toNat : Int) else 0
    let disp : Int32 :=
      if kind == fixupKindPcTableEntry then
        Int32.ofInt (tgtOff - pcTableOff)
      else
        Int32.ofInt (tgtOff - ((patchOff.toNat + 4 : Nat) : Int))
    patchU32LEFast buf patchOff.toNat disp.toUInt32) cb.bytes

@[csimp] theorem applyX64Rel32Fixups_eq_fast :
    @X64Emit.applyX64Rel32Fixups = @applyX64Rel32FixupsFast := by
  funext cb targetOffs pcTableTargetId
  unfold X64Emit.applyX64Rel32Fixups applyX64Rel32FixupsFast
  simp only [CodeBuf.patchI32LE, patchU32LE_eq_fast]

/-- Fast `applyArm64Fixups` executing 1 C `baReadU32LE` + 1 C `baWriteU32LE` per fixup. -/
def applyArm64FixupsFast (buf : CodeBuf) (targetByteOffs : Array UInt32) : ByteArray :=
  buf.fixups.foldl (init := buf.bytes) fun bytes (patchOff, targetId, kind) =>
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

/-! ## 3. Verified Bulk C `memcpy` Slice Copier (`appendSliceFast`) & Fast Zen 5 Finalizer -/

/-- Pure reference loop pushing bytes `[cursor, limit)` from `src` onto `out`. -/
def pushSliceLoop (src : ByteArray) (limit : Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, out => out
  | rem + 1, cursor, out =>
    if cursor < limit then
      pushSliceLoop src limit rem (cursor + 1) (out.push (src.get! cursor))
    else out

/-- Bulk C `memcpy` slice append using `ByteArray.copySlice ... (exact := false)` so pre-allocated
    capacity in `out` is reused with zero intermediate reallocations and zero per-byte `push` loops. -/
@[inline] def appendSliceFast (out src : ByteArray) (cursor limit : Nat) : ByteArray :=
  if cursor < limit then
    if limit ≤ src.size then
      src.copySlice cursor out out.size (limit - cursor) false
    else
      pushSliceLoop src limit (limit - cursor) cursor out
  else out

private theorem byteArray_ext_data {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

private theorem pushSliceLoop_data (src : ByteArray) (limit : Nat) :
    ∀ (rem cursor : Nat) (out : ByteArray),
      cursor + rem = limit →
      limit ≤ src.data.size →
      (pushSliceLoop src limit rem cursor out).data =
        out.data ++ src.data.extract cursor limit
  | 0, cursor, out, hsum, _ => by
    unfold pushSliceLoop
    have hcur : cursor = limit := by omega
    subst hcur
    have hemp : src.data.extract cursor cursor = #[] := by
      apply Array.ext
      · simp only [Array.size_extract, Array.size_empty]; omega
      · intro i hi _; simp only [Array.size_extract] at hi; omega
    rw [hemp, Array.append_empty]
  | rem + 1, cursor, out, hsum, hle => by
    unfold pushSliceLoop
    have hlt : cursor < limit := by omega
    simp only [hlt, ↓reduceIte]
    have ih := pushSliceLoop_data src limit rem (cursor + 1) (out.push (src.get! cursor)) (by omega) hle
    rw [ih]
    have hsrcLt : cursor < src.data.size := by omega
    have hget : src.get! cursor = src.data[cursor]'hsrcLt := by
      change src.data[cursor]! = src.data[cursor]'hsrcLt
      exact getElem!_pos src.data cursor hsrcLt
    have hpushData : (out.push (src.get! cursor)).data = out.data.push (src.get! cursor) := rfl
    have hszOut : (out.data.push (src.get! cursor)).size = out.data.size + 1 := Array.size_push _
    rw [hpushData]
    apply Array.ext
    · simp only [Array.size_append, Array.size_extract, hszOut]
      omega
    · intro i hi1 hi2
      by_cases hi : i < out.data.size
      · rw [Array.getElem_append_left (by rw [hszOut]; omega), Array.getElem_append_left hi]
        exact Array.getElem_push_lt hi
      · by_cases heq : i = out.data.size
        · subst heq
          have h0 : 0 < (src.data.extract cursor limit).size := by
            simp only [Array.size_extract]; omega
          rw [Array.getElem_append_left (by rw [hszOut]; omega),
              Array.getElem_append_right (Nat.le_refl _)]
          have hsub : out.data.size - out.data.size = 0 := Nat.sub_self _
          simp only [hsub, Array.getElem_push_eq, Array.getElem_extract, Nat.add_zero, hget]
        · have hgt : out.data.size + 1 ≤ i := by omega
          rw [Array.getElem_append_right (by rw [hszOut]; omega),
              Array.getElem_append_right (by omega),
              Array.getElem_extract, Array.getElem_extract]
          congr 1
          rw [hszOut]
          omega

/-- **Universal Pure-Kernel Correctness of Bulk `memcpy` `appendSliceFast`:**
    For EVERY `out`, `src`, `cursor`, `limit`, `appendSliceFast` produces the byte-for-byte
    identical `ByteArray` as pushing `[cursor, limit)` one byte at a time! -/
theorem appendSliceFast_eq_pushSliceLoop (out src : ByteArray) (cursor limit : Nat) :
    appendSliceFast out src cursor limit = pushSliceLoop src limit (limit - cursor) cursor out := by
  unfold appendSliceFast
  by_cases hlt : cursor < limit
  · simp only [hlt, ↓reduceIte]
    by_cases hle : limit ≤ src.size
    · simp only [hle, ↓reduceIte]
      apply byteArray_ext_data
      have hleData : limit ≤ src.data.size := hle
      rw [pushSliceLoop_data src limit (limit - cursor) cursor out (by omega) hleData]
      unfold ByteArray.copySlice
      dsimp only
      have hadd : cursor + (limit - cursor) = limit := by omega
      have hleft : out.data.extract 0 out.data.size = out.data := by
        apply Array.ext
        · simp only [Array.size_extract]; omega
        · intro i hi _; rw [Array.getElem_extract]; simp
      have hright : ∀ k, out.data.extract (out.data.size + k) = #[] := fun k => by
        apply Array.ext
        · simp only [Array.size_extract, Array.size_empty]; omega
        · intro i hi _; simp only [Array.size_extract] at hi; omega
      change out.data.extract 0 out.data.size ++ src.data.extract cursor (cursor + (limit - cursor)) ++
          out.data.extract (out.data.size + min (limit - cursor) (src.data.size - cursor)) = _
      rw [hleft, hadd, hright, Array.append_empty]
    · simp only [hle, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    have hzero : limit - cursor = 0 := by omega
    rw [hzero]
    rfl

/-- Bulk-`memcpy` Zen 5 `rel8`/`rel32` branch relaxation finalizer replacing all 4 byte-by-byte
    `while cursor < ...` loops with single-call C `memcpy` (`appendSliceFast`) and using
    `applyX64Rel32FixupsFast` on the no-shrink fast path. -/
def finalizeX64CodeBufFast (cb : CodeBuf) (targetOffs : Array UInt32) (pcTableTargetId : UInt32) :
    ByteArray × Array UInt32 :=
  let nFix := cb.fixups.size
  let (shrinkFlags, checkpoints) := Id.run do
    let mut flags := Array.replicate nFix false
    let mut ckpts : Array (UInt32 × UInt32) := Array.emptyWithCapacity (nFix / 2 + 1)
    let mut saved : Nat := 0
    for i in [:nFix] do
      let (patchOff, tgtId, kind) := cb.fixups[i]!
      if kind == fixupKindJmpRelax || kind == fixupKindJccRelax then
        let tgtOff : Int :=
          if tgtId.toNat < targetOffs.size then (targetOffs[tgtId.toNat]!.toNat : Int) else 0
        let delta : Int := tgtOff - ((patchOff.toNat + 4 : Nat) : Int)
        if -128 ≤ delta && delta ≤ 127 then
          flags := flags.set! i true
          let s := if kind == fixupKindJmpRelax then 3 else 4
          saved := saved + s
          ckpts := ckpts.push (patchOff + 4, saved.toUInt32)
    return (flags, ckpts)
  if checkpoints.isEmpty then
    (applyX64Rel32FixupsFast cb targetOffs pcTableTargetId, cb.pcOffs)
  else
    let newTargets := targetOffs.map fun off => (remapShrunkOffset checkpoints off.toNat).toUInt32
    let newPcOffs  := cb.pcOffs.map fun off => (remapShrunkOffset checkpoints off.toNat).toUInt32
    let newPcTableOff : Int :=
      if pcTableTargetId.toNat < newTargets.size then (newTargets[pcTableTargetId.toNat]!.toNat : Int) else 0
    let totalSaved := checkpoints[checkpoints.size - 1]!.2.toNat
    let finalBytes := Id.run do
      let mut out := ByteArray.emptyWithCapacity (cb.bytes.size - totalSaved)
      let mut cursor : Nat := 0
      for i in [:nFix] do
        let (patchOffU, tgtId, kind) := cb.fixups[i]!
        let patchOff := patchOffU.toNat
        let tgtNew : Int :=
          if tgtId.toNat < newTargets.size then (newTargets[tgtId.toNat]!.toNat : Int) else 0
        if shrinkFlags[i]! then
          if kind == fixupKindJmpRelax then
            let opcOff := patchOff - 1
            out := appendSliceFast out cb.bytes cursor opcOff
            let rel8Off : Int := tgtNew - ((out.size + 2 : Nat) : Int)
            out := (out.push 0xEB).push (Int8.ofInt rel8Off).toUInt8
            cursor := patchOff + 4
          else
            let opcOff := patchOff - 2
            out := appendSliceFast out cb.bytes cursor opcOff
            let ccByte := cb.bytes.get! (patchOff - 1) - 0x10
            let rel8Off : Int := tgtNew - ((out.size + 2 : Nat) : Int)
            out := (out.push ccByte).push (Int8.ofInt rel8Off).toUInt8
            cursor := patchOff + 4
        else
          out := appendSliceFast out cb.bytes cursor patchOff
          let disp : Int32 :=
            if kind == fixupKindPcTableEntry then
              Int32.ofInt (tgtNew - newPcTableOff)
            else
              Int32.ofInt (tgtNew - ((out.size + 4 : Nat) : Int))
          let u := disp.toUInt32
          out := out
            |>.push u.toUInt8
            |>.push (u >>> 8).toUInt8
            |>.push (u >>> 16).toUInt8
            |>.push (u >>> 24).toUInt8
          cursor := patchOff + 4
      out := appendSliceFast out cb.bytes cursor cb.bytes.size
      return out
    (finalBytes, newPcOffs)

/-- Fast Zen 5 compiler entrypoint routing through bulk-`memcpy` `finalizeX64CodeBufFast`. -/
def compileX64Fast (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  let (cb, targetOffs) := compileX64CodeBuf ir plan
  let targets := mkFixedTargets ir.numSlots
  let (code, pcOffsets) := finalizeX64CodeBufFast cb targetOffs targets.pcTable
  { code := code, entryOffset := 0, pcOffsets := pcOffsets }

#trjitt_verify_axioms patchU32LE_eq_fast
#trjitt_verify_axioms applyX64Rel32Fixups_eq_fast
#trjitt_verify_axioms applyArm64Fixups_eq_fast
#trjitt_verify_axioms finalizeArm64CodeBuf_eq_fast
#trjitt_verify_axioms compileArm64_eq_fast
#trjitt_verify_axioms appendSliceFast_eq_pushSliceLoop

end Trjitt.Backend.FastFinalize
