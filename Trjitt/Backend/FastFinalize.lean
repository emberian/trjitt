import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.Tactics.FrameSpec
import Trjitt.Backend.Arm64Emit
import Trjitt.Backend.X64Emit

/-!
# Native fixup and offset rewrites

The ARM64 and x64 non-shrinking paths patch in-bounds words with a single
`baWriteU32LE`. Both x64 relaxation paths use the reference bulk slice copier.
The compiler remaps each nonzero target once, then takes the slot prefix for
artifact callers. The byte-only entry points skip both PC maps.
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
  cb.foldFixups (fun buf (patchOff, tgtId, kind) =>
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

abbrev Checkpoints := Array (UInt32 × UInt32)

/-- Even a malformed checkpoint array can only subtract from an old offset. -/
@[inline] def remapTarget (ck : Checkpoints) (off : UInt32) : UInt32 :=
  if off == 0 then 0 else (remapShrunkOffset ck off.toNat).toUInt32

private theorem remapTarget_eq (ck : Checkpoints) :
    remapTarget ck = fun off => (remapShrunkOffset ck off.toNat).toUInt32 := by
  funext off
  unfold remapTarget
  split
  · rename_i h
    rw [beq_iff_eq.mp h]
    unfold remapShrunkOffset
    simp
  · rfl

/-! ### Remapping a whole table

Offsets in the target table mostly ascend, and so does the number of checkpoints below them.
Starting each lookup at the previous answer replaces the binary search by one or two
comparisons. Any answer accepted this way is the search's own when the checkpoints ascend,
which one pass over them decides. -/

/-- Entries before `i` end at or before `off`, entries from `i` on end after it. -/
private def Splits (ck : Checkpoints) (off i : Nat) : Prop :=
  i ≤ ck.size ∧ (∀ j, j < i → ck[j]!.1.toNat ≤ off) ∧
    ∀ j, i ≤ j → j < ck.size → off < ck[j]!.1.toNat

private def Ascending (ck : Checkpoints) : Prop :=
  ∀ i j, i ≤ j → j < ck.size → ck[i]!.1.toNat ≤ ck[j]!.1.toNat

private def ascendingFrom (ck : Checkpoints) : Nat → Nat → UInt32 → Bool
  | 0, _, _ => true
  | n + 1, i, prev =>
    let cur := ck[i]!.1
    if prev ≤ cur then ascendingFrom ck n (i + 1) cur else false

private theorem ascendingFrom_spec (ck : Checkpoints) : ∀ (n i : Nat) (prev : UInt32),
    i + n = ck.size → (∀ j, j < i → ck[j]!.1.toNat ≤ prev.toNat) →
    (∀ a b, a ≤ b → b < i → ck[a]!.1.toNat ≤ ck[b]!.1.toNat) →
    ascendingFrom ck n i prev = true → Ascending ck
  | 0, i, _, hn, _, hasc, _ => fun a b hab hb => hasc a b hab (by omega)
  | n + 1, i, prev, hn, hle, hasc, h => by
    rw [ascendingFrom] at h
    dsimp only at h
    split at h
    · rename_i hp
      have hp : prev.toNat ≤ ck[i]!.1.toNat := hp
      refine ascendingFrom_spec ck n (i + 1) _ (by omega) ?_ ?_ h
      · intro j hj
        by_cases hji : j = i
        · subst hji; exact Nat.le_refl _
        · exact Nat.le_trans (hle j (by omega)) hp
      · intro a b hab hb
        by_cases hbi : b = i
        · subst hbi
          by_cases hai : a = b
          · subst hai; exact Nat.le_refl _
          · exact Nat.le_trans (hle a (by omega)) hp
        · exact hasc a b hab (by omega)
    · cases h

private theorem Splits.unique {ck : Checkpoints} {off i j : Nat}
    (hi : Splits ck off i) (hj : Splits ck off j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := hi.2.2 i (Nat.le_refl _) (by have := hj.1; omega)
    have := hj.2.1 i h
    omega
  · exact h
  · have := hj.2.2 j (Nat.le_refl _) (by have := hi.1; omega)
    have := hi.2.1 j h
    omega

private theorem bsearch_splits {ck : Checkpoints} (asc : Ascending ck) (off : Nat) :
    ∀ (w lo hi : Nat), hi - lo ≤ w → lo ≤ hi → hi ≤ ck.size →
      (∀ j, j < lo → ck[j]!.1.toNat ≤ off) →
      (∀ j, hi ≤ j → j < ck.size → off < ck[j]!.1.toNat) →
      Splits ck off (remapShrunkOffset.bsearch ck off lo hi)
  | 0, lo, hi, hw, hlh, hsz, hlo, hhi => by
    rw [remapShrunkOffset.bsearch_step, ite_eq_left (by omega)]
    exact ⟨by omega, hlo, fun j hj hs => hhi j (by omega) hs⟩
  | w + 1, lo, hi, hw, hlh, hsz, hlo, hhi => by
    rw [remapShrunkOffset.bsearch_step]
    split
    · exact ⟨by omega, hlo, fun j hj hs => hhi j (by omega) hs⟩
    · dsimp only
      split
      · rename_i hge hle
        refine bsearch_splits asc off w _ _ (by omega) (by omega) hsz ?_ hhi
        intro j hj
        exact Nat.le_trans (asc j ((lo + hi) / 2) (by omega) (by omega)) hle
      · rename_i hge hgt
        refine bsearch_splits asc off w _ _ (by omega) (by omega) (by omega) hlo ?_
        intro j hj hs
        exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le hgt) (asc ((lo + hi) / 2) j hj hs)

/-- Walk forward from a split candidate. `k` bounds the walk before the search takes over. -/
private def locate (ck : Checkpoints) (off : Nat) : Nat → Nat → Nat
  | 0, _ => remapShrunkOffset.bsearch ck off 0 ck.size
  | k + 1, i =>
    if i < ck.size then
      if off < ck[i]!.1.toNat then
        if i == 0 || ck[i - 1]!.1.toNat ≤ off then i
        else remapShrunkOffset.bsearch ck off 0 ck.size
      else locate ck off k (i + 1)
    else if i == ck.size && (i == 0 || ck[i - 1]!.1.toNat ≤ off) then i
    else remapShrunkOffset.bsearch ck off 0 ck.size

private theorem locate_eq {ck : Checkpoints} (asc : Ascending ck) (off : Nat) :
    ∀ k i, locate ck off k i = remapShrunkOffset.bsearch ck off 0 ck.size := by
  have full : Splits ck off (remapShrunkOffset.bsearch ck off 0 ck.size) :=
    bsearch_splits asc off ck.size 0 ck.size (by omega) (by omega) (Nat.le_refl _)
      (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun j hj hs => absurd hs (by omega))
  have below : ∀ i, i ≤ ck.size → (i == 0 || decide (ck[i - 1]!.1.toNat ≤ off)) = true →
      ∀ j, j < i → ck[j]!.1.toNat ≤ off := by
    intro i hi h j hj
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with h | h
    · omega
    · exact Nat.le_trans (asc j (i - 1) (by omega) (by omega)) h
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    rw [locate]
    split
    · rename_i hi
      split
      · rename_i hlt
        split
        · rename_i hb
          exact Splits.unique ⟨by omega, below i (by omega) hb, fun j hj hs =>
            Nat.lt_of_lt_of_le hlt (asc i j hj hs)⟩ full
        · rfl
      · exact ih _
    · split
      · rename_i hb
        rw [Bool.and_eq_true, beq_iff_eq] at hb
        exact Splits.unique ⟨by omega, below i (by omega) hb.2, fun j hj hs => absurd hs (by omega)⟩ full
      · rfl

private def remapLoop (ck : Checkpoints) : Nat → Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, _, out => out
  | n + 1, i, hint, out =>
    let off := out[i]!
    if off == 0 then remapLoop ck n (i + 1) hint out
    else
      let at_ := locate ck off.toNat 8 hint
      let new := if at_ == 0 then off else (off.toNat - ck[at_ - 1]!.2.toNat).toUInt32
      remapLoop ck n (i + 1) at_ (out.set! i new)

private theorem remapLoop_spec {ck : Checkpoints} (asc : Ascending ck) (ne : ck.isEmpty = false) :
    ∀ (n i hint : Nat) (out : Array UInt32), i + n = out.size →
      (remapLoop ck n i hint out).size = out.size ∧
      ∀ j, j < out.size → (remapLoop ck n i hint out)[j]! =
        if j < i then out[j]! else remapTarget ck out[j]!
  | 0, i, hint, out, hn => ⟨rfl, fun j hj => by rw [ite_eq_left (by omega)]; rfl⟩
  | n + 1, i, hint, out, hn => by
    rw [remapLoop]
    dsimp only
    split
    · rename_i hz
      obtain ⟨h1, h2⟩ := remapLoop_spec asc ne n (i + 1) hint out (by omega)
      refine ⟨h1, fun j hj => ?_⟩
      rw [h2 j hj]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left (by omega), ite_eq_right (by omega), remapTarget, ite_eq_left hz]
        exact beq_iff_eq.mp hz
      · by_cases hlt : j < i
        · rw [ite_eq_left (by omega), ite_eq_left hlt]
        · rw [ite_eq_right (by omega), ite_eq_right hlt]
    · rename_i hz
      rw [locate_eq asc]
      generalize hv : (if (remapShrunkOffset.bsearch ck out[i]!.toNat 0 ck.size == 0) = true then
        out[i]! else _) = v
      have hval : v = remapTarget ck out[i]! := by
        rw [← hv, remapTarget, ite_eq_right hz, remapShrunkOffset, ne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> simp
      obtain ⟨h1, h2⟩ := remapLoop_spec asc ne n (i + 1)
        (remapShrunkOffset.bsearch ck out[i]!.toNat 0 ck.size) (out.set! i v) (by simp; omega)
      refine ⟨by rw [h1]; simp, fun j hj => ?_⟩
      rw [h2 j (by simpa using hj)]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ← hval]
        simp [Array.set!, Array.setIfInBounds, hj]
      · have same : (out.set! i v)[j]! = out[j]! := by
          simp [Array.set!, Array.getElem!_eq_getD, Array.getD, Array.setIfInBounds,
            show i < out.size by omega, hj, Array.getElem_set, Ne.symm hji]
        rw [same]
        by_cases hlt : j < i
        · rw [ite_eq_left (by omega), ite_eq_left hlt]
        · rw [ite_eq_right (by omega), ite_eq_right hlt]

def remapTargets (ck : Checkpoints) (offs : Array UInt32) : Array UInt32 :=
  offs.map (remapTarget ck)

private def remapTargetsFast (ck : Checkpoints) (offs : Array UInt32) : Array UInt32 :=
  if ck.isEmpty then offs
  else if ascendingFrom ck ck.size 0 0 then remapLoop ck offs.size 0 0 offs
  else offs.map (remapTarget ck)

@[csimp] private theorem remapTargets_eq_fast : remapTargets = remapTargetsFast := by
  funext ck offs
  unfold remapTargets remapTargetsFast
  split
  · rename_i h
    have same : remapTarget ck = id := by
      funext off
      unfold remapTarget remapShrunkOffset
      rw [h]
      split <;> simp_all
    rw [same, Array.map_id]
  · rename_i hne
    split
    · rename_i h
      have asc := ascendingFrom_spec ck ck.size 0 0 (by omega)
        (fun j hj => absurd hj (Nat.not_lt_zero _))
        (fun a b _ hb => absurd hb (Nat.not_lt_zero _)) h
      obtain ⟨h1, h2⟩ := remapLoop_spec asc (by simpa using hne) offs.size 0 0 offs (by omega)
      apply Array.ext
      · rw [h1, Array.size_map]
      · intro i hi hj
        have hs : i < offs.size := by simpa using hi
        have := h2 i hs
        rw [ite_eq_right (Nat.not_lt_zero _)] at this
        rw [Array.getElem_map, ← getElem!_pos offs i hs, ← this]
        exact getElem!_pos _ i hj
    · rfl

#trjitt_verify_axioms remapTargets_eq_fast

/-- Keep the fixup accumulators as separate loop arguments. The equality
    below lets the reference range traversals stay in the layout proofs. -/
@[inline] private def scanStep (cb : CodeBuf) (targetOffs : Array UInt32)
    (i : Nat) (s : Array Bool × Checkpoints × Nat) : Id (ForInStep (Array Bool × Checkpoints × Nat)) :=
  let (patchOff, tgtId, kind) := cb.fixupAt i
  if kind == fixupKindJmpRelax || kind == fixupKindJccRelax then
    let tgtOff : Int :=
      if tgtId.toNat < targetOffs.size then (targetOffs[tgtId.toNat]!.toNat : Int) else 0
    let delta : Int := tgtOff - ((patchOff.toNat + 4 : Nat) : Int)
    if -128 ≤ delta && delta ≤ 127 then
      let saved := s.2.2 + if kind == fixupKindJmpRelax then 3 else 4
      .yield (s.1.set! i true, s.2.1.push (patchOff + 4, saved.toUInt32), saved)
    else .yield s
  else .yield s

private def scanFixups (cb : CodeBuf) (targetOffs : Array UInt32)
    (n : Nat) (init : Array Bool × Checkpoints × Nat) :=
  forIn [:n] init fun i s => scanStep cb targetOffs i s

private def scanLoop (cb : CodeBuf) (targetOffs : Array UInt32) :
    Nat → Nat → Array Bool → Checkpoints → Nat → Array Bool × Checkpoints × Nat
  | 0, _, flags, ck, saved => (flags, ck, saved)
  | k + 1, i, flags, ck, saved =>
    match scanStep cb targetOffs i (flags, ck, saved) with
    | .done s => s
    | .yield s => scanLoop cb targetOffs k (i + 1) s.1 s.2.1 s.2.2

@[inline] private def scanFast (cb : CodeBuf) (targetOffs : Array UInt32)
    (n : Nat) (init : Array Bool × Checkpoints × Nat) :=
  scanLoop cb targetOffs n 0 init.1 init.2.1 init.2.2

@[csimp] private theorem scanFixups_eq : scanFixups = scanFast := by
  funext cb targetOffs n init
  unfold scanFixups scanFast
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_one_sub_one, Nat.sub_zero, Nat.div_one]
  suffices ∀ i s, forIn (List.range' i n 1) s (scanStep cb targetOffs) = scanLoop cb targetOffs n i s.1 s.2.1 s.2.2 from this 0 init
  intro i s
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    simp only [List.range'_succ, List.forIn_cons, scanLoop, Bind.bind, Id.run]
    cases scanStep cb targetOffs i s <;> first | rfl | apply ih

private def shrinkInfo (cb : CodeBuf) (targetOffs : Array UInt32) : Array Bool × Checkpoints :=
  let nFix := cb.fixupCount
  let s := scanFixups cb targetOffs nFix (Array.replicate nFix false, Array.emptyWithCapacity (nFix / 2 + 1), 0)
  (s.1, s.2.1)

@[inline] private def streamStep (cb : CodeBuf) (shrinkFlags : Array Bool) (newTargets : Array UInt32) (newPcTableOff : Int)
    (i : Nat) (s : ByteArray × Nat) : Id (ForInStep (ByteArray × Nat)) :=
  let out := s.1
  let cursor := s.2
  let (patchOffU, tgtId, kind) := cb.fixupAt i
  let patchOff := patchOffU.toNat
  let tgtNew : Int :=
    if tgtId.toNat < newTargets.size then (newTargets[tgtId.toNat]!.toNat : Int) else 0
  if shrinkFlags[i]! then
    if kind == fixupKindJmpRelax then
      let opcOff := patchOff - 1
      let out := appendByteSlice out cb.bytes cursor opcOff
      let rel8Off : Int := tgtNew - ((out.size + 2 : Nat) : Int)
      .yield (CodeBuf.pushPair out 0xEB (Int8.ofInt rel8Off).toUInt8, patchOff + 4)
    else
      let opcOff := patchOff - 2
      let out := appendByteSlice out cb.bytes cursor opcOff
      let ccByte := cb.bytes.get! (patchOff - 1) - 0x10
      let rel8Off : Int := tgtNew - ((out.size + 2 : Nat) : Int)
      .yield (CodeBuf.pushPair out ccByte (Int8.ofInt rel8Off).toUInt8, patchOff + 4)
  else
    let out := appendByteSlice out cb.bytes cursor patchOff
    let disp : Int32 :=
      if kind == fixupKindPcTableEntry then
        Int32.ofInt (tgtNew - newPcTableOff)
      else
        Int32.ofInt (tgtNew - ((out.size + 4 : Nat) : Int))
    .yield (CodeBuf.pushWord out disp.toUInt32, patchOff + 4)

private def streamFixups (cb : CodeBuf) (shrinkFlags : Array Bool) (newTargets : Array UInt32) (newPcTableOff : Int)
    (n : Nat) (init : ByteArray × Nat) :=
  forIn [:n] init (streamStep cb shrinkFlags newTargets newPcTableOff)

private def streamLoop (cb : CodeBuf) (shrinkFlags : Array Bool) (newTargets : Array UInt32) (newPcTableOff : Int) :
    Nat → Nat → ByteArray → Nat → ByteArray × Nat
  | 0, _, out, cursor => (out, cursor)
  | k + 1, i, out, cursor =>
    match streamStep cb shrinkFlags newTargets newPcTableOff i (out, cursor) with
    | .done s => s
    | .yield s => streamLoop cb shrinkFlags newTargets newPcTableOff k (i + 1) s.1 s.2

@[inline] private def streamFast (cb : CodeBuf) (shrinkFlags : Array Bool) (newTargets : Array UInt32) (newPcTableOff : Int)
    (n : Nat) (init : ByteArray × Nat) :=
  streamLoop cb shrinkFlags newTargets newPcTableOff n 0 init.1 init.2

@[csimp] private theorem streamFixups_eq : streamFixups = streamFast := by
  funext cb shrinkFlags newTargets newPcTableOff n init
  unfold streamFixups streamFast
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_one_sub_one, Nat.sub_zero, Nat.div_one]
  suffices ∀ i s, forIn (List.range' i n 1) s (streamStep cb shrinkFlags newTargets newPcTableOff) = streamLoop cb shrinkFlags newTargets newPcTableOff n i s.1 s.2 from this 0 init
  intro i s
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    simp only [List.range'_succ, List.forIn_cons, streamLoop, Bind.bind, Id.run]
    cases streamStep cb shrinkFlags newTargets newPcTableOff i s <;> first | rfl | apply ih

#trjitt_verify_axioms scanFixups_eq
#trjitt_verify_axioms streamFixups_eq

/-- Stream the relaxed code once. Keep the remapped targets for artifact callers.
    Byte-only callers drop both tables without materializing a PC map. -/
private def relaxX64 (cb : CodeBuf) (targetOffs : Array UInt32) (pcTableTargetId : UInt32) :
    ByteArray × Array UInt32 × Checkpoints :=
  let nFix := cb.fixupCount
  let (shrinkFlags, checkpoints) := shrinkInfo cb targetOffs
  if checkpoints.isEmpty then
    (applyX64Rel32FixupsFast cb targetOffs pcTableTargetId, targetOffs, checkpoints)
  else
    let newTargets := remapTargets checkpoints targetOffs
    let newPcTableOff : Int :=
      if pcTableTargetId.toNat < newTargets.size then (newTargets[pcTableTargetId.toNat]!.toNat : Int) else 0
    let totalSaved := checkpoints[checkpoints.size - 1]!.2.toNat
    let result := streamFixups cb shrinkFlags newTargets newPcTableOff nFix (ByteArray.emptyWithCapacity (cb.bytes.size - totalSaved), 0)
    let finalBytes := appendByteSlice result.1 cb.bytes result.2 cb.bytes.size
    (finalBytes, newTargets, checkpoints)

/-- Standalone callers may supply an arbitrary PC map unrelated to the target table. -/
def finalizeX64CodeBufFast (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) :
    ByteArray × Array UInt32 :=
  let res := relaxX64 cb offs tid
  let ck := res.2.2
  (res.1, if ck.isEmpty then cb.pcOffs else remapTargets ck cb.pcOffs)

@[csimp] theorem finalizeX64CodeBuf_eq_fast :
    @X64Emit.finalizeX64CodeBuf = @finalizeX64CodeBufFast := by
  funext cb offs tid
  unfold X64Emit.finalizeX64CodeBuf finalizeX64CodeBufFast relaxX64 remapTargets
  simp only [applyX64Rel32Fixups_eq_fast, remapTarget_eq]
  by_cases h : (shrinkInfo cb offs).2.isEmpty = true
  all_goals
    dsimp only [shrinkInfo, scanFixups, scanStep, Id.run, Bind.bind, Pure.pure] at h ⊢
    simp only [h, ↓reduceIte, Bool.false_eq_true] <;> rfl

/-- For generated buffers the PC map is the slot prefix of the targets. -/
def compileX64Fast (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  let (cb, offs) := compileX64Body ir plan
  let (code, targets, _) := relaxX64 cb offs (mkFixedTargets ir.numSlots).pcTable
  { code, entryOffset := 0, pcOffsets := pcPrefix ir.numSlots targets }

/-- This is the original slot-by-slot map, including zero padding for short tables. -/
theorem pcPrefix_eq_ofFn (n : Nat) (offs : Array UInt32) :
    pcPrefix n offs = Array.ofFn (n := n) fun i =>
      if i.val < offs.size then offs[i.val]! else 0 := by
  unfold pcPrefix
  split
  · apply Array.ext
    · simp; omega
    · intro i hi hj
      have h : i < offs.size := by simp at hj; omega
      rw [Array.getElem_extract, Array.getElem_ofFn]
      simp [h]
  · rfl

#trjitt_verify_axioms pcPrefix_eq_ofFn

private theorem remap_prefix (n : Nat) (offs : Array UInt32) (ck : Checkpoints) :
    (pcPrefix n offs).map (remapTarget ck) = pcPrefix n (offs.map (remapTarget ck)) := by
  rw [pcPrefix_eq_ofFn, pcPrefix_eq_ofFn, Array.size_map]
  apply Array.ext
  · simp
  · intro i hi hj
    rw [Array.getElem_map, Array.getElem_ofFn, Array.getElem_ofFn]
    dsimp only
    split
    · rename_i h
      rw [getElem!_pos offs i h, getElem!_pos (offs.map (remapTarget ck)) i (by simp [h]),
        Array.getElem_map]
    · rfl

private theorem relax_prefix (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) (n : Nat) :
    finalizeX64CodeBufFast { cb with pcOffs := pcPrefix n offs } offs tid =
      ((relaxX64 cb offs tid).1, pcPrefix n (relaxX64 cb offs tid).2.1) := by
  have same : relaxX64 { cb with pcOffs := pcPrefix n offs } offs tid =
      relaxX64 cb offs tid := rfl
  unfold finalizeX64CodeBufFast
  rw [same]
  unfold relaxX64 remapTargets
  dsimp only
  generalize shrinkInfo cb offs = info
  obtain ⟨flags, ck⟩ := info
  by_cases h : ck.isEmpty = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true, remap_prefix]

@[csimp] theorem compileX64_eq_fast : @X64Emit.compileX64 = @compileX64Fast := by
  funext ir plan
  unfold X64Emit.compileX64 compileX64CodeBuf compileX64Fast
  rw [finalizeX64CodeBuf_eq_fast]
  simp only [relax_prefix]

def finalizeX64BytesFast (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) : ByteArray :=
  (relaxX64 cb offs tid).1

theorem finalizeX64Bytes_eq_fast (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) :
    (X64Emit.finalizeX64CodeBuf cb offs tid).1 = finalizeX64BytesFast cb offs tid := by
  rw [finalizeX64CodeBuf_eq_fast]
  rfl

#trjitt_verify_axioms finalizeX64Bytes_eq_fast

def compileX64BytesFast (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  let (cb, offs) := compileX64Body ir plan
  finalizeX64BytesFast cb offs (mkFixedTargets ir.numSlots).pcTable

@[csimp] theorem compileX64Bytes_eq_fast :
    @X64Emit.compileX64Bytes = @compileX64BytesFast := by
  funext ir plan
  unfold X64Emit.compileX64Bytes
  rw [compileX64_eq_fast]
  rfl

def compileArm64BytesFast (ir : PackedIrProg) (plan : MachPlan) : ByteArray :=
  let (buf, offs) := compileArm64Body ir plan
  applyArm64FixupsFast buf offs

theorem compileArm64Bytes_eq_fast (ir : PackedIrProg) (plan : MachPlan) :
    (Arm64Emit.compileArm64 ir plan).code = compileArm64BytesFast ir plan := by
  rw [compileArm64_eq_fast]
  rfl

#trjitt_verify_axioms finalizeX64CodeBuf_eq_fast
#trjitt_verify_axioms compileX64_eq_fast
#trjitt_verify_axioms compileX64Bytes_eq_fast
#trjitt_verify_axioms compileArm64Bytes_eq_fast
#trjitt_verify_axioms patchU32LE_eq_fast
#trjitt_verify_axioms applyX64Rel32Fixups_eq_fast
#trjitt_verify_axioms applyArm64Fixups_eq_fast
#trjitt_verify_axioms finalizeArm64CodeBuf_eq_fast
#trjitt_verify_axioms compileArm64_eq_fast
#trjitt_verify_axioms appendSliceFast_eq_pushSliceLoop

end Trjitt.Backend.FastFinalize
