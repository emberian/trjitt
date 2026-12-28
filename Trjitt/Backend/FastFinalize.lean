import Trjitt.AxiomGate
import Trjitt.FastByteSlab
import Trjitt.Tactics.FrameSpec
import Trjitt.Backend.X64Emit

/-!
# Native fixup and offset rewrites

The ARM64 and x64 non-shrinking paths patch in-bounds words with a single
`baWriteU32LE`. Artifact callers remap the whole table for the PC map.
The x64 bytes-only path looks up destinations on demand, copies runs between
short branches and patches the long displacements in the output.
-/

namespace Trjitt.Backend.FastFinalize

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Tactics.FrameSpec
open Trjitt.Backend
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

/-- A short displacement is measured from the end of the four-byte
    field. Widen before adding so the test also works near 2^32. -/
private theorem fits_byte (dst pos : UInt32) :
    (decide (-128 ≤ (dst.toNat : Int) - ((pos.toNat + 4 : Nat) : Int)) &&
     decide ((dst.toNat : Int) - ((pos.toNat + 4 : Nat) : Int) ≤ 127)) =
    (decide (dst.toUInt64 + 124 ≥ pos.toUInt64) &&
     decide (dst.toUInt64 ≤ pos.toUInt64 + 131)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le,
    UInt64.toNat_add, UInt32.toNat_toUInt64, show (124 : UInt64).toNat = 124 by rfl,
    show (131 : UInt64).toNat = 131 by rfl]
  have := dst.toNat_lt
  have := pos.toNat_lt
  omega

/-- The bounded loops can bypass the per-entry array bounds check. -/
private theorem fixup_eq (cb : CodeBuf) (i : Nat) (hi : i < cb.fixupCount) :
    cb.fixupAt i = cb.fixupData.read i := by
  rw [CodeBuf.fixupCount_eq, CodeBuf.countPacked] at hi
  rw [CodeBuf.fixupAt_eq, CodeBuf.readPacked, ite_eq_left hi]

/-- Read the kind first. For non-branches neither word of the entry is needed. -/
@[inline] private def scanPacked (cb : CodeBuf) (targetOffs : Array UInt32)
    (i : Nat) (s : Array Bool × Checkpoints × Nat) : Id (ForInStep (Array Bool × Checkpoints × Nat)) :=
  let kind := cb.fixupData.data.get! (i * 9 + 8)
  if kind == fixupKindJmpRelax || kind == fixupKindJccRelax then
    let (patchOff, tgtId, _) := cb.fixupData.read i
    let tgtOff := if tgtId.toNat < targetOffs.size then targetOffs[tgtId.toNat]! else 0
    if tgtOff.toUInt64 + 124 ≥ patchOff.toUInt64 && tgtOff.toUInt64 ≤ patchOff.toUInt64 + 131 then
      let saved := s.2.2 + if kind == fixupKindJmpRelax then 3 else 4
      .yield (s.1.set! i true, s.2.1.push (patchOff + 4, saved.toUInt32), saved)
    else .yield s
  else .yield s

private theorem scanPacked_eq (cb : CodeBuf) (targets : Array UInt32) (i : Nat)
    (hi : i < cb.fixupCount) (s : Array Bool × Checkpoints × Nat) :
    scanStep cb targets i s = scanPacked cb targets i s := by
  unfold scanStep scanPacked
  rw [fixup_eq cb i hi]
  unfold FixupSlab.read
  dsimp only
  split
  · split
    · rw [fits_byte]
    · rw [show (0 : Int) = ((0 : UInt32).toNat : Int) by rfl, fits_byte]
  · rfl

private def scanFixups (cb : CodeBuf) (targetOffs : Array UInt32)
    (init : Array Bool × Checkpoints × Nat) :=
  forIn [:cb.fixupCount] init fun i s => scanStep cb targetOffs i s

private def scanLoop (cb : CodeBuf) (targetOffs : Array UInt32) :
    Nat → Nat → Array Bool → Checkpoints → Nat → Array Bool × Checkpoints × Nat
  | 0, _, flags, ck, saved => (flags, ck, saved)
  | k + 1, i, flags, ck, saved =>
    match scanPacked cb targetOffs i (flags, ck, saved) with
    | .done s => s
    | .yield s => scanLoop cb targetOffs k (i + 1) s.1 s.2.1 s.2.2

@[inline] private def scanFast (cb : CodeBuf) (targetOffs : Array UInt32)
    (init : Array Bool × Checkpoints × Nat) :=
  scanLoop cb targetOffs cb.fixupCount 0 init.1 init.2.1 init.2.2

@[csimp] private theorem scanFixups_eq : scanFixups = scanFast := by
  funext cb targetOffs init
  unfold scanFixups scanFast
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_one_sub_one, Nat.sub_zero, Nat.div_one]
  suffices ∀ n i s, i + n ≤ cb.fixupCount →
      forIn (List.range' i n 1) s (scanStep cb targetOffs) =
      scanLoop cb targetOffs n i s.1 s.2.1 s.2.2 from this _ 0 init (by omega)
  intro n i s hi
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    simp only [List.range'_succ, List.forIn_cons, scanLoop, Bind.bind, Id.run]
    rw [scanPacked_eq cb targetOffs i (by omega)]
    cases scanPacked cb targetOffs i s <;> first | rfl | exact ih _ _ (by omega)

private def shrinkInfo (cb : CodeBuf) (targetOffs : Array UInt32) : Array Bool × Checkpoints :=
  let nFix := cb.fixupCount
  let s := scanFixups cb targetOffs (Array.replicate nFix false, Array.emptyWithCapacity (nFix / 2 + 1), 0)
  (s.1, s.2.1)

/-- Share the slice boundaries and opcode selection between the reference
    pass and the packed loop. Only the displacement arithmetic differs. -/
@[macro_inline] private def streamAt (cb : CodeBuf) (short : Bool) (pos : Nat) (kind : UInt8)
    (rel8 : Nat → UInt8) (rel32 : Nat → UInt32) (s : ByteArray × Nat) :
    Id (ForInStep (ByteArray × Nat)) :=
  if short then
    if kind == fixupKindJmpRelax then
      let out := appendByteSlice s.1 cb.bytes s.2 (pos - 1)
      .yield (CodeBuf.pushPair out 0xEB (rel8 out.size), pos + 4)
    else
      let out := appendByteSlice s.1 cb.bytes s.2 (pos - 2)
      let ccByte := cb.bytes.get! (pos - 1) - 0x10
      .yield (CodeBuf.pushPair out ccByte (rel8 out.size), pos + 4)
  else
    let out := appendByteSlice s.1 cb.bytes s.2 pos
    .yield (CodeBuf.pushWord out (rel32 out.size), pos + 4)

@[inline] private def streamStep (cb : CodeBuf) (flags : Array Bool) (targets : Array UInt32)
    (base : Int) (i : Nat) (s : ByteArray × Nat) :=
  let (pos, id, kind) := cb.fixupAt i
  let dst : Int := if id.toNat < targets.size then (targets[id.toNat]!.toNat : Int) else 0
  streamAt cb flags[i]! pos.toNat kind
    (fun n => (Int8.ofInt (dst - ((n + 2 : Nat) : Int))).toUInt8)
    (fun n => (if kind == fixupKindPcTableEntry then Int32.ofInt (dst - base)
      else Int32.ofInt (dst - ((n + 4 : Nat) : Int))).toUInt32) s

/-- Displacements are emitted modulo their field width. Keep the target
    and the table base in machine words throughout the streaming pass. -/
@[inline] private def streamPacked (cb : CodeBuf) (flags : Array Bool) (targets : Array UInt32)
    (base : UInt32) (i : Nat) (s : ByteArray × Nat) :=
  let (pos, id, kind) := cb.fixupData.read i
  let dst := if id.toNat < targets.size then targets[id.toNat]! else (0 : UInt32)
  streamAt cb flags[i]! pos.toNat kind
    (fun n => (dst - (n.toUInt32 + 2)).toUInt8)
    (fun n => if kind == fixupKindPcTableEntry then dst - base else dst - (n.toUInt32 + 4)) s

private theorem rel8_eq (t : UInt32) (n : Nat) :
    (Int8.ofInt ((t.toNat : Int) - ((n + 2 : Nat) : Int))).toUInt8 =
      (t - (n.toUInt32 + 2)).toUInt8 := by
  rw [Int8.ofInt_sub, Int8.toUInt8_sub, Int8.ofInt_eq_ofNat, Int8.ofInt_eq_ofNat,
      Int8.toUInt8_ofNat', Int8.toUInt8_ofNat', UInt8.ofNat_add, UInt32.toUInt8_sub,
      UInt32.toUInt8_add]
  simp [Nat.toUInt32]

private theorem rel32_eq (t : UInt32) (n : Nat) :
    (Int32.ofInt ((t.toNat : Int) - ((n + 4 : Nat) : Int))).toUInt32 =
      t - (n.toUInt32 + 4) := by
  rw [Int32.ofInt_sub, Int32.toUInt32_sub, Int32.ofInt_eq_ofNat, Int32.ofInt_eq_ofNat,
      Int32.toUInt32_ofNat', Int32.toUInt32_ofNat', UInt32.ofNat_toNat, UInt32.ofNat_add]
  rfl

private theorem streamPacked_eq (cb : CodeBuf) (flags : Array Bool) (targets : Array UInt32)
    (base : Int) (i : Nat) (hi : i < cb.fixupCount) (s : ByteArray × Nat) :
    streamStep cb flags targets base i s =
    streamPacked cb flags targets (Int32.ofInt base).toUInt32 i s := by
  unfold streamStep streamPacked
  rw [fixup_eq cb i hi]
  obtain ⟨pos, id, kind⟩ := cb.fixupData.read i
  dsimp only
  have cast : (if id.toNat < targets.size then (targets[id.toNat]!.toNat : Int) else 0) =
      (((if id.toNat < targets.size then targets[id.toNat]! else (0 : UInt32)).toNat) : Int) := by
    split <;> rfl
  rw [cast]
  generalize (if id.toNat < targets.size then targets[id.toNat]! else (0 : UInt32)) = t
  congr 1
  · funext n; exact rel8_eq t n
  · funext n
    split
    · rw [Int32.ofInt_sub, Int32.toUInt32_sub, Int32.ofInt_eq_ofNat,
          Int32.toUInt32_ofNat', UInt32.ofNat_toNat]
    · rw [rel32_eq]

private def streamFixups (cb : CodeBuf) (shrinkFlags : Array Bool) (newTargets : Array UInt32) (newPcTableOff : Int)
    (init : ByteArray × Nat) :=
  forIn [:cb.fixupCount] init (streamStep cb shrinkFlags newTargets newPcTableOff)

private def streamLoop (cb : CodeBuf) (shrinkFlags : Array Bool) (newTargets : Array UInt32) (newPcTableOff : UInt32) :
    Nat → Nat → ByteArray → Nat → ByteArray × Nat
  | 0, _, out, cursor => (out, cursor)
  | k + 1, i, out, cursor =>
    match streamPacked cb shrinkFlags newTargets newPcTableOff i (out, cursor) with
    | .done s => s
    | .yield s => streamLoop cb shrinkFlags newTargets newPcTableOff k (i + 1) s.1 s.2

@[inline] private def streamFast (cb : CodeBuf) (shrinkFlags : Array Bool) (newTargets : Array UInt32) (newPcTableOff : Int)
    (init : ByteArray × Nat) :=
  streamLoop cb shrinkFlags newTargets (Int32.ofInt newPcTableOff).toUInt32 cb.fixupCount 0 init.1 init.2

@[csimp] private theorem streamFixups_eq : streamFixups = streamFast := by
  funext cb shrinkFlags newTargets newPcTableOff init
  unfold streamFixups streamFast
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.add_one_sub_one, Nat.sub_zero, Nat.div_one]
  suffices ∀ n i s, i + n ≤ cb.fixupCount →
      forIn (List.range' i n 1) s (streamStep cb shrinkFlags newTargets newPcTableOff) =
      streamLoop cb shrinkFlags newTargets (Int32.ofInt newPcTableOff).toUInt32 n i s.1 s.2
      from this _ 0 init (by omega)
  intro n i s hi
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
    simp only [List.range'_succ, List.forIn_cons, streamLoop, Bind.bind, Id.run]
    rw [streamPacked_eq cb shrinkFlags newTargets newPcTableOff i (by omega)]
    cases streamPacked cb shrinkFlags newTargets (Int32.ofInt newPcTableOff).toUInt32 i s <;>
      first | rfl | exact ih _ _ (by omega)

#trjitt_verify_axioms scanFixups_eq
#trjitt_verify_axioms streamFixups_eq

/-- Stream the relaxed code once. Keep the remapped targets for artifact callers.
    Byte-only callers drop both tables without materializing a PC map. -/
private def relaxX64 (cb : CodeBuf) (targetOffs : Array UInt32) (pcTableTargetId : UInt32) :
    ByteArray × Array UInt32 × Checkpoints :=
  let (shrinkFlags, checkpoints) := shrinkInfo cb targetOffs
  if checkpoints.isEmpty then
    (applyX64Rel32FixupsFast cb targetOffs pcTableTargetId, targetOffs, checkpoints)
  else
    let newTargets := remapTargets checkpoints targetOffs
    let newPcTableOff : Int :=
      if pcTableTargetId.toNat < newTargets.size then (newTargets[pcTableTargetId.toNat]!.toNat : Int) else 0
    let totalSaved := checkpoints[checkpoints.size - 1]!.2.toNat
    let result := streamFixups cb shrinkFlags newTargets newPcTableOff (ByteArray.emptyWithCapacity (cb.bytes.size - totalSaved), 0)
    let finalBytes := appendByteSlice result.1 cb.bytes result.2 cb.bytes.size
    (finalBytes, newTargets, checkpoints)

/-! ### The same pass on flat tables

A checkpoint is eight bytes of one slab instead of a pair object, and a shrink flag one byte. The
target table is remapped in one walk that starts each lookup at the first checkpoint of the target's
own 64-byte line, so no lookup needs the binary search. `relaxSlab_eq` ties the slabs to the arrays. -/

@[inline] private def ckEnd (ck : ByteArray) (j : Nat) : UInt32 := FastByteSlab.baReadU32LE ck (8 * j)
@[inline] private def ckSaved (ck : ByteArray) (j : Nat) : UInt32 := FastByteSlab.baReadU32LE ck (8 * j + 4)
@[inline] private def ckPush (ck : ByteArray) (e s : UInt32) : ByteArray := CodeBuf.pushWord (CodeBuf.pushWord ck e) s

private def absCk (ck : ByteArray) : Checkpoints := Array.ofFn (n := ck.size / 8) fun j => (ckEnd ck j.val, ckSaved ck j.val)

private theorem absCk_size (ck : ByteArray) : (absCk ck).size = ck.size / 8 := by simp [absCk]

private theorem absCk_get (ck : ByteArray) (h8 : ck.size % 8 = 0) (j : Nat) :
    (absCk ck)[j]! = (ckEnd ck j, ckSaved ck j) := by
  by_cases h : j < ck.size / 8
  · rw [getElem!_pos _ _ (by simpa [absCk] using h)]
    simp [absCk]
  · rw [getElem!_neg _ _ (by simpa [absCk] using h)]
    unfold ckEnd ckSaved FastByteSlab.baReadU32LE
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

private theorem readWord_of_sliceAt {buf : ByteArray} {pos : Nat} {w : UInt32}
    (hs : CodeBuf.SliceAt buf pos (CodeBuf.u32LEBytes w)) : FastByteSlab.baReadU32LE buf pos = w := by
  have h : pos + 4 ≤ buf.size := hs.1
  unfold FastByteSlab.baReadU32LE
  rw [ite_eq_left h]
  exact CodeBuf.readU32LE_of_sliceAt hs

private theorem readWord_prefix {a b : ByteArray} (h : CodeBuf.IsPrefix a b) (pos : Nat) (hp : pos + 4 ≤ a.size) :
    FastByteSlab.baReadU32LE b pos = FastByteSlab.baReadU32LE a pos := by
  unfold FastByteSlab.baReadU32LE
  rw [ite_eq_left hp, ite_eq_left (Nat.le_trans hp h.1), h.2 _ (by omega), h.2 _ (by omega), h.2 _ (by omega), h.2 _ (by omega)]

private theorem pushWord_size (b : ByteArray) (v : UInt32) : (CodeBuf.pushWord b v).size = b.size + 4 := by
  simp [CodeBuf.pushWord]

private theorem absCk_push (ck : ByteArray) (h8 : ck.size % 8 = 0) (e s : UInt32) :
    absCk (ckPush ck e s) = (absCk ck).push (e, s) := by
  have p1 : CodeBuf.IsPrefix ck (CodeBuf.pushWord ck e) := CodeBuf.isPrefix_pushBytes _ (CodeBuf.u32LEBytes e)
  have p2 : CodeBuf.IsPrefix (CodeBuf.pushWord ck e) (ckPush ck e s) := CodeBuf.isPrefix_pushBytes _ (CodeBuf.u32LEBytes s)
  have sz : (ckPush ck e s).size = ck.size + 8 := by simp only [ckPush, pushWord_size]
  apply Array.ext
  · simp only [absCk, Array.size_ofFn, Array.size_push, sz]; omega
  · intro i hi hj
    simp only [absCk, Array.size_ofFn, sz] at hi
    simp only [absCk, Array.getElem_ofFn]
    by_cases h : i < ck.size / 8
    · rw [Array.getElem_push_lt (by simpa [absCk] using h)]
      simp only [Array.getElem_ofFn, ckEnd, ckSaved]
      rw [readWord_prefix (p1.trans p2) _ (by omega), readWord_prefix (p1.trans p2) _ (by omega)]
    · have he : i = ck.size / 8 := by omega
      subst he
      rw [Array.getElem_push, dite_eq_right (by simp)]
      have h1 : CodeBuf.SliceAt (ckPush ck e s) ck.size (CodeBuf.u32LEBytes e) :=
        CodeBuf.sliceAt_mono p2 (CodeBuf.sliceAt_pushBytes ck (CodeBuf.u32LEBytes e))
      have h2 : CodeBuf.SliceAt (ckPush ck e s) (CodeBuf.pushWord ck e).size (CodeBuf.u32LEBytes s) :=
        CodeBuf.sliceAt_pushBytes _ (CodeBuf.u32LEBytes s)
      rw [pushWord_size] at h2
      unfold ckEnd ckSaved
      rw [show 8 * (ck.size / 8) = ck.size by omega, readWord_of_sliceAt h1, readWord_of_sliceAt h2]

/-- `at_` is nine times the index of the entry. -/
private def scanSlab (fx : ByteArray) (offs : Array UInt32) :
    Nat → Nat → ByteArray → ByteArray → UInt32 → ByteArray × ByteArray
  | 0, _, flags, ck, _ => (flags, ck)
  | k + 1, at_, flags, ck, saved =>
    let kind := fx.get! (at_ + 8)
    if kind == fixupKindJmpRelax || kind == fixupKindJccRelax then
      let pos := FastByteSlab.baReadU32LE fx at_
      let id := FastByteSlab.baReadU32LE fx (at_ + 4)
      let dst := if id.toNat < offs.size then offs[id.toNat]! else 0
      if dst.toUInt64 + 124 ≥ pos.toUInt64 && dst.toUInt64 ≤ pos.toUInt64 + 131 then
        let saved := saved + if kind == fixupKindJmpRelax then 3 else 4
        scanSlab fx offs k (at_ + 9) (flags.push 1) (ckPush ck (pos + 4) saved) saved
      else scanSlab fx offs k (at_ + 9) (flags.push 0) ck saved
    else scanSlab fx offs k (at_ + 9) (flags.push 0) ck saved

/-- The flags so far agree, and the array still has its initial value behind them. -/
private def FlagsAt (n : Nat) (fs : Array Bool) (fb : ByteArray) : Prop :=
  fs.size = n ∧ fb.size ≤ n ∧ ∀ j, fs[j]! = (decide (j < fb.size) && fb.get! j != 0)

private theorem get!_push (b : ByteArray) (x : UInt8) (j : Nat) :
    (b.push x).get! j = if j < b.size then b.get! j else if j = b.size then x else 0 := by
  split
  · rename_i h; exact CodeBuf.byteArray_get!_push_lt b x h
  · split
    · rename_i h; subst h; exact CodeBuf.byteArray_get!_push_self b x
    · change (b.data.push x)[j]! = 0
      rw [getElem!_neg _ _ (by rw [Array.size_push]; change ¬ j < b.size + 1; omega)]
      rfl

private theorem FlagsAt.zero {n : Nat} {fs : Array Bool} {fb : ByteArray} (h : FlagsAt n fs fb) (room : fb.size < n) :
    FlagsAt n fs (fb.push 0) := by
  refine ⟨h.1, by rw [ByteArray.size_push]; omega, fun j => ?_⟩
  rw [h.2.2 j, get!_push, ByteArray.size_push]
  by_cases h1 : j < fb.size
  · simp [h1, show j < fb.size + 1 by omega]
  · by_cases h2 : j = fb.size <;> simp [h1, h2]

private theorem FlagsAt.one {n : Nat} {fs : Array Bool} {fb : ByteArray} (h : FlagsAt n fs fb) (room : fb.size < n) :
    FlagsAt n (fs.set! fb.size true) (fb.push 1) := by
  refine ⟨by simp [h.1], by rw [ByteArray.size_push]; omega, fun j => ?_⟩
  rw [get!_push, ByteArray.size_push]
  have old := h.2.2 j
  by_cases h2 : j = fb.size
  · subst h2
    simp [Array.getElem!_eq_getD, Array.getD, h.1, room]
  · have same : (fs.set! fb.size true)[j]! = fs[j]! := by
      simp only [Array.getElem!_eq_getD, Array.getD, Array.set!, Array.setIfInBounds]
      split <;> simp [Array.getElem_set, Ne.symm h2]
    rw [same, old]
    by_cases h1 : j < fb.size
    · simp [h1, show j < fb.size + 1 by omega]
    · simp [h1, h2, show ¬ j < fb.size + 1 by omega]

private theorem scanSlab_spec (cb : CodeBuf) (offs : Array UInt32) (n : Nat) :
    ∀ (k i : Nat) (fs : Array Bool) (fb ck : ByteArray) (saved : Nat),
      i + k = n → fb.size = i → FlagsAt n fs fb → ck.size % 8 = 0 →
      let r := scanSlab cb.fixupData.data offs k (i * 9) fb ck saved.toUInt32
      let s := scanLoop cb offs k i fs (absCk ck) saved
      FlagsAt n s.1 r.1 ∧ r.1.size = n ∧ s.2.1 = absCk r.2 ∧ r.2.size % 8 = 0
  | 0, i, fs, fb, ck, saved, hn, hi, hf, h8 => ⟨hf, by simp only [scanSlab]; omega, rfl, h8⟩
  | k + 1, i, fs, fb, ck, saved, hn, hi, hf, h8 => by
    have room : fb.size < n := by omega
    have adv : i * 9 + 9 = (i + 1) * 9 := by omega
    have zero := scanSlab_spec cb offs n k (i + 1) fs (fb.push 0) ck saved (by omega) (by rw [ByteArray.size_push, hi])
      (hf.zero room) h8
    dsimp only
    rw [scanSlab, scanLoop]
    unfold scanPacked FixupSlab.read
    dsimp only
    rw [adv]
    generalize FastByteSlab.baReadU32LE cb.fixupData.data (i * 9) = pos
    generalize (if (FastByteSlab.baReadU32LE cb.fixupData.data (i * 9 + 4)).toNat < offs.size then
      offs[(FastByteSlab.baReadU32LE cb.fixupData.data (i * 9 + 4)).toNat]! else 0) = dst
    generalize cb.fixupData.data.get! (i * 9 + 8) = kind
    by_cases hk : (kind == fixupKindJmpRelax || kind == fixupKindJccRelax) = true
    · by_cases hd : (decide (dst.toUInt64 + 124 ≥ pos.toUInt64) && decide (dst.toUInt64 ≤ pos.toUInt64 + 131)) = true
      · have h8' : (ckPush ck (pos + 4) (saved.toUInt32 + if kind == fixupKindJmpRelax then 3 else 4)).size % 8 = 0 := by
          simp only [ckPush, pushWord_size]; omega
        have sum : (saved + if kind == fixupKindJmpRelax then 3 else 4).toUInt32 =
            saved.toUInt32 + if kind == fixupKindJmpRelax then 3 else 4 := by
          split <;> exact UInt32.ofNat_add _ _
        have one := scanSlab_spec cb offs n k (i + 1) (fs.set! i true) (fb.push 1) _
          (saved + if kind == fixupKindJmpRelax then 3 else 4) (by omega)
          (by rw [ByteArray.size_push, hi]) (hi ▸ hf.one room) h8'
        rw [absCk_push ck h8] at one
        simp only [hk, hd, ↓reduceIte, sum] at one ⊢
        exact one
      · simp only [hk, hd, ↓reduceIte, Bool.false_eq_true]
        exact zero
    · simp only [hk, ↓reduceIte, Bool.false_eq_true]
      exact zero

/-! #### Remapping -/

/-- The binary search on the slab itself: falling back must not build the array. -/
private def searchSlab (ck : ByteArray) (off : UInt32) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo ≥ hi then lo
    else
      let mid := (lo + hi) / 2
      if ckEnd ck mid ≤ off then searchSlab ck off fuel (mid + 1) hi else searchSlab ck off fuel lo mid

private theorem searchSlab_eq (ck : ByteArray) (h8 : ck.size % 8 = 0) (off : UInt32) : ∀ (fuel lo hi : Nat), hi - lo ≤ fuel →
    searchSlab ck off fuel lo hi = remapShrunkOffset.bsearch (absCk ck) off.toNat lo hi
  | 0, lo, hi, h => by rw [searchSlab, remapShrunkOffset.bsearch_step, ite_eq_left (by omega)]
  | fuel + 1, lo, hi, h => by
    rw [searchSlab, remapShrunkOffset.bsearch_step]
    split
    · rfl
    · dsimp only
      rw [absCk_get ck h8]
      simp only [UInt32.le_iff_toNat_le]
      split
      · exact searchSlab_eq ck h8 off fuel _ _ (by omega)
      · exact searchSlab_eq ck h8 off fuel _ _ (by omega)

private def locateSlab (ck : ByteArray) (n : Nat) (off : UInt32) : Nat → Nat → Nat
  | 0, _ => searchSlab ck off n 0 n
  | k + 1, i =>
    if i < n then
      if off < ckEnd ck i then
        if i == 0 || ckEnd ck (i - 1) ≤ off then i
        else searchSlab ck off n 0 n
      else locateSlab ck n off k (i + 1)
    else if i == n && (i == 0 || ckEnd ck (i - 1) ≤ off) then i
    else searchSlab ck off n 0 n

private theorem locateSlab_eq (ck : ByteArray) (h8 : ck.size % 8 = 0) (off : UInt32) :
    ∀ k i, locateSlab ck (ck.size / 8) off k i = locate (absCk ck) off.toNat k i := by
  have full := searchSlab_eq ck h8 off (ck.size / 8) 0 (ck.size / 8) (by omega)
  intro k
  induction k with
  | zero => intro i; rw [locateSlab, locate, absCk_size, full]
  | succ k ih =>
    intro i
    rw [locateSlab, locate, absCk_size, absCk_get ck h8, absCk_get ck h8, full]
    simp only [UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, ih]

/-- For each 64-byte line the number of checkpoints that end before it. Only a hint. -/
private def lineHints (ck : ByteArray) (n : Nat) : Nat → UInt32 → Nat → ByteArray → ByteArray
  | 0, _, _, out => out
  | fuel + 1, line, j, out =>
    if j < n && ckEnd ck j < line then lineHints ck n fuel line (j + 1) out
    else lineHints ck n fuel (line + 64) j (CodeBuf.pushWord out j.toUInt32)

/-- Every label behind the last checkpoint, `last`, is behind all `m`. -/
private def remapSlabLoop (ck hints : ByteArray) (m : Nat) (last : UInt32) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, out => out
  | n + 1, i, out =>
    let off := out[i]!
    if off == 0 then remapSlabLoop ck hints m last n (i + 1) out
    else
      let at_ := locateSlab ck m off 16 (if off < last then (FastByteSlab.baReadU32LE hints ((off >>> 6).toNat * 4)).toNat else m)
      if at_ == 0 then remapSlabLoop ck hints m last n (i + 1) out
      else remapSlabLoop ck hints m last n (i + 1) (out.set! i (off - ckSaved ck (at_ - 1)))

private def ascendingSlab (ck : ByteArray) : Nat → Nat → UInt32 → Bool
  | 0, _, _ => true
  | n + 1, i, prev =>
    let cur := ckEnd ck i
    if prev ≤ cur && ckSaved ck i ≤ cur then ascendingSlab ck n (i + 1) cur else false

private theorem ascendingSlab_spec (ck : ByteArray) (h8 : ck.size % 8 = 0) : ∀ (n i : Nat) (prev : UInt32),
    ascendingSlab ck n i prev = true →
      ascendingFrom (absCk ck) n i prev = true ∧ ∀ j, i ≤ j → j < i + n → ckSaved ck j ≤ ckEnd ck j
  | 0, i, prev, _ => ⟨rfl, fun j h1 h2 => by omega⟩
  | n + 1, i, prev, h => by
    rw [ascendingSlab] at h
    dsimp only at h
    split at h
    · rename_i hc
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
      obtain ⟨h1, h2⟩ := ascendingSlab_spec ck h8 n (i + 1) _ h
      refine ⟨?_, fun j hj hk => ?_⟩
      · rw [ascendingFrom, absCk_get ck h8]
        dsimp only
        rw [ite_eq_left hc.1]
        exact h1
      · by_cases he : j = i
        · subst he; exact hc.2
        · exact h2 j (by omega) (by omega)
    · cases h

private theorem set!_same (out : Array UInt32) (i : Nat) (hi : i < out.size) : out.set! i out[i]! = out := by
  rw [getElem!_pos out i hi]
  simp [Array.set!, Array.setIfInBounds, hi]

private theorem remapSlabLoop_eq (ck hints : ByteArray) (last : UInt32) (h8 : ck.size % 8 = 0) (asc : Ascending (absCk ck))
    (small : ∀ j, j < ck.size / 8 → ckSaved ck j ≤ ckEnd ck j) :
    ∀ (n i hint : Nat) (out : Array UInt32), i + n = out.size →
      remapSlabLoop ck hints (ck.size / 8) last n i out = remapLoop (absCk ck) n i hint out
  | 0, i, hint, out, _ => rfl
  | n + 1, i, hint, out, hn => by
    rw [remapSlabLoop, remapLoop]
    dsimp only
    split
    · exact remapSlabLoop_eq ck hints last h8 asc small n (i + 1) hint out (by omega)
    · rw [locateSlab_eq ck h8, locate_eq asc, locate_eq asc]
      have split_at := bsearch_splits asc out[i]!.toNat (absCk ck).size 0 (absCk ck).size (by omega) (by omega) (Nat.le_refl _)
        (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun j hj hs => absurd hs (by omega))
      generalize remapShrunkOffset.bsearch (absCk ck) out[i]!.toNat 0 (absCk ck).size = a at *
      split
      · rename_i ha
        rw [set!_same out i (by omega)]
        exact remapSlabLoop_eq ck hints last h8 asc small n (i + 1) a out (by omega)
      · rename_i ha
        have ha : 0 < a := by
          rcases Nat.eq_zero_or_pos a with h | h
          · subst h; exact absurd rfl ha
          · exact h
        have hs := split_at.1
        rw [absCk_size] at hs
        have le := split_at.2.1 (a - 1) (by omega)
        have sm := UInt32.le_iff_toNat_le.mp (small (a - 1) (by omega))
        rw [absCk_get ck h8] at le ⊢
        dsimp only at le ⊢
        have val : out[i]! - ckSaved ck (a - 1) = (out[i]!.toNat - (ckSaved ck (a - 1)).toNat).toUInt32 := by
          apply UInt32.toNat_inj.mp
          have := out[i]!.toNat_lt
          rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (Nat.le_trans sm le))]
          simp only [Nat.toUInt32, UInt32.toNat_ofNat']
          omega
        rw [val]
        exact remapSlabLoop_eq ck hints last h8 asc small n (i + 1) a _ (by simp; omega)

private def remapSlab (ck : ByteArray) (offs : Array UInt32) : Array UInt32 :=
  let m := ck.size / 8
  if m == 0 then offs
  else if ascendingSlab ck m 0 0 then
    let last := ckEnd ck (m - 1)
    let lines := last.toNat / 64 + 2
    let hints := lineHints ck m (m + lines) 0 0 (ByteArray.emptyWithCapacity (4 * (m + lines)))
    remapSlabLoop ck hints m last offs.size 0 offs
  else remapTargets (absCk ck) offs

private theorem remapSlab_eq (ck : ByteArray) (h8 : ck.size % 8 = 0) (offs : Array UInt32) :
    remapSlab ck offs = remapTargets (absCk ck) offs := by
  unfold remapSlab
  dsimp only
  have empty : (absCk ck).isEmpty = (ck.size / 8 == 0) := by
    rw [Array.isEmpty, absCk_size]; rfl
  split
  · rename_i h
    rw [remapTargets_eq_fast, remapTargetsFast, ite_eq_left (by rw [empty]; exact h)]
  · rename_i h
    split
    · rename_i ha
      obtain ⟨h1, h2⟩ := ascendingSlab_spec ck h8 _ _ _ ha
      have asc := ascendingFrom_spec (absCk ck) (ck.size / 8) 0 0 (by rw [absCk_size]; omega)
        (fun j hj => absurd hj (Nat.not_lt_zero _))
        (fun a b _ hb => absurd hb (Nat.not_lt_zero _)) h1
      rw [remapTargets_eq_fast, remapTargetsFast, ite_eq_right (by rw [empty]; exact h), absCk_size, ite_eq_left h1]
      exact remapSlabLoop_eq ck _ _ h8 asc (fun j hj => h2 j (by omega) (by omega)) _ _ 0 _ (by omega)
    · rfl

/-! #### Streaming -/

private def streamSlab (fx src flags : ByteArray) (targets : Array UInt32) (base : UInt32) :
    Nat → Nat → Nat → ByteArray → Nat → ByteArray × Nat
  | 0, _, _, out, cursor => (out, cursor)
  | k + 1, i, at_, out, cursor =>
    let pos := (FastByteSlab.baReadU32LE fx at_).toNat
    let id := (FastByteSlab.baReadU32LE fx (at_ + 4)).toNat
    let kind := fx.get! (at_ + 8)
    let dst := if id < targets.size then targets[id]! else (0 : UInt32)
    if flags.get! i != 0 then
      if kind == fixupKindJmpRelax then
        let out := appendByteSlice out src cursor (pos - 1)
        streamSlab fx src flags targets base k (i + 1) (at_ + 9) (CodeBuf.pushPair out 0xEB (dst - (out.size.toUInt32 + 2)).toUInt8) (pos + 4)
      else
        let out := appendByteSlice out src cursor (pos - 2)
        let ccByte := src.get! (pos - 1) - 0x10
        streamSlab fx src flags targets base k (i + 1) (at_ + 9) (CodeBuf.pushPair out ccByte (dst - (out.size.toUInt32 + 2)).toUInt8) (pos + 4)
    else
      let out := appendByteSlice out src cursor pos
      let word := if kind == fixupKindPcTableEntry then dst - base else dst - (out.size.toUInt32 + 4)
      streamSlab fx src flags targets base k (i + 1) (at_ + 9) (CodeBuf.pushWord out word) (pos + 4)

private theorem streamSlab_eq (cb : CodeBuf) (n : Nat) (fs : Array Bool) (fb : ByteArray) (hf : FlagsAt n fs fb) (hb : fb.size = n)
    (targets : Array UInt32) (base : UInt32) :
    ∀ (k i : Nat) (out : ByteArray) (cursor : Nat), i + k = n →
      streamSlab cb.fixupData.data cb.bytes fb targets base k i (i * 9) out cursor = streamLoop cb fs targets base k i out cursor
  | 0, _, _, _, _ => rfl
  | k + 1, i, out, cursor, hn => by
    have flag : fs[i]! = (fb.get! i != 0) := by
      rw [hf.2.2 i]; simp [show i < fb.size by omega]
    rw [streamSlab, streamLoop]
    unfold streamPacked FixupSlab.read streamAt
    rw [flag, show i * 9 + 9 = (i + 1) * 9 by omega]
    dsimp only
    split
    · split
      · exact streamSlab_eq cb n fs fb hf hb targets base k (i + 1) _ _ (by omega)
      · exact streamSlab_eq cb n fs fb hf hb targets base k (i + 1) _ _ (by omega)
    · exact streamSlab_eq cb n fs fb hf hb targets base k (i + 1) _ _ (by omega)

private def relaxSlab (cb : CodeBuf) (targetOffs : Array UInt32) (pcTableTargetId : UInt32) :
    ByteArray × Array UInt32 × ByteArray :=
  let n := cb.fixupData.size
  let (flags, ck) := scanSlab cb.fixupData.data targetOffs n 0 (ByteArray.emptyWithCapacity n) (ByteArray.emptyWithCapacity (4 * n)) 0
  if ck.size / 8 == 0 then
    (applyX64Rel32FixupsFast cb targetOffs pcTableTargetId, targetOffs, ck)
  else
    let targets := remapSlab ck targetOffs
    let base := if pcTableTargetId.toNat < targets.size then targets[pcTableTargetId.toNat]! else 0
    let (out, cursor) := streamSlab cb.fixupData.data cb.bytes flags targets base n 0 0
      (ByteArray.emptyWithCapacity (cb.bytes.size - (ckSaved ck (ck.size / 8 - 1)).toNat)) 0
    (appendByteSlice out cb.bytes cursor cb.bytes.size, targets, ck)

private theorem relaxSlab_eq (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) :
    let r := relaxSlab cb offs tid
    relaxX64 cb offs tid = (r.1, r.2.1, absCk r.2.2) ∧ r.2.2.size % 8 = 0 := by
  have start : FlagsAt cb.fixupData.size (Array.replicate cb.fixupData.size false) (ByteArray.emptyWithCapacity cb.fixupData.size) := by
    refine ⟨by simp, Nat.zero_le _, fun j => ?_⟩
    have : (ByteArray.emptyWithCapacity cb.fixupData.size).size = 0 := rfl
    rw [this]
    by_cases h : j < cb.fixupData.size <;> simp [Array.getElem!_eq_getD, Array.getD, h]
  have none : absCk (ByteArray.emptyWithCapacity (4 * cb.fixupData.size)) = Array.emptyWithCapacity (cb.fixupData.size / 2 + 1) := by
    have h : (absCk (ByteArray.emptyWithCapacity (4 * cb.fixupData.size))).size = 0 := by
      rw [absCk_size, show (ByteArray.emptyWithCapacity (4 * cb.fixupData.size)).size = 0 from rfl]
    rw [Array.eq_empty_of_size_eq_zero h]; rfl
  have scan := scanSlab_spec cb offs cb.fixupData.size cb.fixupData.size 0 _ _ (ByteArray.emptyWithCapacity (4 * cb.fixupData.size)) 0
    (by omega) rfl start rfl
  rw [none, Nat.zero_mul] at scan
  unfold relaxSlab relaxX64 shrinkInfo
  rw [scanFixups_eq]
  unfold scanFast
  rw [show cb.fixupCount = cb.fixupData.size from congrFun CodeBuf.fixupCount_eq cb]
  dsimp only at scan ⊢
  rw [show (0 : Nat).toUInt32 = 0 from rfl] at scan
  generalize scanSlab cb.fixupData.data offs cb.fixupData.size 0 (ByteArray.emptyWithCapacity cb.fixupData.size)
    (ByteArray.emptyWithCapacity (4 * cb.fixupData.size)) 0 = r at *
  generalize scanLoop cb offs cb.fixupData.size 0 (Array.replicate cb.fixupData.size false)
    (Array.emptyWithCapacity (cb.fixupData.size / 2 + 1)) 0 = s at *
  obtain ⟨flags, ck⟩ := r
  obtain ⟨fs, cks, sv⟩ := s
  dsimp only at scan ⊢
  obtain ⟨hf, hb, hck, h8⟩ := scan
  subst hck
  have empty : (absCk ck).isEmpty = (ck.size / 8 == 0) := by
    rw [Array.isEmpty, absCk_size]; rfl
  rw [empty]
  split
  · exact ⟨rfl, h8⟩
  · refine ⟨?_, h8⟩
    dsimp only
    rw [remapSlab_eq ck h8, streamFixups_eq]
    unfold streamFast
    rw [show cb.fixupCount = cb.fixupData.size from congrFun CodeBuf.fixupCount_eq cb]
    generalize remapTargets (absCk ck) offs = targets
    have base : (Int32.ofInt (if tid.toNat < targets.size then (targets[tid.toNat]!.toNat : Int) else 0)).toUInt32 =
        if tid.toNat < targets.size then targets[tid.toNat]! else 0 := by
      split
      · rw [Int32.ofInt_eq_ofNat, Int32.toUInt32_ofNat', UInt32.ofNat_toNat]
      · rfl
    have st := streamSlab_eq cb _ fs flags hf hb targets (if tid.toNat < targets.size then targets[tid.toNat]! else 0)
      cb.fixupData.size 0 (ByteArray.emptyWithCapacity (cb.bytes.size - (ckSaved ck (ck.size / 8 - 1)).toNat)) 0 (by omega)
    rw [Nat.zero_mul] at st
    rw [base, absCk_size, absCk_get ck h8, st]

#trjitt_verify_axioms relaxSlab_eq

/-- Standalone callers may supply an arbitrary PC map unrelated to the target table. -/
def finalizeX64CodeBufFast (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) :
    ByteArray × Array UInt32 :=
  let (code, _, ck) := relaxSlab cb offs tid
  (code, remapSlab ck cb.pcOffs)

private theorem finalizeFast_eq (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) :
    finalizeX64CodeBufFast cb offs tid = ((relaxX64 cb offs tid).1,
      if (relaxX64 cb offs tid).2.2.isEmpty then cb.pcOffs else remapTargets (relaxX64 cb offs tid).2.2 cb.pcOffs) := by
  obtain ⟨h1, h2⟩ := relaxSlab_eq cb offs tid
  rw [h1]
  unfold finalizeX64CodeBufFast
  dsimp only
  rw [remapSlab_eq _ h2]
  congr 1
  split
  · rename_i h
    rw [remapTargets_eq_fast, remapTargetsFast, ite_eq_left h]
  · rfl

@[csimp] theorem finalizeX64CodeBuf_eq_fast :
    @X64Emit.finalizeX64CodeBuf = @finalizeX64CodeBufFast := by
  funext cb offs tid
  rw [finalizeFast_eq]
  unfold X64Emit.finalizeX64CodeBuf relaxX64 remapTargets
  simp only [applyX64Rel32Fixups_eq_fast, remapTarget_eq]
  by_cases h : (shrinkInfo cb offs).2.isEmpty = true
  all_goals
    dsimp only [shrinkInfo, scanFixups, scanStep, Id.run, Bind.bind, Pure.pure] at h ⊢
    simp only [h, ↓reduceIte, Bool.false_eq_true] <;> rfl

/-- For generated buffers the PC map is the slot prefix of the targets. -/
def compileX64Fast (ir : PackedIrProg) (plan : MachPlan) : CompiledArtifact :=
  let (cb, offs) := compileX64Body ir plan
  let (code, targets, _) := relaxSlab cb offs (mkFixedTargets ir.numSlots).pcTable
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
  rw [finalizeFast_eq, same]
  unfold relaxX64 remapTargets
  dsimp only
  generalize shrinkInfo cb offs = info
  obtain ⟨flags, ck⟩ := info
  by_cases h : ck.isEmpty = true <;> simp only [h, ↓reduceIte, Bool.false_eq_true, remap_prefix]

@[csimp] theorem compileX64_eq_fast : @X64Emit.compileX64 = @compileX64Fast := by
  funext ir plan
  unfold X64Emit.compileX64 compileX64CodeBuf compileX64Fast
  rw [finalizeX64CodeBuf_eq_fast]
  simp only [relax_prefix, (relaxSlab_eq _ _ _).1]

/-! ### Bytes without a label table

The directory covers 64-byte lines of the original code. Validation and
directory construction share a forward walk. A constant line needs just
one load to translate any number of destinations. -/

@[inline] private def prior (ck : ByteArray) (i : Nat) : UInt32 :=
  if i == 0 then 0 else ckSaved ck (i - 1)

private theorem at_split (ck : ByteArray) (m i : Nat) (off : UInt32)
    (hi : i < m) (lo : i = 0 ∨ ckEnd ck (i - 1) ≤ off) (up : off < ckEnd ck i) :
    locateSlab ck m off 16 i = i := by
  rw [locateSlab, ite_eq_left hi, ite_eq_left up, ite_eq_left (by simpa using lo)]

@[inline] private def lineWord (d : ByteArray) (off : UInt32) : UInt32 :=
  FastByteSlab.baReadU32LE d ((off >>> 6).toNat * 4)

private theorem lineWord_push (d : ByteArray) (w off : UInt32) (line : Nat)
    (len : d.size = line * 4) (h : off.toNat < (line + 1) * 64) :
    lineWord (CodeBuf.pushWord d w) off =
      if off.toNat < line * 64 then lineWord d off else w := by
  have sh : (off >>> 6).toNat = off.toNat / 64 := by
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  unfold lineWord
  rw [sh]
  split
  · exact readWord_prefix (CodeBuf.isPrefix_pushBytes d (CodeBuf.u32LEBytes w)) _ (by omega)
  · rw [show off.toNat / 64 * 4 = d.size by omega]
    exact readWord_of_sliceAt (CodeBuf.sliceAt_pushBytes d (CodeBuf.u32LEBytes w))

/-- Low 24 bits hold savings at the line start, bits 24–29 a nonzero
    transition position, bit 30 distinguishes a four-byte saving from three.
    Bit 31 selects a checked hint instead, including on overflow. -/
@[inline] private def credit (ck : ByteArray) (m : Nat) (off w : UInt32) : UInt32 :=
  if w < 0x1000000 then w
  else if w < 0x80000000 then
    let s := w % 0x1000000
    if w / 0x1000000 % 64 ≤ off % 64 then s + (if w < 0x40000000 then 3 else 4) else s
  else prior ck (locateSlab ck m off 16 (w - 0x80000000).toNat)

@[inline] private def indirect (i : Nat) : UInt32 :=
  0x80000000 + i.toUInt32 % 0x80000000

@[inline] private def entryWord (ck : ByteArray) (m i line : Nat) (e s : UInt32) : UInt32 :=
  if s < 0x1000000 then
    if (line + 1) * 64 ≤ e.toNat then s
    else if i + 1 < m ∧ (line + 1) * 64 ≤ (ckEnd ck (i + 1)).toNat then
      let t := ckSaved ck i
      if t == s + 3 then s + e % 64 * 0x1000000
      else if t == s + 4 then s + (e % 64 + 64) * 0x1000000
      else indirect i
    else indirect i
  else indirect i

private def Covers (ck : ByteArray) (m : Nat) (off w : UInt32) : Prop :=
  ∃ hint, credit ck m off w = prior ck (locateSlab ck m off 16 hint)

private theorem covers_indirect (ck : ByteArray) (m i : Nat) (off : UInt32) :
    Covers ck m off (indirect i) := by
  have ht : 0x80000000 ≤ indirect i := by
    rw [indirect, UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt32.toNat_mod]
    change 2147483648 ≤ (2147483648 + i.toUInt32.toNat % 2147483648) % 4294967296
    omega
  unfold Covers credit
  have bound : 2147483648 ≤ (indirect i).toNat := UInt32.le_iff_toNat_le.mp ht
  have low : ¬indirect i < 0x1000000 := by
    change ¬(indirect i).toNat < 16777216
    omega
  have high : ¬indirect i < 0x80000000 := by
    change ¬(indirect i).toNat < 2147483648
    omega
  rw [ite_eq_right low, ite_eq_right high]
  exact ⟨(indirect i - 0x80000000).toNat, rfl⟩

private theorem credit_split (ck : ByteArray) (m line : Nat) (off e s : UInt32)
    (hs : s < 0x1000000) (he : line * 64 < e.toNat) (hu : e.toNat < (line + 1) * 64)
    (lo : line * 64 ≤ off.toNat) (hi : off.toNat < (line + 1) * 64) :
    credit ck m off (s + e % 64 * 0x1000000) = (if off < e then s else s + 3) ∧
    credit ck m off (s + (e % 64 + 64) * 0x1000000) = (if off < e then s else s + 4) := by
  have hs' : s.toNat < 16777216 := UInt32.lt_iff_toNat_lt.mp hs
  have ep : e.toNat % 64 = e.toNat - line * 64 := by omega
  have op : off.toNat % 64 = off.toNat - line * 64 := by omega
  have facts (w : UInt32) (a : Nat) (ha : a = 0 ∨ a = 64)
      (hw : w.toNat = s.toNat + (e.toNat % 64 + a) * 16777216) :
      credit ck m off w = (if off < e then s else s + (if a = 0 then 3 else 4)) := by
    have quot : w.toNat / 16777216 = e.toNat % 64 + a := by omega
    have mod : w % 0x1000000 = s := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_mod]
      change w.toNat % 16777216 = s.toNat
      omega
    have cut : w / 0x1000000 % 64 ≤ off % 64 ↔ ¬ off < e := by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_mod, UInt32.toNat_div, UInt32.toNat_mod]
      change w.toNat / 16777216 % 64 ≤ off.toNat % 64 ↔ ¬off.toNat < e.toNat
      rw [quot]
      omega
    have d : w < 0x40000000 ↔ a = 0 := by
      change w.toNat < 1073741824 ↔ a = 0
      omega
    have low : ¬w < 0x1000000 := by
      change ¬w.toNat < 16777216
      omega
    have high : w < 0x80000000 := by
      change w.toNat < 2147483648
      omega
    rw [credit, ite_eq_right low, ite_eq_left high, mod]
    simp only [cut, d]
    by_cases ho : off < e <;> simp [ho]
  constructor
  · apply facts _ 0 (Or.inl rfl)
    rw [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_mod]
    change (s.toNat + (e.toNat % 64 * 16777216) % 4294967296) % 4294967296 = _
    omega
  · apply facts _ 64 (Or.inr rfl)
    rw [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_add, UInt32.toNat_mod]
    change (s.toNat + ((e.toNat % 64 + 64) % 4294967296 * 16777216) % 4294967296) % 4294967296 = _
    omega

private theorem entry_covers (ck : ByteArray) (m i line : Nat) (off : UInt32)
    (hi : i < m) (prev : i = 0 ∨ (ckEnd ck (i - 1)).toNat ≤ line * 64)
    (he : line * 64 < (ckEnd ck i).toNat)
    (lo : line * 64 ≤ off.toNat) (up : off.toNat < (line + 1) * 64) :
    Covers ck m off (entryWord ck m i line (ckEnd ck i) (prior ck i)) := by
  have before (h : off < ckEnd ck i) := at_split ck m i off hi
    (by rw [UInt32.le_iff_toNat_le]; omega) h
  unfold entryWord
  split
  · rename_i hs
    split
    · exact ⟨i, by rw [before (UInt32.lt_iff_toNat_lt.mpr (by omega)), credit, ite_eq_left hs]⟩
    · rename_i hu
      split
      · rename_i good
        obtain ⟨hj, hn⟩ := good
        have ok (w : UInt32) (hw : credit ck m off w =
            if off < ckEnd ck i then prior ck i else ckSaved ck i) : Covers ck m off w := by
          by_cases h : off < ckEnd ck i
          · exact ⟨i, by rw [hw, ite_eq_left h, before h]⟩
          · have after := at_split ck m (i + 1) off hj
              (Or.inr (by
                rw [Nat.add_sub_cancel, UInt32.le_iff_toNat_le]
                rw [UInt32.lt_iff_toNat_lt] at h
                omega)) (UInt32.lt_iff_toNat_lt.mpr (by omega))
            exact ⟨i + 1, by rw [hw, ite_eq_right h, after]; simp [prior]⟩
        obtain ⟨h3, h4⟩ := credit_split ck m line off _ _ hs he (by omega) lo up
        dsimp only
        split
        · rename_i h
          apply ok
          rw [h3, beq_iff_eq.mp h]
        · split
          · rename_i h
            apply ok
            rw [h4, beq_iff_eq.mp h]
          · exact covers_indirect ..
      · exact covers_indirect ..
  · exact covers_indirect ..

/-- Consume a checkpoint at or before the line start, or emit a line.
    Each step uses one unit of fuel. Failure takes the original slab path. -/
private def directory (ck : ByteArray) (m : Nat) :
    Nat → Nat → Nat → UInt32 → UInt32 → ByteArray → Option ByteArray
  | 0, _, _, _, _, _ => none
  | fuel + 1, i, line, prev, saved, out =>
    if i < m then
      let e := ckEnd ck i
      if e.toNat ≤ line * 64 then
        let s := ckSaved ck i
        if prev ≤ e ∧ s ≤ e then directory ck m fuel (i + 1) line e s out else none
      else
        let w := entryWord ck m i line e saved
        directory ck m fuel i (line + 1) prev saved (CodeBuf.pushWord out w)
    else some out

private def Covered (ck : ByteArray) (m top : Nat) (d : ByteArray) : Prop :=
  ∀ off : UInt32, off.toNat < top → Covers ck m off (lineWord d off)

private theorem directory_spec (ck : ByteArray) (m : Nat) (hm : 0 < m) :
    ∀ (fuel i line : Nat) (prev saved : UInt32) (out d : ByteArray),
      i ≤ m → (i = 0 ∨ prev = ckEnd ck (i - 1) ∧ prev.toNat ≤ line * 64) →
      saved = prior ck i → out.size = line * 4 → Covered ck m (line * 64) out →
      directory ck m fuel i line prev saved out = some d →
      ascendingSlab ck (m - i) i prev = true ∧ Covered ck m (ckEnd ck (m - 1)).toNat d
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by rw [directory] at h; contradiction
  | fuel + 1, i, line, prev, saved, out, d, hi, hp, hs, len, cov, h => by
    rw [directory] at h
    split at h
    · rename_i hlt
      dsimp only at h
      split at h
      · rename_i he
        split at h
        · rename_i good
          obtain ⟨a, b⟩ := directory_spec ck m hm fuel (i + 1) line _ _ out d
            (by omega) (Or.inr ⟨by simp, he⟩) (by simp [prior]) len cov h
          refine ⟨?_, b⟩
          rw [show m - i = m - (i + 1) + 1 by omega, ascendingSlab]
          simpa only [good.1, good.2, decide_true, Bool.and_self, ↓reduceIte] using a
        · contradiction
      · rename_i he
        apply directory_spec ck m hm fuel i (line + 1) prev saved _ d hi
          (hp.imp_right (fun h => ⟨h.1, by have := h.2; omega⟩)) hs _ _ h
        · rw [pushWord_size, len]; omega
        · intro off hu
          rw [lineWord_push _ _ _ line len hu]
          split
          · exact cov off (by assumption)
          · rw [hs]
            apply entry_covers ck m i line off hlt _ (by omega) (by omega) hu
            rcases hp with hz | ⟨rfl, hle⟩
            · exact Or.inl hz
            · exact Or.inr hle
    · have eq : i = m := by omega
      subst i
      rw [Option.some.inj h] at cov
      simp only [Nat.sub_self, ascendingSlab, true_and]
      have bound : (ckEnd ck (m - 1)).toNat ≤ line * 64 := by
        obtain ⟨rfl, hle⟩ := hp.resolve_left (by omega)
        exact hle
      exact fun off ho => cov off (by omega)

@[inline] private def translated (ck hints : ByteArray) (m : Nat) (last saved off : UInt32) : UInt32 :=
  if off == 0 then 0
  else if last ≤ off then off - saved
  else
    off - credit ck m off (lineWord hints off)

private theorem translated_eq (ck hints : ByteArray) (h8 : ck.size % 8 = 0)
    (hd : Covered ck (ck.size / 8) (ckEnd ck (ck.size / 8 - 1)).toNat hints)
    (hm : 0 < ck.size / 8) (asc : Ascending (absCk ck))
    (small : ∀ j, j < ck.size / 8 → ckSaved ck j ≤ ckEnd ck j) (off : UInt32) :
    translated ck hints (ck.size / 8) (ckEnd ck (ck.size / 8 - 1))
      (ckSaved ck (ck.size / 8 - 1)) off = remapTarget (absCk ck) off := by
  unfold translated remapTarget
  split
  · rfl
  · have ne : (absCk ck).isEmpty = false := by
      simp [Array.isEmpty, absCk_size, Nat.ne_of_gt hm]
    simp only [remapShrunkOffset, ne, Bool.false_eq_true, ↓reduceIte]
    have loc (hint : Nat) := (locateSlab_eq ck h8 off 16 hint).trans (locate_eq asc _ _ _)
    have sp := bsearch_splits asc off.toNat (absCk ck).size 0 (absCk ck).size
      (by omega) (by omega) (Nat.le_refl _) (fun j hj => by omega) (fun j hj hs => by omega)
    generalize remapShrunkOffset.bsearch (absCk ck) off.toNat 0 (absCk ck).size = a at *
    have val (ha : 0 < a) :
        off - ckSaved ck (a - 1) = (off.toNat - (absCk ck)[a - 1]!.2.toNat).toUInt32 := by
      have sz := sp.1
      rw [absCk_size] at sz
      have le := sp.2.1 (a - 1) (by omega)
      rw [absCk_get ck h8] at le ⊢
      have bound := Nat.le_trans (UInt32.le_iff_toNat_le.mp (small (a - 1) (by omega))) le
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr bound)]
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']
      have := off.toNat_lt
      omega
    split
    · rename_i hl
      have eq := loc (ck.size / 8)
      rw [locateSlab, ite_eq_right (Nat.lt_irrefl _), ite_eq_left (by simp [hl])] at eq
      subst a
      rw [ite_eq_right (show ¬(ck.size / 8 == 0) = true by rw [beq_iff_eq]; omega)]
      exact val hm
    · rename_i interior
      obtain ⟨hint, hw⟩ := hd off (by rw [UInt32.le_iff_toNat_le] at interior; omega)
      rw [hw, loc, prior]
      split
      · simp
      · rename_i hn
        exact val (Nat.pos_of_ne_zero (by simpa using hn))

@[inline] private def lookup (offs : Array UInt32) (i : Nat) : UInt32 :=
  if i < offs.size then offs[i]! else 0

@[inline] private def destination (offs : Array UInt32) (ck hints : ByteArray)
    (m : Nat) (last saved : UInt32) (i : Nat) : UInt32 :=
  if i < offs.size then translated ck hints m last saved offs[i]! else 0

private theorem destination_eq (offs : Array UInt32) (ck hints : ByteArray) (h8 : ck.size % 8 = 0)
    (hm : 0 < ck.size / 8) (ha : ascendingSlab ck (ck.size / 8) 0 0 = true) :
    Covered ck (ck.size / 8) (ckEnd ck (ck.size / 8 - 1)).toNat hints →
    destination offs ck hints (ck.size / 8) (ckEnd ck (ck.size / 8 - 1))
      (ckSaved ck (ck.size / 8 - 1)) = lookup (remapSlab ck offs) := by
  intro hd
  obtain ⟨h1, h2⟩ := ascendingSlab_spec ck h8 _ _ _ ha
  have asc := ascendingFrom_spec (absCk ck) (ck.size / 8) 0 0 (by rw [absCk_size]; omega)
    (fun j hj => by omega) (fun a b _ hb => by omega) h1
  funext i
  rw [remapSlab_eq ck h8]
  unfold destination lookup remapTargets
  rw [Array.size_map]
  split
  · rename_i hi
    rw [getElem!_pos offs _ hi, getElem!_pos _ i (by simp [hi]), Array.getElem_map]
    exact translated_eq ck hints h8 hd hm asc (fun j hj => h2 j (by omega) (by omega)) _
  · rfl

/-! #### Copying a run and patching it in place

The extra suffix of the output is a verbatim copy up to the next short
branch. Writing into it advances the reference cursor by the same four
bytes as appending a word at the end of the reference output. -/

private theorem slice_data (out src : ByteArray) {p e : Nat} (hp : p ≤ e) (he : e ≤ src.size) :
    (appendByteSlice out src p e).data = out.data ++ src.data.extract p e := by
  unfold appendByteSlice
  by_cases h : p < e
  · rw [ite_eq_left h, ite_eq_left he]
    simp only [ByteArray.copySlice, ← ByteArray.size_data,
      Nat.add_sub_of_le hp, Array.extract_eq_self_of_le (Nat.le_refl _),
      Array.extract_empty_of_size_le_start (Nat.le_add_right _ _), Array.append_empty]
  · rw [ite_eq_right h, Array.extract_empty_of_stop_le_start (by omega), Array.append_empty]

private theorem slice_join (out src : ByteArray) {p q e : Nat} (hp : p ≤ q)
    (hq : q ≤ e) (he : e ≤ src.size) :
    appendByteSlice (appendByteSlice out src p q) src q e = appendByteSlice out src p e := by
  apply byteArray_ext_data
  rw [slice_data _ _ hq he, slice_data _ _ hp (by omega), slice_data _ _ (by omega) he,
      Array.append_assoc, Array.extract_append_extract, Nat.min_eq_left hp, Nat.max_eq_right hq]

private theorem slice_size (out src : ByteArray) {p e : Nat} (hp : p ≤ e) (he : e ≤ src.size) :
    (appendByteSlice out src p e).size = out.size + (e - p) := by
  rw [← ByteArray.size_data, slice_data out src hp he, Array.size_append,
      Array.size_extract_of_le (show e ≤ src.data.size from he), ByteArray.size_data]

private theorem slice_set (out src : ByteArray) {p e : Nat} (hp : p < e) (he : e ≤ src.size)
    (x : UInt8) :
    (appendByteSlice out src p e).set! out.size x = appendByteSlice (out.push x) src (p + 1) e := by
  rw [← slice_join out src (Nat.le_succ p) hp he]
  apply byteArray_ext_data
  change (appendByteSlice _ _ _ _).data.set! out.data.size x = _
  rw [slice_data _ _ hp he, slice_data _ _ (Nat.le_succ p) (by omega),
      slice_data _ _ hp he, Array.extract_succ_right (Nat.lt_succ_self p)
        (show p < src.data.size from Nat.lt_of_lt_of_le hp he),
      Array.extract_empty_of_stop_le_start (Nat.le_refl _), Array.append_push, Array.append_empty,
      Array.set!_eq_setIfInBounds, Array.setIfInBounds_append_left (by simp)]
  simp only [Array.setIfInBounds, Array.size_push, Nat.lt_succ_self, ↓reduceDIte, Array.set_push,
    Nat.lt_irrefl]
  rfl

private theorem slice_word (out src : ByteArray) {p e : Nat} (hp : p + 4 ≤ e) (he : e ≤ src.size)
    (w : UInt32) :
    FastByteSlab.baWriteU32LE (appendByteSlice out src p e) out.size w =
      appendByteSlice (CodeBuf.pushWord out w) src (p + 4) e := by
  have bound : out.size + 4 ≤ (appendByteSlice out src p e).size := by
    rw [slice_size _ _ (by omega) he]; omega
  unfold FastByteSlab.baWriteU32LE
  simp only [bound, ↓reduceIte, u32_and_ff_toUInt8]
  rw [slice_set out src (by omega) he, ← ByteArray.size_push (bs := out) (b := w.toUInt8),
      slice_set _ src (by omega) he]
  have two : ((out.push w.toUInt8).push (w >>> 8).toUInt8).size = out.size + 2 := by
    simp only [ByteArray.size_push]
  have three : (((out.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).size =
      out.size + 3 := by simp only [ByteArray.size_push]
  rw [← two, slice_set _ src (by omega) he, ← three, slice_set _ src (by omega) he]
  rfl

/-- A checkpoint ends just after the old instruction. Its length was two bytes
    plus the increment in savings. We check this proposed boundary against the
    actual fixups before accepting the result, including the last run. -/
@[inline] private def runEnd (ck : ByteArray) (m size j : Nat) : Nat :=
  if j < m then
    let prev := if j == 0 then 0 else ckSaved ck (j - 1)
    (ckEnd ck j).toNat - ((ckSaved ck j - prev).toNat + 2)
  else size

/-! #### Scanning without a flag array

The bytes-only stream already needs the old destination, position and kind.
Use them for the short-branch test before translation. Only checkpoints
cross the boundary between the scan and the stream. -/

@[inline] private def relaxable (kind : UInt8) : Bool :=
  kind == fixupKindJmpRelax || kind == fixupKindJccRelax

@[inline] private def inRange (pos dst : UInt32) : Bool :=
  dst.toUInt64 + 124 ≥ pos.toUInt64 && dst.toUInt64 ≤ pos.toUInt64 + 131

private def scanEnds (fx : ByteArray) (offs : Array UInt32) :
    Nat → UInt32 → ByteArray → UInt32 → ByteArray
  | 0, _, ck, _ => ck
  | k + 1, at_, ck, saved =>
    let kind := fx.get! (at_ + 8).toNat
    if relaxable kind then
      let pair := FastByteSlab.baReadU64LE fx at_.toNat
      let pos := pair.toUInt32
      let dst := lookup offs (pair >>> 32).toUInt32.toNat
      if inRange pos dst then
        let total := saved + if kind == fixupKindJmpRelax then 3 else 4
        scanEnds fx offs k (at_ + 9) (ckPush ck (pos + 4) total) total
      else scanEnds fx offs k (at_ + 9) ck saved
    else scanEnds fx offs k (at_ + 9) ck saved

private theorem pair_fields (fx : ByteArray) (at_ : Nat) (h : at_ + 8 ≤ fx.size) :
    let pair := FastByteSlab.baReadU64LE fx at_
    pair.toUInt32 = FastByteSlab.baReadU32LE fx at_ ∧
    (pair >>> 32).toUInt32 = FastByteSlab.baReadU32LE fx (at_ + 4) := by
  simp only [FastByteSlab.baReadU64LE, h, ↓reduceIte]
  constructor <;> apply UInt32.eq_of_toBitVec_eq <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp (disch := omega) [BitVec.getLsbD_of_ge]

private theorem field_indices (i : Nat) (h : i * 9 + 9 ≤ 2^32) :
    (i * 9).toUInt32.toNat = i * 9 ∧ ((i * 9).toUInt32 + 8).toNat = i * 9 + 8 ∧
    (i * 9).toUInt32 + 9 = ((i + 1) * 9).toUInt32 := by
  have add (k : Nat) : (i * 9 + k).toUInt32 = (i * 9).toUInt32 + k.toUInt32 := UInt32.ofNat_add _ _
  rw [show (i + 1) * 9 = i * 9 + 9 by omega, add 9,
      show (i * 9).toUInt32 + 8 = (i * 9 + 8).toUInt32 from (add 8).symm]
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), rfl⟩

private def choiceAt (fx : ByteArray) (offs : Array UInt32) (j : Nat) : Bool :=
  relaxable (fx.get! (j * 9 + 8)) &&
    inRange (FastByteSlab.baReadU32LE fx (j * 9))
      (lookup offs (FastByteSlab.baReadU32LE fx (j * 9 + 4)).toNat)

private def Choices (fx : ByteArray) (offs : Array UInt32) (i : Nat) (flags : ByteArray) : Prop :=
  flags.size = i ∧ ∀ j, j < i → (flags.get! j != 0) = choiceAt fx offs j

private theorem Choices.push {fx flags : ByteArray} {offs : Array UInt32} {i : Nat}
    (h : Choices fx offs i flags) (v : UInt8) (hv : (v != 0) = choiceAt fx offs i) :
    Choices fx offs (i + 1) (flags.push v) := by
  refine ⟨by rw [ByteArray.size_push, h.1], fun j hj => ?_⟩
  rw [get!_push, h.1]
  by_cases he : j < i
  · rw [ite_eq_left he]; exact h.2 j he
  · have : j = i := by omega
    subst j
    simpa using hv

private theorem scanEnds_eq (fx : ByteArray) (offs : Array UInt32) (bound : fx.size ≤ 2^32) :
    ∀ (k i : Nat) (flags ck : ByteArray) (saved : UInt32),
      (i + k) * 9 ≤ fx.size → Choices fx offs i flags →
      let r := scanSlab fx offs k (i * 9) flags ck saved
      scanEnds fx offs k (i * 9).toUInt32 ck saved = r.2 ∧ Choices fx offs (i + k) r.1
  | 0, _, _, _, _, _, h => ⟨rfl, h⟩
  | k + 1, i, flags, ck, saved, room, h => by
    obtain ⟨atEq, kindEq, adv⟩ := field_indices i (by omega)
    obtain ⟨posEq, idEq⟩ := pair_fields fx (i * 9) (by omega)
    have go (v : UInt8) (b : ByteArray) (s : UInt32) (hv : (v != 0) = choiceAt fx offs i) :=
      scanEnds_eq fx offs bound k (i + 1) (flags.push v) b s (by omega) (h.push v hv)
    dsimp only
    rw [scanEnds, scanSlab]
    dsimp only
    rw [kindEq, atEq, adv, posEq, idEq, show i * 9 + 9 = (i + 1) * 9 by omega,
        show i + (k + 1) = i + 1 + k by omega]
    unfold choiceAt relaxable inRange lookup at go
    unfold relaxable inRange lookup
    generalize (if (FastByteSlab.baReadU32LE fx (i * 9 + 4)).toNat < offs.size then
      offs[(FastByteSlab.baReadU32LE fx (i * 9 + 4)).toNat]! else 0) = dst at go ⊢
    split
    · rename_i hk
      split
      · rename_i hd
        exact go 1 _ _ (by rw [hk, hd]; rfl)
      · rename_i hd
        exact go 0 _ _ (by rw [hk, Bool.eq_false_iff.mpr hd]; rfl)
    · rename_i hk
      exact go 0 _ _ (by simp [hk])

/-- The long case only updates a field in the copied run. The bytes removed
    before this run stay constant through all its long patches. Check the
    complete field in widened arithmetic before subtracting that displacement. -/
private def streamRuns (fx src ck hints : ByteArray) (offs : Array UInt32)
    (m : Nat) (last saved base : UInt32) :
    Nat → UInt32 → Nat → UInt32 → UInt32 → UInt32 → ByteArray → Option ByteArray
  | 0, _, _, _, stop, _, out => if stop.toNat = src.size then some out else none
  | k + 1, at_, j, cursor, stop, removed, out =>
    let pair := FastByteSlab.baReadU64LE fx at_.toNat
    let pos := pair.toUInt32
    let kind := fx.get! (at_ + 8).toNat
    let off := lookup offs (pair >>> 32).toUInt32.toNat
    let dst := translated ck hints m last saved off
    if relaxable kind && inRange pos off then
      let jump := kind == fixupKindJmpRelax
      let next := runEnd ck m src.size (j + 1)
      let start := pos.toNat + 4
      if stop.toNat = pos.toNat - (if jump then 1 else 2) ∧ start ≤ next ∧ next ≤ src.size then
        let opcode := if jump then 0xEB else src.get! (pos.toNat - 1) - 0x10
        let out := CodeBuf.pushPair out opcode (dst - (out.size.toUInt32 + 2)).toUInt8
        streamRuns fx src ck hints offs m last saved base k (at_ + 9) (j + 1)
          start.toUInt32 next.toUInt32 (start - out.size).toUInt32 (appendByteSlice out src start next)
      else none
    else if cursor ≤ pos ∧ pos.toUInt64 + 4 ≤ stop.toUInt64 then
      let atOut := pos - removed
      let word := if kind == fixupKindPcTableEntry then dst - base else dst - (atOut + 4)
      streamRuns fx src ck hints offs m last saved base k (at_ + 9) j
        (pos + 4) stop removed (FastByteSlab.baWriteU32LE out atOut.toNat word)
    else none

private theorem field_fits (pos : UInt32) (cursor stop : Nat) (hc : cursor ≤ stop) (hs : stop < 2^32) :
    (cursor.toUInt32 ≤ pos ∧ pos.toUInt64 + 4 ≤ stop.toUInt32.toUInt64) ↔
      cursor ≤ pos.toNat ∧ pos.toNat + 4 ≤ stop := by
  rw [UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt32.toNat_toUInt64,
      UInt32.toNat_toUInt64, show (4 : UInt64).toNat = 4 from rfl]
  have := pos.toNat_lt
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  omega

private theorem translated_lookup (offs : Array UInt32) (ck hints : ByteArray) (m : Nat)
    (last saved : UInt32) (i : Nat) :
    translated ck hints m last saved (lookup offs i) = destination offs ck hints m last saved i := by
  unfold lookup destination
  split
  · rfl
  · simp [translated]

private theorem streamRuns_eq (fx src flags ck hints : ByteArray) (offs targets : Array UInt32)
    (m : Nat) (last saved base : UInt32)
    (hd : destination offs ck hints m last saved = lookup targets)
    (hb : fx.size ≤ 2^32) (hsz : src.size < 2^32) :
    ∀ (k i j cursor stop : Nat) (out result : ByteArray),
      (i + k) * 9 ≤ fx.size → Choices fx offs (i + k) flags →
      out.size ≤ cursor → cursor ≤ stop → stop ≤ src.size →
      streamRuns fx src ck hints offs m last saved base k (i * 9).toUInt32 j
        cursor.toUInt32 stop.toUInt32 (cursor - out.size).toUInt32
        (appendByteSlice out src cursor stop) = some result →
      let r := streamSlab fx src flags targets base k i (i * 9) out cursor
      result = appendByteSlice r.1 src r.2 src.size
  | 0, _, _, _, stop, _, _, _, _, _, _, hs, h => by
    have small : stop.toUInt32.toNat = stop := Nat.mod_eq_of_lt (by omega)
    rw [streamRuns, small] at h
    split at h
    · rename_i he
      rw [he] at h
      exact (Option.some.inj h).symm
    · contradiction
  | k + 1, i, j, cursor, stop, out, result, room, choices, ho, hc, hs, h => by
    obtain ⟨atEq, kindEq, adv⟩ := field_indices i (by omega)
    obtain ⟨posEq, idEq⟩ := pair_fields fx (i * 9) (by omega)
    have flag := choices.2 i (by omega)
    unfold choiceAt at flag
    have small : stop.toUInt32.toNat = stop := Nat.mod_eq_of_lt (by omega)
    rw [show i + (k + 1) = i + 1 + k by omega] at choices room
    have ih := streamRuns_eq fx src flags ck hints offs targets m last saved base hd hb hsz k (i + 1)
    rw [streamRuns] at h
    dsimp only at h
    rw [atEq, kindEq, adv, posEq, idEq, translated_lookup, hd, small, ← flag] at h
    rw [streamSlab, show i * 9 + 9 = (i + 1) * 9 by omega]
    dsimp only [lookup] at h ⊢
    generalize FastByteSlab.baReadU32LE fx (i * 9) = pos at h ⊢
    generalize fx.get! (i * 9 + 8) = kind at h ⊢
    generalize (FastByteSlab.baReadU32LE fx (i * 9 + 4)).toNat = id at h ⊢
    generalize (if id < targets.size then targets[id]! else (0 : UInt32)) = dst at h ⊢
    split at h
    · rename_i hf
      rw [ite_eq_left hf]
      by_cases hj : (kind == fixupKindJmpRelax) = true
      all_goals
        simp only [hj, ↓reduceIte, Bool.false_eq_true] at h ⊢
        split at h
        · rename_i good
          obtain ⟨eq, hnext, hsize⟩ := good
          subst stop
          apply ih (j + 1) _ _ _ _ room choices _ hnext hsize h
          simp only [CodeBuf.pushPair, ByteArray.size_push]
          rw [slice_size _ _ hc hs]
          omega
        · contradiction
    · rename_i hf
      rw [ite_eq_right hf]
      simp only [field_fits pos cursor stop hc (by omega)] at h
      split at h
      · rename_i good
        obtain ⟨hp, he⟩ := good
        have sz : (pos - (cursor - out.size).toUInt32).toNat =
            (appendByteSlice out src cursor pos.toNat).size := by
          have le : (cursor - out.size).toUInt32.toNat = cursor - out.size := Nat.mod_eq_of_lt (by omega)
          rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), le,
              slice_size _ _ hp (by omega)]
          omega
        have start : pos + 4 = (pos.toNat + 4).toUInt32 := by
          have a : (pos.toNat + 4).toUInt32 = pos.toNat.toUInt32 + 4 := UInt32.ofNat_add _ _
          rw [a, show pos.toNat.toUInt32 = pos from UInt32.ofNat_toNat]
        have word (v : UInt32) : v = v.toNat.toUInt32 := UInt32.ofNat_toNat.symm
        rw [start, sz, word (pos - (cursor - out.size).toUInt32), sz,
            ← slice_join out src hp (by omega) hs, slice_word _ _ he hs] at h
        have size : (CodeBuf.pushWord (appendByteSlice out src cursor pos.toNat)
              (if kind == fixupKindPcTableEntry then dst - base
               else dst - ((appendByteSlice out src cursor pos.toNat).size.toUInt32 + 4))).size =
              out.size + (pos.toNat - cursor) + 4 := by
          rw [pushWord_size, slice_size _ _ hp (by omega)]
        apply ih j _ _ _ _ room choices _ he hs
        · rw [size, show pos.toNat + 4 - (out.size + (pos.toNat - cursor) + 4) = cursor - out.size by omega]
          exact h
        · rw [size]; omega
      · contradiction

private def tryRuns (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32)
    (ck : ByteArray) : Option ByteArray :=
  let m := ck.size / 8
  let last := ckEnd ck (m - 1)
  let saved := ckSaved ck (m - 1)
  if last.toNat ≤ cb.bytes.size then
    let lines := last.toNat / 64 + 1
    match directory ck m (m + lines + 1) 0 0 0 0 (ByteArray.emptyWithCapacity (4 * lines)) with
    | none => none
    | some hints =>
      let base := destination offs ck hints m last saved tid.toNat
      let stop := runEnd ck m cb.bytes.size 0
      let out := ByteArray.emptyWithCapacity (cb.bytes.size - saved.toNat)
      streamRuns cb.fixupData.data cb.bytes ck hints offs m last saved base cb.fixupData.size
        0 0 0 stop.toUInt32 0 (appendByteSlice out cb.bytes 0 stop)
  else none

private def finishSlab (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32)
    (flags ck : ByteArray) : ByteArray :=
  let targets := remapSlab ck offs
  let base := lookup targets tid.toNat
  let out := ByteArray.emptyWithCapacity (cb.bytes.size - (ckSaved ck (ck.size / 8 - 1)).toNat)
  let r := streamSlab cb.fixupData.data cb.bytes flags targets base cb.fixupData.size 0 0 out 0
  appendByteSlice r.1 cb.bytes r.2 cb.bytes.size

private theorem tryRuns_eq (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32)
    (flags ck result : ByteArray) (h8 : ck.size % 8 = 0) (hm : 0 < ck.size / 8)
    (hb : cb.fixupData.data.size ≤ 2^32) (hsz : cb.bytes.size < 2^32)
    (choices : Choices cb.fixupData.data offs cb.fixupData.size flags)
    (h : tryRuns cb offs tid ck = some result) :
    result = finishSlab cb offs tid flags ck := by
  unfold tryRuns at h
  dsimp only at h
  split at h
  · rename_i hl
    split at h
    · contradiction
    · rename_i hints hd
      obtain ⟨ha, hc⟩ := directory_spec ck (ck.size / 8) hm _ 0 0 0 0 _ hints
        (by omega) (Or.inl rfl) rfl rfl (fun off ho => by omega) hd
      rw [Nat.sub_zero] at ha
      have hs : runEnd ck (ck.size / 8) cb.bytes.size 0 ≤ cb.bytes.size := by
        rw [runEnd, ite_eq_left hm]
        have ord := ascendingFrom_spec (absCk ck) (ck.size / 8) 0 0 (by rw [absCk_size]; omega)
          (fun j hj => by omega) (fun a b _ hb => by omega) (ascendingSlab_spec ck h8 _ _ _ ha).1
        have le := ord 0 (ck.size / 8 - 1) (Nat.zero_le _) (by rw [absCk_size]; omega)
        rw [absCk_get ck h8, absCk_get ck h8] at le
        exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans le hl)
      rw [destination_eq offs ck _ h8 hm ha hc] at h
      have room : (0 + cb.fixupData.size) * 9 ≤ cb.fixupData.data.size := by
        unfold FixupSlab.size; omega
      exact streamRuns_eq cb.fixupData.data cb.bytes flags ck hints offs (remapSlab ck offs)
        _ _ _ _ (destination_eq offs ck _ h8 hm ha hc) hb hsz cb.fixupData.size 0 0 0 _
        (ByteArray.emptyWithCapacity _) result room (by rwa [Nat.zero_add])
        (Nat.le_refl 0) (Nat.zero_le _) hs h
  · contradiction

def finalizeX64BytesFast (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) : ByteArray :=
  if cb.fixupData.data.size ≤ 2^32 ∧ cb.bytes.size < 2^32 then
    let n := cb.fixupData.size
    let ck := scanEnds cb.fixupData.data offs n 0 (ByteArray.emptyWithCapacity (4 * n)) 0
    if ck.size / 8 == 0 then applyX64Rel32FixupsFast cb offs tid
    else
      match tryRuns cb offs tid ck with
      | some bytes => bytes
      | none => (relaxSlab cb offs tid).1
  else (relaxSlab cb offs tid).1

private theorem bytes_eq_slab (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) :
    finalizeX64BytesFast cb offs tid = (relaxSlab cb offs tid).1 := by
  unfold finalizeX64BytesFast
  split
  · rename_i bounds
    obtain ⟨hb, hsz⟩ := bounds
    have room : (0 + cb.fixupData.size) * 9 ≤ cb.fixupData.data.size := by
      unfold FixupSlab.size; omega
    have scan := scanEnds_eq cb.fixupData.data offs hb cb.fixupData.size 0
      (ByteArray.emptyWithCapacity cb.fixupData.size) (ByteArray.emptyWithCapacity (4 * cb.fixupData.size))
      0 room ⟨rfl, fun j hj => by omega⟩
    have h8 := (relaxSlab_eq cb offs tid).2
    unfold relaxSlab at h8 ⊢
    simp only [Nat.zero_add, Nat.zero_mul, show Nat.toUInt32 0 = 0 by rfl] at scan h8 ⊢
    generalize scanSlab cb.fixupData.data offs cb.fixupData.size 0
      (ByteArray.emptyWithCapacity cb.fixupData.size)
      (ByteArray.emptyWithCapacity (4 * cb.fixupData.size)) 0 = r at *
    obtain ⟨flags, ck⟩ := r
    dsimp only at scan h8 ⊢
    rw [scan.1]
    split
    · rfl
    · rename_i hm
      rw [ite_eq_right hm] at h8
      cases h : tryRuns cb offs tid ck with
      | some result =>
        exact tryRuns_eq cb offs tid flags ck result h8 (Nat.pos_of_ne_zero (by simpa using hm))
          hb hsz scan.2 h
      | none => rfl
  · rfl

#trjitt_verify_axioms bytes_eq_slab

theorem finalizeX64Bytes_eq_fast (cb : CodeBuf) (offs : Array UInt32) (tid : UInt32) :
    (X64Emit.finalizeX64CodeBuf cb offs tid).1 = finalizeX64BytesFast cb offs tid := by
  rw [finalizeX64CodeBuf_eq_fast, bytes_eq_slab]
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
  unfold compileX64Fast compileX64BytesFast
  simp only [bytes_eq_slab]

#trjitt_verify_axioms finalizeX64CodeBuf_eq_fast
#trjitt_verify_axioms compileX64_eq_fast
#trjitt_verify_axioms compileX64Bytes_eq_fast
#trjitt_verify_axioms patchU32LE_eq_fast
#trjitt_verify_axioms applyX64Rel32Fixups_eq_fast
#trjitt_verify_axioms appendSliceFast_eq_pushSliceLoop

end Trjitt.Backend.FastFinalize
