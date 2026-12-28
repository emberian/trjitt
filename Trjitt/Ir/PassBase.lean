import Trjitt.Ir.ByteFrame
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.CfgSummary
import Trjitt.Backend.BitVecBridges
import Trjitt.Ir.SlabCursor

/-!
# Shared Pass Proof Foundations, `ByteArray` / `GuestMem` Laws, & `ExactFlow` (`Trjitt.Ir.PassBase`)

Zero-validator, zero-`sorry` foundational layer shared by all `VerifiedPackedPass` passes:
1. **Unboxed `ByteArray` Algebraic Laws:** `zeroByteArray_get!`, `readU32LE_writeU32LE_self/disjoint`,
   and `readU64LE_writeBytesLE_disjoint`.
2. **Exact `GuestMem.loadWithCfg` / `storeWithCfg` Read-After-Write & `r10` Non-Overlap Laws**
   (covering BOTH contiguous `load`/`store` AND v0 gapped stack frames `enableStackFrameGaps = true`).
3. **Generic 1-Step Relational Lifter (`StepOutcomeRel` → `OutcomeObsEq`)** so each pass proves
   a single-step relational diagram with zero per-pass fuel induction.
4. **All-Slot Exact Predecessor Graph (`ExactFlow` + `buildExactFlow_sound`)** computed in one
   linear `O(N)` pass over `0 .. p.numSlots - 1` (zero runtime `*ValidBool` validators!).
5. **`stepOpView` Program Congruence, Flow Edges, & Frame Preservation:** `stepOpView_congr_prog`,
   `stepOpView_hasFlowEdge`, and `stepOpView_nonCall_preserves_frames_and_cold`.

Zero `sorry`, zero `bv_decide`, zero `native_decide`, zero `Array (Option ...)`, zero custom axioms.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges

/-! ## 1. `zeroByteArray` & Little-Endian `ByteArray` Read/Write Lemmas -/

private theorem byteArray_get!_push_lt (b : ByteArray) (v : UInt8) (i : Nat) (h : i < b.size) :
    (b.push v).get! i = b.get! i := by
  change (b.data.push v)[i]! = b.data[i]!
  have h1 : i < b.data.size := h
  have h' : i < (b.data.push v).size := by rw [Array.size_push]; omega
  rw [getElem!_pos (b.data.push v) i h', getElem!_pos b.data i h1, Array.getElem_push_lt h1]

private theorem byteArray_get!_push_eq (b : ByteArray) (v : UInt8) :
    (b.push v).get! b.size = v := by
  change (b.data.push v)[b.data.size]! = v
  have h' : b.data.size < (b.data.push v).size := by rw [Array.size_push]; omega
  rw [getElem!_pos (b.data.push v) b.data.size h', Array.getElem_push_eq]

private theorem byteArray_get!_oob (b : ByteArray) (i : Nat) (h : ¬ i < b.size) :
    b.get! i = 0 := by
  change b.data[i]! = 0
  rw [getElem!_neg b.data i h]
  rfl

private theorem pushZeroBytes_get! :
    ∀ k (buf : ByteArray) i, (∀ j, buf.get! j = 0) → (Trjitt.ElfReloc.pushZeroBytes k buf).get! i = 0
  | 0, _, i, h => h i
  | k + 1, buf, i, h => by
    unfold Trjitt.ElfReloc.pushZeroBytes
    apply pushZeroBytes_get! k (buf.push 0) i
    intro j
    by_cases hlt : j < buf.size
    · rw [byteArray_get!_push_lt buf 0 j hlt]; exact h j
    · by_cases heq : j = buf.size
      · subst heq; exact byteArray_get!_push_eq buf 0
      · exact byteArray_get!_oob (buf.push 0) j (by rw [ByteArray.size_push]; omega)

theorem zeroByteArray_get! (n i : Nat) : (zeroByteArray n).get! i = 0 := by
  unfold zeroByteArray Trjitt.ElfReloc.zeroByteArray
  apply pushZeroBytes_get!
  intro j
  exact byteArray_get!_oob (ByteArray.emptyWithCapacity n) j (by
    have : (ByteArray.emptyWithCapacity n).size = 0 := rfl
    omega)

theorem readU32LE_zeroByteArray (n off : Nat) : readU32LE (zeroByteArray n) off = 0 := by
  unfold readU32LE
  simp only [zeroByteArray_get!]
  rfl

theorem readU64LE_zeroByteArray (n off : Nat) : readU64LE (zeroByteArray n) off = 0 := by
  unfold readU64LE
  simp only [readU32LE_zeroByteArray]
  rfl

theorem readU32LE_writeU32LE_disjoint (buf : ByteArray) (off1 off2 : Nat) (v : UInt32)
    (hdisj : off1 + 4 ≤ off2 ∨ off2 + 4 ≤ off1) :
    readU32LE (writeU32LE buf off1 v) off2 = readU32LE buf off2 := by
  unfold writeU32LE readU32LE
  have h4 : (MemWidth.b4.bytes).toNat = 4 := rfl
  repeat rw [writeBytesLE_get!_out buf off1 _ .b4 v.toUInt64 (by omega)]

private theorem u32_shift_byte_getLsbD (v : UInt32) (s : UInt64) (hs : s.toNat < 32) (i : Nat) :
    (((v.toUInt64 >>> s) &&& 0xFF).toUInt8).toUInt32.toBitVec.getLsbD i =
      (decide (i < 8) && v.toBitVec.getLsbD (s.toNat + i)) := by
  have h1 : (((v.toUInt64 >>> s) &&& 0xFF).toUInt8).toUInt32.toBitVec =
      (((v.toUInt64 >>> s) &&& 0xFF).toUInt8).toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    change (((v.toUInt64 >>> s) &&& 0xFF).toUInt8).toUInt32.toNat = _
    rw [UInt8.toNat_toUInt32, Nat.mod_eq_of_lt (Nat.lt_trans (UInt8.toBitVec _).isLt (by omega))]
    rfl
  rw [h1, BitVec.getLsbD_setWidth]
  by_cases hi8 : i < 8
  · have h2 : (((v.toUInt64 >>> s) &&& 0xFF).toUInt8).toBitVec =
        ((v.toUInt64 >>> s) &&& 0xFF).toBitVec.setWidth 8 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt64.toNat_toUInt8 _
    have hff : (0xFF : UInt64).toBitVec.getLsbD i = true := by
      have : ∀ m : Fin 8, (0xFF : UInt64).toBitVec.getLsbD m.val = true := by decide
      exact this ⟨i, hi8⟩
    have hmod : (s.toBitVec % 64#64).toNat = s.toNat := by
      rw [BitVec.toNat_umod]; change s.toNat % 64 = s.toNat; exact Nat.mod_eq_of_lt (by omega)
    rw [h2, BitVec.getLsbD_setWidth, UInt64.toBitVec_and, BitVec.getLsbD_and, hff,
        UInt64.toBitVec_shiftRight]
    change (decide (i < 32) && (decide (i < 8) &&
      ((v.toUInt64.toBitVec >>> (s.toBitVec % 64#64).toNat).getLsbD i && true))) = _
    rw [hmod, BitVec.getLsbD_ushiftRight, uint32_toUInt64_toBitVec, BitVec.getLsbD_setWidth]
    by_cases hlt : s.toNat + i < 32
    · simp [hi8, show i < 32 by omega, hlt, show s.toNat + i < 64 by omega]
    · simp [hi8, show i < 32 by omega,
            BitVec.getLsbD_of_ge v.toBitVec (s.toNat + i) (by omega)]
  · simp [hi8]

theorem readU32LE_writeU32LE_self (buf : ByteArray) (off : Nat) (v : UInt32)
    (h : off + 4 ≤ buf.size) :
    readU32LE (writeU32LE buf off v) off = v := by
  unfold writeU32LE readU32LE writeBytesLE
  have g0 : (((((buf.set! off (v.toUInt64 &&& 0xFF).toUInt8).set! (off + 1)
      ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8).set! (off + 2)
      ((v.toUInt64 >>> 16) &&& 0xFF).toUInt8).set! (off + 3)
      ((v.toUInt64 >>> 24) &&& 0xFF).toUInt8).get! off) = (v.toUInt64 &&& 0xFF).toUInt8 := by
    rw [byteArray_get!_set!_ne_pb _ _ _ _ (by omega), byteArray_get!_set!_ne_pb _ _ _ _ (by omega),
        byteArray_get!_set!_ne_pb _ _ _ _ (by omega), byteArray_get!_set!_self_pb _ _ _ (by omega)]
  have g1 : (((((buf.set! off (v.toUInt64 &&& 0xFF).toUInt8).set! (off + 1)
      ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8).set! (off + 2)
      ((v.toUInt64 >>> 16) &&& 0xFF).toUInt8).set! (off + 3)
      ((v.toUInt64 >>> 24) &&& 0xFF).toUInt8).get! (off + 1)) = ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8 := by
    rw [byteArray_get!_set!_ne_pb _ _ _ _ (by omega), byteArray_get!_set!_ne_pb _ _ _ _ (by omega),
        byteArray_get!_set!_self_pb _ _ _ (by simp [ByteArray.size_set!]; omega)]
  have g2 : (((((buf.set! off (v.toUInt64 &&& 0xFF).toUInt8).set! (off + 1)
      ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8).set! (off + 2)
      ((v.toUInt64 >>> 16) &&& 0xFF).toUInt8).set! (off + 3)
      ((v.toUInt64 >>> 24) &&& 0xFF).toUInt8).get! (off + 2)) = ((v.toUInt64 >>> 16) &&& 0xFF).toUInt8 := by
    rw [byteArray_get!_set!_ne_pb _ _ _ _ (by omega),
        byteArray_get!_set!_self_pb _ _ _ (by simp [ByteArray.size_set!]; omega)]
  have g3 : (((((buf.set! off (v.toUInt64 &&& 0xFF).toUInt8).set! (off + 1)
      ((v.toUInt64 >>> 8) &&& 0xFF).toUInt8).set! (off + 2)
      ((v.toUInt64 >>> 16) &&& 0xFF).toUInt8).set! (off + 3)
      ((v.toUInt64 >>> 24) &&& 0xFF).toUInt8).get! (off + 3)) = ((v.toUInt64 >>> 24) &&& 0xFF).toUInt8 := by
    rw [byteArray_get!_set!_self_pb _ _ _ (by simp [ByteArray.size_set!]; omega)]
  rw [g0, g1, g2, g3]
  have hbyte0 : ∀ i : Nat, ((v.toUInt64 &&& 0xFF).toUInt8).toUInt32.toBitVec.getLsbD i =
      (decide (i < 8) && v.toBitVec.getLsbD i) := fun i => by
    have hsh0 : v.toUInt64 = v.toUInt64 >>> (0 : UInt64) := by
      apply UInt64.eq_of_toBitVec_eq; simp
    have h0 := u32_shift_byte_getLsbD v 0 (by decide) i
    rw [← hsh0] at h0
    simpa [show (0 : UInt64).toNat = 0 from rfl] using h0
  apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hshl : ∀ (x s : UInt32), s.toNat < 32 →
      (x <<< s).toBitVec.getLsbD i = (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
    intro x s hs
    rw [UInt32.toBitVec_shiftLeft]
    have hm : (s.toBitVec % 32#32).toNat = s.toNat := by
      rw [BitVec.toNat_umod]; change s.toNat % 32 = s.toNat; exact Nat.mod_eq_of_lt hs
    change (x.toBitVec <<< (s.toBitVec % 32#32).toNat).getLsbD i = _
    rw [hm, BitVec.getLsbD_shiftLeft]
    by_cases hlt : i < s.toNat
    · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
    · simp [hi, hlt, show s.toNat ≤ i by omega]
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or]
  rw [hshl _ 8 (by decide), hshl _ 16 (by decide), hshl _ 24 (by decide),
      hbyte0 i,
      u32_shift_byte_getLsbD v 8 (by decide),
      u32_shift_byte_getLsbD v 16 (by decide),
      u32_shift_byte_getLsbD v 24 (by decide)]
  have h8n : (8 : UInt32).toNat = 8 := rfl
  have h16n : (16 : UInt32).toNat = 16 := rfl
  have h24n : (24 : UInt32).toNat = 24 := rfl
  have g8n : (8 : UInt64).toNat = 8 := rfl
  have g16n : (16 : UInt64).toNat = 16 := rfl
  have g24n : (24 : UInt64).toNat = 24 := rfl
  simp only [h8n, h16n, h24n, g8n, g16n, g24n]
  by_cases h1 : i < 8
  · simp [h1, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
  · by_cases h2 : i < 16
    · simp [h1, show 8 ≤ i by omega, show i - 8 < 8 by omega,
            show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega, show 8 + (i - 8) = i by omega]
    · by_cases h3 : i < 24
      · simp [h1, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega, show i - 16 < 8 by omega,
              show ¬ (24 ≤ i) by omega, show 16 + (i - 16) = i by omega]
      · simp [h1, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show 24 ≤ i by omega, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

/-! ## 2. Exact `GuestMem.loadWithCfg` / `storeWithCfg` Read-After-Write & Non-Overlap Laws -/

private theorem offsetOf_congr_data (r : MemRegion) (d' : ByteArray) (hsz : d'.size = r.data.size)
    (vaddr len : UInt64) :
    ({ r with data := d' } : MemRegion).offsetOf vaddr len = r.offsetOf vaddr len := by
  unfold MemRegion.offsetOf; simp [hsz]

private theorem offsetOfGapped_congr_data (r : MemRegion) (d' : ByteArray) (hsz : d'.size = r.data.size)
    (frameSz : Nat) (vaddr len : UInt64) :
    ({ r with data := d' } : MemRegion).offsetOfGapped frameSz vaddr len =
      r.offsetOfGapped frameSz vaddr len := by
  unfold MemRegion.offsetOfGapped
  simp only [offsetOf_congr_data r d' hsz, hsz]

private theorem isStackGapFault_congr_data (r : MemRegion) (d' : ByteArray) (hsz : d'.size = r.data.size)
    (cfg : AgaveConfig) (vaddr len : UInt64) :
    ({ r with data := d' } : MemRegion).isStackGapFault cfg vaddr len =
      r.isStackGapFault cfg vaddr len := by
  unfold MemRegion.isStackGapFault; simp [hsz]

private theorem offsetOf_le_size {r : MemRegion} {vaddr len : UInt64} {off : Nat}
    (h : r.offsetOf vaddr len = some off) : off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOf at h
  split at h
  · dsimp only at h
    split at h
    · injection h with h; subst h; assumption
    · cases h
  · cases h

private theorem offsetOfGapped_le_size {r : MemRegion} {frameSz : Nat} {vaddr len : UInt64} {off : Nat}
    (h : r.offsetOfGapped frameSz vaddr len = some off) : off + len.toNat ≤ r.data.size := by
  unfold MemRegion.offsetOfGapped at h
  split at h
  · exact offsetOf_le_size h
  · split at h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · injection h with h; subst h; assumption
        · cases h
    · cases h

private theorem findExtRegionIdxGo_congr (exts1 exts2 : Array MemRegion) (vaddr len : UInt64)
    (hsz : exts1.size = exts2.size)
    (hlay : ∀ i (hi : i < exts1.size),
      exts1[i].vaddr = exts2[i]!.vaddr ∧ exts1[i].data.size = exts2[i]!.data.size) :
    ∀ idx, findExtRegionIdxGo exts1 vaddr len idx = findExtRegionIdxGo exts2 vaddr len idx := by
  intro idx
  generalize hk : exts1.size - idx = rem
  induction rem generalizing idx with
  | zero =>
    unfold findExtRegionIdxGo
    have h1 : ¬ idx < exts1.size := by omega
    have h2 : ¬ idx < exts2.size := by omega
    simp [h1, h2]
  | succ rem ih =>
    unfold findExtRegionIdxGo
    have h1 : idx < exts1.size := by omega
    have h2 : idx < exts2.size := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hlo := hlay idx h1
    have hget2 : exts2[idx]! = exts2[idx] := getElem!_pos exts2 idx h2
    rw [hget2] at hlo
    have hoff : exts1[idx].offsetOf vaddr len = exts2[idx].offsetOf vaddr len := by
      unfold MemRegion.offsetOf; rw [hlo.1, hlo.2]
    rw [hoff]
    cases exts2[idx].offsetOf vaddr len with
    | some off => rfl
    | none => exact ih (idx + 1) (by omega)

private theorem findExtRegionIdxGo_sound (exts : Array MemRegion) (vaddr len : UInt64) :
    ∀ start idx off, findExtRegionIdxGo exts vaddr len start = some (idx, off) →
      idx < exts.size ∧ exts[idx]!.offsetOf vaddr len = some off := by
  intro start
  generalize hk : exts.size - start = rem
  induction rem generalizing start with
  | zero =>
    intro idx off h; unfold findExtRegionIdxGo at h
    have h1 : ¬ start < exts.size := by omega
    simp only [h1, ↓reduceDIte] at h; cases h
  | succ rem ih =>
    intro idx off h; unfold findExtRegionIdxGo at h
    have h1 : start < exts.size := by omega
    simp only [h1, ↓reduceDIte] at h
    cases ho : exts[start].offsetOf vaddr len with
    | some o =>
      rw [ho] at h; injection h with hpair
      have hidx : start = idx := congrArg Prod.fst hpair
      have hoff : o = off := congrArg Prod.snd hpair
      subst hidx; subst hoff
      exact ⟨h1, by rw [getElem!_pos exts start h1]; exact ho⟩
    | none =>
      rw [ho] at h; exact ih (start + 1) (by omega) idx off h

private theorem loadExtRegions_storeExtRegions_b8_self (exts exts' : Array MemRegion)
    (addr val : UInt64) (h : storeExtRegions exts .b8 addr val = some exts') :
    exts'.isEmpty = exts.isEmpty ∧ loadExtRegions exts' .b8 addr = some val := by
  unfold storeExtRegions at h
  split at h; · cases h
  rename_i hne
  cases hf : findExtRegionIdx exts addr MemWidth.b8.bytes with
  | none => rw [hf] at h; cases h
  | some p =>
    rcases p with ⟨idx, off⟩
    rw [hf] at h; dsimp only at h
    split at h
    · injection h with heq; subst heq
      have hfs := findExtRegionIdxGo_sound exts addr MemWidth.b8.bytes 0 idx off hf
      have hdSz : (writeBytesLE exts[idx]!.data off .b8 val).size = exts[idx]!.data.size :=
        writeBytesLE_size _ _ _ _
      generalize hd : writeBytesLE exts[idx]!.data off .b8 val = d' at hdSz ⊢
      let r' : MemRegion := { exts[idx]! with data := d' }
      have hszEq : (exts.set! idx r').size = exts.size := array_set_bang_size _ _ _
      have hempEq : (exts.set! idx r').isEmpty = exts.isEmpty := by
        simp [Array.isEmpty]
      have hneF : exts.isEmpty = false := Bool.eq_false_iff.mpr hne
      have hfindEq : findExtRegionIdx (exts.set! idx r') addr MemWidth.b8.bytes =
          findExtRegionIdx exts addr MemWidth.b8.bytes := by
        unfold findExtRegionIdx
        apply findExtRegionIdxGo_congr _ _ _ _ hszEq
        intro i hi
        have hi0 : i < exts.size := by rw [← hszEq]; exact hi
        rw [← getElem!_pos _ i hi]
        by_cases he : i = idx
        · subst he
          rw [getElem_bang_set_bang_self exts i r' hi0]
          exact ⟨rfl, hdSz⟩
        · rw [getElem_bang_set_bang_ne exts idx i r' (Ne.symm he)]
          exact ⟨rfl, rfl⟩
      refine ⟨hempEq, ?_⟩
      unfold loadExtRegions
      rw [hempEq, hneF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hfindEq, hf]
      dsimp only
      rw [getElem_bang_set_bang_self exts idx r' hfs.1]
      have hle := offsetOf_le_size hfs.2
      have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
      dsimp only [r']
      rw [← hd]
      exact congrArg some (readU64LE_writeU64LE_self exts[idx]!.data off val (by omega))
    · cases h

/-- **Universal Read-After-Write Law (`guestMem_loadWithCfg_storeWithCfg_b8_self`):**
    After any succeeding 8-byte store `storeWithCfg cfg .b8 addr val = some m'`,
    reading back `loadWithCfg cfg .b8 addr` returns `some val` for EVERY `AgaveConfig`. -/
theorem guestMem_loadWithCfg_storeWithCfg_b8_self (cfg : AgaveConfig) (m m' : GuestMem)
    (addr val : UInt64) (h : m.storeWithCfg cfg .b8 addr val = some m') :
    m'.loadWithCfg cfg .b8 addr = some val := by
  unfold GuestMem.storeWithCfg at h
  unfold GuestMem.loadWithCfg
  cases hgap : cfg.enableStackFrameGaps with
  | false =>
    simp only [hgap, Bool.not_false, ↓reduceIte] at h ⊢
    unfold GuestMem.store at h; unfold GuestMem.load
    dsimp only at h ⊢
    cases hs : m.stack.offsetOf addr MemWidth.b8.bytes with
    | some off =>
      rw [hs] at h; dsimp only at h
      split at h
      · injection h with h; subst h
        have hsz := offsetOf_le_size hs
        have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
        simp only [offsetOf_congr_data _ _ (writeBytesLE_size _ _ _ _), hs]
        exact congrArg some (readU64LE_writeU64LE_self m.stack.data off val (by omega))
      · cases h
    | none =>
      rw [hs] at h; dsimp only at h
      cases hi : m.input.offsetOf addr MemWidth.b8.bytes with
      | some off =>
        rw [hi] at h; dsimp only at h
        split at h
        · injection h with h; subst h
          have hsz := offsetOf_le_size hi
          have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
          simp only [hs, offsetOf_congr_data _ _ (writeBytesLE_size _ _ _ _), hi]
          exact congrArg some (readU64LE_writeU64LE_self m.input.data off val (by omega))
        · cases h
      | none =>
        rw [hi] at h; dsimp only at h
        cases hh : m.heap.offsetOf addr MemWidth.b8.bytes with
        | some off =>
          rw [hh] at h; dsimp only at h
          split at h
          · injection h with h; subst h
            have hsz := offsetOf_le_size hh
            have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
            simp only [hs, hi, offsetOf_congr_data _ _ (writeBytesLE_size _ _ _ _), hh]
            exact congrArg some (readU64LE_writeU64LE_self m.heap.data off val (by omega))
          · cases h
        | none =>
          rw [hh] at h; dsimp only at h
          split at h; · cases h
          rename_i hne
          cases hro : m.rodata.offsetOf addr MemWidth.b8.bytes with
          | some _ => rw [hro] at h; cases h
          | none =>
            rw [hro] at h; dsimp only at h
            cases hex : storeExtRegions m.extRegions .b8 addr val with
            | none => rw [hex] at h; cases h
            | some exts' =>
              rw [hex] at h; injection h with hm; subst hm
              obtain ⟨hemp, hld⟩ := loadExtRegions_storeExtRegions_b8_self m.extRegions exts' addr val hex
              have hneF : m.extRegions.isEmpty = false := Bool.eq_false_iff.mpr hne
              simp only [hs, hi, hh, hro, hemp, hneF, Bool.false_eq_true, ↓reduceIte, hld]
  | true =>
    simp only [hgap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hs : m.stack.offsetOfGapped cfg.stackFrameSize addr MemWidth.b8.bytes with
    | some off =>
      rw [hs] at h; dsimp only at h
      split at h
      · injection h with h; subst h
        have hsz := offsetOfGapped_le_size hs
        have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
        simp only [offsetOfGapped_congr_data _ _ (writeBytesLE_size _ _ _ _), hs]
        exact congrArg some (readU64LE_writeU64LE_self m.stack.data off val (by omega))
      · cases h
    | none =>
      rw [hs] at h; dsimp only at h
      split at h; · cases h
      rename_i hnogap
      cases hi : m.input.offsetOf addr MemWidth.b8.bytes with
      | some off =>
        rw [hi] at h; dsimp only at h
        split at h
        · injection h with h; subst h
          have hsz := offsetOf_le_size hi
          have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
          simp only [hs, hnogap, offsetOf_congr_data _ _ (writeBytesLE_size _ _ _ _), hi]
          exact congrArg some (readU64LE_writeU64LE_self m.input.data off val (by omega))
        · cases h
      | none =>
        rw [hi] at h; dsimp only at h
        cases hh : m.heap.offsetOf addr MemWidth.b8.bytes with
        | some off =>
          rw [hh] at h; dsimp only at h
          split at h
          · injection h with h; subst h
            have hsz := offsetOf_le_size hh
            have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
            simp only [hs, hnogap, hi, offsetOf_congr_data _ _ (writeBytesLE_size _ _ _ _), hh]
            exact congrArg some (readU64LE_writeU64LE_self m.heap.data off val (by omega))
          · cases h
        | none =>
          rw [hh] at h; dsimp only at h
          split at h; · cases h
          rename_i hne
          cases hro : m.rodata.offsetOf addr MemWidth.b8.bytes with
          | some _ => rw [hro] at h; cases h
          | none =>
            rw [hro] at h; dsimp only at h
            cases hex : storeExtRegions m.extRegions .b8 addr val with
            | none => rw [hex] at h; cases h
            | some exts' =>
              rw [hex] at h; injection h with hm; subst hm
              obtain ⟨hemp, hld⟩ := loadExtRegions_storeExtRegions_b8_self m.extRegions exts' addr val hex
              have hneF : m.extRegions.isEmpty = false := Bool.eq_false_iff.mpr hne
              have hngF : m.stack.isStackGapFault cfg addr MemWidth.b8.bytes = false := Bool.eq_false_iff.mpr hnogap
              simp only [hs, hngF, hi, hh, hro, hemp, hneF, Bool.false_eq_true, ↓reduceIte, hld]

/-- Pure modular 64-bit arithmetic non-overlap proof for two `Int16` offsets off the same base `r10`. -/
private theorem uint64_sub_diff_eq_sext (r10 base : UInt64) (off1 off2 : Int16) :
    (r10 + sextInt64 off2.toInt - base).toBitVec - (r10 + sextInt64 off1.toInt - base).toBitVec =
      BitVec.ofInt 64 (off2.toInt - off1.toInt) := by
  have h1 : (r10 + sextInt64 off2.toInt - base).toBitVec - (r10 + sextInt64 off1.toInt - base).toBitVec =
      (sextInt64 off2.toInt).toBitVec - (sextInt64 off1.toInt).toBitVec := by
    simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
    generalize r10.toBitVec = r
    generalize (sextInt64 off2.toInt).toBitVec = a
    generalize (sextInt64 off1.toInt).toBitVec = b
    generalize base.toBitVec = c
    have hsum : (a - b) + (r + b - c) = r + a - c := by
      simp only [BitVec.sub_eq_add_neg]
      rw [BitVec.add_assoc a (-b), BitVec.add_assoc r b (-c), ← BitVec.add_assoc (-b) r,
          BitVec.add_comm (-b) r, BitVec.add_assoc r (-b), ← BitVec.add_assoc (-b) b,
          BitVec.add_comm (-b) b, ← BitVec.sub_eq_add_neg b b, BitVec.sub_self,
          BitVec.zero_add, ← BitVec.add_assoc a r, BitVec.add_comm a r, BitVec.add_assoc r a]
    rw [← hsum, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
  rw [h1]
  change BitVec.ofInt 64 off2.toInt - BitVec.ofInt 64 off1.toInt = BitVec.ofInt 64 (off2.toInt - off1.toInt)
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
  congr 1

private theorem bv64_ofInt_sub_toNat (x y : UInt64) :
    BitVec.ofInt 64 ((x.toNat : Int) - (y.toNat : Int)) = x.toBitVec - y.toBitVec := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  change BitVec.ofNat 64 x.toBitVec.toNat + -(BitVec.ofNat 64 y.toBitVec.toNat) = x.toBitVec - y.toBitVec
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.sub_eq_add_neg]

private theorem bv64_ofInt_inj_small {a b : Int}
    (ha : -(2 ^ 62 : Int) ≤ a ∧ a < 2 ^ 62)
    (hb : -(2 ^ 62 : Int) ≤ b ∧ b < 2 ^ 62)
    (heq : BitVec.ofInt 64 a = BitVec.ofInt 64 b) : a = b := by
  have hto := congrArg BitVec.toInt heq
  rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt] at hto
  have hba : Int.bmod a (2 ^ 64) = a := by
    rw [Int.bmod_def]
    have hdiv : ((2 ^ 64 : Nat) + 1 : Int) / 2 = 2 ^ 63 := by decide
    rw [hdiv]
    by_cases hneg : 0 ≤ a
    · rw [Int.emod_eq_of_lt hneg (by omega), ite_eq_left (by omega)]
    · have hm : a % (2 ^ 64 : Nat) = a + (2 ^ 64 : Nat) := by
        have h1 : (a + (2 ^ 64 : Nat)) % (2 ^ 64 : Nat) = a + (2 ^ 64 : Nat) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rwa [Int.add_emod_right] at h1
      rw [hm, ite_eq_right (by omega)]; omega
  have hbb : Int.bmod b (2 ^ 64) = b := by
    rw [Int.bmod_def]
    have hdiv : ((2 ^ 64 : Nat) + 1 : Int) / 2 = 2 ^ 63 := by decide
    rw [hdiv]
    by_cases hneg : 0 ≤ b
    · rw [Int.emod_eq_of_lt hneg (by omega), ite_eq_left (by omega)]
    · have hm : b % (2 ^ 64 : Nat) = b + (2 ^ 64 : Nat) := by
        have h1 : (b + (2 ^ 64 : Nat)) % (2 ^ 64 : Nat) = b + (2 ^ 64 : Nat) :=
          Int.emod_eq_of_lt (by omega) (by omega)
        rwa [Int.add_emod_right] at h1
      rw [hm, ite_eq_right (by omega)]; omega
  rw [hba, hbb] at hto; exact hto

private theorem offsetOf_r10_disjoint (r : MemRegion) (r10 : UInt64) (off1 off2 : Int16)
    (w : MemWidth) (h1 h2 : Nat)
    (ho1 : r.offsetOf (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes = some h1)
    (ho2 : r.offsetOf (r10 + sextInt64 off2.toInt) w.bytes = some h2)
    (hdisj : off1.toInt + 8 ≤ off2.toInt ∨ off2.toInt + (w.bytes.toNat : Int) ≤ off1.toInt) :
    h2 + w.bytes.toNat ≤ h1 ∨ h1 + 8 ≤ h2 := by
  unfold MemRegion.offsetOf at ho1 ho2
  split at ho1
  · dsimp only at ho1; split at ho1
    · injection ho1 with hh1
      split at ho2
      · dsimp only at ho2; split at ho2
        · injection ho2 with hh2
          have hw := memWidth_bytes_pos w
          exact Classical.byContradiction fun hnot => by
            have hrange : -((w.bytes.toNat : Int)) < (h2 : Int) - (h1 : Int) ∧ (h2 : Int) - (h1 : Int) < 8 := by omega
            have hbv : BitVec.ofInt 64 ((h2 : Int) - (h1 : Int)) = BitVec.ofInt 64 (off2.toInt - off1.toInt) := by
              rw [← uint64_sub_diff_eq_sext r10 r.vaddr off1 off2, ← hh1, ← hh2]
              exact bv64_ofInt_sub_toNat _ _
            have ho1B : -32768 ≤ off1.toInt ∧ off1.toInt ≤ 32767 := by
              have hlt := off1.toBitVec.toInt_lt; have hle := off1.toBitVec.le_toInt
              have heq : off1.toInt = off1.toBitVec.toInt := rfl
              omega
            have ho2B : -32768 ≤ off2.toInt ∧ off2.toInt ≤ 32767 := by
              have hlt := off2.toBitVec.toInt_lt; have hle := off2.toBitVec.le_toInt
              have heq : off2.toInt = off2.toBitVec.toInt := rfl
              omega
            have heq := bv64_ofInt_inj_small (by omega) (by omega) hbv
            omega
        · cases ho2
      · cases ho2
    · cases ho1
  · cases ho1

private theorem offsetOfGapped_r10_disjoint (r : MemRegion) (frameSz : Nat) (r10 : UInt64)
    (off1 off2 : Int16) (w : MemWidth) (h1 h2 : Nat)
    (ho1 : r.offsetOfGapped frameSz (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes = some h1)
    (ho2 : r.offsetOfGapped frameSz (r10 + sextInt64 off2.toInt) w.bytes = some h2)
    (hdisj : off1.toInt + 8 ≤ off2.toInt ∨ off2.toInt + (w.bytes.toNat : Int) ≤ off1.toInt) :
    h2 + w.bytes.toNat ≤ h1 ∨ h1 + 8 ≤ h2 := by
  unfold MemRegion.offsetOfGapped at ho1 ho2
  by_cases hfs : frameSz = 0
  · subst hfs; simp only [beq_self_eq_true, ↓reduceIte] at ho1 ho2
    exact offsetOf_r10_disjoint r r10 off1 off2 w h1 h2 ho1 ho2 hdisj
  · have hfsB : (frameSz == 0) = false := beq_false_of_ne hfs
    simp only [hfsB, Bool.false_eq_true, ↓reduceIte] at ho1 ho2
    split at ho1
    · split at ho1; · cases ho1
      rename_i hge1 hok1
      split at ho1
      · injection ho1 with hh1
        split at ho2
        · split at ho2; · cases ho2
          rename_i hge2 hok2
          split at ho2
          · injection ho2 with hh2
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hok1 hok2
            have h8 : MemWidth.b8.bytes.toNat = 8 := rfl
            have hw := memWidth_bytes_pos w
            generalize ho1_def : (r10 + sextInt64 off1.toInt - r.vaddr).toNat = o1 at hok1 hh1
            generalize ho2_def : (r10 + sextInt64 off2.toInt - r.vaddr).toNat = o2 at hok2 hh2
            have hf1_even : (o1 / frameSz) % 2 = 0 := by omega
            have hf2_even : (o2 / frameSz) % 2 = 0 := by omega
            have hin1 : o1 % frameSz + 8 ≤ frameSz := by omega
            have hin2 : o2 % frameSz + w.bytes.toNat ≤ frameSz := by omega
            by_cases hsame : o1 / frameSz / 2 = o2 / frameSz / 2
            · have hfeq : o1 / frameSz = o2 / frameSz := by omega
              have ho1_eq : o1 = (o1 / frameSz) * frameSz + o1 % frameSz := by
                have := Nat.div_add_mod o1 frameSz; rw [Nat.mul_comm] at this; omega
              have ho2_eq : o2 = (o2 / frameSz) * frameSz + o2 % frameSz := by
                have := Nat.div_add_mod o2 frameSz; rw [Nat.mul_comm] at this; omega
              exact Classical.byContradiction fun hnot => by
                have hfeqm : (o1 / frameSz) * frameSz = (o2 / frameSz) * frameSz := congrArg (· * frameSz) hfeq
                have hdiff_h : (h2 : Int) - (h1 : Int) = (o2 : Int) - (o1 : Int) := by
                  rw [← hh1, ← hh2, hsame]; omega
                have hrange : -((w.bytes.toNat : Int)) < (o2 : Int) - (o1 : Int) ∧ (o2 : Int) - (o1 : Int) < 8 := by omega
                have hbv : BitVec.ofInt 64 ((o2 : Int) - (o1 : Int)) = BitVec.ofInt 64 (off2.toInt - off1.toInt) := by
                  rw [← uint64_sub_diff_eq_sext r10 r.vaddr off1 off2, ← ho1_def, ← ho2_def]
                  exact bv64_ofInt_sub_toNat _ _
                have ho1B : -32768 ≤ off1.toInt ∧ off1.toInt ≤ 32767 := by
                  have hlt := off1.toBitVec.toInt_lt; have hle := off1.toBitVec.le_toInt
                  have heq : off1.toInt = off1.toBitVec.toInt := rfl
                  omega
                have ho2B : -32768 ≤ off2.toInt ∧ off2.toInt ≤ 32767 := by
                  have hlt := off2.toBitVec.toInt_lt; have hle := off2.toBitVec.le_toInt
                  have heq : off2.toInt = off2.toBitVec.toInt := rfl
                  omega
                have heq := bv64_ofInt_inj_small (by omega) (by omega) hbv
                omega
            · rw [← hh1, ← hh2]
              rcases Nat.lt_or_gt_of_ne hsame with hlt | hgt
              · right
                have hstep : (o1 / frameSz / 2 + 1) * frameSz ≤ (o2 / frameSz / 2) * frameSz :=
                  Nat.mul_le_mul_right frameSz (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hstep
                omega
              · left
                have hstep : (o2 / frameSz / 2 + 1) * frameSz ≤ (o1 / frameSz / 2) * frameSz :=
                  Nat.mul_le_mul_right frameSz (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hstep
                omega
          · cases ho2
        · cases ho2
      · cases ho1
    · cases ho1

private theorem loadExtRegions_storeExtRegions_b8_disjoint_r10 (exts exts' : Array MemRegion)
    (r10 : UInt64) (off1 off2 : Int16) (w : MemWidth) (val : UInt64)
    (hstore : storeExtRegions exts w (r10 + sextInt64 off2.toInt) val = some exts')
    (hdisj : off1.toInt + 8 ≤ off2.toInt ∨ off2.toInt + (w.bytes.toNat : Int) ≤ off1.toInt) :
    exts'.isEmpty = exts.isEmpty ∧
    loadExtRegions exts' .b8 (r10 + sextInt64 off1.toInt) =
      loadExtRegions exts .b8 (r10 + sextInt64 off1.toInt) := by
  unfold storeExtRegions at hstore
  split at hstore; · cases hstore
  rename_i hne
  cases hf2 : findExtRegionIdx exts (r10 + sextInt64 off2.toInt) w.bytes with
  | none => rw [hf2] at hstore; cases hstore
  | some p2 =>
    rcases p2 with ⟨idx2, o2⟩
    rw [hf2] at hstore; dsimp only at hstore
    split at hstore
    · injection hstore with heq; subst heq
      have hfs2 := findExtRegionIdxGo_sound exts (r10 + sextInt64 off2.toInt) w.bytes 0 idx2 o2 hf2
      have hszEq : (exts.set! idx2 { exts[idx2]! with data := writeBytesLE exts[idx2]!.data o2 w val }).size = exts.size :=
        array_set_bang_size _ _ _
      have hempEq : (exts.set! idx2 { exts[idx2]! with data := writeBytesLE exts[idx2]!.data o2 w val }).isEmpty = exts.isEmpty := by
        simp [Array.isEmpty]
      have hfindEq : findExtRegionIdx (exts.set! idx2 { exts[idx2]! with data := writeBytesLE exts[idx2]!.data o2 w val })
          (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes =
          findExtRegionIdx exts (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes := by
        unfold findExtRegionIdx
        apply findExtRegionIdxGo_congr _ _ _ _ hszEq
        intro i hi
        have hi0 : i < exts.size := by rw [← hszEq]; exact hi
        rw [← getElem!_pos _ i hi]
        by_cases he : i = idx2
        · subst he; rw [getElem_bang_set_bang_self exts i _ hi0]; exact ⟨rfl, writeBytesLE_size _ _ _ _⟩
        · rw [getElem_bang_set_bang_ne exts idx2 i _ (Ne.symm he)]; exact ⟨rfl, rfl⟩
      refine ⟨hempEq, ?_⟩
      unfold loadExtRegions
      rw [hempEq]; simp only [hne, hfindEq]
      cases hf1 : findExtRegionIdx exts (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨idx1, o1⟩
        have hfs1 := findExtRegionIdxGo_sound exts (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes 0 idx1 o1 hf1
        dsimp only
        by_cases heq : idx1 = idx2
        · subst heq
          rw [getElem_bang_set_bang_self exts idx1 _ hfs1.1]
          exact congrArg some (readU64LE_writeBytesLE_disjoint _ o2 o1 w val
            (offsetOf_r10_disjoint exts[idx1]! r10 off1 off2 w o1 o2 hfs1.2 hfs2.2 hdisj))
        · rw [getElem_bang_set_bang_ne exts idx2 idx1 _ (Ne.symm heq)]
    · cases hstore

/-- **Universal Non-Overlapping `r10` Store Preservation Law (`guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10`):**
    Any store `[r10 + off2]` of width `w` that does not overlap `[r10 + off1, r10 + off1 + 8)`
    preserves `loadWithCfg cfg .b8 (r10 + sextInt64 off1.toInt)` across EVERY `AgaveConfig`. -/
theorem guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10 (cfg : AgaveConfig)
    (m m' : GuestMem) (r10 : UInt64) (off1 off2 : Int16) (w : MemWidth) (val v : UInt64)
    (hload : m.loadWithCfg cfg .b8 (r10 + sextInt64 off1.toInt) = some v)
    (hstore : m.storeWithCfg cfg w (r10 + sextInt64 off2.toInt) val = some m')
    (hdisj : off1.toInt + 8 ≤ off2.toInt ∨ off2.toInt + (w.bytes.toNat : Int) ≤ off1.toInt) :
    m'.loadWithCfg cfg .b8 (r10 + sextInt64 off1.toInt) = some v := by
  unfold GuestMem.storeWithCfg at hstore
  unfold GuestMem.loadWithCfg at hload ⊢
  cases hgap : cfg.enableStackFrameGaps with
  | false =>
    simp only [hgap, Bool.not_false, ↓reduceIte] at hstore hload ⊢
    unfold GuestMem.store at hstore
    unfold GuestMem.load at hload ⊢
    dsimp only at hstore hload ⊢
    cases hs2 : m.stack.offsetOf (r10 + sextInt64 off2.toInt) w.bytes with
    | some o2 =>
      rw [hs2] at hstore; dsimp only at hstore
      split at hstore
      · injection hstore with hm; subst hm
        simp only [offsetOf_congr_data _ _ (writeBytesLE_size _ _ _ _)]
        cases hs1 : m.stack.offsetOf (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
        | some o1 =>
          rw [hs1] at hload; dsimp only at hload ⊢
          rw [readU64LE_writeBytesLE_disjoint _ o2 o1 w val (offsetOf_r10_disjoint _ _ _ _ _ o1 o2 hs1 hs2 hdisj)]
          exact hload
        | none => rw [hs1] at hload; exact hload
      · cases hstore
    | none =>
      rw [hs2] at hstore; dsimp only at hstore
      cases hi2 : m.input.offsetOf (r10 + sextInt64 off2.toInt) w.bytes with
      | some o2 =>
        rw [hi2] at hstore; dsimp only at hstore
        split at hstore
        · injection hstore with hm; subst hm
          simp only [offsetOf_congr_data _ _ (writeBytesLE_size _ _ _ _)]
          cases hs1 : m.stack.offsetOf (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
          | some o1 => rw [hs1] at hload; exact hload
          | none =>
            rw [hs1] at hload; dsimp only at hload ⊢
            cases hi1 : m.input.offsetOf (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
            | some o1 =>
              rw [hi1] at hload; dsimp only at hload ⊢
              rw [readU64LE_writeBytesLE_disjoint _ o2 o1 w val (offsetOf_r10_disjoint _ _ _ _ _ o1 o2 hi1 hi2 hdisj)]
              exact hload
            | none => rw [hi1] at hload; exact hload
        · cases hstore
      | none =>
        rw [hi2] at hstore; dsimp only at hstore
        cases hh2 : m.heap.offsetOf (r10 + sextInt64 off2.toInt) w.bytes with
        | some o2 =>
          rw [hh2] at hstore; dsimp only at hstore
          split at hstore
          · injection hstore with hm; subst hm
            simp only [offsetOf_congr_data _ _ (writeBytesLE_size _ _ _ _)]
            cases hs1 : m.stack.offsetOf (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
            | some o1 => rw [hs1] at hload; exact hload
            | none =>
              rw [hs1] at hload; dsimp only at hload ⊢
              cases hi1 : m.input.offsetOf (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
              | some o1 => rw [hi1] at hload; exact hload
              | none =>
                rw [hi1] at hload; dsimp only at hload ⊢
                cases hh1 : m.heap.offsetOf (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
                | some o1 =>
                  rw [hh1] at hload; dsimp only at hload ⊢
                  rw [readU64LE_writeBytesLE_disjoint _ o2 o1 w val (offsetOf_r10_disjoint _ _ _ _ _ o1 o2 hh1 hh2 hdisj)]
                  exact hload
                | none => rw [hh1] at hload; exact hload
          · cases hstore
        | none =>
          rw [hh2] at hstore; dsimp only at hstore
          split at hstore; · cases hstore
          cases hro2 : m.rodata.offsetOf (r10 + sextInt64 off2.toInt) w.bytes with
          | some _ => rw [hro2] at hstore; cases hstore
          | none =>
            rw [hro2] at hstore; dsimp only at hstore
            cases hex2 : storeExtRegions m.extRegions w (r10 + sextInt64 off2.toInt) val with
            | none => rw [hex2] at hstore; cases hstore
            | some exts' =>
              rw [hex2] at hstore; injection hstore with hm; subst hm
              obtain ⟨hemp, hld⟩ := loadExtRegions_storeExtRegions_b8_disjoint_r10 m.extRegions exts' r10 off1 off2 w val hex2 hdisj
              simpa only [hemp, hld] using hload
  | true =>
    simp only [hgap, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstore hload ⊢
    cases hs2 : m.stack.offsetOfGapped cfg.stackFrameSize (r10 + sextInt64 off2.toInt) w.bytes with
    | some o2 =>
      rw [hs2] at hstore; dsimp only at hstore
      split at hstore
      · injection hstore with hm; subst hm
        simp only [offsetOfGapped_congr_data _ _ (writeBytesLE_size _ _ _ _),
                   isStackGapFault_congr_data _ _ (writeBytesLE_size _ _ _ _)]
        cases hs1 : m.stack.offsetOfGapped cfg.stackFrameSize (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
        | some o1 =>
          rw [hs1] at hload; dsimp only at hload ⊢
          rw [readU64LE_writeBytesLE_disjoint _ o2 o1 w val
                (offsetOfGapped_r10_disjoint _ _ _ _ _ _ o1 o2 hs1 hs2 hdisj)]
          exact hload
        | none => rw [hs1] at hload; exact hload
      · cases hstore
    | none =>
      rw [hs2] at hstore; dsimp only at hstore
      split at hstore; · cases hstore
      cases hi2 : m.input.offsetOf (r10 + sextInt64 off2.toInt) w.bytes with
      | some o2 =>
        rw [hi2] at hstore; dsimp only at hstore
        split at hstore
        · injection hstore with hm; subst hm
          simp only [offsetOf_congr_data _ _ (writeBytesLE_size _ _ _ _)]
          cases hs1 : m.stack.offsetOfGapped cfg.stackFrameSize (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
          | some o1 => rw [hs1] at hload; exact hload
          | none =>
            rw [hs1] at hload; dsimp only at hload ⊢
            split at hload
            · cases hload
            · rename_i hng; simp only [hng]
              cases hi1 : m.input.offsetOf (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
              | some o1 =>
                rw [hi1] at hload; dsimp only at hload ⊢
                rw [readU64LE_writeBytesLE_disjoint _ o2 o1 w val (offsetOf_r10_disjoint _ _ _ _ _ o1 o2 hi1 hi2 hdisj)]
                exact hload
              | none => rw [hi1] at hload; exact hload
        · cases hstore
      | none =>
        rw [hi2] at hstore; dsimp only at hstore
        cases hh2 : m.heap.offsetOf (r10 + sextInt64 off2.toInt) w.bytes with
        | some o2 =>
          rw [hh2] at hstore; dsimp only at hstore
          split at hstore
          · injection hstore with hm; subst hm
            simp only [offsetOf_congr_data _ _ (writeBytesLE_size _ _ _ _)]
            cases hs1 : m.stack.offsetOfGapped cfg.stackFrameSize (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
            | some o1 => rw [hs1] at hload; exact hload
            | none =>
              rw [hs1] at hload; dsimp only at hload ⊢
              split at hload
              · cases hload
              · rename_i hng; simp only [hng]
                cases hi1 : m.input.offsetOf (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
                | some o1 => rw [hi1] at hload; exact hload
                | none =>
                  rw [hi1] at hload; dsimp only at hload ⊢
                  cases hh1 : m.heap.offsetOf (r10 + sextInt64 off1.toInt) MemWidth.b8.bytes with
                  | some o1 =>
                    rw [hh1] at hload; dsimp only at hload ⊢
                    rw [readU64LE_writeBytesLE_disjoint _ o2 o1 w val (offsetOf_r10_disjoint _ _ _ _ _ o1 o2 hh1 hh2 hdisj)]
                    exact hload
                  | none => rw [hh1] at hload; exact hload
          · cases hstore
        | none =>
          rw [hh2] at hstore; dsimp only at hstore
          split at hstore; · cases hstore
          cases hro2 : m.rodata.offsetOf (r10 + sextInt64 off2.toInt) w.bytes with
          | some _ => rw [hro2] at hstore; cases hstore
          | none =>
            rw [hro2] at hstore; dsimp only at hstore
            cases hex2 : storeExtRegions m.extRegions w (r10 + sextInt64 off2.toInt) val with
            | none => rw [hex2] at hstore; cases hstore
            | some exts' =>
              rw [hex2] at hstore; injection hstore with hm; subst hm
              obtain ⟨hemp, hld⟩ := loadExtRegions_storeExtRegions_b8_disjoint_r10 m.extRegions exts' r10 off1 off2 w val hex2 hdisj
              simpa only [hemp, hld] using hload

/-! ## 3. Generic 1-Step Relational Simulation Lifter & `ProgHeaderEq` -/

/-- Exact 1-step relational lockstep between `stepPackedIr p'` and `stepPackedIr p`. -/
def StepOutcomeRel (R : PackedIrState → PackedIrState → Prop) :
    PackedStepOutcome → PackedStepOutcome → Prop
  | .halt c1 vm1, .halt c2 vm2 =>
    c1 = c2 ∧ vm1 = vm2
  | .haltSpan e1 c1 vm1 sv1, .haltSpan e2 c2 vm2 sv2 =>
    e1 = e2 ∧ c1 = c2 ∧ vm1 = vm2 ∧ ∀ k, sv1 k = sv2 k
  | .cont st1, .cont st2 =>
    R st1 st2
  | .contSpan e1 st1 sv1, .contSpan e2 st2 sv2 =>
    e1 = e2 ∧ R st1 st2 ∧ ∀ k, sv1 k = sv2 k
  | _, _ => False

/-- **Generic Relational Lifter (`runState_obsEq_of_stepRel`):**
    Lifts any 1-step `StepOutcomeRel R` diagram (with `R st1 st2 → st1.vm = st2.vm`) to full
    `OutcomeObsEq` across arbitrary fuel (`0` per-pass fuel induction needed!). -/
theorem runState_obsEq_of_stepRel {p' p : PackedIrProg} {sys : SyscallHandler}
    (R : PackedIrState → PackedIrState → Prop)
    (hvm : ∀ st1 st2, R st1 st2 → st1.vm = st2.vm)
    (hstep : ∀ st1 st2, R st1 st2 →
      StepOutcomeRel R (stepPackedIr p' sys st1) (stepPackedIr p sys st2)) :
    ∀ (fuel : Nat) (st1 st2 : PackedIrState), R st1 st2 →
      OutcomeObsEq (packedSemantics.runState p' sys fuel st1)
                   (packedSemantics.runState p sys fuel st2) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro st1 st2 hR
    cases fuel with
    | zero =>
      simp only [PackedSemantics.runState]
      rw [hvm st1 st2 hR]; exact OutcomeObsEq.refl _
    | succ f =>
      simp only [PackedSemantics.runState, packedSemantics]
      have hs := hstep st1 st2 hR
      cases h1 : stepPackedIr p' sys st1 <;> cases h2 : stepPackedIr p sys st2 <;>
        rw [h1, h2] at hs
      case cont.cont =>
        exact ih f (Nat.lt_succ_self f) _ _ hs
      case contSpan.contSpan =>
        obtain ⟨rfl, hR', hsv⟩ := hs
        dsimp only
        split
        · exact ih (f - _) (by omega) _ _ hR'
        · rw [hsv (f + 1)]; exact OutcomeObsEq.refl _
      case halt.halt =>
        obtain ⟨rfl, rfl⟩ := hs
        exact OutcomeObsEq.refl _
      case haltSpan.haltSpan =>
        obtain ⟨rfl, rfl, rfl, hsv⟩ := hs
        dsimp only
        split
        · exact OutcomeObsEq.refl _
        · rw [hsv (f + 1)]; exact OutcomeObsEq.refl _
      all_goals exact False.elim hs

theorem runFuel_obsEq_of_stepRel {p' p : PackedIrProg} {sys : SyscallHandler}
    (R : PackedIrState → PackedIrState → Prop)
    (hvm : ∀ st1 st2, R st1 st2 → st1.vm = st2.vm)
    (hstep : ∀ st1 st2, R st1 st2 →
      StepOutcomeRel R (stepPackedIr p' sys st1) (stepPackedIr p sys st2))
    (fuel : Nat) (vm : VmState) (hinit : R { vm := vm } { vm := vm }) :
    OutcomeObsEq (packedSemantics.runFuel p' sys fuel vm)
                 (packedSemantics.runFuel p sys fuel vm) :=
  runState_obsEq_of_stepRel R hvm hstep fuel { vm := vm } { vm := vm } hinit

/-- Structural header invariance shared by all in-place `PackedIrProg` slot-rewriting passes. -/
structure ProgHeaderEq (p' p : PackedIrProg) : Prop where
  version_eq  : p'.version = p.version
  cfg_eq      : p'.cfg = p.cfg
  entryPc_eq  : p'.entryPc = p.entryPc
  numSlots_eq : p'.numSlots = p.numSlots
  leaders_eq  : p'.leaders = p.leaders
  rawText_eq  : p'.rawText = p.rawText
  slotsSz_eq  : p'.slots.size = p.slots.size

theorem ProgHeaderEq.refl (p : PackedIrProg) : ProgHeaderEq p p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ProgHeaderEq.setSlot {p' p : PackedIrProg} (h : ProgHeaderEq p' p) (pc : Nat) (op : IrOpView) :
    ProgHeaderEq (p'.setSlot pc op) p :=
  ⟨by rw [PackedIrProg.setSlot_version, h.version_eq],
   by rw [PackedIrProg.setSlot_cfg, h.cfg_eq],
   by rw [PackedIrProg.setSlot_entryPc, h.entryPc_eq],
   by rw [PackedIrProg.setSlot_numSlots, h.numSlots_eq],
   by rw [PackedIrProg.setSlot_leaders, h.leaders_eq],
   by rw [PackedIrProg.setSlot_rawText, h.rawText_eq],
   by rw [PackedIrProg.setSlot_slots_size, h.slotsSz_eq]⟩

theorem ProgHeaderEq.wf {p' p : PackedIrProg} (h : ProgHeaderEq p' p) (hwf : PackedIrWf p) :
    PackedIrWf p' :=
  { slotsSize := by rw [h.slotsSz_eq, h.numSlots_eq]; exact hwf.slotsSize
    rawSize   := by rw [h.rawText_eq, h.numSlots_eq]; exact hwf.rawSize
    entryLt   := by rw [h.entryPc_eq, h.numSlots_eq]; exact hwf.entryLt
    entryLead := by unfold PackedIrProg.isLeader; rw [h.leaders_eq, h.entryPc_eq]; exact hwf.entryLead }

theorem ProgHeaderEq.isLeader_eq {p' p : PackedIrProg} (h : ProgHeaderEq p' p) (pc : Nat) :
    p'.isLeader pc = p.isLeader pc := by
  unfold PackedIrProg.isLeader; rw [h.leaders_eq]

private theorem stepMacroCond_preserves_regsWf {st st' nextSt : PackedIrState} {cost : Nat}
    {oocPc : Nat → Nat} (hnext : RegsWf nextSt.vm) :
    (stepMacroCond st cost oocPc nextSt = .cont st' → RegsWf st'.vm) ∧
    (∀ extra sv, stepMacroCond st cost oocPc nextSt = .contSpan extra st' sv → RegsWf st'.vm) := by
  refine ⟨fun h => ?_, fun _ _ h => ?_⟩
  · dsimp only [stepMacroCond] at h
    split at h; · split at h <;> cases h
    split at h; · injection h with h; subst h; exact hnext
    cases h
  · dsimp only [stepMacroCond] at h
    split at h; · split at h <;> cases h
    split at h; · cases h
    injection h with _ h _; subst h; exact hnext

private theorem noCont {code : ExitCode} {vm' : VmState} {st' : PackedIrState} :
    (PackedStepOutcome.halt code vm' = .cont st' → RegsWf st'.vm) ∧
    (∀ extra sv, PackedStepOutcome.halt code vm' = .contSpan extra st' sv → RegsWf st'.vm) :=
  ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem stepMacroFaultAt_noCont {st st' : PackedIrState} {slotIdx : Nat} {code : ExitCode}
    {faultVm : VmState} {memAt : Nat → GuestMem} :
    (stepMacroFaultAt st slotIdx code faultVm memAt = .cont st' → RegsWf st'.vm) ∧
    (∀ extra sv, stepMacroFaultAt st slotIdx code faultVm memAt = .contSpan extra st' sv → RegsWf st'.vm) := by
  refine ⟨fun h => ?_, fun _ _ h => ?_⟩
  · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
  · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)

theorem stepOpView_preserves_regsWf (prog : PackedIrProg) (sys : SyscallHandler)
    (hsys : SyscallPcWf sys) (op : IrOpView) {st st' : PackedIrState} (coldNext : Bool)
    (hwf : RegsWf st.vm) :
    (stepOpView prog sys op st coldNext = .cont st' → RegsWf st'.vm) ∧
    (∀ extra sv, stepOpView prog sys op st coldNext = .contSpan extra st' sv → RegsWf st'.vm) := by
  have h1 : RegsWf { st.vm with cu := st.vm.cu - 1 } := hwf
  cases op with
  | empty => exact noCont
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
    simp only [stepOpView]; split
    · exact noCont
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact setReg_preserves_regsWf _ _ _ h1
  | endian _ _ | lddw _ _ | frameBump _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact setReg_preserves_regsWf _ _ _ h1
  | ldx _ _ _ _ | fastFrameLoad _ _ _ | fastWinLoad _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact noCont
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact setReg_preserves_regsWf _ _ _ h1
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact noCont
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact h1
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact h1
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; unfold PackedIrState.setWin; split <;> exact h1
  | callImm _ =>
    simp only [stepOpView]
    split; · exact noCont
    split; · exact noCont
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact setReg_preserves_regsWf _ _ _ h1
  | callSyscall hash =>
    simp only [stepOpView, IrOpView.slotSpan]
    cases hs : sys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } with
    | halt _ _ => exact noCont
    | cont vm' =>
      refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact (hsys hash { st.vm with cu := st.vm.cu - 1, pc := st.vm.pc + 1 } vm' hwf hs).1
  | callReg _ =>
    simp only [stepOpView]
    split; · exact noCont
    split; · exact noCont
    split; · exact noCont
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact setReg_preserves_regsWf _ _ _ h1
  | exit =>
    simp only [stepOpView]; split
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h
      exact setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
        (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _
          (setReg_preserves_regsWf _ _ _ h1))))
    · exact noCont
  | nop _ =>
    simp only [stepOpView, stepMacroFixed]
    exact stepMacroCond_preserves_regsWf hwf
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView]
    split; · exact noCont
    split; · exact noCont
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    dsimp only [RegsWf, PackedIrState.clearWins]
    split
    · exact setReg_preserves_regsWf _ _ _ h1
    · exact h1
  | macroOp kind _ _ _ _ _ _ _ arg0 _ =>
    simp only [stepOpView]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      simp only [stepMacroOp, stepMacroFixed]
      exact stepMacroCond_preserves_regsWf (setReg_preserves_regsWf _ _ _ hwf)
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 =>
      simp only [stepMacroOp]
      exact stepMacroCond_preserves_regsWf (setReg_preserves_regsWf _ _ _ hwf)
    | u128Add | u128Sub =>
      simp only [stepMacroOp]
      exact stepMacroCond_preserves_regsWf (setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hwf))
    | constUdiv64 =>
      simp only [stepMacroOp, stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact noCont
        · exact stepMacroCond_preserves_regsWf (setReg_preserves_regsWf _ _ _ hwf)
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact noCont
        · exact stepMacroCond_preserves_regsWf (setReg_preserves_regsWf _ _ _ hwf)
    | constUdiv32 =>
      simp only [stepMacroOp, stepMacroFixed]; split
      · exact noCont
      · exact stepMacroCond_preserves_regsWf (setReg_preserves_regsWf _ _ _ hwf)
    | pubkeyEqBranch =>
      simp only [stepMacroOp]; split
      · split
        · exact stepMacroCond_preserves_regsWf hwf
        · exact noCont
      · split
        · split
          · exact stepMacroCond_preserves_regsWf hwf
          all_goals exact stepMacroFaultAt_noCont
        · exact noCont
    | winLoadPair64 =>
      simp only [stepMacroOp]
      split; · exact noCont
      split; · exact noCont
      split; · exact stepMacroFaultAt_noCont
      refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
      injection h with _ h _; subst h
      exact setReg_preserves_regsWf _ _ _ (setReg_preserves_regsWf _ _ _ hwf)
    | winStorePair64 =>
      have hcold : ∀ (ra rb : UInt8) (npc : Nat) (st' : PackedIrState) (extra : Nat) (sv : Nat → VmState),
          (stepWinStorePairCold prog st ra rb npc = .cont st' → RegsWf st'.vm) ∧
          (stepWinStorePairCold prog st ra rb npc = .contSpan extra st' sv → RegsWf st'.vm) := by
        intro ra rb npc _ _ _; unfold stepWinStorePairCold
        cases prog.getSlot (st.vm.pc + 1) with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            split; · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            split; · exact ⟨stepMacroFaultAt_noCont.1, stepMacroFaultAt_noCont.2 _ _⟩
            exact ⟨fun h => (by cases h), fun h => (by injection h with _ h _; subst h; exact hwf)⟩
          | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      simp only [stepMacroOp]; split
      · split
        · split; · exact noCont
          exact ⟨fun h => (by cases h), fun _ _ h => (by injection h with _ h _; subst h; exact hwf)⟩
        · exact ⟨(hcold _ _ _ _ 0 fun _ => st.vm).1, fun e sv => (hcold _ _ _ _ e sv).2⟩
      · exact ⟨(hcold _ _ _ _ 0 fun _ => st.vm).1, fun e sv => (hcold _ _ _ _ e sv).2⟩

/-! ## 4. Exact All-Slot Predecessor Graph (`ExactFlow` + `buildExactFlow_sound`) -/

/-- Exact relation describing every non-call / non-exit control-flow edge `q → tgt`
    reachable in one step of `stepOpView` from slot `q` of `p`. -/
def HasFlowEdge (p : PackedIrProg) (q tgt : Nat) : Prop :=
  match p.getSlot q with
  | .empty | .exit | .callImm _ | .callSyscall _ | .callReg _ => False
  | .ja off => tgt = jumpTargetPc q off
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    tgt = jumpTargetPc q off ∨ tgt = q + 1
  | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
    tgt = jumpTargetPc (q + 1) brOff ∨ tgt = q + 2
  | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 =>
    let stride := if span == 0 then 1 else span.toNat
    let off := Int16.ofUInt16 arg1.toUInt16
    tgt = ((q : Int) + (stride : Int) + off.toInt).toNat ∨ tgt = q + stride
  | op => tgt = q + op.slotSpan

/-- Whether `p.rawText` at slot `q` has raw opcode `0x85` (`call`/`syscall`) or `0x8d` (`callx`). -/
@[inline] def rawTextIsCallOpcode (p : PackedIrProg) (q : Nat) : Bool :=
  let off := 8 * q
  if off < p.rawText.size then
    let opc := p.rawText.get! off
    opc == 0x85 || opc == 0x8d
  else false

/-- Flat unboxed predecessor summary computed in one linear `O(N)` pass over `0 .. p.numSlots - 1`. -/
structure ExactFlow where
  numSlots   : Nat
  numBlocks  : Nat
  inDeg      : ByteArray -- `1` byte per slot (`0`, `1`, `2`, `3 = barrier/multi`)
  blkPredPc0 : ByteArray -- `UInt32` LE per block: 1st predecessor op PC (`0xFFFFFFFF` if none)
  blkPredPc1 : ByteArray -- `UInt32` LE per block: 2nd predecessor op PC (`0xFFFFFFFF` if none)
  hasCallReg : Bool
  deriving Inhabited

namespace ExactFlow

@[inline] def inDegOf (f : ExactFlow) (pc : Nat) : UInt8 :=
  if pc < f.inDeg.size then f.inDeg.get! pc else 3

@[inline] def predPc0Of (f : ExactFlow) (b : Nat) : UInt32 :=
  let off := 4 * b
  if off + 4 ≤ f.blkPredPc0.size then readU32LE f.blkPredPc0 off else noBlockId

@[inline] def predPc1Of (f : ExactFlow) (b : Nat) : UInt32 :=
  let off := 4 * b
  if off + 4 ≤ f.blkPredPc1.size then readU32LE f.blkPredPc1 off else noBlockId

end ExactFlow

/-- Record one barrier (`inDeg[tgt] := 3`) at `tgt < n`. -/
@[inline] private def flowMarkBarrier (inDeg : ByteArray) (tgt : Nat) : ByteArray :=
  if tgt < inDeg.size then inDeg.set! tgt 3 else inDeg

/-- Record one distinct incoming edge `srcPc → tgtPc` into `(inDeg, blkPredPc0, blkPredPc1)`.
    Checks `cfg.blockStart[dstBlk] == tgtPc` so distinct PCs can NEVER collide on the same block ID
    even for an arbitrary `cfg : CfgSummary`! -/
@[inline] private def flowRecordEdge (cfg : CfgSummary) (inDeg p0 p1 : ByteArray)
    (srcPc tgtPc : Nat) : ByteArray × ByteArray × ByteArray :=
  if tgtPc < inDeg.size then
    let d := inDeg.get! tgtPc
    let dstBlk := cfg.blockOfPc tgtPc
    let validBlk : Bool :=
      dstBlk != noBlockId && dstBlk.toNat < cfg.numBlocks &&
      dstBlk.toNat < cfg.blockStart.size && cfg.blockStart[dstBlk.toNat]!.toNat == tgtPc
    if d == 0 then
      let inDeg' := inDeg.set! tgtPc 1
      let p0' :=
        if validBlk && 4 * dstBlk.toNat + 4 ≤ p0.size then
          writeU32LE p0 (4 * dstBlk.toNat) srcPc.toUInt32
        else p0
      (inDeg', p0', p1)
    else if d == 1 then
      if validBlk && 4 * dstBlk.toNat + 4 ≤ p1.size then
        (inDeg.set! tgtPc 2, p0, writeU32LE p1 (4 * dstBlk.toNat) srcPc.toUInt32)
      else
        (inDeg.set! tgtPc 3, p0, p1)
    else
      (inDeg.set! tgtPc 3, p0, p1)
  else
    (inDeg, p0, p1)

/-- Record distinct successors once each. Split the first edge's result
    before testing for a duplicate so both branches carry the three slabs
    separately to the next iteration. -/
private def flowRecordTwo (cfg : CfgSummary) (d a b : ByteArray) (q t1 t2 : Nat) (h : Bool) :=
  let r1 := flowRecordEdge cfg d a b q t1
  let r := if t2 == t1 then r1 else flowRecordEdge cfg r1.1 r1.2.1 r1.2.2 q t2
  (r.1, r.2.1, r.2.2, h)

@[inline] private def flowRecordTwoFast (cfg : CfgSummary) (d a b : ByteArray) (q t1 t2 : Nat) (h : Bool) :=
  let (d, a, b) := flowRecordEdge cfg d a b q t1
  if t2 == t1 then (d, a, b, h)
  else
    let (d, a, b) := flowRecordEdge cfg d a b q t2
    (d, a, b, h)

@[csimp] private theorem flowRecordTwo_eq : flowRecordTwo = flowRecordTwoFast := by
  funext cfg d a b q t1 t2 h
  unfold flowRecordTwo flowRecordTwoFast
  dsimp only
  split <;> rfl

#trjitt_verify_axioms flowRecordTwo_eq

/-- Single-slot update of `ExactFlow` for slot `q` (extracted so `scanFlowLoop_inv` stays fast). -/
@[inline] private def stepFlowSlot (p : PackedIrProg) (cfg : CfgSummary) (q : Nat)
    (inDeg p0 p1 : ByteArray) (hcr : Bool) : ByteArray × ByteArray × ByteArray × Bool :=
  let inDeg0 := if rawTextIsCallOpcode p q then flowMarkBarrier inDeg (q + 1) else inDeg
  match p.getSlot q with
  | .empty | .exit => (inDeg0, p0, p1, hcr)
  | .callImm tgt =>
    (flowMarkBarrier (flowMarkBarrier inDeg0 tgt.toNat) (q + 1), p0, p1, hcr)
  | .callSyscall _ =>
    (flowMarkBarrier inDeg0 (q + 1), p0, p1, hcr)
  | .callReg _ =>
    (flowMarkBarrier inDeg0 (q + 1), p0, p1, true)
  | .ja off =>
    let r := flowRecordEdge cfg inDeg0 p0 p1 q (jumpTargetPc q off)
    (r.1, r.2.1, r.2.2, hcr)
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    let t1 := jumpTargetPc q off
    let t2 := q + 1
    flowRecordTwo cfg inDeg0 p0 p1 q t1 t2 hcr
  | .fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
    let t1 := jumpTargetPc (q + 1) brOff
    let t2 := q + 2
    flowRecordTwo cfg inDeg0 p0 p1 q t1 t2 hcr
  | .macroOp .pubkeyEqBranch span _ _ _ _ _ _ _ arg1 =>
    let stride := if span == 0 then 1 else span.toNat
    let off := Int16.ofUInt16 arg1.toUInt16
    let t1 := ((q : Int) + (stride : Int) + off.toInt).toNat
    let t2 := q + stride
    flowRecordTwo cfg inDeg0 p0 p1 q t1 t2 hcr
  | op =>
    let r := flowRecordEdge cfg inDeg0 p0 p1 q (q + op.slotSpan)
    (r.1, r.2.1, r.2.2, hcr)

/-- Single linear `O(N)` scan over `q = 0 .. p.numSlots - 1` building `ExactFlow`. -/
private def scanFlowLoop (p : PackedIrProg) (cfg : CfgSummary) :
    Nat → Nat → ByteArray → ByteArray → ByteArray → Bool →
    ByteArray × ByteArray × ByteArray × Bool
  | 0, _, inDeg, p0, p1, hcr => (inDeg, p0, p1, hcr)
  | rem + 1, q, inDeg, p0, p1, hcr =>
    let (inDeg', p0', p1', hcr') := stepFlowSlot p cfg q inDeg p0 p1 hcr
    scanFlowLoop p cfg rem (q + 1) inDeg' p0' p1' hcr'

-- Keep the two predecessor slabs distinct. Common-subexpression
-- elimination otherwise passes the first slab twice to scanFlowLoop,
-- forcing a full copy at the first edge.
@[noinline] private def secondPredSlab (n : Nat) := zeroByteArray (4 * n)

/-- Build exact all-slot predecessor summary `ExactFlow` in one linear `O(N)` pass. -/
def buildExactFlow (p : PackedIrProg) (cfg : CfgSummary) : ExactFlow :=
  let n := p.numSlots
  let nb := cfg.numBlocks
  let inDeg0 := flowMarkBarrier (zeroByteArray n) p.entryPc
  let p0Init := zeroByteArray (4 * nb)
  let p1Init := secondPredSlab nb
  let (inDeg, p0, p1, hcr) := scanFlowLoop p cfg n 0 inDeg0 p0Init p1Init false
  { numSlots := n, numBlocks := nb, inDeg, blkPredPc0 := p0, blkPredPc1 := p1, hasCallReg := hcr }

/-- `scanFlowLoop` with an unboxed cursor. Every place that a step touches is a sum of the cursor and a small number, so that all of it stays in
    registers. -/
private def scanFlowU (p : PackedIrProg) (cfg : CfgSummary) (n q : UInt32) (inDeg p0 p1 : ByteArray) (hcr : Bool) :
    ByteArray × ByteArray × ByteArray × Bool :=
  if h : q < n then
    let (inDeg', p0', p1', hcr') := stepFlowSlot p cfg q.toNat inDeg p0 p1 hcr
    scanFlowU p cfg n (q + 1) inDeg' p0' p1' hcr'
  else (inDeg, p0, p1, hcr)
termination_by n.toNat - q.toNat
decreasing_by exact SlabCursor.next_lt h

private theorem scanFlowU_eq (p : PackedIrProg) (cfg : CfgSummary) (n : UInt32) :
    ∀ rem q inDeg p0 p1 hcr, n.toNat - q.toNat = rem → scanFlowU p cfg n q inDeg p0 p1 hcr = scanFlowLoop p cfg rem q.toNat inDeg p0 p1 hcr
  | 0, q, _, _, _, _, hrem => by
    rw [scanFlowU, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]; rfl
  | rem + 1, q, _, _, _, _, hrem => by
    have := n.toNat_lt
    have h1 : (q + 1).toNat = q.toNat + 1 := SlabCursor.u32_add_toNat (by show q.toNat + 1 < 2 ^ 32; omega)
    rw [scanFlowU, dite_eq_left (UInt32.lt_iff_toNat_lt.mpr (by omega)), scanFlowLoop]
    dsimp only
    rw [scanFlowU_eq p cfg n rem (q + 1) _ _ _ _ (by omega), h1]

private def buildExactFlowFast (p : PackedIrProg) (cfg : CfgSummary) : ExactFlow :=
  let n := p.numSlots
  let nb := cfg.numBlocks
  let inDeg0 := flowMarkBarrier (zeroByteArray n) p.entryPc
  let p0Init := zeroByteArray (4 * nb)
  let p1Init := secondPredSlab nb
  let (inDeg, p0, p1, hcr) :=
    if n < 2 ^ 27 then scanFlowU p cfg n.toUInt32 0 inDeg0 p0Init p1Init false else scanFlowLoop p cfg n 0 inDeg0 p0Init p1Init false
  { numSlots := n, numBlocks := nb, inDeg, blkPredPc0 := p0, blkPredPc1 := p1, hasCallReg := hcr }

@[csimp] private theorem buildExactFlow_eq_fast : @buildExactFlow = @buildExactFlowFast := by
  funext p cfg
  unfold buildExactFlow buildExactFlowFast
  have h : ∀ a b c, (if p.numSlots < 2 ^ 27 then scanFlowU p cfg p.numSlots.toUInt32 0 a b c false else scanFlowLoop p cfg p.numSlots 0 a b c false) =
      scanFlowLoop p cfg p.numSlots 0 a b c false := fun a b c => by
    split
    · rename_i hn
      exact scanFlowU_eq p cfg _ p.numSlots 0 _ _ _ _ (by rw [SlabCursor.toUInt32_toNat hn]; rfl)
    · rfl
  dsimp only
  rw [h]

#trjitt_verify_axioms buildExactFlow_eq_fast

/-- Structural soundness certificate of `ExactFlow` (proved by induction over `scanFlowLoop`!). -/
structure ExactFlowSound (p : PackedIrProg) (cfg : CfgSummary) (f : ExactFlow) : Prop where
  inDegSz     : f.inDeg.size = p.numSlots
  p0Sz        : f.blkPredPc0.size = 4 * cfg.numBlocks
  p1Sz        : f.blkPredPc1.size = 4 * cfg.numBlocks
  entryBarr   : p.entryPc < p.numSlots → f.inDegOf p.entryPc ≥ 3
  noCallReg   : f.hasCallReg = false → ∀ q < p.numSlots, ∀ r, p.getSlot q ≠ .callReg r
  callImmBarr : ∀ q < p.numSlots, ∀ tgt, p.getSlot q = .callImm tgt →
    (tgt.toNat < p.numSlots → f.inDegOf tgt.toNat ≥ 3) ∧
    (q + 1 < p.numSlots → f.inDegOf (q + 1) ≥ 3)
  callSysBarr : ∀ q < p.numSlots, ∀ h, p.getSlot q = .callSyscall h →
    (q + 1 < p.numSlots → f.inDegOf (q + 1) ≥ 3)
  callRegBarr : ∀ q < p.numSlots, ∀ r, p.getSlot q = .callReg r →
    (q + 1 < p.numSlots → f.inDegOf (q + 1) ≥ 3)
  rawCallBarr : ∀ q < p.numSlots, rawTextIsCallOpcode p q = true →
    (q + 1 < p.numSlots → f.inDegOf (q + 1) ≥ 3)
  edgePos     : ∀ q < p.numSlots, ∀ tgt < p.numSlots, HasFlowEdge p q tgt → 1 ≤ f.inDegOf tgt
  edgeUnique  : ∀ q1 < p.numSlots, ∀ q2 < p.numSlots, ∀ tgt < p.numSlots,
    HasFlowEdge p q1 tgt → HasFlowEdge p q2 tgt → f.inDegOf tgt = 1 → q1 = q2
  edgeBlk1    : p.numSlots < 2 ^ 32 →
    ∀ q < p.numSlots, ∀ tgt < p.numSlots, HasFlowEdge p q tgt →
      f.inDegOf tgt = 1 →
      ∀ b, cfg.blockOfPc tgt = b → b ≠ noBlockId → b.toNat < cfg.numBlocks →
        b.toNat < cfg.blockStart.size → cfg.blockStart[b.toNat]!.toNat = tgt →
        q = (f.predPc0Of b.toNat).toNat
  edgeBlk2    : p.numSlots < 2 ^ 32 →
    ∀ q < p.numSlots, ∀ tgt < p.numSlots, HasFlowEdge p q tgt →
      f.inDegOf tgt = 2 →
      ∀ b, cfg.blockOfPc tgt = b → b ≠ noBlockId → b.toNat < cfg.numBlocks →
        b.toNat < cfg.blockStart.size → cfg.blockStart[b.toNat]!.toNat = tgt →
        q = (f.predPc0Of b.toNat).toNat ∨ q = (f.predPc1Of b.toNat).toNat

/-- Prefix invariant of `scanFlowLoop` for all `q < limit` (exact structural induction). -/
private structure FlowLoopInv (p : PackedIrProg) (cfg : CfgSummary) (limit : Nat)
    (inDeg p0 p1 : ByteArray) (hcr : Bool) : Prop where
  inDegSz     : inDeg.size = p.numSlots
  p0Sz        : p0.size = 4 * cfg.numBlocks
  p1Sz        : p1.size = 4 * cfg.numBlocks
  entryBarr   : p.entryPc < p.numSlots → inDeg.get! p.entryPc ≥ 3
  noCallReg   : hcr = false → ∀ q < limit, ∀ r, p.getSlot q ≠ .callReg r
  callImmBarr : ∀ q < limit, ∀ tgt, p.getSlot q = .callImm tgt →
    (tgt.toNat < p.numSlots → inDeg.get! tgt.toNat ≥ 3) ∧
    (q + 1 < p.numSlots → inDeg.get! (q + 1) ≥ 3)
  callSysBarr : ∀ q < limit, ∀ h, p.getSlot q = .callSyscall h →
    (q + 1 < p.numSlots → inDeg.get! (q + 1) ≥ 3)
  callRegBarr : ∀ q < limit, ∀ r, p.getSlot q = .callReg r →
    (q + 1 < p.numSlots → inDeg.get! (q + 1) ≥ 3)
  rawCallBarr : ∀ q < limit, rawTextIsCallOpcode p q = true →
    (q + 1 < p.numSlots → inDeg.get! (q + 1) ≥ 3)
  edgePos     : ∀ q < limit, ∀ tgt < p.numSlots, HasFlowEdge p q tgt → 1 ≤ inDeg.get! tgt
  edgeUnique  : ∀ q1 < limit, ∀ q2 < limit, ∀ tgt < p.numSlots,
    HasFlowEdge p q1 tgt → HasFlowEdge p q2 tgt → inDeg.get! tgt = 1 → q1 = q2
  edgeBlk1    : p.numSlots < 2 ^ 32 →
    ∀ q < limit, ∀ tgt < p.numSlots, HasFlowEdge p q tgt →
      inDeg.get! tgt = 1 →
      ∀ b, cfg.blockOfPc tgt = b → b ≠ noBlockId → b.toNat < cfg.numBlocks →
        b.toNat < cfg.blockStart.size → cfg.blockStart[b.toNat]!.toNat = tgt →
        q = (readU32LE p0 (4 * b.toNat)).toNat
  edgeBlk2    : p.numSlots < 2 ^ 32 →
    ∀ q < limit, ∀ tgt < p.numSlots, HasFlowEdge p q tgt →
      inDeg.get! tgt = 2 →
      ∀ b, cfg.blockOfPc tgt = b → b ≠ noBlockId → b.toNat < cfg.numBlocks →
        b.toNat < cfg.blockStart.size → cfg.blockStart[b.toNat]!.toNat = tgt →
        q = (readU32LE p0 (4 * b.toNat)).toNat ∨ q = (readU32LE p1 (4 * b.toNat)).toNat

private theorem flowMarkBarrier_size (inDeg : ByteArray) (tgt : Nat) :
    (flowMarkBarrier inDeg tgt).size = inDeg.size := by
  unfold flowMarkBarrier; split <;> simp [ByteArray.size_set!]

private theorem flowMarkBarrier_self (inDeg : ByteArray) (tgt : Nat) (h : tgt < inDeg.size) :
    (flowMarkBarrier inDeg tgt).get! tgt = 3 := by
  unfold flowMarkBarrier; simp only [h, ↓reduceIte]
  exact byteArray_get!_set!_self_pb inDeg tgt 3 h

private theorem flowMarkBarrier_ne (inDeg : ByteArray) (tgt j : Nat) (hne : tgt ≠ j) :
    (flowMarkBarrier inDeg tgt).get! j = inDeg.get! j := by
  unfold flowMarkBarrier; split
  · exact byteArray_get!_set!_ne_pb inDeg tgt j 3 hne
  · rfl

private theorem flowMarkBarrier_ge (inDeg : ByteArray) (tgt j : Nat) (h3 : inDeg.get! j ≥ 3) :
    (flowMarkBarrier inDeg tgt).get! j ≥ 3 := by
  by_cases he : tgt = j
  · subst he; unfold flowMarkBarrier; split
    · rename_i hlt; rw [byteArray_get!_set!_self_pb _ _ _ hlt]; decide
    · exact h3
  · rw [flowMarkBarrier_ne _ _ _ he]; exact h3

private theorem flowMarkBarrier_mono_pos (inDeg : ByteArray) (tgt j : Nat) (h1 : 1 ≤ inDeg.get! j) :
    1 ≤ (flowMarkBarrier inDeg tgt).get! j := by
  by_cases he : tgt = j
  · subst he; unfold flowMarkBarrier; split
    · rename_i hlt; rw [byteArray_get!_set!_self_pb _ _ _ hlt]; decide
    · exact h1
  · rw [flowMarkBarrier_ne _ _ _ he]; exact h1

private theorem flowMarkBarrier_eq_of_lt3 (inDeg : ByteArray) (tgt j : Nat) (v : UInt8)
    (hv : v < 3) (heq : (flowMarkBarrier inDeg tgt).get! j = v) :
    inDeg.get! j = v := by
  by_cases he : tgt = j
  · subst he; unfold flowMarkBarrier at heq; split at heq
    · rename_i hlt; rw [byteArray_get!_set!_self_pb _ _ _ hlt] at heq; subst heq; exact absurd hv (by decide)
    · exact heq
  · rw [flowMarkBarrier_ne _ _ _ he] at heq; exact heq

private theorem flowMarkBarrier_inv {p : PackedIrProg} {cfg : CfgSummary} {limit : Nat}
    {inDeg p0 p1 : ByteArray} {hcr : Bool} (hinv : FlowLoopInv p cfg limit inDeg p0 p1 hcr)
    (tgt : Nat) :
    FlowLoopInv p cfg limit (flowMarkBarrier inDeg tgt) p0 p1 hcr :=
  { inDegSz     := by rw [flowMarkBarrier_size]; exact hinv.inDegSz
    p0Sz        := hinv.p0Sz
    p1Sz        := hinv.p1Sz
    entryBarr   := fun h => flowMarkBarrier_ge _ _ _ (hinv.entryBarr h)
    noCallReg   := hinv.noCallReg
    callImmBarr := fun q hq t hop =>
      ⟨fun ht => flowMarkBarrier_ge _ _ _ ((hinv.callImmBarr q hq t hop).1 ht),
       fun h1 => flowMarkBarrier_ge _ _ _ ((hinv.callImmBarr q hq t hop).2 h1)⟩
    callSysBarr := fun q hq h hop h1 => flowMarkBarrier_ge _ _ _ (hinv.callSysBarr q hq h hop h1)
    callRegBarr := fun q hq r hop h1 => flowMarkBarrier_ge _ _ _ (hinv.callRegBarr q hq r hop h1)
    rawCallBarr := fun q hq hr h1 => flowMarkBarrier_ge _ _ _ (hinv.rawCallBarr q hq hr h1)
    edgePos     := fun q hq t ht he => flowMarkBarrier_mono_pos _ _ _ (hinv.edgePos q hq t ht he)
    edgeUnique  := fun q1 h1 q2 h2 t ht e1 e2 hd =>
      hinv.edgeUnique q1 h1 q2 h2 t ht e1 e2 (flowMarkBarrier_eq_of_lt3 _ _ _ 1 (by decide) hd)
    edgeBlk1    := fun hsm q hq t ht he hd b hb hne hbl hbs hst =>
      hinv.edgeBlk1 hsm q hq t ht he (flowMarkBarrier_eq_of_lt3 _ _ _ 1 (by decide) hd) b hb hne hbl hbs hst
    edgeBlk2    := fun hsm q hq t ht he hd b hb hne hbl hbs hst =>
      hinv.edgeBlk2 hsm q hq t ht he (flowMarkBarrier_eq_of_lt3 _ _ _ 2 (by decide) hd) b hb hne hbl hbs hst }

private theorem flowRecordEdge_sizes (cfg : CfgSummary) (inDeg p0 p1 : ByteArray) (srcPc tgtPc : Nat) :
    let r := flowRecordEdge cfg inDeg p0 p1 srcPc tgtPc
    r.1.size = inDeg.size ∧ r.2.1.size = p0.size ∧ r.2.2.size = p1.size := by
  unfold flowRecordEdge
  split
  · dsimp only
    split
    · refine ⟨by simp [ByteArray.size_set!], ?_, rfl⟩
      split <;> simp [writeU32LE_size]
    · split
      · split <;> simp [ByteArray.size_set!, writeU32LE_size]
      · simp [ByteArray.size_set!]
  · exact ⟨rfl, rfl, rfl⟩

/-- Monotone preservation + new-edge soundness for a single `flowRecordEdge` step at `srcPc = limit`. -/
private theorem flowRecordEdge_step {p : PackedIrProg} {cfg : CfgSummary} {limit : Nat}
    {inDeg p0 p1 : ByteArray} {hcr : Bool} (hinv : FlowLoopInv p cfg limit inDeg p0 p1 hcr)
    (hlim : limit < p.numSlots) (tgtPc : Nat) :
    let r := flowRecordEdge cfg inDeg p0 p1 limit tgtPc
    FlowLoopInv p cfg limit r.1 r.2.1 r.2.2 hcr ∧
    (tgtPc < p.numSlots → 1 ≤ r.1.get! tgtPc) ∧
    (tgtPc < p.numSlots → r.1.get! tgtPc = 1 → ∀ q < limit, ¬ HasFlowEdge p q tgtPc) ∧
    (p.numSlots < 2 ^ 32 → tgtPc < p.numSlots → r.1.get! tgtPc = 1 →
      ∀ b, cfg.blockOfPc tgtPc = b → b ≠ noBlockId → b.toNat < cfg.numBlocks →
        b.toNat < cfg.blockStart.size → cfg.blockStart[b.toNat]!.toNat = tgtPc →
        limit = (readU32LE r.2.1 (4 * b.toNat)).toNat) ∧
    (p.numSlots < 2 ^ 32 → tgtPc < p.numSlots → r.1.get! tgtPc = 2 →
      ∀ b, cfg.blockOfPc tgtPc = b → b ≠ noBlockId → b.toNat < cfg.numBlocks →
        b.toNat < cfg.blockStart.size → cfg.blockStart[b.toNat]!.toNat = tgtPc →
        limit = (readU32LE r.2.1 (4 * b.toNat)).toNat ∨ limit = (readU32LE r.2.2 (4 * b.toNat)).toNat) ∧
    (∀ j, j ≠ tgtPc → r.1.get! j = inDeg.get! j) ∧
    (∀ b, b < cfg.numBlocks → b < cfg.blockStart.size → cfg.blockStart[b]!.toNat ≠ tgtPc →
      readU32LE r.2.1 (4 * b) = readU32LE p0 (4 * b) ∧
      readU32LE r.2.2 (4 * b) = readU32LE p1 (4 * b)) := by
  have hsz := flowRecordEdge_sizes cfg inDeg p0 p1 limit tgtPc
  unfold flowRecordEdge
  by_cases ht : tgtPc < inDeg.size
  · simp only [ht, ↓reduceIte]
    have htn : tgtPc < p.numSlots := by rw [← hinv.inDegSz]; exact ht
    let dstBlk := cfg.blockOfPc tgtPc
    let validBlk : Bool :=
      dstBlk != noBlockId && dstBlk.toNat < cfg.numBlocks &&
      dstBlk.toNat < cfg.blockStart.size && cfg.blockStart[dstBlk.toNat]!.toNat == tgtPc
    have hvb_spec : validBlk = true →
        dstBlk ≠ noBlockId ∧ dstBlk.toNat < cfg.numBlocks ∧
        dstBlk.toNat < cfg.blockStart.size ∧ cfg.blockStart[dstBlk.toNat]!.toNat = tgtPc := by
      intro hv
      simp only [validBlk, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hv
      exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2, hv.2⟩
    have hdisjBlk : ∀ (b : Nat), b < cfg.numBlocks → b < cfg.blockStart.size →
        cfg.blockStart[b]!.toNat ≠ tgtPc → validBlk = true → 4 * dstBlk.toNat + 4 ≤ 4 * b ∨ 4 * b + 4 ≤ 4 * dstBlk.toNat := by
      intro b _ _ hne hv
      have hs := hvb_spec hv
      have hnb : dstBlk.toNat ≠ b := fun heq => hne (by rw [← heq]; exact hs.2.2.2)
      omega
    have hlim32 : p.numSlots < 2 ^ 32 → limit.toUInt32.toNat = limit := fun hsm => by
      simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show limit < 2 ^ 32 by omega)]
    by_cases hd0 : (inDeg.get! tgtPc == 0) = true
    · simp only [hd0, ↓reduceIte]
      have hd0' : inDeg.get! tgtPc = 0 := beq_iff_eq.mp hd0
      have hnoEdgePrev : ∀ q < limit, ¬ HasFlowEdge p q tgtPc := fun q hq he => by
        have hpos := hinv.edgePos q hq tgtPc htn he
        rw [hd0'] at hpos; exact absurd hpos (by decide)
      have hge3 : ∀ j, inDeg.get! j ≥ 3 → (inDeg.set! tgtPc 1).get! j ≥ 3 := fun j hj => by
        by_cases he : j = tgtPc
        · subst he; rw [hd0'] at hj; exact absurd hj (by decide)
        · rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm he)]; exact hj
      have hpos1 : ∀ j, 1 ≤ inDeg.get! j → 1 ≤ (inDeg.set! tgtPc 1).get! j := fun j hj => by
        by_cases he : j = tgtPc
        · subst he; rw [byteArray_get!_set!_self_pb _ _ _ ht]; decide
        · rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm he)]; exact hj
      have hp0Other : ∀ b, b < cfg.numBlocks → b < cfg.blockStart.size →
          cfg.blockStart[b]!.toNat ≠ tgtPc →
          readU32LE (if validBlk && 4 * dstBlk.toNat + 4 ≤ p0.size then writeU32LE p0 (4 * dstBlk.toNat) limit.toUInt32 else p0) (4 * b) =
            readU32LE p0 (4 * b) := fun b hb hbs hne => by
        split
        · rename_i hcond
          have hvb : validBlk = true := by simp only [Bool.and_eq_true] at hcond; exact hcond.1
          exact readU32LE_writeU32LE_disjoint p0 (4 * dstBlk.toNat) (4 * b) _ (hdisjBlk b hb hbs hne hvb)
        · rfl
      refine ⟨{
        inDegSz := by rw [ByteArray.size_set!]; exact hinv.inDegSz
        p0Sz := by split <;> simp [writeU32LE_size, hinv.p0Sz]
        p1Sz := hinv.p1Sz
        entryBarr := fun h => hge3 _ (hinv.entryBarr h)
        noCallReg := hinv.noCallReg
        callImmBarr := fun q hq t hop => ⟨fun h => hge3 _ ((hinv.callImmBarr q hq t hop).1 h), fun h => hge3 _ ((hinv.callImmBarr q hq t hop).2 h)⟩
        callSysBarr := fun q hq h hop h1 => hge3 _ (hinv.callSysBarr q hq h hop h1)
        callRegBarr := fun q hq r hop h1 => hge3 _ (hinv.callRegBarr q hq r hop h1)
        rawCallBarr := fun q hq hr h1 => hge3 _ (hinv.rawCallBarr q hq hr h1)
        edgePos := fun q hq t hlt he => hpos1 _ (hinv.edgePos q hq t hlt he)
        edgeUnique := fun q1 h1 q2 h2 t hlt e1 e2 hd => by
          by_cases he : t = tgtPc
          · subst he; exact absurd e1 (hnoEdgePrev q1 h1)
          · rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm he)] at hd
            exact hinv.edgeUnique q1 h1 q2 h2 t hlt e1 e2 hd
        edgeBlk1 := fun hsm q hq t hlt he hd b hb hne hbl hbs hst => by
          by_cases het : t = tgtPc
          · subst het; exact absurd he (hnoEdgePrev q hq)
          · rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm het)] at hd
            rw [hp0Other b.toNat hbl hbs (by omega)]
            exact hinv.edgeBlk1 hsm q hq t hlt he hd b hb hne hbl hbs hst
        edgeBlk2 := fun hsm q hq t hlt he hd b hb hne hbl hbs hst => by
          by_cases het : t = tgtPc
          · subst het; exact absurd he (hnoEdgePrev q hq)
          · rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm het)] at hd
            rw [hp0Other b.toNat hbl hbs (by omega)]
            exact hinv.edgeBlk2 hsm q hq t hlt he hd b hb hne hbl hbs hst
      }, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; rw [byteArray_get!_set!_self_pb _ _ _ ht]; decide
      · intro _ _ q hq; exact hnoEdgePrev q hq
      · intro hsm _ _ b hb hne hbl hbs hst
        have hcond : ((b != noBlockId && decide (b.toNat < cfg.numBlocks) &&
            decide (b.toNat < cfg.blockStart.size) &&
            (cfg.blockStart[b.toNat]!.toNat == tgtPc)) &&
            decide (4 * b.toNat + 4 ≤ p0.size)) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨⟨⟨hne, hbl⟩, hbs⟩, hst⟩, by rw [hinv.p0Sz]; omega⟩
        simp only [hb, hcond, ↓reduceIte]
        rw [readU32LE_writeU32LE_self p0 (4 * b.toNat) limit.toUInt32 (by rw [hinv.p0Sz]; omega), hlim32 hsm]
      · intro _ _ hd2; rw [byteArray_get!_set!_self_pb _ _ _ ht] at hd2; exact absurd hd2 (by decide)
      · intro j hne; exact byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm hne)
      · intro b hb hbs hne; exact ⟨hp0Other b hb hbs hne, trivial⟩
    · simp only [hd0, Bool.false_eq_true, ↓reduceIte]
      by_cases hd1 : (inDeg.get! tgtPc == 1) = true
      · simp only [hd1, ↓reduceIte]
        have hd1' : inDeg.get! tgtPc = 1 := beq_iff_eq.mp hd1
        split
        · rename_i hcond
          have hvb : validBlk = true := ((Bool.and_eq_true _ _).mp hcond).1
          have hp1sz : 4 * dstBlk.toNat + 4 ≤ p1.size := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
          have hge3 : ∀ j, inDeg.get! j ≥ 3 → (inDeg.set! tgtPc 2).get! j ≥ 3 := fun j hj => by
            by_cases he : j = tgtPc
            · subst he; rw [hd1'] at hj; exact absurd hj (by decide)
            · rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm he)]; exact hj
          have hpos1 : ∀ j, 1 ≤ inDeg.get! j → 1 ≤ (inDeg.set! tgtPc 2).get! j := fun j hj => by
            by_cases he : j = tgtPc
            · subst he; rw [byteArray_get!_set!_self_pb _ _ _ ht]; decide
            · rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm he)]; exact hj
          have hp1Other : ∀ b, b < cfg.numBlocks → b < cfg.blockStart.size →
              cfg.blockStart[b]!.toNat ≠ tgtPc →
              readU32LE (writeU32LE p1 (4 * dstBlk.toNat) limit.toUInt32) (4 * b) = readU32LE p1 (4 * b) :=
            fun b hb hbs hne => readU32LE_writeU32LE_disjoint p1 (4 * dstBlk.toNat) (4 * b) _ (hdisjBlk b hb hbs hne hvb)
          refine ⟨{
            inDegSz := by rw [ByteArray.size_set!]; exact hinv.inDegSz
            p0Sz := hinv.p0Sz
            p1Sz := by rw [writeU32LE_size]; exact hinv.p1Sz
            entryBarr := fun h => hge3 _ (hinv.entryBarr h)
            noCallReg := hinv.noCallReg
            callImmBarr := fun q hq t hop => ⟨fun h => hge3 _ ((hinv.callImmBarr q hq t hop).1 h), fun h => hge3 _ ((hinv.callImmBarr q hq t hop).2 h)⟩
            callSysBarr := fun q hq h hop h1 => hge3 _ (hinv.callSysBarr q hq h hop h1)
            callRegBarr := fun q hq r hop h1 => hge3 _ (hinv.callRegBarr q hq r hop h1)
            rawCallBarr := fun q hq hr h1 => hge3 _ (hinv.rawCallBarr q hq hr h1)
            edgePos := fun q hq t hlt he => hpos1 _ (hinv.edgePos q hq t hlt he)
            edgeUnique := fun q1 h1 q2 h2 t hlt e1 e2 hd => by
              by_cases he : t = tgtPc
              · subst he; rw [byteArray_get!_set!_self_pb _ _ _ ht] at hd; exact absurd hd (by decide)
              · rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm he)] at hd
                exact hinv.edgeUnique q1 h1 q2 h2 t hlt e1 e2 hd
            edgeBlk1 := fun hsm q hq t hlt he hd b hb hne hbl hbs hst => by
              by_cases het : t = tgtPc
              · subst het; rw [byteArray_get!_set!_self_pb _ _ _ ht] at hd; exact absurd hd (by decide)
              · rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm het)] at hd
                exact hinv.edgeBlk1 hsm q hq t hlt he hd b hb hne hbl hbs hst
            edgeBlk2 := fun hsm q hq t hlt he hd b hb hne hbl hbs hst => by
              by_cases het : t = tgtPc
              · subst het
                exact Or.inl (hinv.edgeBlk1 hsm q hq t hlt he hd1' b hb hne hbl hbs hst)
              · rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm het)] at hd
                rw [hp1Other b.toNat hbl hbs (by omega)]
                exact hinv.edgeBlk2 hsm q hq t hlt he hd b hb hne hbl hbs hst
          }, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro _; rw [byteArray_get!_set!_self_pb _ _ _ ht]; decide
          · intro _ hd; rw [byteArray_get!_set!_self_pb _ _ _ ht] at hd; exact absurd hd (by decide)
          · intro _ _ hd; rw [byteArray_get!_set!_self_pb _ _ _ ht] at hd; exact absurd hd (by decide)
          · intro hsm _ _ b hb hne hbl hbs hst
            right
            dsimp only
            rw [hb, readU32LE_writeU32LE_self p1 (4 * b.toNat) limit.toUInt32 (by rw [hinv.p1Sz]; omega), hlim32 hsm]
          · intro j hne; exact byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm hne)
          · intro b hb hbs hne; exact ⟨rfl, hp1Other b hb hbs hne⟩
        · have hinv' := flowMarkBarrier_inv hinv tgtPc
          have heqB : flowMarkBarrier inDeg tgtPc = inDeg.set! tgtPc 3 := by unfold flowMarkBarrier; simp [ht]
          rw [heqB] at hinv'
          refine ⟨hinv', ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro _; rw [byteArray_get!_set!_self_pb _ _ _ ht]; decide
          · intro _ hd; rw [byteArray_get!_set!_self_pb _ _ _ ht] at hd; exact absurd hd (by decide)
          · intro _ _ hd; rw [byteArray_get!_set!_self_pb _ _ _ ht] at hd; exact absurd hd (by decide)
          · intro _ _ hd; rw [byteArray_get!_set!_self_pb _ _ _ ht] at hd; exact absurd hd (by decide)
          · intro j hne; exact byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm hne)
          · intro _ _ _ _; exact ⟨rfl, rfl⟩
      · simp only [hd1, Bool.false_eq_true, ↓reduceIte]
        have hinv' := flowMarkBarrier_inv hinv tgtPc
        have heqB : flowMarkBarrier inDeg tgtPc = inDeg.set! tgtPc 3 := by unfold flowMarkBarrier; simp [ht]
        rw [heqB] at hinv'
        refine ⟨hinv', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro _; rw [byteArray_get!_set!_self_pb _ _ _ ht]; decide
        · intro _ hd; rw [byteArray_get!_set!_self_pb _ _ _ ht] at hd; exact absurd hd (by decide)
        · intro _ _ hd; rw [byteArray_get!_set!_self_pb _ _ _ ht] at hd; exact absurd hd (by decide)
        · intro _ _ hd; rw [byteArray_get!_set!_self_pb _ _ _ ht] at hd; exact absurd hd (by decide)
        · intro j hne; exact byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm hne)
        · intro _ _ _ _; exact ⟨trivial, trivial⟩
  · simp only [ht, ↓reduceIte]
    have hge : ¬ tgtPc < p.numSlots := by rw [← hinv.inDegSz]; exact ht
    refine ⟨hinv, fun h => absurd h hge, fun h => absurd h hge, fun _ h => absurd h hge,
            fun _ h => absurd h hge, fun _ _ => trivial, fun _ _ _ _ => ⟨trivial, trivial⟩⟩

/-- Extend `FlowLoopInv` from `limit` to `limit + 1` after processing a 1-target op at `limit`. -/
private theorem flowInv_extend1 {p : PackedIrProg} {cfg : CfgSummary} {limit : Nat}
    {inDeg p0 p1 : ByteArray} {hcr : Bool} (hinv : FlowLoopInv p cfg limit inDeg p0 p1 hcr)
    (hlim : limit < p.numSlots) (t1 : Nat)
    (hraw : rawTextIsCallOpcode p limit = true → limit + 1 < p.numSlots → inDeg.get! (limit + 1) ≥ 3)
    (hnoCall : ∀ r, p.getSlot limit ≠ .callReg r)
    (hnoImm : ∀ tgt, p.getSlot limit ≠ .callImm tgt)
    (hnoSys : ∀ h, p.getSlot limit ≠ .callSyscall h)
    (hedge : ∀ t, HasFlowEdge p limit t → t = t1) :
    let r := flowRecordEdge cfg inDeg p0 p1 limit t1
    FlowLoopInv p cfg (limit + 1) r.1 r.2.1 r.2.2 hcr := by
  have hs := flowRecordEdge_step hinv hlim t1
  rcases hs with ⟨hI, hpos, huniq, hblk1, hblk2, hother, hotherB⟩
  have hge3 : ∀ j, inDeg.get! j ≥ 3 → (flowRecordEdge cfg inDeg p0 p1 limit t1).1.get! j ≥ 3 := fun j hj => by
    by_cases he : j = t1
    · subst he
      by_cases hlt : j < inDeg.size
      · have hne0 : (inDeg.get! j == 0) = false := by
          cases hb : (inDeg.get! j == 0) with | false => rfl | true => have := beq_iff_eq.mp hb; rw [this] at hj; exact absurd hj (by decide)
        have hne1 : (inDeg.get! j == 1) = false := by
          cases hb : (inDeg.get! j == 1) with | false => rfl | true => have := beq_iff_eq.mp hb; rw [this] at hj; exact absurd hj (by decide)
        unfold flowRecordEdge; simp only [hlt, ↓reduceIte, hne0, hne1, Bool.false_eq_true]
        rw [byteArray_get!_set!_self_pb _ _ _ hlt]; decide
      · unfold flowRecordEdge; simp only [hlt, ↓reduceIte]; exact hj
    · rw [hother j he]; exact hj
  refine {
    inDegSz := hI.inDegSz, p0Sz := hI.p0Sz, p1Sz := hI.p1Sz, entryBarr := hI.entryBarr
    noCallReg := fun h q hq r => by
      by_cases he : q = limit
      · subst he; exact hnoCall r
      · exact hI.noCallReg h q (by omega) r
    callImmBarr := fun q hq t hop => by
      by_cases he : q = limit
      · subst he; exact absurd hop (hnoImm t)
      · exact hI.callImmBarr q (by omega) t hop
    callSysBarr := fun q hq h hop => by
      by_cases he : q = limit
      · subst he; exact absurd hop (hnoSys h)
      · exact hI.callSysBarr q (by omega) h hop
    callRegBarr := fun q hq r hop => by
      by_cases he : q = limit
      · subst he; exact absurd hop (hnoCall r)
      · exact hI.callRegBarr q (by omega) r hop
    rawCallBarr := fun q hq hr h1 => by
      by_cases he : q = limit
      · subst he; exact hge3 _ (hraw hr h1)
      · exact hI.rawCallBarr q (by omega) hr h1
    edgePos := fun q hq t ht he => by
      by_cases hql : q = limit
      · subst hql; rw [hedge t he]; exact hpos (by rw [← hedge t he]; exact ht)
      · exact hI.edgePos q (by omega) t ht he
    edgeUnique := fun q1 h1 q2 h2 t ht e1 e2 hd => by
      by_cases hq1 : q1 = limit
      · subst hq1
        by_cases hq2 : q2 = q1
        · exact hq2.symm
        · have ht1 := hedge t e1; subst ht1
          exact absurd e2 (huniq ht hd q2 (by omega))
      · by_cases hq2 : q2 = limit
        · subst hq2
          have ht1 := hedge t e2; subst ht1
          exact absurd e1 (huniq ht hd q1 (by omega))
        · exact hI.edgeUnique q1 (by omega) q2 (by omega) t ht e1 e2 hd
    edgeBlk1 := fun hsm q hq t ht he hd b hb hne hbl hbs hst => by
      by_cases hql : q = limit
      · subst hql; have ht1 := hedge t he; subst ht1
        exact hblk1 hsm ht hd b hb hne hbl hbs hst
      · exact hI.edgeBlk1 hsm q (by omega) t ht he hd b hb hne hbl hbs hst
    edgeBlk2 := fun hsm q hq t ht he hd b hb hne hbl hbs hst => by
      by_cases hql : q = limit
      · subst hql; have ht1 := hedge t he; subst ht1
        exact hblk2 hsm ht hd b hb hne hbl hbs hst
      · exact hI.edgeBlk2 hsm q (by omega) t ht he hd b hb hne hbl hbs hst
  }

/-- Extend `FlowLoopInv` from `limit` to `limit + 1` after processing a 2-target op (`t1`, `t2`) at `limit`. -/
private theorem flowInv_extend2 {p : PackedIrProg} {cfg : CfgSummary} {limit : Nat}
    {inDeg p0 p1 : ByteArray} {hcr : Bool} (hinv : FlowLoopInv p cfg limit inDeg p0 p1 hcr)
    (hlim : limit < p.numSlots) (t1 t2 : Nat)
    (hraw : rawTextIsCallOpcode p limit = true → limit + 1 < p.numSlots → inDeg.get! (limit + 1) ≥ 3)
    (hnoCall : ∀ r, p.getSlot limit ≠ .callReg r)
    (hnoImm : ∀ tgt, p.getSlot limit ≠ .callImm tgt)
    (hnoSys : ∀ h, p.getSlot limit ≠ .callSyscall h)
    (hedge : ∀ t, HasFlowEdge p limit t → t = t1 ∨ t = t2) :
    let r1 := flowRecordEdge cfg inDeg p0 p1 limit t1
    let r := if t2 == t1 then r1 else flowRecordEdge cfg r1.1 r1.2.1 r1.2.2 limit t2
    FlowLoopInv p cfg (limit + 1) r.1 r.2.1 r.2.2 hcr := by
  by_cases hsame : (t2 == t1) = true
  · simp only [hsame, ↓reduceIte]
    have ht21 : t2 = t1 := beq_iff_eq.mp hsame
    exact flowInv_extend1 hinv hlim t1 hraw hnoCall hnoImm hnoSys
      (fun t he => by rcases hedge t he with rfl | rfl; exact rfl; exact ht21)
  · simp only [hsame, Bool.false_eq_true, ↓reduceIte]
    have hne12 : t2 ≠ t1 := fun h => hsame (beq_iff_eq.mpr h)
    have hs1 := flowRecordEdge_step hinv hlim t1
    rcases hs1 with ⟨hI1, hpos1, huniq1, hblk1_1, hblk2_1, hother1, _⟩
    have hs2 := flowRecordEdge_step hI1 hlim t2
    rcases hs2 with ⟨hI2, hpos2, huniq2, hblk1_2, hblk2_2, hother2, hotherB2⟩
    have hge3_step : ∀ (buf a b : ByteArray) (t j : Nat), buf.get! j ≥ 3 →
        (flowRecordEdge cfg buf a b limit t).1.get! j ≥ 3 := fun buf a b t j hj => by
      by_cases he : j = t
      · subst he
        by_cases hlt : j < buf.size
        · have hne0 : (buf.get! j == 0) = false := by
            cases hb : (buf.get! j == 0) with | false => rfl | true => have := beq_iff_eq.mp hb; rw [this] at hj; exact absurd hj (by decide)
          have hne1 : (buf.get! j == 1) = false := by
            cases hb : (buf.get! j == 1) with | false => rfl | true => have := beq_iff_eq.mp hb; rw [this] at hj; exact absurd hj (by decide)
          unfold flowRecordEdge; simp only [hlt, ↓reduceIte, hne0, hne1, Bool.false_eq_true]
          rw [byteArray_get!_set!_self_pb _ _ _ hlt]; decide
        · unfold flowRecordEdge; simp only [hlt, ↓reduceIte]; exact hj
      · unfold flowRecordEdge; split
        · dsimp only; split
          · rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm he)]; exact hj
          · split
            · split <;> (rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm he)]; exact hj)
            · rw [byteArray_get!_set!_ne_pb _ _ _ _ (Ne.symm he)]; exact hj
        · exact hj
    refine {
      inDegSz := hI2.inDegSz, p0Sz := hI2.p0Sz, p1Sz := hI2.p1Sz, entryBarr := hI2.entryBarr
      noCallReg := fun h q hq r => by
        by_cases he : q = limit
        · subst he; exact hnoCall r
        · exact hI2.noCallReg h q (by omega) r
      callImmBarr := fun q hq t hop => by
        by_cases he : q = limit
        · subst he; exact absurd hop (hnoImm t)
        · exact hI2.callImmBarr q (by omega) t hop
      callSysBarr := fun q hq h hop => by
        by_cases he : q = limit
        · subst he; exact absurd hop (hnoSys h)
        · exact hI2.callSysBarr q (by omega) h hop
      callRegBarr := fun q hq r hop => by
        by_cases he : q = limit
        · subst he; exact absurd hop (hnoCall r)
        · exact hI2.callRegBarr q (by omega) r hop
      rawCallBarr := fun q hq hr h1 => by
        by_cases he : q = limit
        · subst he; exact hge3_step _ _ _ _ _ (hge3_step _ _ _ _ _ (hraw hr h1))
        · exact hI2.rawCallBarr q (by omega) hr h1
      edgePos := fun q hq t ht he => by
        by_cases hql : q = limit
        · subst hql
          rcases hedge t he with rfl | rfl
          · rw [hother2 t (Ne.symm hne12)]; exact hpos1 ht
          · exact hpos2 ht
        · exact hI2.edgePos q (by omega) t ht he
      edgeUnique := fun q1 h1 q2 h2 t ht e1 e2 hd => by
        by_cases hq1 : q1 = limit
        · subst hq1
          by_cases hq2 : q2 = q1
          · exact hq2.symm
          · rcases hedge t e1 with rfl | rfl
            · rw [hother2 t (Ne.symm hne12)] at hd
              exact absurd e2 (huniq1 ht hd q2 (by omega))
            · exact absurd e2 (huniq2 ht hd q2 (by omega))
        · by_cases hq2 : q2 = limit
          · subst hq2
            rcases hedge t e2 with rfl | rfl
            · rw [hother2 t (Ne.symm hne12)] at hd
              exact absurd e1 (huniq1 ht hd q1 (by omega))
            · exact absurd e1 (huniq2 ht hd q1 (by omega))
          · exact hI2.edgeUnique q1 (by omega) q2 (by omega) t ht e1 e2 hd
      edgeBlk1 := fun hsm q hq t ht he hd b hb hne hbl hbs hst => by
        by_cases hql : q = limit
        · subst hql
          rcases hedge t he with rfl | rfl
          · rw [hother2 t (Ne.symm hne12)] at hd
            rw [(hotherB2 b.toNat hbl hbs (by omega)).1]
            exact hblk1_1 hsm ht hd b hb hne hbl hbs hst
          · exact hblk1_2 hsm ht hd b hb hne hbl hbs hst
        · exact hI2.edgeBlk1 hsm q (by omega) t ht he hd b hb hne hbl hbs hst
      edgeBlk2 := fun hsm q hq t ht he hd b hb hne hbl hbs hst => by
        by_cases hql : q = limit
        · subst hql
          rcases hedge t he with rfl | rfl
          · rw [hother2 t (Ne.symm hne12)] at hd
            rw [(hotherB2 b.toNat hbl hbs (by omega)).1, (hotherB2 b.toNat hbl hbs (by omega)).2]
            exact hblk2_1 hsm ht hd b hb hne hbl hbs hst
          · exact hblk2_2 hsm ht hd b hb hne hbl hbs hst
        · exact hI2.edgeBlk2 hsm q (by omega) t ht he hd b hb hne hbl hbs hst
    }

private theorem stepFlowSlot_inv (p : PackedIrProg) (cfg : CfgSummary) (q : Nat)
    (inDeg p0 p1 : ByteArray) (hcr : Bool) (hql : q < p.numSlots)
    (hinv : FlowLoopInv p cfg q inDeg p0 p1 hcr) :
    let step := stepFlowSlot p cfg q inDeg p0 p1 hcr
    FlowLoopInv p cfg (q + 1) step.1 step.2.1 step.2.2.1 step.2.2.2 := by
  unfold stepFlowSlot flowRecordTwo
  let inDeg0 := if rawTextIsCallOpcode p q then flowMarkBarrier inDeg (q + 1) else inDeg
  have hinv0 : FlowLoopInv p cfg q inDeg0 p0 p1 hcr := by
    dsimp only [inDeg0]; split
    · exact flowMarkBarrier_inv hinv (q + 1)
    · exact hinv
  have hraw0 : rawTextIsCallOpcode p q = true → q + 1 < p.numSlots → inDeg0.get! (q + 1) ≥ 3 := by
    intro hr h1; dsimp only [inDeg0]; simp only [hr, ↓reduceIte]
    rw [flowMarkBarrier_self inDeg (q + 1) (by rw [hinv.inDegSz]; exact h1)]; decide
  have hstepNoEdge : ∀ (inD' : ByteArray) (hcr' : Bool),
      FlowLoopInv p cfg q inD' p0 p1 hcr' →
      (hcr' = false → ∀ r, p.getSlot q ≠ .callReg r) →
      (∀ tgt, p.getSlot q = .callImm tgt →
        (tgt.toNat < p.numSlots → inD'.get! tgt.toNat ≥ 3) ∧
        (q + 1 < p.numSlots → inD'.get! (q + 1) ≥ 3)) →
      (∀ h, p.getSlot q = .callSyscall h → q + 1 < p.numSlots → inD'.get! (q + 1) ≥ 3) →
      (∀ r, p.getSlot q = .callReg r → q + 1 < p.numSlots → inD'.get! (q + 1) ≥ 3) →
      (rawTextIsCallOpcode p q = true → q + 1 < p.numSlots → inD'.get! (q + 1) ≥ 3) →
      (∀ t, ¬ HasFlowEdge p q t) →
      FlowLoopInv p cfg (q + 1) inD' p0 p1 hcr' := fun inD' hcr' hI hnc hci hcs hcrB hrb hne =>
    { inDegSz := hI.inDegSz, p0Sz := hI.p0Sz, p1Sz := hI.p1Sz, entryBarr := hI.entryBarr
      noCallReg := fun h q' hq' r => by
        by_cases he : q' = q
        · subst he; exact hnc h r
        · exact hI.noCallReg h q' (by omega) r
      callImmBarr := fun q' hq' t hop => by
        by_cases he : q' = q
        · subst he; exact hci t hop
        · exact hI.callImmBarr q' (by omega) t hop
      callSysBarr := fun q' hq' h hop => by
        by_cases he : q' = q
        · subst he; exact hcs h hop
        · exact hI.callSysBarr q' (by omega) h hop
      callRegBarr := fun q' hq' r hop => by
        by_cases he : q' = q
        · subst he; exact hcrB r hop
        · exact hI.callRegBarr q' (by omega) r hop
      rawCallBarr := fun q' hq' hr => by
        by_cases he : q' = q
        · subst he; exact hrb hr
        · exact hI.rawCallBarr q' (by omega) hr
      edgePos := fun q' hq' t ht he => by
        by_cases hqq : q' = q
        · subst hqq; exact absurd he (hne t)
        · exact hI.edgePos q' (by omega) t ht he
      edgeUnique := fun q1 h1 q2 h2 t ht e1 e2 hd => by
        by_cases hq1 : q1 = q
        · subst hq1; exact absurd e1 (hne t)
        · by_cases hq2 : q2 = q
          · subst hq2; exact absurd e2 (hne t)
          · exact hI.edgeUnique q1 (by omega) q2 (by omega) t ht e1 e2 hd
      edgeBlk1 := fun hsm q' hq' t ht he => by
        by_cases hqq : q' = q
        · subst hqq; exact absurd he (hne t)
        · exact hI.edgeBlk1 hsm q' (by omega) t ht he
      edgeBlk2 := fun hsm q' hq' t ht he => by
        by_cases hqq : q' = q
        · subst hqq; exact absurd he (hne t)
        · exact hI.edgeBlk2 hsm q' (by omega) t ht he }
  generalize hop : p.getSlot q = op
  cases op with
  | empty | exit =>
    exact hstepNoEdge inDeg0 hcr hinv0 (fun _ _ h => by rw [hop] at h; cases h) (fun _ h => by rw [hop] at h; cases h)
      (fun _ h => by rw [hop] at h; cases h) (fun _ h => by rw [hop] at h; cases h) hraw0 (fun t he => by simp [HasFlowEdge, hop] at he)
  | callImm tgt =>
    refine hstepNoEdge _ hcr (flowMarkBarrier_inv (flowMarkBarrier_inv hinv0 tgt.toNat) (q + 1))
      (fun _ _ h => by rw [hop] at h; cases h) ?_ (fun _ h => by rw [hop] at h; cases h) (fun _ h => by rw [hop] at h; cases h)
      (fun hr h1 => flowMarkBarrier_ge _ _ _ (flowMarkBarrier_ge _ _ _ (hraw0 hr h1)))
      (fun t he => by simp [HasFlowEdge, hop] at he)
    intro t ht; rw [hop] at ht; injection ht with ht; subst ht
    refine ⟨fun hlt => flowMarkBarrier_ge _ _ _ (by rw [flowMarkBarrier_self _ _ (by rw [hinv0.inDegSz]; exact hlt)]; decide),
            fun h1 => by rw [flowMarkBarrier_self _ _ (by rw [flowMarkBarrier_size, hinv0.inDegSz]; exact h1)]; decide⟩
  | callSyscall h =>
    refine hstepNoEdge _ hcr (flowMarkBarrier_inv hinv0 (q + 1))
      (fun _ _ h => by rw [hop] at h; cases h) (fun _ h => by rw [hop] at h; cases h) ?_ (fun _ h => by rw [hop] at h; cases h)
      (fun hr h1 => flowMarkBarrier_ge _ _ _ (hraw0 hr h1))
      (fun t he => by simp [HasFlowEdge, hop] at he)
    intro _ _ h1; rw [flowMarkBarrier_self _ _ (by rw [hinv0.inDegSz]; exact h1)]; decide
  | callReg r =>
    have hItrue : FlowLoopInv p cfg q (flowMarkBarrier inDeg0 (q + 1)) p0 p1 true :=
      let h1 := flowMarkBarrier_inv hinv0 (q + 1)
      { h1 with noCallReg := fun h => by cases h }
    refine hstepNoEdge _ true hItrue (fun h => by cases h) (fun _ h => by rw [hop] at h; cases h)
      (fun _ h => by rw [hop] at h; cases h) ?_ (fun hr h1 => flowMarkBarrier_ge _ _ _ (hraw0 hr h1))
      (fun t he => by simp [HasFlowEdge, hop] at he)
    intro _ _ h1; rw [flowMarkBarrier_self _ _ (by rw [hinv0.inDegSz]; exact h1)]; decide
  | ja off =>
    exact flowInv_extend1 hinv0 hql (jumpTargetPc q off) hraw0
      (fun _ h => by rw [hop] at h; cases h) (fun _ h => by rw [hop] at h; cases h)
      (fun _ h => by rw [hop] at h; cases h) (fun t he => by simpa [HasFlowEdge, hop] using he)
  | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
    exact flowInv_extend2 hinv0 hql (jumpTargetPc q off) (q + 1) hraw0
      (fun _ h => by rw [hop] at h; cases h) (fun _ h => by rw [hop] at h; cases h)
      (fun _ h => by rw [hop] at h; cases h) (fun t he => by simpa [HasFlowEdge, hop] using he)
  | fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
    exact flowInv_extend2 hinv0 hql (jumpTargetPc (q + 1) brOff) (q + 2) hraw0
      (fun _ h => by rw [hop] at h; cases h) (fun _ h => by rw [hop] at h; cases h)
      (fun _ h => by rw [hop] at h; cases h) (fun t he => by simpa [HasFlowEdge, hop] using he)
  | macroOp kind span _ _ _ _ _ _ _ arg1 =>
    cases kind with
    | pubkeyEqBranch =>
      let stride : Nat := if span == 0 then 1 else span.toNat
      exact flowInv_extend2 hinv0 hql
        (((q : Int) + (stride : Int) + (Int16.ofUInt16 arg1.toUInt16).toInt).toNat)
        (q + stride) hraw0
        (fun _ h => by rw [hop] at h; cases h) (fun _ h => by rw [hop] at h; cases h)
        (fun _ h => by rw [hop] at h; cases h)
        (fun t he => by simp only [HasFlowEdge, hop] at he; exact he)
    | _ =>
      exact flowInv_extend1 hinv0 hql (q + (IrOpView.macroOp _ span _ _ _ _ _ _ _ arg1).slotSpan) hraw0
        (fun _ h => by rw [hop] at h; cases h) (fun _ h => by rw [hop] at h; cases h)
        (fun _ h => by rw [hop] at h; cases h) (fun t he => by simpa [HasFlowEdge, hop] using he)
  | _ =>
    exact flowInv_extend1 hinv0 hql (q + (IrOpView.slotSpan _)) hraw0
      (fun _ h => by rw [hop] at h; cases h) (fun _ h => by rw [hop] at h; cases h)
      (fun _ h => by rw [hop] at h; cases h) (fun t he => by simpa [HasFlowEdge, hop] using he)

private theorem scanFlowLoop_inv (p : PackedIrProg) (cfg : CfgSummary) :
    ∀ rem q inDeg p0 p1 hcr,
      q + rem ≤ p.numSlots →
      FlowLoopInv p cfg q inDeg p0 p1 hcr →
      let r := scanFlowLoop p cfg rem q inDeg p0 p1 hcr
      FlowLoopInv p cfg (q + rem) r.1 r.2.1 r.2.2.1 r.2.2.2
  | 0, _, _, _, _, _, _, hinv => hinv
  | rem + 1, q, inDeg, p0, p1, hcr, hle, hinv => by
    unfold scanFlowLoop
    have hstep := stepFlowSlot_inv p cfg q inDeg p0 p1 hcr (by omega) hinv
    have ih := scanFlowLoop_inv p cfg rem (q + 1) _ _ _ _ (by omega) hstep
    rw [show q + (rem + 1) = q + 1 + rem by omega]
    exact ih

/-- **Universal Soundness of `buildExactFlow` (`buildExactFlow_sound`):**
    Zero runtime validators, holds for EVERY `p : PackedIrProg` and EVERY `cfg : CfgSummary`! -/
theorem buildExactFlow_sound (p : PackedIrProg) (cfg : CfgSummary) :
    ExactFlowSound p cfg (buildExactFlow p cfg) := by
  have hinit : FlowLoopInv p cfg 0
      (flowMarkBarrier (zeroByteArray p.numSlots) p.entryPc)
      (zeroByteArray (4 * cfg.numBlocks))
      (secondPredSlab cfg.numBlocks) false :=
    { inDegSz     := by rw [flowMarkBarrier_size, zeroByteArray_size]
      p0Sz        := zeroByteArray_size _
      p1Sz        := zeroByteArray_size _
      entryBarr   := fun h => by
        rw [flowMarkBarrier_self _ _ (by rw [zeroByteArray_size]; exact h)]; decide
      noCallReg   := fun _ _ h => by omega
      callImmBarr := fun _ h => by omega
      callSysBarr := fun _ h => by omega
      callRegBarr := fun _ h => by omega
      rawCallBarr := fun _ h => by omega
      edgePos     := fun _ h => by omega
      edgeUnique  := fun _ h => by omega
      edgeBlk1    := fun _ _ h => by omega
      edgeBlk2    := fun _ h => by omega }
  have hres := scanFlowLoop_inv p cfg p.numSlots 0 _ _ _ false (by omega) hinit
  simp only [Nat.zero_add] at hres
  refine {
    inDegSz     := hres.inDegSz
    p0Sz        := hres.p0Sz
    p1Sz        := hres.p1Sz
    entryBarr   := fun h => by
      unfold ExactFlow.inDegOf buildExactFlow; simp only [hres.inDegSz, h, ↓reduceIte]; exact hres.entryBarr h
    noCallReg   := hres.noCallReg
    callImmBarr := fun q hq t hop =>
      ⟨fun ht => by unfold ExactFlow.inDegOf buildExactFlow; simp only [hres.inDegSz, ht, ↓reduceIte]; exact (hres.callImmBarr q hq t hop).1 ht,
       fun h1 => by unfold ExactFlow.inDegOf buildExactFlow; simp only [hres.inDegSz, h1, ↓reduceIte]; exact (hres.callImmBarr q hq t hop).2 h1⟩
    callSysBarr := fun q hq h hop h1 => by
      unfold ExactFlow.inDegOf buildExactFlow; simp only [hres.inDegSz, h1, ↓reduceIte]; exact hres.callSysBarr q hq h hop h1
    callRegBarr := fun q hq r hop h1 => by
      unfold ExactFlow.inDegOf buildExactFlow; simp only [hres.inDegSz, h1, ↓reduceIte]; exact hres.callRegBarr q hq r hop h1
    rawCallBarr := fun q hq hr h1 => by
      unfold ExactFlow.inDegOf buildExactFlow; simp only [hres.inDegSz, h1, ↓reduceIte]; exact hres.rawCallBarr q hq hr h1
    edgePos := fun q hq t ht he => by
      unfold ExactFlow.inDegOf buildExactFlow; simp only [hres.inDegSz, ht, ↓reduceIte]; exact hres.edgePos q hq t ht he
    edgeUnique := fun q1 h1 q2 h2 t ht e1 e2 hd => by
      unfold ExactFlow.inDegOf buildExactFlow at hd; simp only [hres.inDegSz, ht, ↓reduceIte] at hd
      exact hres.edgeUnique q1 h1 q2 h2 t ht e1 e2 hd
    edgeBlk1 := fun hsm q hq t ht he hd b hb hne hbl hbs hst => by
      unfold ExactFlow.inDegOf buildExactFlow at hd; simp only [hres.inDegSz, ht, ↓reduceIte] at hd
      have hp0lt : 4 * b.toNat + 4 ≤ (buildExactFlow p cfg).blkPredPc0.size := by
        change 4 * b.toNat + 4 ≤ (scanFlowLoop p cfg p.numSlots 0 _ _ _ false).2.1.size
        rw [hres.p0Sz]; omega
      unfold ExactFlow.predPc0Of
      simp only [hp0lt, ↓reduceIte]
      exact hres.edgeBlk1 hsm q hq t ht he hd b hb hne hbl hbs hst
    edgeBlk2 := fun hsm q hq t ht he hd b hb hne hbl hbs hst => by
      unfold ExactFlow.inDegOf buildExactFlow at hd; simp only [hres.inDegSz, ht, ↓reduceIte] at hd
      have hp0lt : 4 * b.toNat + 4 ≤ (buildExactFlow p cfg).blkPredPc0.size := by
        change 4 * b.toNat + 4 ≤ (scanFlowLoop p cfg p.numSlots 0 _ _ _ false).2.1.size
        rw [hres.p0Sz]; omega
      have hp1lt : 4 * b.toNat + 4 ≤ (buildExactFlow p cfg).blkPredPc1.size := by
        change 4 * b.toNat + 4 ≤ (scanFlowLoop p cfg p.numSlots 0 _ _ _ false).2.2.1.size
        rw [hres.p1Sz]; omega
      unfold ExactFlow.predPc0Of ExactFlow.predPc1Of
      simp only [hp0lt, hp1lt, ↓reduceIte]
      exact hres.edgeBlk2 hsm q hq t ht he hd b hb hne hbl hbs hst
  }

/-! ## 5. `stepOpView` Program Congruence, Flow Edges, & Frame Preservation -/

/-- Congruence of `stepOpView` when `p'` and `p` share headers, `.empty` positions, and any
    `.macroOp` tail slots (`pc + 1`, `pc + 3`). -/
theorem stepOpView_congr_prog (p' p : PackedIrProg) (sys : SyscallHandler) (op : IrOpView)
    (st : PackedIrState) (coldNext : Bool)
    (hhdr : ProgHeaderEq p' p)
    (hemp : ∀ q, (p'.getSlot q == .empty) = (p.getSlot q == .empty))
    (htail : (∃ kind sp ct ca r0 r1 r2 r3 a0 a1, op = .macroOp kind sp ct ca r0 r1 r2 r3 a0 a1) →
      p'.getSlot (st.vm.pc + 1) = p.getSlot (st.vm.pc + 1) ∧
      p'.getSlot (st.vm.pc + 3) = p.getSlot (st.vm.pc + 3)) :
    stepOpView p' sys op st coldNext = stepOpView p sys op st coldNext := by
  have hL : ∀ x, p'.isLeader x = p.isLeader x := hhdr.isLeader_eq
  cases op with
  | macroOp kind sp ct ca r0 r1 r2 r3 a0 a1 =>
    have ⟨ht1, ht3⟩ := htail ⟨kind, sp, ct, ca, r0, r1, r2, r3, a0, a1, rfl⟩
    unfold stepOpView stepMacroOp
    cases kind <;> simp only [hhdr.cfg_eq, ht1, ht3, stepWinStorePairCold]
  | _ =>
    unfold stepOpView
    simp only [hhdr.version_eq, hhdr.cfg_eq, hhdr.numSlots_eq, hL, hemp]

/-- Every non-call / non-exit step of `stepOpView` reaches a `HasFlowEdge` successor PC. -/
theorem stepOpView_hasFlowEdge (p : PackedIrProg) (sys : SyscallHandler)
    (st st' : PackedIrState) (q : Nat) (hq : st.vm.pc = q)
    (hni : ∀ tgt, p.getSlot q ≠ .callImm tgt)
    (hns : ∀ h, p.getSlot q ≠ .callSyscall h)
    (hnr : ∀ r, p.getSlot q ≠ .callReg r)
    (hne : p.getSlot q ≠ .exit) :
    (stepOpView p sys (p.getSlot q) st false = .cont st' → HasFlowEdge p q st'.vm.pc) ∧
    (∀ e sv, stepOpView p sys (p.getSlot q) st false = .contSpan e st' sv → HasFlowEdge p q st'.vm.pc) := by
  subst hq
  cases hop : p.getSlot st.vm.pc with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd hop (hni tgt)
  | callSyscall h => exact absurd hop (hns h)
  | callReg r => exact absurd hop (hnr r)
  | exit => exact absurd hop hne
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _ =>
    simp only [stepOpView, HasFlowEdge, hop]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; rfl
  | endian _ _ | lddw _ _ | frameBump _ =>
    simp only [stepOpView, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; rfl
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; unfold PackedIrState.setWin; split <;> rfl
  | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ | fastFrameLoad _ _ _
  | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinLoad _ _ _ _ _ _ | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView, HasFlowEdge, hop]
    split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; rfl
  | ja off =>
    simp only [stepOpView, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; rfl
  | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
    simp only [stepOpView, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h
    dsimp only [PackedIrState.clearWins]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  | nop c =>
    simp only [stepOpView, stepMacroFixed, stepMacroCond, HasFlowEdge, hop]
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; rfl
      · cases h
    · split at h; · split at h <;> cases h
      split at h; · cases h
      · injection h with _ h _; subst h; rfl
  | fusedCmpBranch _ _ _ _ _ _ brOff _ _ =>
    simp only [stepOpView, HasFlowEdge, hop, IrOpView.slotSpan]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h
    dsimp only [PackedIrState.clearWins]
    split <;> split
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  | macroOp kind span _ _ _ _ _ _ arg0 arg1 =>
    have hmc : ∀ {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState},
        (stepMacroCond st cost oocPc nextSt = .cont st' → st'.vm.pc = nextSt.vm.pc) ∧
        (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv → st'.vm.pc = nextSt.vm.pc) := by
      intro cost oocPc nextSt
      refine ⟨fun h => ?_, fun _ _ h => ?_⟩
      · unfold stepMacroCond at h; dsimp only at h; split at h; · split at h <;> cases h
        split at h; · injection h with h; subst h; rfl
        · cases h
      · unfold stepMacroCond at h; dsimp only at h; split at h; · split at h <;> cases h
        split at h; · cases h
        · injection h with _ h _; subst h; rfl
    have hmf : ∀ {slotIdx : Nat} {code : ExitCode} {fvm : VmState} {memAt : Nat → GuestMem} {P : Prop},
        (stepMacroFaultAt st slotIdx code fvm memAt = .cont st' → P) ∧
        (∀ e sv, stepMacroFaultAt st slotIdx code fvm memAt = .contSpan e st' sv → P) := by
      intro _ _ _ _ _
      refine ⟨fun h => ?_, fun _ _ h => ?_⟩
      · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
      · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
    simp only [stepOpView, stepMacroOp, HasFlowEdge, hop, IrOpView.slotSpan]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      dsimp only [stepMacroFixed]; exact hmc
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      dsimp only; exact hmc
    | constUdiv64 =>
      dsimp only [stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc
    | constUdiv32 =>
      dsimp only [stepMacroFixed]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · exact hmc
    | pubkeyEqBranch =>
      dsimp only
      let stride : Nat := if span == 0 then 1 else span.toNat
      have hdest : ∀ (taken : Bool),
          (if taken then ((st.vm.pc : Int) + (stride : Int) +
              (Int16.ofUInt16 arg1.toUInt16).toInt).toNat
           else st.vm.pc + stride) =
            ((st.vm.pc : Int) + (stride : Int) +
              (Int16.ofUInt16 arg1.toUInt16).toInt).toNat ∨
          (if taken then ((st.vm.pc : Int) + (stride : Int) +
              (Int16.ofUInt16 arg1.toUInt16).toInt).toNat
           else st.vm.pc + stride) =
            st.vm.pc + stride := fun taken => by
        cases taken <;> simp
      split
      · split
        · refine ⟨fun h => ?_, fun _ _ h => ?_⟩
          · rw [hmc.1 h]; exact hdest _
          · rw [hmc.2 _ _ h]; exact hdest _
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · split
        · split
          · refine ⟨fun h => ?_, fun _ _ h => ?_⟩
            · rw [hmc.1 h]; exact hdest _
            · rw [hmc.2 _ _ h]; exact hdest _
          all_goals exact hmf
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | winLoadPair64 =>
      dsimp only
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact hmf
      refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
      injection h with _ h _; subst h; rfl
    | winStorePair64 =>
      dsimp only
      have hcold : ∀ {r1 r2 : UInt8} {nextPc : Nat},
          (stepWinStorePairCold p st r1 r2 nextPc = .cont st' → st'.vm.pc = nextPc) ∧
          (∀ e sv, stepWinStorePairCold p st r1 r2 nextPc = .contSpan e st' sv → st'.vm.pc = nextPc) := by
        intro r1 r2 nextPc; unfold stepWinStorePairCold
        cases p.getSlot (st.vm.pc + 1) with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
            split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
            split; · exact hmf
            refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
            injection h with _ h _; subst h; rfl
          | _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        | _ => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split
      · split
        · split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
          refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
          injection h with _ h _; subst h; rfl
        · exact hcold
      · exact hcold

theorem stepOpView_nonCall_preserves_frames_and_cold (p : PackedIrProg) (sys : SyscallHandler)
    (op : IrOpView) {st st' : PackedIrState} (hcold : st.coldMidBlock = false)
    (hni : ∀ tgt, op ≠ .callImm tgt) (hns : ∀ h, op ≠ .callSyscall h)
    (hnr : ∀ r, op ≠ .callReg r) (hnx : op ≠ .exit) :
    (stepOpView p sys op st false = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
    (∀ e sv, stepOpView p sys op st false = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
  have hmc : ∀ {cost : Nat} {oocPc : Nat → Nat} {nextSt : PackedIrState},
      nextSt.coldMidBlock = false → nextSt.vm.frames = st.vm.frames →
      (stepMacroCond st cost oocPc nextSt = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
      (∀ e sv, stepMacroCond st cost oocPc nextSt = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
    intro cost oocPc nextSt hnc hnf
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · injection h with h; subst h; exact ⟨hnc, hnf⟩
      cases h
    · dsimp only [stepMacroCond] at h; split at h; · split at h <;> cases h
      split at h; · cases h
      injection h with _ h _; subst h; exact ⟨hnc, hnf⟩
  have hmf : ∀ {slotIdx : Nat} {code : ExitCode} {faultVm : VmState} {memAt : Nat → GuestMem},
      (stepMacroFaultAt st slotIdx code faultVm memAt = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
      (∀ e sv, stepMacroFaultAt st slotIdx code faultVm memAt = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
    intro _ _ _ _
    refine ⟨fun h => ?_, fun _ _ h => ?_⟩
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
    · dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)
  cases op with
  | empty => exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
  | callImm tgt => exact absurd rfl (hni tgt)
  | callSyscall h => exact absurd rfl (hns h)
  | callReg r => exact absurd rfl (hnr r)
  | exit => exact absurd rfl hnx
  | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
  | ldx _ _ _ _ | fastFrameLoad _ _ _ | fastWinLoad _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], rfl⟩
  | endian _ _ | lddw _ _ | frameBump _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.setReg], rfl⟩
  | stx _ _ _ _ | stImm _ _ _ _ | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    simp only [stepOpView]; split
    · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    · refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
      injection h with h; subst h; exact ⟨by simp, rfl⟩
  | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; exact ⟨by simp [PackedIrState.clearWins], rfl⟩
  | checkedWindow _ _ _ _ _ =>
    simp only [stepOpView]
    refine ⟨fun h => ?_, fun _ _ h => (by cases h)⟩
    injection h with h; subst h; unfold PackedIrState.setWin; split <;> exact ⟨by simp, rfl⟩
  | nop _ =>
    simp only [stepOpView, stepMacroFixed]; exact hmc (by simp) rfl
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ =>
    simp only [stepOpView]
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
    injection h with _ h _; subst h; exact ⟨rfl, rfl⟩
  | macroOp kind _ _ _ _ _ _ _ arg0 _ =>
    simp only [stepOpView]
    cases kind with
    | rot64Imm | rot32Imm | zextShift64 | sextShift64 | ubfx64 | shiftAdd64 | leaImm64 =>
      simp only [stepMacroOp, stepMacroFixed]; exact hmc hcold rfl
    | csel64 | boolCset64 | satSub64 | uMin64 | uMax64 | u128Add | u128Sub =>
      simp only [stepMacroOp]; exact hmc hcold rfl
    | constUdiv64 =>
      simp only [stepMacroOp, stepMacroFixed]
      by_cases hz : ((arg0 >>> 1 &&& 1) == 1) = true
      · simp only [hz, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc hcold rfl
      · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
        · exact hmc hcold rfl
    | constUdiv32 =>
      simp only [stepMacroOp, stepMacroFixed]; split
      · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · exact hmc hcold rfl
    | pubkeyEqBranch =>
      simp only [stepMacroOp]; split
      · split
        · exact hmc rfl rfl
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      · split
        · split
          · exact hmc rfl rfl
          all_goals exact hmf
        · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
    | winLoadPair64 =>
      simp only [stepMacroOp]
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
      split; · exact hmf
      refine ⟨fun h => (by cases h), fun _ _ h => ?_⟩
      injection h with _ h _; subst h; exact ⟨hcold, rfl⟩
    | winStorePair64 =>
      have hcw : ∀ (ra rb : UInt8) (npc : Nat) (st' : PackedIrState) (e : Nat) (sv : Nat → VmState),
          (stepWinStorePairCold p st ra rb npc = .cont st' → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) ∧
          (stepWinStorePairCold p st ra rb npc = .contSpan e st' sv → st'.coldMidBlock = false ∧ st'.vm.frames = st.vm.frames) := by
        intro ra rb npc _ _ _; unfold stepWinStorePairCold
        cases p.getSlot (st.vm.pc + 1) with
        | fastWinStoreReg _ w _ _ _ _ =>
          cases w with
          | b8 =>
            dsimp only
            split; · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            split; · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            split; · exact ⟨fun h => (by dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h)),
                             fun h => (by dsimp only [stepMacroFaultAt] at h; split at h <;> (split at h <;> cases h))⟩
            exact ⟨fun h => (by cases h), fun h => (by injection h with _ h _; subst h; exact ⟨hcold, rfl⟩)⟩
          | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        | _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      simp only [stepMacroOp]; split
      · split
        · split; · exact ⟨fun h => (by cases h), fun _ _ h => (by cases h)⟩
          exact ⟨fun h => (by cases h), fun _ _ h => (by injection h with _ h _; subst h; exact ⟨hcold, rfl⟩)⟩
        · exact ⟨(hcw _ _ _ _ 0 fun _ => st.vm).1, fun e sv => (hcw _ _ _ _ e sv).2⟩
      · exact ⟨(hcw _ _ _ _ 0 fun _ => st.vm).1, fun e sv => (hcw _ _ _ _ e sv).2⟩

#trjitt_verify_axioms zeroByteArray_get!
#trjitt_verify_axioms readU32LE_writeU32LE_self
#trjitt_verify_axioms readU32LE_writeU32LE_disjoint
#trjitt_verify_axioms readU64LE_writeBytesLE_disjoint
#trjitt_verify_axioms guestMem_loadWithCfg_storeWithCfg_b8_self
#trjitt_verify_axioms guestMem_loadWithCfg_storeWithCfg_b8_disjoint_r10
#trjitt_verify_axioms runState_obsEq_of_stepRel
#trjitt_verify_axioms runFuel_obsEq_of_stepRel
#trjitt_verify_axioms stepOpView_preserves_regsWf
#trjitt_verify_axioms buildExactFlow_sound
#trjitt_verify_axioms stepOpView_congr_prog
#trjitt_verify_axioms stepOpView_hasFlowEdge
#trjitt_verify_axioms stepOpView_nonCall_preserves_frames_and_cold

end Trjitt.Ir

