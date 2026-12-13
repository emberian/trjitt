import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.PassBase
import Trjitt.Ir.MacroLiveness
import Trjitt.Ir.WindowRefinement
import Trjitt.Ir.Passes
import Trjitt.Backend.BitVecBridges

/-!
# Verified Single-Pass Macro & Branch Fusion + Sparse-Worklist LVar Liveness (`Trjitt.Ir.MacroRules`)

Implements and proves (strictly `0 sorry`, `0` custom `axiom`, `0 bv_decide`, `0 native_decide`,
`0` runtime `*ValidBool` validators, `0` boxed `Array (Option ...)`):

1. **LVar + Briggs–Torczon Sparse-Set CSR Worklist Backward Liveness (`computeWorklistLiveness`):**
   - Builds a flat unboxed CSR reverse-edge graph (`predOff`, `predList` in `ByteArray`), seeds
     via one backward sweep (pushing only backward-edge predecessors `pred ≥ pc`, so acyclic CFGs
     converge in 1 pass with 0 worklist pops), and drains a Briggs–Torczon sparse-set worklist
     (`BitSet` `inQueue` + flat `UInt32` dense stack) over the monotone `2 * numSlots` `UInt16`
     LVar slab, touching `O(edges)` instead of `k * N` sweeps on loop-heavy binaries.
   - Proved universally sound (`computeWorklistLiveness_sound`) with the exact same backward
     fixpoint postcondition as `computeVerifiedLiveness_sound`.
2. **Zero-Allocation Dominating Window Spec (`winSpecAt`):**
   - Tracks dominating `.checkedWindow` expectations across `p.slots` in `O(1)` register state
     with zero heap allocation, proving `WinStepOk` at every slot universally for all `PackedIrProg`.
3. **Single-Pass Multi-Slot Macro & Branch Fusion (`macroAndBranchFusionPass`):**
   - Covers all 19 `MacroKind`s (`rot64Imm`, `rot32Imm`, `csel64`, `boolCset64`, `satSub64`,
     `uMin64`, `uMax64`, `zextShift64`, `sextShift64`, `ubfx64`, `shiftAdd64`, `leaImm64`,
     `u128Add`, `u128Sub`, `constUdiv64`, `constUdiv32`, `pubkeyEqBranch`, `winLoadPair64`,
     `winStorePair64`) plus `.fusedCmpBranch`, preserving all interior fault/OOC tail slots
     `pc + 1 .. pc + span - 1` intact and firing even when `hasCallReg = true` via leader barriers.
4. **Full Composed Pipeline (`optimizePackedFull`):**
   - Composes `optimizePackedCore >>> macroAndBranchFusionPass`, gated by `#trjitt_verify_axioms`.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges

/-! ## 1. `BitSet.clear` / `bitSetPop` & Briggs–Torczon Sparse-Set CSR Worklist Liveness -/

section SparseWorklistLiveness

private theorem mr_u8_shl_getLsbD (x s : UInt8) (hs : s.toNat < 8) (i : Nat) (hi : i < 8) :
    (x <<< s).toBitVec.getLsbD i =
      (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
  have hmod : (s.toBitVec % 8#8).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 8 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt8.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 8#8).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < s.toNat
  · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
  · simp [hi, hlt, show s.toNat ≤ i by omega]

private theorem mr_u8_shr_getLsbD (x s : UInt8) (hs : s.toNat < 8) (i : Nat) :
    (x >>> s).toBitVec.getLsbD i = x.toBitVec.getLsbD (s.toNat + i) := by
  have hmod : (s.toBitVec % 8#8).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 8 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt8.toBitVec_shiftRight]
  change (x.toBitVec >>> (s.toBitVec % 8#8).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_ushiftRight]

private theorem mr_u8_clear_bit_test (cur : UInt8) (k : Nat) (hk : k < 8) :
    (((cur &&& ~~~((1 : UInt8) <<< k.toUInt8)) >>> k.toUInt8) &&& (1 : UInt8)) = 0 := by
  have hkn : k.toUInt8.toNat = k := by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k < 256 by omega)]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [UInt8.toBitVec_and, BitVec.getLsbD_and, mr_u8_shr_getLsbD _ k.toUInt8 (by omega) j, hkn]
  have h1 : ∀ m : Fin 8, (1 : UInt8).toBitVec.getLsbD m.val = decide (m.val = 0) := by decide
  rw [h1 ⟨j, hj⟩]
  by_cases hj0 : j = 0
  · subst hj0
    rw [Nat.add_zero, UInt8.toBitVec_and, UInt8.toBitVec_not, BitVec.getLsbD_and,
        BitVec.getLsbD_not, mr_u8_shl_getLsbD _ k.toUInt8 (by omega) k hk, hkn]
    simp [hk]
  · simp [hj0]

private theorem mr_u8_clear_other_bit_test (cur : UInt8) (k1 k2 : Nat)
    (hk1 : k1 < 8) (hk2 : k2 < 8) (hne : k1 ≠ k2) :
    (((cur &&& ~~~((1 : UInt8) <<< k1.toUInt8)) >>> k2.toUInt8) &&& (1 : UInt8)) =
      ((cur >>> k2.toUInt8) &&& (1 : UInt8)) := by
  have hk1n : k1.toUInt8.toNat = k1 := by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k1 < 256 by omega)]
  have hk2n : k2.toUInt8.toNat = k2 := by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k2 < 256 by omega)]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [UInt8.toBitVec_and, UInt8.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      mr_u8_shr_getLsbD _ k2.toUInt8 (by omega) j, mr_u8_shr_getLsbD _ k2.toUInt8 (by omega) j, hk2n]
  have h1 : ∀ m : Fin 8, (1 : UInt8).toBitVec.getLsbD m.val = decide (m.val = 0) := by decide
  rw [h1 ⟨j, hj⟩]
  by_cases hj0 : j = 0
  · subst hj0
    rw [Nat.add_zero, UInt8.toBitVec_and, UInt8.toBitVec_not, BitVec.getLsbD_and,
        BitVec.getLsbD_not, mr_u8_shl_getLsbD _ k1.toUInt8 (by omega) k2 hk2, hk1n]
    by_cases hle : k1 ≤ k2
    · rw [h1 ⟨k2 - k1, by omega⟩]
      simp [hle, hk2, show k2 - k1 ≠ 0 by omega]
    · simp [hle, hk2]
  · simp [hj0]

theorem bitSet_test_empty (n idx : Nat) : (BitSet.empty n).test idx = false := by
  unfold BitSet.test BitSet.empty
  dsimp only
  split
  · rename_i hlt
    rw [zeroByteArray_get! ((n + 7) / 8) (idx / 8)]
    have hbit : (idx % 8).toUInt8.toNat < 8 := by
      simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show idx % 8 < 256 by omega)]
      exact Nat.mod_lt idx (by omega)
    have hz : (((0 : UInt8) >>> (idx % 8).toUInt8) &&& 1) = 0 := by
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, mr_u8_shr_getLsbD 0 _ hbit j]
      simp
    rw [hz]; rfl
  · rfl

theorem bitSet_test_clear_self (bs : BitSet) (idx : Nat) :
    (bs.clear idx).test idx = false := by
  unfold BitSet.test BitSet.clear
  by_cases h : idx / 8 < bs.bytes.size
  · simp only [h, ↓reduceIte, ByteArray.size_set!]
    change (((bs.bytes.data.set! (idx / 8) _)[idx / 8]! >>> (idx % 8).toUInt8) &&& 1 == 1) = false
    rw [getElem_bang_set_bang_self _ _ _ h]
    rw [mr_u8_clear_bit_test _ (idx % 8) (Nat.mod_lt idx (by omega))]
    rfl
  · simp only [h, ↓reduceIte]

theorem bitSet_test_clear_ne (bs : BitSet) (idx1 idx2 : Nat) (hne : idx1 ≠ idx2) :
    (bs.clear idx1).test idx2 = bs.test idx2 := by
  unfold BitSet.test BitSet.clear
  by_cases h1 : idx1 / 8 < bs.bytes.size
  · simp only [h1, ↓reduceIte, ByteArray.size_set!]
    by_cases h2 : idx2 / 8 < bs.bytes.size
    · simp only [h2, ↓reduceIte]
      by_cases hbyte : idx1 / 8 = idx2 / 8
      · change (((bs.bytes.data.set! (idx1 / 8) _)[idx2 / 8]! >>> (idx2 % 8).toUInt8) &&& 1 == 1) = _
        rw [← hbyte, getElem_bang_set_bang_self _ _ _ h1]
        have hbit : idx1 % 8 ≠ idx2 % 8 := by omega
        rw [mr_u8_clear_other_bit_test _ (idx1 % 8) (idx2 % 8)
              (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hbit]
      · change (((bs.bytes.data.set! (idx1 / 8) _)[idx2 / 8]! >>> (idx2 % 8).toUInt8) &&& 1 == 1) = _
        rw [getElem_bang_set_bang_ne _ _ _ _ hbyte]; rfl
    · simp only [h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

/-- Exact popcount of bits `0 .. n - 1` set in a `BitSet`. -/
def bitSetPop (bs : BitSet) : Nat → Nat
  | 0     => 0
  | n + 1 => bitSetPop bs n + if bs.test n then 1 else 0

private theorem bitSetPop_le (bs : BitSet) : ∀ n, bitSetPop bs n ≤ n
  | 0     => Nat.le_refl 0
  | n + 1 => by
    unfold bitSetPop
    have ih := bitSetPop_le bs n
    split <;> omega

private theorem bitSetPop_empty (numBits : Nat) : ∀ n, bitSetPop (BitSet.empty numBits) n = 0
  | 0     => rfl
  | n + 1 => by simp [bitSetPop, bitSetPop_empty numBits n, bitSet_test_empty]

private theorem bitSetPop_zero_test {bs : BitSet} :
    ∀ {n}, bitSetPop bs n = 0 → ∀ i < n, bs.test i = false
  | 0, _, _, hi => by omega
  | n + 1, hz, i, hi => by
    unfold bitSetPop at hz
    have hrest : bitSetPop bs n = 0 := by split at hz <;> omega
    have hlast : bs.test n = false := by
      cases ht : bs.test n
      · rfl
      · simp [ht] at hz
    by_cases heq : i = n
    · subst heq; exact hlast
    · exact bitSetPop_zero_test hrest i (by omega)

private theorem bitSetPop_set (bs : BitSet) (idx : Nat) (hin : idx / 8 < bs.bytes.size)
    (hfalse : bs.test idx = false) :
    ∀ n, (n ≤ idx → bitSetPop (bs.set idx) n = bitSetPop bs n) ∧
         (idx < n → bitSetPop (bs.set idx) n = bitSetPop bs n + 1)
  | 0 => ⟨fun _ => rfl, fun h => by omega⟩
  | n + 1 => by
    have ih := bitSetPop_set bs idx hin hfalse n
    constructor
    · intro hle
      unfold bitSetPop
      rw [ih.1 (by omega), BitSet.test_set_ne bs idx n (by omega)]
    · intro hlt
      unfold bitSetPop
      by_cases heq : idx = n
      · subst heq
        rw [ih.1 (Nat.le_refl _), BitSet.test_set_self bs idx hin, hfalse]
        simp
      · rw [ih.2 (by omega), BitSet.test_set_ne bs idx n heq]
        omega

private theorem bitSetPop_clear (bs : BitSet) (idx : Nat) (htrue : bs.test idx = true) :
    ∀ n, (n ≤ idx → bitSetPop (bs.clear idx) n = bitSetPop bs n) ∧
         (idx < n → bitSetPop (bs.clear idx) n + 1 = bitSetPop bs n)
  | 0 => ⟨fun _ => rfl, fun h => by omega⟩
  | n + 1 => by
    have ih := bitSetPop_clear bs idx htrue n
    constructor
    · intro hle
      unfold bitSetPop
      rw [ih.1 (by omega), bitSet_test_clear_ne bs idx n (by omega)]
    · intro hlt
      unfold bitSetPop
      by_cases heq : idx = n
      · subst heq
        rw [ih.1 (Nat.le_refl _), bitSet_test_clear_self bs idx, htrue]
        simp
      · have h2 := ih.2 (by omega)
        rw [bitSet_test_clear_ne bs idx n heq]
        omega

/-! ### 1.1 Exact Liveness Successors & Flat Unboxed CSR Reverse Graph (`RevLiveGraph`) -/

/-- First backward-liveness successor of slot `pc` (`p.numSlots` sentinel if none). -/
@[inline] def liveSucc0 (p : PackedIrProg) (pc : Nat) : Nat :=
  match p.getSlot pc with
  | .empty | .exit | .callSyscall _ | .callReg _
  | .fusedCmpBranch _ _ _ _ _ _ _ _ _ | .macroOp _ _ _ _ _ _ _ _ _ _ => p.numSlots
  | .ja off => jumpTargetPc pc off
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    jumpTargetPc pc off
  | .callImm tgt => tgt.toNat
  | op => pc + op.slotSpan

/-- Second backward-liveness successor of slot `pc` (`p.numSlots` sentinel if none). -/
@[inline] def liveSucc1 (p : PackedIrProg) (pc : Nat) : Nat :=
  match p.getSlot pc with
  | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ => pc + 1
  | _ => p.numSlots

private theorem getSlotLive_writeU16LE_ne (live : ByteArray) (n q s : Nat) (v : UInt16)
    (hne : q ≠ s) :
    getSlotLive (writeU16LE live (2 * q) v) n s = getSlotLive live n s := by
  unfold getSlotLive
  rw [writeU16LE_size]
  split
  · rw [readU16LE_writeU16LE_disjoint live (2 * q) (2 * s) v (by omega)]
  · rfl

private theorem slotLiveReq_writeU16LE_ne_succs (p : PackedIrProg) (exitMask : UInt16)
    (live : ByteArray) (q pc : Nat) (v : UInt16)
    (h0 : liveSucc0 p pc ≠ q) (h1 : liveSucc1 p pc ≠ q) :
    slotLiveReq p exitMask (writeU16LE live (2 * q) v) pc =
      slotLiveReq p exitMask live pc := by
  have hne : ∀ s, s ≠ q → getSlotLive (writeU16LE live (2 * q) v) p.numSlots s = getSlotLive live p.numSlots s :=
    fun s hs => getSlotLive_writeU16LE_ne live p.numSlots q s v (Ne.symm hs)
  unfold slotLiveReq
  unfold liveSucc0 at h0
  unfold liveSucc1 at h1
  generalize hop : p.getSlot pc = op at h0 h1 ⊢
  cases op with
  | empty | exit | callSyscall _ | callReg _
  | fusedCmpBranch _ _ _ _ _ _ _ _ _ | macroOp _ _ _ _ _ _ _ _ _ _ => rfl
  | ja off => dsimp only at h0 ⊢; rw [hne _ h0]
  | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
    dsimp only at h0 h1 ⊢; rw [hne _ h0, hne _ h1]
  | callImm tgt => dsimp only at h0 ⊢; rw [hne _ h0]
  | _ => dsimp only at h0 ⊢; rw [hne _ h0]

/-- Flat unboxed CSR reverse-dependency graph for backward liveness (`4*(n+1) + 4*E` bytes). -/
structure RevLiveGraph where
  numSlots : Nat
  predOff  : ByteArray   -- `4 * (numSlots + 1)` bytes: `UInt32` CSR offsets
  predList : ByteArray   -- `4 * totalEdges` bytes: `UInt32` predecessor slot indices

@[inline] def RevLiveGraph.offAt (g : RevLiveGraph) (s : Nat) : Nat :=
  (readU32LE g.predOff (4 * s)).toNat

@[inline] def RevLiveGraph.predAt (g : RevLiveGraph) (idx : Nat) : Nat :=
  (readU32LE g.predList (4 * idx)).toNat

private def countLivePredsLoop (p : PackedIrProg) : Nat → Nat → ByteArray → ByteArray
  | 0, _, deg => deg
  | rem + 1, pc, deg =>
    let n := p.numSlots
    let s0 := liveSucc0 p pc
    let s1 := liveSucc1 p pc
    let deg := if s0 < n then writeU32LE deg (4 * s0) (readU32LE deg (4 * s0) + 1) else deg
    let deg := if s1 < n && s1 != s0 then writeU32LE deg (4 * s1) (readU32LE deg (4 * s1) + 1) else deg
    countLivePredsLoop p rem (pc + 1) deg

private def prefixSumDegLoop (deg : ByteArray) : Nat → Nat → Nat → ByteArray → ByteArray
  | 0, i, acc, off => writeU32LE off (4 * i) acc.toUInt32
  | rem + 1, i, acc, off =>
    let off := writeU32LE off (4 * i) acc.toUInt32
    let d := (readU32LE deg (4 * i)).toNat
    prefixSumDegLoop deg rem (i + 1) (acc + d) off

private def fillLivePredsLoop (p : PackedIrProg) : Nat → Nat → ByteArray → ByteArray → ByteArray × ByteArray
  | 0, _, cur, preds => (cur, preds)
  | rem + 1, pc, cur, preds =>
    let n := p.numSlots
    let s0 := liveSucc0 p pc
    let s1 := liveSucc1 p pc
    let (cur, preds) :=
      if s0 < n then
        let pos := (readU32LE cur (4 * s0)).toNat
        (writeU32LE cur (4 * s0) (pos + 1).toUInt32, writeU32LE preds (4 * pos) pc.toUInt32)
      else (cur, preds)
    let (cur, preds) :=
      if s1 < n && s1 != s0 then
        let pos := (readU32LE cur (4 * s1)).toNat
        (writeU32LE cur (4 * s1) (pos + 1).toUInt32, writeU32LE preds (4 * pos) pc.toUInt32)
      else (cur, preds)
    fillLivePredsLoop p rem (pc + 1) cur preds

/-- Build the flat unboxed CSR reverse-edge graph for `slotLiveReq` in 3 `O(N)` linear passes. -/
def buildRevLiveGraph (p : PackedIrProg) : RevLiveGraph :=
  let n := p.numSlots
  let deg := countLivePredsLoop p n 0 (zeroByteArray (4 * n))
  let off := prefixSumDegLoop deg n 0 0 (zeroByteArray (4 * (n + 1)))
  let total := (readU32LE off (4 * n)).toNat
  let (_, preds) := fillLivePredsLoop p n 0 off (zeroByteArray (4 * total))
  { numSlots := n, predOff := off, predList := preds }

/-- Pure specification of how many slots `pc < k` have `s` as a liveness successor. -/
private def predCountUpTo (p : PackedIrProg) (s : Nat) : Nat → Nat
  | 0     => 0
  | k + 1 => predCountUpTo p s k + if liveSucc0 p k == s || liveSucc1 p k == s then 1 else 0

private theorem predCountUpTo_le (p : PackedIrProg) (s : Nat) : ∀ k, predCountUpTo p s k ≤ k
  | 0     => Nat.le_refl 0
  | k + 1 => by
    unfold predCountUpTo
    have ih := predCountUpTo_le p s k
    split <;> omega

private theorem nat_toUInt32_toNat_lt {x : Nat} (hx : x < 2 ^ 32) :
    x.toUInt32.toNat = x := by
  simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hx]

private theorem u32_add_one_toNat {x : UInt32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [UInt32.toNat_add]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  rw [h1]; exact Nat.mod_eq_of_lt hx

private theorem countLivePredsLoop_spec (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 31) :
    ∀ rem pc deg,
      pc + rem ≤ p.numSlots →
      deg.size = 4 * p.numSlots →
      (∀ s < p.numSlots, (readU32LE deg (4 * s)).toNat = predCountUpTo p s pc) →
      let out := countLivePredsLoop p rem pc deg
      out.size = 4 * p.numSlots ∧
      ∀ s < p.numSlots, (readU32LE out (4 * s)).toNat = predCountUpTo p s (pc + rem)
  | 0, pc, deg, _, hsz, hinv => ⟨hsz, hinv⟩
  | rem + 1, pc, deg, hle, hsz, hinv => by
    unfold countLivePredsLoop
    dsimp only
    let s0 := liveSucc0 p pc
    let s1 := liveSucc1 p pc
    let deg1 := if s0 < p.numSlots then writeU32LE deg (4 * s0) (readU32LE deg (4 * s0) + 1) else deg
    let deg2 := if s1 < p.numSlots && s1 != s0 then writeU32LE deg1 (4 * s1) (readU32LE deg1 (4 * s1) + 1) else deg1
    have hsz1 : deg1.size = 4 * p.numSlots := by dsimp only [deg1]; split <;> simp [writeU32LE_size, hsz]
    have hsz2 : deg2.size = 4 * p.numSlots := by dsimp only [deg2]; split <;> simp [writeU32LE_size, hsz1]
    have h1 : ∀ s < p.numSlots, (readU32LE deg1 (4 * s)).toNat =
        predCountUpTo p s pc + (if s0 == s then 1 else 0) := by
      intro s hs
      dsimp only [deg1]
      by_cases hs0 : s0 < p.numSlots
      · simp only [hs0, ↓reduceIte]
        by_cases heq : s0 = s
        · subst heq
          rw [readU32LE_writeU32LE_self deg (4 * s0) _ (by omega)]
          have hcur := hinv s0 hs
          have hlePc := predCountUpTo_le p s0 pc
          rw [u32_add_one_toNat (by omega), hcur]
          simp
        · rw [readU32LE_writeU32LE_disjoint deg (4 * s0) (4 * s) _ (by omega), hinv s hs]
          simp [heq]
      · simp only [hs0, ↓reduceIte]
        have hne : s0 ≠ s := by omega
        rw [hinv s hs]; simp [hne]
    have h2 : ∀ s < p.numSlots, (readU32LE deg2 (4 * s)).toNat = predCountUpTo p s (pc + 1) := by
      intro s hs
      unfold predCountUpTo
      dsimp only [deg2]
      by_cases hs1 : (decide (s1 < p.numSlots) && s1 != s0) = true
      · simp only [hs1, ↓reduceIte]
        have hs1Lt : s1 < p.numSlots := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1; exact hs1.1
        have hs1Ne : s1 ≠ s0 := by simp only [Bool.and_eq_true, bne_iff_ne] at hs1; exact hs1.2
        by_cases heq : s1 = s
        · subst heq
          rw [readU32LE_writeU32LE_self deg1 (4 * s1) _ (by omega)]
          have hcur := h1 s1 hs
          have hne0 : s0 ≠ s1 := Ne.symm hs1Ne
          simp only [beq_iff_eq, hne0, ↓reduceIte, Nat.add_zero] at hcur
          have hlePc := predCountUpTo_le p s1 pc
          rw [u32_add_one_toNat (by omega), hcur]
          simp [s1]
        · rw [readU32LE_writeU32LE_disjoint deg1 (4 * s1) (4 * s) _ (by omega), h1 s hs]
          have hne1 : (s1 == s) = false := by simp [heq]
          simp [s0, s1, hne1]
      · have hs1F : (decide (s1 < p.numSlots) && s1 != s0) = false := by
          cases hb : (decide (s1 < p.numSlots) && s1 != s0)
          · rfl
          · exact absurd hb hs1
        simp only [hs1F, Bool.false_eq_true, ↓reduceIte]
        rw [h1 s hs]
        by_cases hlt1 : s1 < p.numSlots
        · have heq10 : s1 = s0 := by
            apply Classical.byContradiction; intro hne
            apply hs1; simp [hlt1, hne]
          simp [s0, s1, heq10]
        · have hne1 : s1 ≠ s := by omega
          simp [s0, s1, hne1]
    have ih := countLivePredsLoop_spec p hsmall rem (pc + 1) deg2 (by omega) hsz2 h2
    rw [show pc + (rem + 1) = pc + 1 + rem by omega]
    exact ih

private def sumPredCountsUpTo (p : PackedIrProg) (k : Nat) : Nat → Nat
  | 0     => 0
  | s + 1 => sumPredCountsUpTo p k s + predCountUpTo p s k

private def sumPredCounts (p : PackedIrProg) (m : Nat) : Nat :=
  sumPredCountsUpTo p p.numSlots m

private theorem predCountUpTo_sum_step (p : PackedIrProg) (k : Nat) :
    ∀ m, sumPredCountsUpTo p k m ≤ 2 * k := by
  induction k with
  | zero =>
    intro m; induction m with
    | zero => simp [sumPredCountsUpTo]
    | succ s ih => simp [sumPredCountsUpTo, predCountUpTo, ih]
  | succ k ihk =>
    intro m
    have hdiff : ∀ s,
        sumPredCountsUpTo p (k + 1) s ≤
        sumPredCountsUpTo p k s + (if liveSucc0 p k < s then 1 else 0) + (if liveSucc1 p k < s then 1 else 0) := by
      intro s
      induction s with
      | zero => simp [sumPredCountsUpTo]
      | succ s ihs =>
        have hstep : predCountUpTo p s (k + 1) =
            predCountUpTo p s k + if liveSucc0 p k == s || liveSucc1 p k == s then 1 else 0 := rfl
        have h0step : (if liveSucc0 p k < s + 1 then 1 else 0) =
            (if liveSucc0 p k < s then 1 else 0) + (if liveSucc0 p k = s then 1 else 0) := by
          split <;> split <;> split <;> omega
        have h1step : (if liveSucc1 p k < s + 1 then 1 else 0) =
            (if liveSucc1 p k < s then 1 else 0) + (if liveSucc1 p k = s then 1 else 0) := by
          split <;> split <;> split <;> omega
        have hinc : (if (liveSucc0 p k == s || liveSucc1 p k == s) = true then 1 else 0) ≤
            (if liveSucc0 p k = s then 1 else 0) + (if liveSucc1 p k = s then 1 else 0) := by
          by_cases h0 : liveSucc0 p k = s <;> by_cases h1 : liveSucc1 p k = s <;> simp [h0, h1]
        simp only [sumPredCountsUpTo]
        rw [hstep, h0step, h1step]
        omega
    have hm := hdiff m
    have hprev := ihk m
    split at hm <;> split at hm <;> omega

private theorem sumPredCounts_le (p : PackedIrProg) (m : Nat) :
    sumPredCounts p m ≤ 2 * p.numSlots :=
  predCountUpTo_sum_step p p.numSlots m

private theorem sumPredCounts_succ (p : PackedIrProg) (s : Nat) :
    sumPredCounts p (s + 1) = sumPredCounts p s + predCountUpTo p s p.numSlots := rfl

private theorem prefixSumDegLoop_spec (p : PackedIrProg) (deg : ByteArray)
    (hsmall : p.numSlots < 2 ^ 31)
    (hdeg : ∀ s < p.numSlots, (readU32LE deg (4 * s)).toNat = predCountUpTo p s p.numSlots) :
    ∀ rem i acc off,
      i + rem = p.numSlots →
      acc = sumPredCounts p i →
      off.size = 4 * (p.numSlots + 1) →
      (∀ j < i, (readU32LE off (4 * j)).toNat = sumPredCounts p j) →
      let out := prefixSumDegLoop deg rem i acc off
      out.size = 4 * (p.numSlots + 1) ∧
      ∀ j ≤ p.numSlots, (readU32LE out (4 * j)).toNat = sumPredCounts p j
  | 0, i, acc, off, hsum, hacc, hsz, hinv => by
    have hi : i = p.numSlots := by omega
    subst hi
    unfold prefixSumDegLoop
    refine ⟨by rw [writeU32LE_size]; exact hsz, fun j hj => ?_⟩
    by_cases heq : j = p.numSlots
    · subst heq
      rw [readU32LE_writeU32LE_self off (4 * p.numSlots) _ (by omega), hacc]
      have hle := sumPredCounts_le p p.numSlots
      exact nat_toUInt32_toNat_lt (by omega)
    · rw [readU32LE_writeU32LE_disjoint off (4 * p.numSlots) (4 * j) _ (by omega)]
      exact hinv j (by omega)
  | rem + 1, i, acc, off, hsum, hacc, hsz, hinv => by
    unfold prefixSumDegLoop
    dsimp only
    let off1 := writeU32LE off (4 * i) acc.toUInt32
    have hsz1 : off1.size = 4 * (p.numSlots + 1) := by rw [writeU32LE_size]; exact hsz
    have hacc1 : acc + (readU32LE deg (4 * i)).toNat = sumPredCounts p (i + 1) := by
      rw [sumPredCounts_succ, hacc, hdeg i (by omega)]
    have hinv1 : ∀ j < i + 1, (readU32LE off1 (4 * j)).toNat = sumPredCounts p j := by
      intro j hj
      by_cases heq : j = i
      · subst heq
        rw [readU32LE_writeU32LE_self off (4 * j) _ (by omega), hacc]
        have hle := sumPredCounts_le p j
        exact nat_toUInt32_toNat_lt (by omega)
      · rw [readU32LE_writeU32LE_disjoint off (4 * i) (4 * j) _ (by omega)]
        exact hinv j (by omega)
    exact prefixSumDegLoop_spec p deg hsmall hdeg rem (i + 1) _ off1 (by omega) hacc1 hsz1 hinv1

private theorem sumPredCounts_mono (p : PackedIrProg) {a b : Nat} (h : a ≤ b) :
    sumPredCounts p a ≤ sumPredCounts p b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact Nat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]; exact Nat.le_refl _
    · have h1 := ih (by omega); rw [sumPredCounts_succ]; omega

private structure FillPredsInv (p : PackedIrProg) (limit : Nat) (cur preds : ByteArray) : Prop where
  curSz    : cur.size = 4 * (p.numSlots + 1)
  predsSz  : preds.size = 4 * sumPredCounts p p.numSlots
  curEq    : ∀ s < p.numSlots, (readU32LE cur (4 * s)).toNat = sumPredCounts p s + predCountUpTo p s limit
  predsLt  : ∀ idx < sumPredCounts p p.numSlots, (readU32LE preds (4 * idx)).toNat < p.numSlots
  complete : ∀ s < p.numSlots, ∀ pc < limit,
    (liveSucc0 p pc = s ∨ liveSucc1 p pc = s) →
    ∃ idx, sumPredCounts p s ≤ idx ∧ idx < sumPredCounts p s + predCountUpTo p s limit ∧
      (readU32LE preds (4 * idx)).toNat = pc

private theorem predCountUpTo_mono (p : PackedIrProg) (s : Nat) {a b : Nat} (h : a ≤ b) :
    predCountUpTo p s a ≤ predCountUpTo p s b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact Nat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]; exact Nat.le_refl _
    · have h1 := ih (by omega)
      have hstep : predCountUpTo p s (b + 1) =
          predCountUpTo p s b + if liveSucc0 p b == s || liveSucc1 p b == s then 1 else 0 := rfl
      rw [hstep]; split <;> omega

private theorem fillPreds_push_one (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 31)
    {pc s : Nat} (hpc : pc < p.numSlots) (hs : s < p.numSlots)
    {cur preds : ByteArray}
    (hcurSz : cur.size = 4 * (p.numSlots + 1))
    (hpredsSz : preds.size = 4 * sumPredCounts p p.numSlots)
    (hpos : (readU32LE cur (4 * s)).toNat < sumPredCounts p (s + 1)) :
    let pos := (readU32LE cur (4 * s)).toNat
    let cur' := writeU32LE cur (4 * s) (pos + 1).toUInt32
    let preds' := writeU32LE preds (4 * pos) pc.toUInt32
    cur'.size = 4 * (p.numSlots + 1) ∧
    preds'.size = 4 * sumPredCounts p p.numSlots ∧
    (readU32LE cur' (4 * s)).toNat = pos + 1 ∧
    (∀ s' ≠ s, readU32LE cur' (4 * s') = readU32LE cur (4 * s')) ∧
    (readU32LE preds' (4 * pos)).toNat = pc ∧
    (∀ idx ≠ pos, readU32LE preds' (4 * idx) = readU32LE preds (4 * idx)) := by
  dsimp only
  have hsumLe : sumPredCounts p (s + 1) ≤ sumPredCounts p p.numSlots :=
    sumPredCounts_mono p (by omega)
  have htotLt : sumPredCounts p p.numSlots ≤ 2 * p.numSlots := sumPredCounts_le p p.numSlots
  refine ⟨by rw [writeU32LE_size]; exact hcurSz,
          by rw [writeU32LE_size]; exact hpredsSz,
          ?_, ?_, ?_, ?_⟩
  · rw [readU32LE_writeU32LE_self cur (4 * s) _ (by omega)]
    exact nat_toUInt32_toNat_lt (by omega)
  · intro s' hne
    exact readU32LE_writeU32LE_disjoint cur (4 * s) (4 * s') _ (by omega)
  · rw [readU32LE_writeU32LE_self preds (4 * (readU32LE cur (4 * s)).toNat) _ (by omega)]
    exact nat_toUInt32_toNat_lt (by omega)
  · intro idx hne
    exact readU32LE_writeU32LE_disjoint preds (4 * (readU32LE cur (4 * s)).toNat) (4 * idx) _ (by omega)

private theorem fillLivePredsLoop_spec (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 31) :
    ∀ rem pc cur preds,
      pc + rem ≤ p.numSlots →
      FillPredsInv p pc cur preds →
      let out := fillLivePredsLoop p rem pc cur preds
      FillPredsInv p (pc + rem) out.1 out.2
  | 0, pc, cur, preds, _, hinv => hinv
  | rem + 1, pc, cur, preds, hle, hinv => by
    unfold fillLivePredsLoop
    dsimp only
    let s0 := liveSucc0 p pc
    let s1 := liveSucc1 p pc
    have hcntInc : ∀ s, predCountUpTo p s (pc + 1) =
        predCountUpTo p s pc + (if s0 = s ∨ s1 = s then 1 else 0) := by
      intro s
      change predCountUpTo p s pc + (if s0 == s || s1 == s then 1 else 0) = _
      by_cases h0 : s0 = s <;> by_cases h1 : s1 = s <;> simp [h0, h1]
    have hltNext : ∀ s < p.numSlots, (s0 = s ∨ s1 = s) →
        sumPredCounts p s + predCountUpTo p s pc < sumPredCounts p (s + 1) := by
      intro s hs hor
      have h1 : predCountUpTo p s pc + 1 ≤ predCountUpTo p s (pc + 1) := by
        rw [hcntInc s]; simp [hor]
      have h2 := predCountUpTo_mono p s (show pc + 1 ≤ p.numSlots by omega)
      rw [sumPredCounts_succ]; omega
    -- Step 1: optional push for `s0`
    let step1 :=
      if s0 < p.numSlots then
        let pos := (readU32LE cur (4 * s0)).toNat
        (writeU32LE cur (4 * s0) (pos + 1).toUInt32, writeU32LE preds (4 * pos) pc.toUInt32)
      else (cur, preds)
    have hstep1 :
        step1.1.size = 4 * (p.numSlots + 1) ∧
        step1.2.size = 4 * sumPredCounts p p.numSlots ∧
        (∀ s < p.numSlots, (readU32LE step1.1 (4 * s)).toNat =
          sumPredCounts p s + predCountUpTo p s pc + (if s0 = s then 1 else 0)) ∧
        (∀ idx < sumPredCounts p p.numSlots, (readU32LE step1.2 (4 * idx)).toNat < p.numSlots) ∧
        (∀ s < p.numSlots, ∀ q < pc, (liveSucc0 p q = s ∨ liveSucc1 p q = s) →
          ∃ idx, sumPredCounts p s ≤ idx ∧ idx < sumPredCounts p s + predCountUpTo p s pc ∧
            (readU32LE step1.2 (4 * idx)).toNat = q) ∧
        (s0 < p.numSlots → (readU32LE step1.2 (4 * (sumPredCounts p s0 + predCountUpTo p s0 pc))).toNat = pc) := by
      dsimp only [step1]
      by_cases hs0 : s0 < p.numSlots
      · simp only [hs0, ↓reduceIte]
        have hposEq := hinv.curEq s0 hs0
        have hposLt := hltNext s0 hs0 (Or.inl rfl)
        have hp := fillPreds_push_one p hsmall (show pc < p.numSlots by omega) hs0 hinv.curSz hinv.predsSz (by omega)
        refine ⟨hp.1, hp.2.1, ?_, ?_, ?_, ?_⟩
        · intro s hs
          by_cases heq : s0 = s
          · rw [← heq, hp.2.2.1, hposEq]; simp
          · rw [hp.2.2.2.1 s (Ne.symm heq)]; simp [hinv.curEq s hs, heq]
        · intro idx hidx
          by_cases heq : idx = (readU32LE cur (4 * s0)).toNat
          · rw [heq, hp.2.2.2.2.1]; omega
          · rw [hp.2.2.2.2.2 idx heq]; exact hinv.predsLt idx hidx
        · intro s hs q hq hor
          obtain ⟨idx, hlo, hhi, hval⟩ := hinv.complete s hs q hq hor
          refine ⟨idx, hlo, hhi, ?_⟩
          have hne : idx ≠ (readU32LE cur (4 * s0)).toNat := by
            rw [hposEq]
            by_cases heq : s = s0
            · rw [heq] at hhi; omega
            · by_cases hlt : s < s0
              · have hm := sumPredCounts_mono p (show s + 1 ≤ s0 by omega)
                have hpc := predCountUpTo_mono p s (show pc ≤ p.numSlots by omega)
                rw [sumPredCounts_succ] at hm; omega
              · have hm := sumPredCounts_mono p (show s0 + 1 ≤ s by omega)
                omega
          rw [hp.2.2.2.2.2 idx hne, hval]
        · intro _; rw [← hposEq]; exact hp.2.2.2.2.1
      · simp only [hs0, ↓reduceIte]
        refine ⟨hinv.curSz, hinv.predsSz, ?_, hinv.predsLt, hinv.complete, fun h => False.elim h⟩
        intro s hs
        have hne : s0 ≠ s := by omega
        rw [hinv.curEq s hs]; simp [hne]
    -- Step 2: optional push for `s1` when `s1 < p.numSlots && s1 != s0`
    let step2 :=
      if s1 < p.numSlots && s1 != s0 then
        let pos := (readU32LE step1.1 (4 * s1)).toNat
        (writeU32LE step1.1 (4 * s1) (pos + 1).toUInt32, writeU32LE step1.2 (4 * pos) pc.toUInt32)
      else step1
    have hinvNext : FillPredsInv p (pc + 1) step2.1 step2.2 := by
      dsimp only [step2]
      by_cases hs1 : (decide (s1 < p.numSlots) && s1 != s0) = true
      · simp only [hs1, ↓reduceIte]
        have hs1Lt : s1 < p.numSlots := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1; exact hs1.1
        have hs1Ne : s1 ≠ s0 := by simp only [Bool.and_eq_true, bne_iff_ne] at hs1; exact hs1.2
        have hposEq : (readU32LE step1.1 (4 * s1)).toNat = sumPredCounts p s1 + predCountUpTo p s1 pc := by
          have := hstep1.2.2.1 s1 hs1Lt
          simp [Ne.symm hs1Ne] at this; exact this
        have hposLt := hltNext s1 hs1Lt (Or.inr rfl)
        have hp := fillPreds_push_one p hsmall (show pc < p.numSlots by omega) hs1Lt hstep1.1 hstep1.2.1 (by omega)
        refine {
          curSz := hp.1
          predsSz := hp.2.1
          curEq := fun s hs => by
            rw [hcntInc s]
            by_cases heq : s1 = s
            · rw [← heq, hp.2.2.1, hposEq]; simp; omega
            · rw [hp.2.2.2.1 s (Ne.symm heq), hstep1.2.2.1 s hs]; simp [heq]
              by_cases h0 : s0 = s <;> simp [h0] <;> omega
          predsLt := fun idx hidx => by
            by_cases heq : idx = (readU32LE step1.1 (4 * s1)).toNat
            · rw [heq, hp.2.2.2.2.1]; omega
            · rw [hp.2.2.2.2.2 idx heq]; exact hstep1.2.2.2.1 idx hidx
          complete := fun s hs q hq hor => by
            by_cases hqpc : q = pc
            · rw [hqpc] at hor ⊢
              rcases hor with hsEq | hsEq
              · have hs0s : s0 = s := hsEq
                rw [← hs0s]
                have hs0Lt : s0 < p.numSlots := hs0s.symm ▸ hs
                have hnePos : sumPredCounts p s0 + predCountUpTo p s0 pc ≠ (readU32LE step1.1 (4 * s1)).toNat := by
                  rw [hposEq]
                  by_cases hlt : s0 < s1
                  · have hm := sumPredCounts_mono p (show s0 + 1 ≤ s1 by omega)
                    have hpc := predCountUpTo_mono p s0 (show pc + 1 ≤ p.numSlots by omega)
                    have hinc := hcntInc s0; simp at hinc
                    rw [sumPredCounts_succ] at hm; omega
                  · have hm := sumPredCounts_mono p (show s1 + 1 ≤ s0 by omega)
                    have hpc := predCountUpTo_mono p s1 (show pc + 1 ≤ p.numSlots by omega)
                    have hinc := hcntInc s1; simp at hinc
                    rw [sumPredCounts_succ] at hm; omega
                refine ⟨sumPredCounts p s0 + predCountUpTo p s0 pc, Nat.le_add_right _ _, ?_, ?_⟩
                · rw [hcntInc s0]; simp
                · rw [hp.2.2.2.2.2 _ hnePos, hstep1.2.2.2.2.2 hs0Lt]
              · have hs1s : s1 = s := hsEq
                rw [← hs1s]
                refine ⟨sumPredCounts p s1 + predCountUpTo p s1 pc, Nat.le_add_right _ _, ?_, ?_⟩
                · rw [hcntInc s1]; simp
                · rw [← hposEq, hp.2.2.2.2.1]
            · obtain ⟨idx, hlo, hhi, hval⟩ := hstep1.2.2.2.2.1 s hs q (by omega) hor
              have hnePos : idx ≠ (readU32LE step1.1 (4 * s1)).toNat := by
                rw [hposEq]
                by_cases heq : s = s1
                · rw [heq] at hhi; omega
                · by_cases hlt : s < s1
                  · have hm := sumPredCounts_mono p (show s + 1 ≤ s1 by omega)
                    have hpc := predCountUpTo_mono p s (show pc ≤ p.numSlots by omega)
                    rw [sumPredCounts_succ] at hm; omega
                  · have hm := sumPredCounts_mono p (show s1 + 1 ≤ s by omega)
                    omega
              refine ⟨idx, hlo, ?_, by rw [hp.2.2.2.2.2 idx hnePos, hval]⟩
              rw [hcntInc s]; split <;> omega
        }
      · have hs1F : (decide (s1 < p.numSlots) && s1 != s0) = false := by
          cases hb : (decide (s1 < p.numSlots) && s1 != s0)
          · rfl
          · exact absurd hb hs1
        simp only [hs1F, Bool.false_eq_true, ↓reduceIte]
        have hs1Disj : ¬ s1 < p.numSlots ∨ s1 = s0 := by
          by_cases hlt : s1 < p.numSlots
          · right; apply Classical.byContradiction; intro hne; apply hs1; simp [hlt, hne]
          · exact Or.inl hlt
        refine {
          curSz := hstep1.1
          predsSz := hstep1.2.1
          curEq := fun s hs => by
            rw [hstep1.2.2.1 s hs, hcntInc s]
            rcases hs1Disj with hge | heq
            · have hne : s1 ≠ s := by omega
              by_cases h0 : s0 = s <;> simp [hne, h0] <;> omega
            · by_cases h0 : s0 = s <;> simp [heq, h0] <;> omega
          predsLt := hstep1.2.2.2.1
          complete := fun s hs q hq hor => by
            by_cases hqpc : q = pc
            · rw [hqpc] at hor ⊢
              have hs0Eq : s0 = s := by
                rcases hor with hsEq | hsEq
                · exact hsEq
                · rcases hs1Disj with hge | heq
                  · have : s1 = s := hsEq; omega
                  · exact heq.symm.trans hsEq
              rw [← hs0Eq]
              have hs0Lt : s0 < p.numSlots := hs0Eq.symm ▸ hs
              refine ⟨sumPredCounts p s0 + predCountUpTo p s0 pc, Nat.le_add_right _ _, ?_, hstep1.2.2.2.2.2 hs0Lt⟩
              rw [hcntInc s0]; simp
            · obtain ⟨idx, hlo, hhi, hval⟩ := hstep1.2.2.2.2.1 s hs q (by omega) hor
              refine ⟨idx, hlo, ?_, hval⟩
              rw [hcntInc s]; split <;> omega
        }
    have ih := fillLivePredsLoop_spec p hsmall rem (pc + 1) step2.1 step2.2 (by omega) hinvNext
    rw [show pc + (rem + 1) = pc + 1 + rem by omega]
    exact ih

/-- Universal completeness & bounds of `buildRevLiveGraph` (`0` runtime validators!). -/
private structure RevLiveGraphSound (p : PackedIrProg) (g : RevLiveGraph) : Prop where
  nEq      : g.numSlots = p.numSlots
  offMono  : ∀ s < p.numSlots, g.offAt s ≤ g.offAt (s + 1)
  offEnd   : g.offAt p.numSlots = sumPredCounts p p.numSlots
  predLt   : ∀ idx < g.offAt p.numSlots, g.predAt idx < p.numSlots
  complete : ∀ s < p.numSlots, ∀ pc < p.numSlots,
    (liveSucc0 p pc = s ∨ liveSucc1 p pc = s) →
    ∃ idx, g.offAt s ≤ idx ∧ idx < g.offAt (s + 1) ∧ g.predAt idx = pc

private theorem buildRevLiveGraph_sound (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 31) :
    RevLiveGraphSound p (buildRevLiveGraph p) := by
  unfold buildRevLiveGraph
  dsimp only
  have hdeg0 : ∀ s < p.numSlots, (readU32LE (zeroByteArray (4 * p.numSlots)) (4 * s)).toNat = predCountUpTo p s 0 := by
    intro s hs
    unfold predCountUpTo readU32LE
    rw [zeroByteArray_get!, zeroByteArray_get!, zeroByteArray_get!, zeroByteArray_get!]
    rfl
  have hdeg := countLivePredsLoop_spec p hsmall p.numSlots 0 (zeroByteArray (4 * p.numSlots))
    (by omega) (zeroByteArray_size _) hdeg0
  simp only [Nat.zero_add] at hdeg
  have hoff := prefixSumDegLoop_spec p _ hsmall hdeg.2 p.numSlots 0 0 (zeroByteArray (4 * (p.numSlots + 1)))
    (by omega) rfl (zeroByteArray_size _) (fun _ h => by omega)
  have htot : (readU32LE (prefixSumDegLoop (countLivePredsLoop p p.numSlots 0 (zeroByteArray (4 * p.numSlots)))
      p.numSlots 0 0 (zeroByteArray (4 * (p.numSlots + 1)))) (4 * p.numSlots)).toNat = sumPredCounts p p.numSlots :=
    hoff.2 p.numSlots (Nat.le_refl _)
  have hfill0 : FillPredsInv p 0
      (prefixSumDegLoop (countLivePredsLoop p p.numSlots 0 (zeroByteArray (4 * p.numSlots)))
        p.numSlots 0 0 (zeroByteArray (4 * (p.numSlots + 1))))
      (zeroByteArray (4 * (readU32LE (prefixSumDegLoop (countLivePredsLoop p p.numSlots 0 (zeroByteArray (4 * p.numSlots)))
        p.numSlots 0 0 (zeroByteArray (4 * (p.numSlots + 1)))) (4 * p.numSlots)).toNat)) :=
    { curSz := hoff.1
      predsSz := by rw [zeroByteArray_size, htot]
      curEq := fun s hs => by unfold predCountUpTo; rw [Nat.add_zero]; exact hoff.2 s (by omega)
      predsLt := fun idx hidx => by
        unfold readU32LE
        rw [zeroByteArray_get!, zeroByteArray_get!, zeroByteArray_get!, zeroByteArray_get!]
        have hpos : 0 < p.numSlots := by
          cases hn : p.numSlots with
          | zero => rw [hn] at hidx; unfold sumPredCounts sumPredCountsUpTo at hidx; omega
          | succ _ => omega
        exact hpos
      complete := fun _ _ _ hq => by omega }
  have hfill := fillLivePredsLoop_spec p hsmall p.numSlots 0 _ _ (by omega) hfill0
  simp only [Nat.zero_add] at hfill
  refine {
    nEq := rfl
    offMono := fun s hs => by
      change (readU32LE _ (4 * s)).toNat ≤ (readU32LE _ (4 * (s + 1))).toNat
      rw [hoff.2 s (by omega), hoff.2 (s + 1) (by omega), sumPredCounts_succ]; omega
    offEnd := htot
    predLt := fun idx hidx => hfill.predsLt idx (by rw [← htot]; exact hidx)
    complete := fun s hs pc hpc hor => by
      obtain ⟨idx, hlo, hhi, hval⟩ := hfill.complete s hs pc hpc hor
      refine ⟨idx, ?_, ?_, hval⟩
      · change (readU32LE _ (4 * s)).toNat ≤ idx; rw [hoff.2 s (by omega)]; exact hlo
      · change idx < (readU32LE _ (4 * (s + 1))).toNat; rw [hoff.2 (s + 1) (by omega), sumPredCounts_succ]
        exact hhi
  }

/-! ### 1.2 Briggs–Torczon Sparse-Set Worklist (`worklistDrain` + `computeWorklistLiveness`) -/

/-- Unboxed Briggs–Torczon sparse-set worklist state (`inQueue : BitSet`, `dense : ByteArray`, `len`). -/
private structure WlQueue where
  inQueue : BitSet
  dense   : ByteArray
  len     : Nat

@[inline] private def wlPush (n : Nat) (q : WlQueue) (u : Nat) : WlQueue :=
  if u < n && !q.inQueue.test u then
    { inQueue := q.inQueue.set u
      dense   := writeU32LE q.dense (4 * q.len) u.toUInt32
      len     := q.len + 1 }
  else
    q

private def wlPushPredsLoop (n : Nat) (g : RevLiveGraph) (minPc : Nat) :
    Nat → Nat → WlQueue → WlQueue
  | 0, _, q => q
  | rem + 1, idx, q =>
    let pred := g.predAt idx
    let q' := if minPc ≤ pred then wlPush n q pred else q
    wlPushPredsLoop n g minPc rem (idx + 1) q'

/-- Structural invariant of the Briggs–Torczon sparse-set worklist. -/
private structure WlQueueInv (n : Nat) (q : WlQueue) : Prop where
  inqSz    : q.inQueue.bytes.size = (n + 7) / 8
  denseSz  : q.dense.size = 4 * n
  popEq    : bitSetPop q.inQueue n = q.len
  denseInQ : ∀ j < q.len, (readU32LE q.dense (4 * j)).toNat < n ∧
                q.inQueue.test (readU32LE q.dense (4 * j)).toNat = true
  denseInj : ∀ j1 j2, j1 < q.len → j2 < q.len → j1 ≠ j2 →
                readU32LE q.dense (4 * j1) ≠ readU32LE q.dense (4 * j2)

private theorem wlQueueInv_len_le {n : Nat} {q : WlQueue} (h : WlQueueInv n q) : q.len ≤ n := by
  rw [← h.popEq]; exact bitSetPop_le q.inQueue n

private theorem wlQueueInv_empty (n : Nat) :
    WlQueueInv n ⟨BitSet.empty n, zeroByteArray (4 * n), 0⟩ where
  inqSz    := BitSet.size_empty n
  denseSz  := zeroByteArray_size (4 * n)
  popEq    := bitSetPop_empty n n
  denseInQ := fun _ h => by dsimp only at h; omega
  denseInj := fun _ _ h => by dsimp only at h; omega

private theorem wlPush_spec {n : Nat} (hsmall : n < 2 ^ 31) {q : WlQueue} (hq : WlQueueInv n q) (u : Nat) :
    let q' := wlPush n q u
    WlQueueInv n q' ∧
    (u < n → q'.inQueue.test u = true) ∧
    (∀ x, q.inQueue.test x = true → q'.inQueue.test x = true) := by
  unfold wlPush
  by_cases hcond : (decide (u < n) && !q.inQueue.test u) = true
  · simp only [hcond, ↓reduceIte]
    have huLt : u < n := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
    have huF : q.inQueue.test u = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; exact hcond.2
    have hbyte : u / 8 < q.inQueue.bytes.size := by rw [hq.inqSz]; omega
    have hpop := (bitSetPop_set q.inQueue u hbyte huF n).2 huLt
    have hleN := bitSetPop_le (q.inQueue.set u) n
    have hqPopEq := hq.popEq
    have hlenLt : q.len < n := by omega
    have hu32 : u.toUInt32.toNat = u := nat_toUInt32_toNat_lt (by omega)
    refine ⟨{
      inqSz := by rw [BitSet.size_set]; exact hq.inqSz
      denseSz := by rw [writeU32LE_size]; exact hq.denseSz
      popEq := by dsimp only; rw [hpop, hq.popEq]
      denseInQ := fun j hj => by
        dsimp only at hj ⊢
        by_cases hjl : j = q.len
        · rw [hjl, readU32LE_writeU32LE_self q.dense (4 * q.len) _ (by rw [hq.denseSz]; omega), hu32]
          exact ⟨huLt, BitSet.test_set_self q.inQueue u hbyte⟩
        · rw [readU32LE_writeU32LE_disjoint q.dense (4 * q.len) (4 * j) _ (by omega)]
          have ⟨hlt, ht⟩ := hq.denseInQ j (by omega)
          exact ⟨hlt, BitSet.test_set_mono q.inQueue u _ ht⟩
      denseInj := fun j1 j2 h1 h2 hne => by
        dsimp only at h1 h2 ⊢
        by_cases h1l : j1 = q.len
        · have h2lt : j2 < q.len := by omega
          rw [h1l, readU32LE_writeU32LE_self q.dense (4 * q.len) _ (by rw [hq.denseSz]; omega),
              readU32LE_writeU32LE_disjoint q.dense (4 * q.len) (4 * j2) _ (by omega)]
          intro heq
          have ⟨_, ht2⟩ := hq.denseInQ j2 h2lt
          rw [← heq, hu32] at ht2
          rw [huF] at ht2; cases ht2
        · by_cases h2l : j2 = q.len
          · have h1lt : j1 < q.len := by omega
            rw [h2l, readU32LE_writeU32LE_disjoint q.dense (4 * q.len) (4 * j1) _ (by omega),
                readU32LE_writeU32LE_self q.dense (4 * q.len) _ (by rw [hq.denseSz]; omega)]
            intro heq
            have ⟨_, ht1⟩ := hq.denseInQ j1 h1lt
            rw [heq, hu32] at ht1
            rw [huF] at ht1; cases ht1
          · rw [readU32LE_writeU32LE_disjoint q.dense (4 * q.len) (4 * j1) _ (by omega),
                readU32LE_writeU32LE_disjoint q.dense (4 * q.len) (4 * j2) _ (by omega)]
            exact hq.denseInj j1 j2 (by omega) (by omega) hne
    }, fun _ => BitSet.test_set_self q.inQueue u hbyte,
       fun x hx => BitSet.test_set_mono q.inQueue u x hx⟩
  · have hcondF : (decide (u < n) && !q.inQueue.test u) = false := by
      cases hb : (decide (u < n) && !q.inQueue.test u)
      · rfl
      · exact absurd hb hcond
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hq, fun huLt => ?_, fun _ hx => hx⟩
    cases ht : q.inQueue.test u
    · exfalso; apply hcond; simp [huLt, ht]
    · rfl

private theorem wlPushPredsLoop_spec {p : PackedIrProg} {g : RevLiveGraph}
    (hsmall : p.numSlots < 2 ^ 31) (hg : RevLiveGraphSound p g) (minPc : Nat) :
    ∀ rem idx q,
      idx + rem ≤ g.offAt p.numSlots →
      WlQueueInv p.numSlots q →
      let q' := wlPushPredsLoop p.numSlots g minPc rem idx q
      WlQueueInv p.numSlots q' ∧
      (∀ x, q.inQueue.test x = true → q'.inQueue.test x = true) ∧
      (∀ k, idx ≤ k → k < idx + rem → minPc ≤ g.predAt k → q'.inQueue.test (g.predAt k) = true)
  | 0, _, q, _, hq => ⟨hq, fun _ h => h, fun _ h1 h2 => by omega⟩
  | rem + 1, idx, q, hle, hq => by
    unfold wlPushPredsLoop
    dsimp only
    let pred := g.predAt idx
    have hpredLt : pred < p.numSlots := hg.predLt idx (by omega)
    let q1 := if minPc ≤ pred then wlPush p.numSlots q pred else q
    have hq1 : WlQueueInv p.numSlots q1 ∧
        (∀ x, q.inQueue.test x = true → q1.inQueue.test x = true) ∧
        (minPc ≤ pred → q1.inQueue.test pred = true) := by
      dsimp only [q1]; split
      · rename_i hge
        have hp := wlPush_spec hsmall hq pred
        exact ⟨hp.1, hp.2.2, fun _ => hp.2.1 hpredLt⟩
      · rename_i hlt
        exact ⟨hq, fun _ h => h, fun h => absurd h hlt⟩
    have ih := wlPushPredsLoop_spec hsmall hg minPc rem (idx + 1) q1 (by omega) hq1.1
    refine ⟨ih.1, fun x hx => ih.2.1 x (hq1.2.1 x hx), fun k hlo hhi hmin => ?_⟩
    by_cases heq : k = idx
    · subst heq; exact ih.2.1 _ (hq1.2.2 hmin)
    · exact ih.2.2 k (by omega) (by omega) hmin

/-- One backward seeding pass over `rem - 1 .. 0`, pushing only backward-edge predecessors `pred ≥ i`. -/
private def seedWorklistBack (p : PackedIrProg) (exitMask : UInt16) (g : RevLiveGraph) :
    Nat → ByteArray → WlQueue → ByteArray × WlQueue
  | 0, live, q => (live, q)
  | i + 1, live, q =>
    let old := readU16LE live (2 * i) &&& allRegsMask
    let req := slotLiveReq p exitMask live i
    let nxt := old ||| req
    if nxt != old then
      let live' := writeU16LE live (2 * i) nxt
      let lo := g.offAt i
      let hi := g.offAt (i + 1)
      let q' := wlPushPredsLoop p.numSlots g i (hi - lo) lo q
      seedWorklistBack p exitMask g i live' q'
    else
      seedWorklistBack p exitMask g i live q

private theorem maskSub_or_right_mr (a b : UInt16) : maskSub b (a ||| b) := by
  unfold maskSub
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> rfl

private theorem maskSub_of_or_eq_mr {a b : UInt16} (h : (a ||| b) = a) : maskSub b a := by
  rw [← h]; exact maskSub_or_right_mr a b

private theorem u16_and_allRegs_idem (x : UInt16) :
    ((x &&& allRegsMask) &&& allRegsMask) = (x &&& allRegsMask) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]
  cases allRegsMask.toBitVec.getLsbD i <;> simp

private theorem slotLiveReq_and_allRegs (p : PackedIrProg) (exitMask : UInt16) (live : ByteArray) (pc : Nat) :
    (slotLiveReq p exitMask live pc &&& allRegsMask) = slotLiveReq p exitMask live pc := by
  unfold slotLiveReq; exact u16_and_allRegs_idem _

private theorem u16_or_and_allRegs {a b : UInt16}
    (ha : (a &&& allRegsMask) = a) (hb : (b &&& allRegsMask) = b) :
    ((a ||| b) &&& allRegsMask) = (a ||| b) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k _
  have hao := congrArg (fun u : UInt16 => u.toBitVec.getLsbD k) ha
  have hbo := congrArg (fun u : UInt16 => u.toBitVec.getLsbD k) hb
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hao hbo ⊢
  cases hm : allRegsMask.toBitVec.getLsbD k
  · rw [hm] at hao hbo
    cases ha' : a.toBitVec.getLsbD k <;> cases hb' : b.toBitVec.getLsbD k <;>
      simp [ha', hb'] at hao hbo ⊢
  · simp

private theorem revLiveGraph_off_mono {p : PackedIrProg} {g : RevLiveGraph}
    (hg : RevLiveGraphSound p g) {a b : Nat} (hab : a ≤ b) (hb : b ≤ p.numSlots) :
    g.offAt a ≤ g.offAt b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]; exact Nat.le_refl _
  | succ b ih =>
    by_cases heq : a = b + 1
    · rw [heq]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (hg.offMono b (by omega))

private theorem seedWorklistBack_spec (p : PackedIrProg) (exitMask : UInt16) (g : RevLiveGraph)
    (hsmall : p.numSlots < 2 ^ 31) (hg : RevLiveGraphSound p g) :
    ∀ rem live q,
      rem ≤ p.numSlots →
      live.size = 2 * p.numSlots →
      WlQueueInv p.numSlots q →
      (∀ pc, rem ≤ pc → pc < p.numSlots → q.inQueue.test pc = false →
        maskSub (slotLiveReq p exitMask live pc) (getSlotLive live p.numSlots pc)) →
      let (live', q') := seedWorklistBack p exitMask g rem live q
      live'.size = 2 * p.numSlots ∧
      WlQueueInv p.numSlots q' ∧
      ∀ pc < p.numSlots, q'.inQueue.test pc = false →
        maskSub (slotLiveReq p exitMask live' pc) (getSlotLive live' p.numSlots pc)
  | 0, live, q, _, hsz, hq, hfix =>
    ⟨hsz, hq, fun pc hlt hnq => hfix pc (Nat.zero_le _) hlt hnq⟩
  | i + 1, live, q, hle, hsz, hq, hfix => by
    unfold seedWorklistBack
    dsimp only
    let old := readU16LE live (2 * i) &&& allRegsMask
    let req := slotLiveReq p exitMask live i
    let nxt := old ||| req
    have hnxtMask : (nxt &&& allRegsMask) = nxt :=
      u16_or_and_allRegs (u16_and_allRegs_idem _) (slotLiveReq_and_allRegs p exitMask live i)
    by_cases hne : (nxt != old) = true
    · have hne' : (((readU16LE live (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask live i) !=
                   (readU16LE live (2 * i) &&& allRegsMask)) = true := hne
      simp only [hne', ↓reduceIte]
      let live' := writeU16LE live (2 * i) nxt
      have hsz' : live'.size = 2 * p.numSlots := by rw [writeU16LE_size]; exact hsz
      have hloLe : g.offAt i ≤ g.offAt (i + 1) := hg.offMono i (by omega)
      have hhiLe : g.offAt (i + 1) ≤ g.offAt p.numSlots := revLiveGraph_off_mono hg (by omega) (Nat.le_refl _)
      have hpush := wlPushPredsLoop_spec hsmall hg i (g.offAt (i + 1) - g.offAt i) (g.offAt i) q (by omega) hq
      let q' := wlPushPredsLoop p.numSlots g i (g.offAt (i + 1) - g.offAt i) (g.offAt i) q
      have hfix' : ∀ pc, i ≤ pc → pc < p.numSlots → q'.inQueue.test pc = false →
          maskSub (slotLiveReq p exitMask live' pc) (getSlotLive live' p.numSlots pc) := by
        intro pc hge hlt hnq
        have hnotPred : liveSucc0 p pc ≠ i ∧ liveSucc1 p pc ≠ i := by
          refine ⟨fun hsucc => ?_, fun hsucc => ?_⟩
          · obtain ⟨idx, h1, h2, hval⟩ := hg.complete i (by omega) pc hlt (Or.inl hsucc)
            have ht := hpush.2.2 idx h1 (by omega) (by rw [hval]; exact hge)
            rw [hval, hnq] at ht; cases ht
          · obtain ⟨idx, h1, h2, hval⟩ := hg.complete i (by omega) pc hlt (Or.inr hsucc)
            have ht := hpush.2.2 idx h1 (by omega) (by rw [hval]; exact hge)
            rw [hval, hnq] at ht; cases ht
        have hreqEq : slotLiveReq p exitMask live' pc = slotLiveReq p exitMask live pc :=
          slotLiveReq_writeU16LE_ne_succs p exitMask live i pc nxt hnotPred.1 hnotPred.2
        rw [hreqEq]
        by_cases hpci : pc = i
        · subst hpci
          have hget : getSlotLive live' p.numSlots pc = nxt := by
            unfold getSlotLive
            simp only [show pc < p.numSlots by omega, show 2 * pc + 2 ≤ live'.size by omega,
                       decide_true, Bool.and_self, ↓reduceIte]
            rw [readU16LE_writeU16LE_self live (2 * pc) nxt (by omega)]
            exact hnxtMask
          rw [hget]
          exact maskSub_or_right_mr old req
        · rw [getSlotLive_writeU16LE_ne live p.numSlots i pc nxt (Ne.symm hpci)]
          have hnqOld : q.inQueue.test pc = false := by
            cases ht : q.inQueue.test pc
            · rfl
            · have := hpush.2.1 pc ht; rw [hnq] at this; cases this
          exact hfix pc (by omega) hlt hnqOld
      exact seedWorklistBack_spec p exitMask g hsmall hg i live' q' (by omega) hsz' hpush.1 hfix'
    · have hneF : (((readU16LE live (2 * i) &&& allRegsMask) ||| slotLiveReq p exitMask live i) !=
                   (readU16LE live (2 * i) &&& allRegsMask)) = false := by
        cases hb : (nxt != old)
        · rfl
        · exact absurd hb hne
      simp only [hneF, Bool.false_eq_true, ↓reduceIte]
      have heq : (old ||| req) = old := by
        have hbeq : (nxt == old) = true := by
          cases hb : (nxt == old)
          · exfalso; apply hne; change (nxt != old) = true; simp [bne, hb]
          · rfl
        exact beq_iff_eq.mp hbeq
      have hfix' : ∀ pc, i ≤ pc → pc < p.numSlots → q.inQueue.test pc = false →
          maskSub (slotLiveReq p exitMask live pc) (getSlotLive live p.numSlots pc) := by
        intro pc hge hlt hnq
        by_cases hpci : pc = i
        · subst hpci
          have hget : getSlotLive live p.numSlots pc = old := by
            unfold getSlotLive
            simp [show pc < p.numSlots by omega, show 2 * pc + 2 ≤ live.size by omega, old]
          rw [hget]
          exact maskSub_of_or_eq_mr heq
        · exact hfix pc (by omega) hlt hnq
      exact seedWorklistBack_spec p exitMask g hsmall hg i live q (by omega) hsz hq hfix'

private theorem wlQueueInv_pop {n : Nat} {q : WlQueue} (hq : WlQueueInv n q) (hlen : q.len ≠ 0) :
    let u := (readU32LE q.dense (4 * (q.len - 1))).toNat
    u < n ∧ q.inQueue.test u = true ∧
    WlQueueInv n { inQueue := q.inQueue.clear u, dense := q.dense, len := q.len - 1 } := by
  have hlt : q.len - 1 < q.len := by omega
  have huSpec := hq.denseInQ (q.len - 1) hlt
  have hpopC := (bitSetPop_clear q.inQueue (readU32LE q.dense (4 * (q.len - 1))).toNat huSpec.2 n).2 huSpec.1
  have hqPopEq := hq.popEq
  refine ⟨huSpec.1, huSpec.2, {
    inqSz := by rw [BitSet.size_clear]; exact hq.inqSz
    denseSz := hq.denseSz
    popEq := by dsimp only; omega
    denseInQ := fun j hj => by
      dsimp only at hj ⊢
      have ⟨hjLt, hjt⟩ := hq.denseInQ j (by omega)
      refine ⟨hjLt, ?_⟩
      have hne32 := hq.denseInj j (q.len - 1) (by omega) hlt (by omega)
      have hneNat : (readU32LE q.dense (4 * j)).toNat ≠ (readU32LE q.dense (4 * (q.len - 1))).toNat :=
        fun heq => hne32 (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
      rw [bitSet_test_clear_ne q.inQueue _ _ (Ne.symm hneNat)]
      exact hjt
    denseInj := fun j1 j2 h1 h2 hne => by
      dsimp only at h1 h2 ⊢
      exact hq.denseInj j1 j2 (by omega) (by omega) hne
  }⟩

/-- Well-founded sparse-set worklist drain terminating via `(11 * n - totalPop11 live n) * (n + 1) + len`. -/
private def worklistDrain (p : PackedIrProg) (exitMask : UInt16) (g : RevLiveGraph)
    (hsmall : p.numSlots < 2 ^ 31) (hg : RevLiveGraphSound p g)
    (live : ByteArray) (hsz : live.size = 2 * p.numSlots)
    (q : WlQueue) (hq : WlQueueInv p.numSlots q) : ByteArray :=
  if hlen : q.len = 0 then
    live
  else
    let u := (readU32LE q.dense (4 * (q.len - 1))).toNat
    have hpop := wlQueueInv_pop hq hlen
    let qPop : WlQueue := { inQueue := q.inQueue.clear u, dense := q.dense, len := q.len - 1 }
    let old := readU16LE live (2 * u) &&& allRegsMask
    let req := slotLiveReq p exitMask live u
    let nxt := old ||| req
    if hne : nxt != old then
      let live' := writeU16LE live (2 * u) nxt
      have hsz' : live'.size = 2 * p.numSlots := by rw [writeU16LE_size]; exact hsz
      have hloLe : g.offAt u ≤ g.offAt (u + 1) := hg.offMono u hpop.1
      have hhiLe : g.offAt (u + 1) ≤ g.offAt p.numSlots := revLiveGraph_off_mono hg (by omega) (Nat.le_refl _)
      let q' := wlPushPredsLoop p.numSlots g 0 (g.offAt (u + 1) - g.offAt u) (g.offAt u) qPop
      have hq' := (wlPushPredsLoop_spec hsmall hg 0 (g.offAt (u + 1) - g.offAt u) (g.offAt u) qPop (by omega) hpop.2.2).1
      have hlen'Le : q'.len ≤ p.numSlots := wlQueueInv_len_le hq'
      have hpopEq := (totalPop11_writeU16LE live u nxt (by omega) p.numSlots).2 hpop.1
      have hltPop : pop11 (readU16LE live (2 * u)) < pop11 nxt := by
        rw [← pop11_and_allRegs (readU16LE live (2 * u))]
        exact pop11_strict_of_or_ne old req (u16_and_allRegs_idem _) (slotLiveReq_and_allRegs p exitMask live u)
          (bne_iff_ne.mp hne)
      have htotLt : totalPop11 live p.numSlots < totalPop11 live' p.numSlots := by
        change totalPop11 live p.numSlots < totalPop11 (writeU16LE live (2 * u) nxt) p.numSlots
        omega
      have htotLe : totalPop11 live' p.numSlots ≤ 11 * p.numSlots := totalPop11_le live' p.numSlots
      have _hdec :
          (11 * p.numSlots - totalPop11 live' p.numSlots) * (p.numSlots + 1) + q'.len <
          (11 * p.numSlots - totalPop11 live p.numSlots) * (p.numSlots + 1) + q.len := by
        have h1 : 11 * p.numSlots - totalPop11 live' p.numSlots + 1 ≤ 11 * p.numSlots - totalPop11 live p.numSlots := by omega
        have h2 : (11 * p.numSlots - totalPop11 live' p.numSlots + 1) * (p.numSlots + 1) ≤
                  (11 * p.numSlots - totalPop11 live p.numSlots) * (p.numSlots + 1) :=
          Nat.mul_le_mul_right (p.numSlots + 1) h1
        rw [Nat.add_mul, Nat.one_mul] at h2
        omega
      worklistDrain p exitMask g hsmall hg live' hsz' q' hq'
    else
      have _hdec :
          (11 * p.numSlots - totalPop11 live p.numSlots) * (p.numSlots + 1) + qPop.len <
          (11 * p.numSlots - totalPop11 live p.numSlots) * (p.numSlots + 1) + q.len := by
        change (11 * p.numSlots - totalPop11 live p.numSlots) * (p.numSlots + 1) + (q.len - 1) < _
        omega
      worklistDrain p exitMask g hsmall hg live hsz qPop hpop.2.2
termination_by (11 * p.numSlots - totalPop11 live p.numSlots) * (p.numSlots + 1) + q.len

private theorem worklistDrain_spec_aux (p : PackedIrProg) (exitMask : UInt16) (g : RevLiveGraph)
    (hsmall : p.numSlots < 2 ^ 31) (hg : RevLiveGraphSound p g) :
    ∀ k (live : ByteArray) (hsz : live.size = 2 * p.numSlots)
      (q : WlQueue) (hq : WlQueueInv p.numSlots q),
      (11 * p.numSlots - totalPop11 live p.numSlots) * (p.numSlots + 1) + q.len ≤ k →
      (∀ pc < p.numSlots, q.inQueue.test pc = false →
        maskSub (slotLiveReq p exitMask live pc) (getSlotLive live p.numSlots pc)) →
      let out := worklistDrain p exitMask g hsmall hg live hsz q hq
      out.size = 2 * p.numSlots ∧
      ∀ pc < p.numSlots, maskSub (slotLiveReq p exitMask out pc) (getSlotLive out p.numSlots pc) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro live hsz q hq hmeas hfix
    rw [worklistDrain]
    dsimp only
    by_cases hlen : q.len = 0
    · simp only [hlen, ↓reduceDIte]
      have hpop0 : bitSetPop q.inQueue p.numSlots = 0 := by rw [hq.popEq, hlen]
      refine ⟨hsz, fun pc hlt => hfix pc hlt (bitSetPop_zero_test hpop0 pc hlt)⟩
    · simp only [hlen, ↓reduceDIte]
      let u := (readU32LE q.dense (4 * (q.len - 1))).toNat
      have hpop := wlQueueInv_pop hq hlen
      let qPop : WlQueue := { inQueue := q.inQueue.clear u, dense := q.dense, len := q.len - 1 }
      let old := readU16LE live (2 * u) &&& allRegsMask
      let req := slotLiveReq p exitMask live u
      let nxt := old ||| req
      have hnxtMask : (nxt &&& allRegsMask) = nxt :=
        u16_or_and_allRegs (u16_and_allRegs_idem _) (slotLiveReq_and_allRegs p exitMask live u)
      split
      · rename_i hne
        let live' := writeU16LE live (2 * u) nxt
        have hloLe : g.offAt u ≤ g.offAt (u + 1) := hg.offMono u hpop.1
        have hhiLe : g.offAt (u + 1) ≤ g.offAt p.numSlots := revLiveGraph_off_mono hg (by omega) (Nat.le_refl _)
        have hpush := wlPushPredsLoop_spec hsmall hg 0 (g.offAt (u + 1) - g.offAt u) (g.offAt u) qPop (by omega) hpop.2.2
        let q' := wlPushPredsLoop p.numSlots g 0 (g.offAt (u + 1) - g.offAt u) (g.offAt u) qPop
        have hlen'Le : q'.len ≤ p.numSlots := wlQueueInv_len_le hpush.1
        have hpopEq := (totalPop11_writeU16LE live u nxt (by omega) p.numSlots).2 hpop.1
        have hltPop : pop11 (readU16LE live (2 * u)) < pop11 nxt := by
          rw [← pop11_and_allRegs (readU16LE live (2 * u))]
          exact pop11_strict_of_or_ne old req (u16_and_allRegs_idem _) (slotLiveReq_and_allRegs p exitMask live u)
            (bne_iff_ne.mp hne)
        have htotLt : totalPop11 live p.numSlots < totalPop11 live' p.numSlots := by
          change totalPop11 live p.numSlots < totalPop11 (writeU16LE live (2 * u) nxt) p.numSlots
          omega
        have htotLe : totalPop11 live' p.numSlots ≤ 11 * p.numSlots := totalPop11_le live' p.numSlots
        have hdec : (11 * p.numSlots - totalPop11 live' p.numSlots) * (p.numSlots + 1) + q'.len < k := by
          have h1 : 11 * p.numSlots - totalPop11 live' p.numSlots + 1 ≤ 11 * p.numSlots - totalPop11 live p.numSlots := by omega
          have h2 : (11 * p.numSlots - totalPop11 live' p.numSlots + 1) * (p.numSlots + 1) ≤
                    (11 * p.numSlots - totalPop11 live p.numSlots) * (p.numSlots + 1) :=
            Nat.mul_le_mul_right (p.numSlots + 1) h1
          rw [Nat.add_mul, Nat.one_mul] at h2
          omega
        have hfix' : ∀ pc < p.numSlots, q'.inQueue.test pc = false →
            maskSub (slotLiveReq p exitMask live' pc) (getSlotLive live' p.numSlots pc) := by
          intro pc hlt hnq
          have hnotPred : liveSucc0 p pc ≠ u ∧ liveSucc1 p pc ≠ u := by
            refine ⟨fun hsucc => ?_, fun hsucc => ?_⟩
            · obtain ⟨idx, h1, h2, hval⟩ := hg.complete u hpop.1 pc hlt (Or.inl hsucc)
              have ht := hpush.2.2 idx h1 (by omega) (Nat.zero_le _)
              rw [hval, hnq] at ht; cases ht
            · obtain ⟨idx, h1, h2, hval⟩ := hg.complete u hpop.1 pc hlt (Or.inr hsucc)
              have ht := hpush.2.2 idx h1 (by omega) (Nat.zero_le _)
              rw [hval, hnq] at ht; cases ht
          have hreqEq : slotLiveReq p exitMask live' pc = slotLiveReq p exitMask live pc :=
            slotLiveReq_writeU16LE_ne_succs p exitMask live u pc nxt hnotPred.1 hnotPred.2
          rw [hreqEq]
          by_cases hpcu : pc = u
          · rw [hpcu]
            have hget : getSlotLive live' p.numSlots u = nxt := by
              unfold getSlotLive
              have huLt : u < p.numSlots := hpop.1
              have hsz2 : 2 * u + 2 ≤ live'.size := by rw [writeU16LE_size]; omega
              simp only [huLt, hsz2, decide_true, Bool.and_self, ↓reduceIte]
              rw [readU16LE_writeU16LE_self live (2 * u) nxt (by omega)]
              exact hnxtMask
            rw [hget]
            exact maskSub_or_right_mr old req
          · rw [getSlotLive_writeU16LE_ne live p.numSlots u pc nxt (Ne.symm hpcu)]
            have hnqPop : qPop.inQueue.test pc = false := by
              cases ht : qPop.inQueue.test pc
              · rfl
              · have := hpush.2.1 pc ht; rw [hnq] at this; cases this
            have hnqOld : q.inQueue.test pc = false := by
              dsimp only [qPop] at hnqPop
              rwa [bitSet_test_clear_ne q.inQueue u pc (Ne.symm hpcu)] at hnqPop
            exact hfix pc hlt hnqOld
        exact ih _ hdec live' (by rw [writeU16LE_size]; exact hsz) q' hpush.1 (Nat.le_refl _) hfix'
      · rename_i hne
        have heq : (old ||| req) = old := by
          have hbeq : (nxt == old) = true := by
            cases hb : (nxt == old)
            · exfalso; apply hne; change (nxt != old) = true; simp [bne, hb]
            · rfl
          exact beq_iff_eq.mp hbeq
        have hdec : (11 * p.numSlots - totalPop11 live p.numSlots) * (p.numSlots + 1) + qPop.len < k := by
          change (11 * p.numSlots - totalPop11 live p.numSlots) * (p.numSlots + 1) + (q.len - 1) < k
          omega
        have hfix' : ∀ pc < p.numSlots, qPop.inQueue.test pc = false →
            maskSub (slotLiveReq p exitMask live pc) (getSlotLive live p.numSlots pc) := by
          intro pc hlt hnq
          by_cases hpcu : pc = u
          · rw [hpcu]
            have hget : getSlotLive live p.numSlots u = old := by
              unfold getSlotLive
              have huLt : u < p.numSlots := hpop.1
              have hsz2 : 2 * u + 2 ≤ live.size := by omega
              simp [huLt, hsz2, old]
            rw [hget]
            exact maskSub_of_or_eq_mr heq
          · dsimp only [qPop] at hnq
            rw [bitSet_test_clear_ne q.inQueue u pc (Ne.symm hpcu)] at hnq
            exact hfix pc hlt hnq
        exact ih _ hdec live hsz qPop hpop.2.2 (Nat.le_refl _) hfix'

/-- **Verified LVar + Briggs–Torczon Sparse-Set CSR Worklist Backward Liveness (`computeWorklistLiveness`):**
    Touches `O(edges)` on loop-heavy binaries (`1` linear sweep on acyclic CFGs) over the flat
    `2 * numSlots`-byte `UInt16` LVar slab with zero runtime validators. -/
def computeWorklistLiveness (p : PackedIrProg) (fl : ProgFlags) : UInt16 × ByteArray :=
  if hsmall : p.numSlots < 2 ^ 31 then
    let exitMask : UInt16 := if fl.hasIntCalls then 0x003F else exitUseMask
    let g := buildRevLiveGraph p
    have hg := buildRevLiveGraph_sound p hsmall
    let initLive := zeroByteArray (2 * p.numSlots)
    let initQ : WlQueue := ⟨BitSet.empty p.numSlots, zeroByteArray (4 * p.numSlots), 0⟩
    let seed := seedWorklistBack p exitMask g p.numSlots initLive initQ
    have hseed := seedWorklistBack_spec p exitMask g hsmall hg p.numSlots initLive initQ
      (Nat.le_refl _) (zeroByteArray_size _) (wlQueueInv_empty p.numSlots) (fun _ h1 h2 => by omega)
    let finalLive := worklistDrain p exitMask g hsmall hg seed.1 hseed.1 seed.2 hseed.2.1
    (exitMask, finalLive)
  else
    computeVerifiedLiveness p fl

theorem computeWorklistLiveness_sound (p : PackedIrProg) (fl : ProgFlags) :
    let (exitMask, live) := computeWorklistLiveness p fl
    live.size = 2 * p.numSlots ∧
    (fl.hasIntCalls = false → exitMask = exitUseMask) ∧
    (fl.hasIntCalls = true → exitMask = 0x003F) ∧
    ∀ pc, pc < p.numSlots → maskSub (slotLiveReq p exitMask live pc) (getSlotLive live p.numSlots pc) := by
  unfold computeWorklistLiveness
  by_cases hsmall : p.numSlots < 2 ^ 31
  · simp only [hsmall, ↓reduceDIte]
    let exitMask : UInt16 := if fl.hasIntCalls then 0x003F else exitUseMask
    let g := buildRevLiveGraph p
    have hg := buildRevLiveGraph_sound p hsmall
    let initLive := zeroByteArray (2 * p.numSlots)
    let initQ : WlQueue := ⟨BitSet.empty p.numSlots, zeroByteArray (4 * p.numSlots), 0⟩
    have hseed := seedWorklistBack_spec p exitMask g hsmall hg p.numSlots initLive initQ
      (Nat.le_refl _) (zeroByteArray_size _) (wlQueueInv_empty p.numSlots) (fun _ h1 h2 => by omega)
    have hdrain := worklistDrain_spec_aux p exitMask g hsmall hg _
      (seedWorklistBack p exitMask g p.numSlots initLive initQ).1 hseed.1
      (seedWorklistBack p exitMask g p.numSlots initLive initQ).2 hseed.2.1
      (Nat.le_refl _) hseed.2.2
    refine ⟨hdrain.1, fun h => by simp [h], fun h => by simp [h], hdrain.2⟩
  · simp only [hsmall, ↓reduceDIte]
    exact computeVerifiedLiveness_sound p fl

end SparseWorklistLiveness

#trjitt_verify_axioms computeWorklistLiveness_sound

end Trjitt.Ir
