import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.PassBase
import Trjitt.Ir.SlabCursor
import Trjitt.Backend.MachPlan

/-!
# Zero-Boxing `@[csimp]` Frontend Bridge & 1-Pass `MachPlan` CFG Builder (`Trjitt.Ir.FastFrontend`)

Eliminates two major whole-program frontend & lowering bottlenecks without touching upstream
`.olean` artifacts or adding any runtime validator:

1. **Zero-Boxing `@[csimp]` Frontend Bridge (`verifyAndLiftPacked` → `verifyRawToPackedExact`):**
   - `verifyAndLiftPacked` is the authoritative single-source specification composing
     `Sbpf.verifyProgramWithConfig` with `PackedSem.liftVerifiedProgramWithRaw`.
   - `verifyRawToPackedExact` decodes raw `.text` bytes straight into the 16-byte/slot unboxed
     `ByteArray` slab and unboxed `BitSet` leader mask (`0` `Array (Option Insn)` heap boxes,
     `0` `Array Bool`, `0` discarded `Array BasicBlock` / `Array (Option Nat)` allocations!).
   - Proves exact propositional equality on BOTH `.ok` and `.error` for ALL inputs (`funext`
     `@[csimp] theorem verifyAndLiftPacked_eq_verifyRawToPackedExact`), including bit-for-bit
     `ByteArray` extensionality on `slots` and `BitSet` extensionality on `leaders`.
2. **1-Pass No-Liveness `MachPlan` CFG Builder (`buildBlockBoundsCfg`):**
   - Partitions `p.isLeader` into identical `(blockStart, blockEnd)` arrays and scans exact
     call classification flags (`hasInternalCalls`, `hasSyscalls`, `hasCallReg`) in ONE linear
     pass over `0 .. p.numSlots - 1` (`0` `pcToBlock` `4*N`-byte slab, `0` successor arrays,
     `0` RPO DFS, `0` backward liveness fixpoint).
   - Proves exact `(blockStart, blockEnd, numBlocks)` identity with `buildCfgSummary`, exact
     call-flag iff completeness, and `MachPlanWf p (buildMachPlan p (buildBlockBoundsCfg p))`.

Strictly `[propext, Classical.choice, Quot.sound]`; ZERO `sorry`, ZERO custom `axiom`,
ZERO `bv_decide`, ZERO `native_decide`, ZERO `Array (Option ...)` allocations.
-/

namespace Trjitt.Ir.FastFrontend

open Trjitt.Sbpf
open Trjitt.Ir
open Trjitt.Backend

/-! ## 1. Pure-Kernel `ByteArray` (`UInt64`-Aligned) & `BitSet` Extensionality -/

private theorem byteArray_ext_get! {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ i < a.size, a.get! i = b.get! i) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      apply Array.ext
      · exact hsz
      · intro i hi1 hi2
        have h1 : da[i]'hi1 = da[i]! := (getElem!_pos da i hi1).symm
        have h2 : db[i]'hi2 = db[i]! := (getElem!_pos db i hi2).symm
        rw [h1, h2]
        exact hget i hi1

private theorem u8_toUInt32_getLsbD (x : UInt8) (k : Nat) :
    x.toUInt32.toBitVec.getLsbD k = (decide (k < 8) && x.toBitVec.getLsbD k) := by
  have h : x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 256 := x.toBitVec.isLt
    change x.toUInt32.toNat = x.toNat % 2 ^ 32
    rw [UInt8.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hk : k < 8
  · simp [hk, show k < 32 by omega]
  · simp [hk, BitVec.getLsbD_of_ge x.toBitVec k (by omega)]

private theorem u32_shl_getLsbD (x s : UInt32) (hs : s.toNat < 32) (k : Nat) (hk : k < 32) :
    (x <<< s).toBitVec.getLsbD k = (decide (s.toNat ≤ k) && x.toBitVec.getLsbD (k - s.toNat)) := by
  have hm : (s.toBitVec % 32#32).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 32 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt32.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 32#32).toNat).getLsbD k = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : k < s.toNat
  · simp [hk, hlt, show ¬ (s.toNat ≤ k) by omega]
  · simp [hk, hlt, show s.toNat ≤ k by omega]

private theorem u32_toUInt64_getLsbD (x : UInt32) (k : Nat) :
    x.toUInt64.toBitVec.getLsbD k = (decide (k < 32) && x.toBitVec.getLsbD k) := by
  have h : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    change x.toUInt64.toNat = x.toNat % 2 ^ 64
    rw [UInt32.toNat_toUInt64]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hk : k < 32
  · simp [hk, show k < 64 by omega]
  · simp [hk, BitVec.getLsbD_of_ge x.toBitVec k (by omega)]

private theorem u64_shl32_getLsbD (x : UInt64) (k : Nat) (hk : k < 64) :
    (x <<< 32).toBitVec.getLsbD k = (decide (32 ≤ k) && x.toBitVec.getLsbD (k - 32)) := by
  have hm : ((32 : UInt64).toBitVec % 64#64).toNat = 32 := by decide
  rw [UInt64.toBitVec_shiftLeft]
  change (x.toBitVec <<< ((32 : UInt64).toBitVec % 64#64).toNat).getLsbD k = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : k < 32
  · simp [hk, hlt, show ¬ (32 ≤ k) by omega]
  · simp [hk, hlt, show 32 ≤ k by omega]

private theorem readU32LE_getLsbD (b : ByteArray) (off k : Nat) (hk : k < 32) :
    (readU32LE b off).toBitVec.getLsbD k =
      if k < 8 then (b.get! off).toBitVec.getLsbD k
      else if k < 16 then (b.get! (off + 1)).toBitVec.getLsbD (k - 8)
      else if k < 24 then (b.get! (off + 2)).toBitVec.getLsbD (k - 16)
      else (b.get! (off + 3)).toBitVec.getLsbD (k - 24) := by
  unfold readU32LE
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or]
  rw [u32_shl_getLsbD _ 8 (by decide) k hk,
      u32_shl_getLsbD _ 16 (by decide) k hk,
      u32_shl_getLsbD _ 24 (by decide) k hk,
      u8_toUInt32_getLsbD, u8_toUInt32_getLsbD, u8_toUInt32_getLsbD, u8_toUInt32_getLsbD]
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have h24 : (24 : UInt32).toNat = 24 := rfl
  simp only [h8, h16, h24]
  by_cases h1 : k < 8
  · simp [h1, show ¬ (8 ≤ k) by omega, show ¬ (16 ≤ k) by omega, show ¬ (24 ≤ k) by omega]
  · by_cases h2 : k < 16
    · simp [h1, h2, show 8 ≤ k by omega, show k - 8 < 8 by omega,
            show ¬ (16 ≤ k) by omega, show ¬ (24 ≤ k) by omega]
    · by_cases h3 : k < 24
      · simp [h1, h2, h3, show ¬ (k - 8 < 8) by omega, show 16 ≤ k by omega,
              show k - 16 < 8 by omega, show ¬ (24 ≤ k) by omega]
      · simp [h1, h2, h3, show ¬ (k - 8 < 8) by omega, show ¬ (k - 16 < 8) by omega,
              show 24 ≤ k by omega, show k - 24 < 8 by omega]

private theorem readU64LE_eq_bytes {a b : ByteArray} {off : Nat}
    (h : readU64LE a off = readU64LE b off) :
    ∀ d < 8, a.get! (off + d) = b.get! (off + d) := by
  have h32 : ∀ (x y : ByteArray) (p : Nat), readU32LE x p = readU32LE y p →
      ∀ d < 4, x.get! (p + d) = y.get! (p + d) := fun x y p heq d hd => by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    have h1 := congrArg (fun u : UInt32 => u.toBitVec.getLsbD (8 * d + bit)) heq
    rw [readU32LE_getLsbD x p (8 * d + bit) (by omega),
        readU32LE_getLsbD y p (8 * d + bit) (by omega)] at h1
    have hd4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd4 with rfl | rfl | rfl | rfl
    · simpa [show bit < 8 by omega] using h1
    · simpa [show ¬ (8 + bit < 8) by omega, show 8 + bit < 16 by omega, show 8 + bit - 8 = bit by omega] using h1
    · simpa [show ¬ (16 + bit < 8) by omega, show ¬ (16 + bit < 16) by omega,
             show 16 + bit < 24 by omega, show 16 + bit - 16 = bit by omega] using h1
    · simpa [show ¬ (24 + bit < 8) by omega, show ¬ (24 + bit < 16) by omega,
             show ¬ (24 + bit < 24) by omega, show 24 + bit - 24 = bit by omega] using h1
  have hlo : readU32LE a off = readU32LE b off := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun u : UInt64 => u.toBitVec.getLsbD k) h
    unfold readU64LE at h1
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shl32_getLsbD _ k (by omega),
               u32_toUInt64_getLsbD] at h1
    simpa [hk, show ¬ (32 ≤ k) by omega] using h1
  have hhi : readU32LE a (off + 4) = readU32LE b (off + 4) := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
    have h1 := congrArg (fun u : UInt64 => u.toBitVec.getLsbD (32 + k)) h
    unfold readU64LE at h1
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shl32_getLsbD _ (32 + k) (by omega),
               u32_toUInt64_getLsbD] at h1
    simpa [show ¬ (32 + k < 32) by omega, show 32 ≤ 32 + k by omega,
           show 32 + k - 32 = k by omega, hk] using h1
  intro d hd
  by_cases hlt4 : d < 4
  · exact h32 a b off hlo d hlt4
  · have hsub : d - 4 < 4 := by omega
    have hadd : off + 4 + (d - 4) = off + d := by omega
    have := h32 a b (off + 4) hhi (d - 4) hsub
    rwa [hadd] at this

/-- Two `16 * n`-byte slot slabs with identical `(lo, hi)` `UInt64` words at every slot `pc < n`
    are bit-for-bit propositionally equal. -/
theorem byteArray_ext_slots16 {a b : ByteArray} {n : Nat}
    (ha : a.size = 16 * n) (hb : b.size = 16 * n)
    (hread : ∀ pc < n,
      readU64LE a (16 * pc) = readU64LE b (16 * pc) ∧
      readU64LE a (16 * pc + 8) = readU64LE b (16 * pc + 8)) :
    a = b := by
  apply byteArray_ext_get! (ha.trans hb.symm)
  intro i hi
  have hpc : i / 16 < n := by omega
  have hr := hread (i / 16) hpc
  by_cases hlo : i % 16 < 8
  · have := readU64LE_eq_bytes hr.1 (i % 16) hlo
    rwa [show 16 * (i / 16) + i % 16 = i by omega] at this
  · have := readU64LE_eq_bytes hr.2 (i % 16 - 8) (by omega)
    rwa [show 16 * (i / 16) + 8 + (i % 16 - 8) = i by omega] at this

private theorem u8_testBit_iff (x : UInt8) (k : Nat) (hk : k < 8) :
    (((x >>> k.toUInt8) &&& (1 : UInt8)) == 1) = x.toBitVec.getLsbD k := by
  have hkn : k.toUInt8.toNat = k := by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k < 256 by omega)]
  have hshr : ∀ j, (x >>> k.toUInt8).toBitVec.getLsbD j = x.toBitVec.getLsbD (k + j) := fun j => by
    have hm : (k.toUInt8.toBitVec % 8#8).toNat = k := by
      rw [BitVec.toNat_umod]; change k.toUInt8.toNat % 8 = k; rw [hkn]; exact Nat.mod_eq_of_lt hk
    rw [UInt8.toBitVec_shiftRight]
    change (x.toBitVec >>> (k.toUInt8.toBitVec % 8#8).toNat).getLsbD j = _
    rw [hm, BitVec.getLsbD_ushiftRight]
  have h1bit : ∀ j : Fin 8, (1 : UInt8).toBitVec.getLsbD j.val = decide (j.val = 0) := by decide
  have hiff : (((x >>> k.toUInt8) &&& (1 : UInt8)) == 1) = true ↔ x.toBitVec.getLsbD k = true := by
    constructor
    · intro h
      have heq := beq_iff_eq.mp h
      have h0 := congrArg (fun u : UInt8 => u.toBitVec.getLsbD 0) heq
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, hshr 0, Nat.add_zero, h1bit ⟨0, by omega⟩] at h0
      simpa using h0
    · intro h
      apply beq_iff_eq.mpr
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, hshr j, h1bit ⟨j, hj⟩]
      by_cases hj0 : j = 0
      · subst hj0; simpa using h
      · simp [hj0]
  cases hb : x.toBitVec.getLsbD k with
  | true => exact hiff.mpr hb
  | false =>
    cases h2 : (((x >>> k.toUInt8) &&& (1 : UInt8)) == 1) with
    | false => rfl
    | true => rw [hiff] at h2; rw [hb] at h2; cases h2

/-- Two `BitSet`s with identical `numBits`, `bytes.size`, and `test idx` for all `idx : Nat`
    are propositionally equal (`bs1 = bs2`). -/
theorem bitSet_ext {bs1 bs2 : BitSet}
    (hnb : bs1.numBits = bs2.numBits)
    (hsz : bs1.bytes.size = bs2.bytes.size)
    (htest : ∀ idx : Nat, bs1.test idx = bs2.test idx) :
    bs1 = bs2 := by
  cases bs1 with
  | mk nb1 b1 =>
    cases bs2 with
    | mk nb2 b2 =>
      dsimp only at hnb hsz
      subst hnb
      congr 1
      apply byteArray_ext_get! hsz
      intro j hj
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have ht := htest (8 * j + k)
      unfold BitSet.test at ht
      have hdiv : (8 * j + k) / 8 = j := by omega
      have hmod : (8 * j + k) % 8 = k := by omega
      have hj2 : j < b2.size := hsz ▸ hj
      simp only [hdiv, hmod, hj, hj2, ↓reduceIte] at ht
      rw [u8_testBit_iff _ k hk, u8_testBit_iff _ k hk] at ht
      exact ht

theorem bitSet_test_empty (n idx : Nat) : (BitSet.empty n).test idx = false := by
  unfold BitSet.test BitSet.empty
  dsimp only
  split
  · rw [zeroByteArray_get!, u8_testBit_iff 0 (idx % 8) (Nat.mod_lt _ (by omega))]; simp
  · rfl

/-! ## 2. Zero-Boxing Exact Verifier (`verifyRawToPackedExact`) & `@[csimp]` Frontend Bridge -/

/-! Eight bytes at once. The definitions go byte by byte, which is what the proofs read. -/

@[inline] def readU64LEFast (b : ByteArray) (i : Nat) : UInt64 := if i + 8 ≤ b.size then FastByteSlab.baReadU64LE b i else readU64LE b i

@[csimp] theorem readU64LE_eq_fast : @readU64LE = @readU64LEFast := by
  funext b i
  unfold readU64LEFast
  split
  · rename_i h
    simp only [FastByteSlab.baReadU64LE, FastByteSlab.baReadU32LE, h, show i + 4 ≤ b.size by omega, show i + 4 + 4 ≤ b.size by omega, ↓reduceIte]
    rfl
  · rfl

@[inline] def writeU64LEFast (b : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  if i + 8 ≤ b.size then FastByteSlab.baWriteU64LE b i v else writeU64LE b i v

@[csimp] theorem writeU64LE_eq_fast : @writeU64LE = @writeU64LEFast := by
  funext b i v
  unfold writeU64LEFast
  split
  · rename_i h
    unfold writeU64LE writeBytesLE FastByteSlab.baWriteU64LE
    simp only [h, ↓reduceIte]
    try rfl
  · rfl

#trjitt_verify_axioms readU64LE_eq_fast
#trjitt_verify_axioms writeU64LE_eq_fast

/-- Authoritative single-source frontend: verifies raw `.text` with `verifyProgramWithConfig`
    and lifts directly to `PackedIrProg` via `liftVerifiedProgramWithRaw`. -/
def verifyAndLiftPacked (ver : Version) (cfg : AgaveConfig) (code : ByteArray)
    (entryPc : Nat := 0) : Except VerifyError PackedIrProg :=
  (verifyProgramWithConfig ver code entryPc cfg).map (fun prog => liftVerifiedProgramWithRaw prog code)

@[inline] def rawSlotEmptyExact (slots : ByteArray) (tgt : Nat) : Bool :=
  let b := 16 * tgt
  if b + 16 ≤ slots.size then IrOpView.byte0 (readU64LE slots b) == 0 else true

@[inline] def rawCheckTgtExact (numSlots : Nat) (slots : ByteArray)
    (i tgt : Nat) : Except VerifyError Unit :=
  if tgt ≥ numSlots then .error (.jumpOutOfBounds i tgt)
  else if rawSlotEmptyExact slots tgt then .error (.jumpIntoLddwMiddle i tgt)
  else .ok ()

/-- Single-slot Pass 2 target check & leader marking directly on the 16B/slot slab + `BitSet`. -/
def verifyRawMarkLeadersStepExact (numSlots : Nat) (slots : ByteArray) (permissive : Bool)
    (i : Nat) (bs : BitSet) : Except VerifyError BitSet :=
  let base := 16 * i
  let op := if base + 16 ≤ slots.size then
              IrOpView.decodeSlot (readU64LE slots base) (readU64LE slots (base + 8))
            else .empty
  let markNext (l : BitSet) : BitSet := if i + 1 < numSlots then l.set (i + 1) else l
  match op with
  | .empty => .ok bs
  | .ja off
  | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
  | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
    let tgt := jumpTargetPc i off
    match rawCheckTgtExact numSlots slots i tgt with
    | .error e => .error e
    | .ok () => .ok (markNext (bs.set tgt))
  | .callImm tgtU32 =>
    let tgt := tgtU32.toNat
    if permissive && decide (tgt ≥ numSlots) then
      .ok (markNext bs)
    else
      match rawCheckTgtExact numSlots slots i tgt with
      | .error e => .error e
      | .ok () => .ok (markNext (bs.set tgt))
  | .callSyscall _ | .callReg _ | .exit =>
    .ok (markNext bs)
  | _ => .ok bs

/-- Only control transfers need operands in the leader pass. In particular
    the usual fallthrough path never reads the second word. -/
@[inline] def markControl (numSlots : Nat) (slots : ByteArray) (permissive : Bool)
    (i : Nat) (bs : BitSet) : Except VerifyError BitSet :=
  let base := 16 * i
  if base + 16 ≤ slots.size then
    let lo := readU64LE slots base
    let markNext (l : BitSet) := if i + 1 < numSlots then l.set (i + 1) else l
    let branch (tgt : Nat) : Except VerifyError BitSet :=
      match rawCheckTgtExact numSlots slots i tgt with
      | .error e => .error e
      | .ok () => .ok (markNext (bs.set tgt))
    match IrOpView.byte0 lo with
    | 10 | 11 | 12 | 13 | 14 => branch (jumpTargetPc i (Int16.ofUInt16 (IrOpView.half2 lo)))
    | 15 =>
      let tgt := (IrOpView.word0 (readU64LE slots (base + 8))).toNat
      if permissive && decide (tgt ≥ numSlots) then .ok (markNext bs)
      else branch tgt
    | 16 | 17 | 18 => .ok (markNext bs)
    | _ => .ok bs
  else .ok bs

@[csimp] theorem markControl_eq : verifyRawMarkLeadersStepExact = markControl := by
  funext n slots perm i bs
  unfold verifyRawMarkLeadersStepExact markControl
  by_cases h : 16 * i + 16 ≤ slots.size
  · simp only [h, ↓reduceIte]
    generalize hop : IrOpView.decodeSlot (readU64LE slots (16 * i)) (readU64LE slots (16 * i + 8)) = op
    unfold IrOpView.decodeSlot at hop
    generalize IrOpView.byte0 (readU64LE slots (16 * i)) = tag at hop ⊢
    split at hop <;> subst op <;> first | rfl | (subst tag; rfl) | skip
    dsimp only
    split <;> first | rfl | contradiction
  · simp only [h, ↓reduceIte]

#trjitt_verify_axioms markControl_eq

/-- Pass 2 loop for `verifyRawToPackedExact` over `0 .. numSlots - 1`. -/
def verifyRawMarkLeadersLoopExact (numSlots : Nat) (slots : ByteArray) (permissive : Bool) :
    Nat → Nat → BitSet → Except VerifyError BitSet
  | 0, _, bs => .ok bs
  | rem + 1, i, bs =>
    match verifyRawMarkLeadersStepExact numSlots slots permissive i bs with
    | .error e => .error e
    | .ok bs'  => verifyRawMarkLeadersLoopExact numSlots slots permissive rem (i + 1) bs'

/-- Slot `i` holds no control transfer. -/
@[inline] def goesOn (slots : ByteArray) (i : Nat) : Bool :=
  let tag := IrOpView.byte0 (if 16 * i + 16 ≤ slots.size then readU64LE slots (16 * i) else 0)
  tag < 10 || 18 < tag

/-- The same, which passes over everything that is no control transfer. -/
def markLeadersFast (numSlots : Nat) (slots : ByteArray) (permissive : Bool) : Nat → Nat → BitSet → Except VerifyError BitSet
  | 0, _, bs => .ok bs
  | rem + 1, i, bs =>
    if goesOn slots i then markLeadersFast numSlots slots permissive rem (i + 1) bs else
    match verifyRawMarkLeadersStepExact numSlots slots permissive i bs with
    | .error e => .error e
    | .ok bs'  => markLeadersFast numSlots slots permissive rem (i + 1) bs'

theorem markStep_plain (n : Nat) (slots : ByteArray) (perm : Bool) (i : Nat) (bs : BitSet)
    (h : goesOn slots i = true) : verifyRawMarkLeadersStepExact n slots perm i bs = .ok bs := by
  unfold goesOn at h
  rw [markControl_eq]
  unfold markControl
  by_cases hz : 16 * i + 16 ≤ slots.size
  · simp only [hz, ↓reduceIte] at h ⊢
    generalize IrOpView.byte0 (readU64LE slots (16 * i)) = tag at h ⊢
    split <;> first | rfl | exact absurd h (by decide)
  · simp only [hz, ↓reduceIte]

private theorem markLeaders_eq_plain : @verifyRawMarkLeadersLoopExact = @markLeadersFast := by
  funext n slots perm rem i bs
  induction rem generalizing i bs with
  | zero => rfl
  | succ rem ih =>
    unfold verifyRawMarkLeadersLoopExact markLeadersFast
    by_cases h : goesOn slots i = true
    · rw [ite_eq_left h, markStep_plain n slots perm i bs h]
      exact ih _ _
    · rw [ite_eq_right h]
      cases verifyRawMarkLeadersStepExact n slots perm i bs with
      | error => rfl
      | ok => exact ih _ _

section Unboxed
open SlabCursor FastByteSlab

/-- The exact step, out of line: inlined, it would bring its closures into the walk. -/
@[noinline] private def markExact (n : Nat) (slots : ByteArray) (permissive : Bool) (i : Nat) (bs : BitSet) : Except VerifyError BitSet :=
  verifyRawMarkLeadersStepExact n slots permissive i bs

/-- `markLeadersFast` over the bare bits. A transfer whose target is in order is marked here, everything else is left to the exact step. -/
private def markLeadersU (slots : ByteArray) (permissive : Bool) (n i : UInt32) (nb : Nat) (bits : ByteArray) : Except VerifyError BitSet :=
  if h : i < n then
    let lo := baReadU64LE slots (i <<< 4).toNat
    let tag := IrOpView.byte0 lo
    if tag - 10 ≥ 9 then markLeadersU slots permissive n (i + 1) nb bits
    else if tag ≥ 16 then markLeadersU slots permissive n (i + 1) nb (if i + 1 < n then setU32 bits (i + 1) else bits)
    else
      let tgt := if tag == 15 then baReadU32LE slots ((i <<< 4).toNat + 8) else jumpU32 i (Int16.ofUInt16 (IrOpView.half2 lo))
      if tgt < n && IrOpView.byte0 (baReadU64LE slots (tgt <<< 4).toNat) != 0 then
        let bits := setU32 bits tgt
        markLeadersU slots permissive n (i + 1) nb (if i + 1 < n then setU32 bits (i + 1) else bits)
      else
        match markExact n.toNat slots permissive i.toNat ⟨nb, bits⟩ with
        | .error e => .error e
        | .ok ⟨nb, bits⟩ => markLeadersU slots permissive n (i + 1) nb bits
  else .ok ⟨nb, bits⟩
termination_by n.toNat - i.toNat
decreasing_by all_goals exact next_lt h

private theorem markLeadersU_eq (slots : ByteArray) (perm : Bool) (n : UInt32) (hn : n.toNat < 2 ^ 27) (hsz : slots.size = 16 * n.toNat) :
    ∀ rem i nb bits, n.toNat - i.toNat = rem →
      markLeadersU slots perm n i nb bits = verifyRawMarkLeadersLoopExact n.toNat slots perm rem i.toNat ⟨nb, bits⟩
  | 0, i, nb, bits, hrem => by
    rw [markLeadersU, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]; rfl
  | rem + 1, i, nb, bits, hrem => by
    have hlt : i < n := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have hpc : (i <<< 4).toNat = 16 * i.toNat := u32_shl4_toNat (by omega)
    have hi1 : (i + 1).toNat = i.toNat + 1 := u32_add_toNat (by show i.toNat + 1 < 2 ^ 32; omega)
    have hfit : 16 * i.toNat + 16 ≤ slots.size := by omega
    have ih := fun nb bits => markLeadersU_eq slots perm n hn hsz rem (i + 1) nb bits (by omega)
    simp only [hi1] at ih
    have hnext : ∀ b : ByteArray, (⟨nb, if i + 1 < n then setU32 b (i + 1) else b⟩ : BitSet) =
        if i.toNat + 1 < n.toNat then (⟨nb, b⟩ : BitSet).set (i.toNat + 1) else ⟨nb, b⟩ := fun b => by
      have : (i + 1 < n) = (i.toNat + 1 < n.toNat) := by rw [UInt32.lt_iff_toNat_lt, hi1]
      simp only [this]
      split
      · rw [setU32_eq, hi1]
      · rfl
    have hrd : ∀ k, k + 8 ≤ slots.size → readU64LE slots k = baReadU64LE slots k := fun k hk => by
      rw [readU64LE_eq_fast]; exact ite_eq_left hk
    have hword : baReadU32LE slots (16 * i.toNat + 8) = IrOpView.word0 (baReadU64LE slots (16 * i.toNat + 8)) := by
      unfold baReadU64LE
      rw [ite_eq_left (by omega : 16 * i.toNat + 8 + 8 ≤ slots.size)]
      exact (IrOpView.word0_packHi _ _).symm
    rw [markLeadersU, dite_eq_left hlt]
    unfold verifyRawMarkLeadersLoopExact markExact
    dsimp only
    rw [hpc, hword]
    have hj := jumpU32_eq (pc := i) (by omega) (Int16.ofUInt16 (IrOpView.half2 (baReadU64LE slots (16 * i.toNat))))
    have hc : ∀ bs, verifyRawMarkLeadersStepExact n.toNat slots perm i.toNat bs = markControl n.toNat slots perm i.toNat bs := fun bs => by rw [markControl_eq]
    -- a target in order
    have hbranch : ∀ tgt : UInt32, (decide (tgt < n) && IrOpView.byte0 (baReadU64LE slots (tgt <<< 4).toNat) != 0) = true →
        rawCheckTgtExact n.toNat slots i.toNat tgt.toNat = .ok () := fun tgt ht => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at ht
      have h1 := UInt32.lt_iff_toNat_lt.mp ht.1
      have h2 := ht.2
      rw [u32_shl4_toNat (by omega)] at h2
      unfold rawCheckTgtExact rawSlotEmptyExact
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega : 16 * tgt.toNat + 16 ≤ slots.size), hrd _ (by omega), beq_eq_false_iff_ne.mpr h2]; rfl
    generalize hlo : baReadU64LE slots (16 * i.toNat) = lo at hj ⊢
    split
    · rename_i ht
      have hg : goesOn slots i.toNat = true := by
        unfold goesOn
        rw [ite_eq_left hfit, hrd _ (by omega), hlo]
        revert ht
        generalize IrOpView.byte0 lo = t
        exact u8_all (P := fun t => t - 10 ≥ 9 → (decide (t < 10) || decide (18 < t)) = true) (by decide +kernel) t
      rw [markStep_plain n.toNat slots perm i.toNat ⟨nb, bits⟩ hg]
      exact ih nb bits
    · rename_i ht
      split
      · rename_i h16
        have hs : verifyRawMarkLeadersStepExact n.toNat slots perm i.toNat ⟨nb, bits⟩ = .ok ⟨nb, if i + 1 < n then setU32 bits (i + 1) else bits⟩ := by
          rw [hc]; unfold markControl
          dsimp only
          rw [ite_eq_left hfit, hrd _ (by omega), hlo, hnext]
          revert ht h16
          generalize IrOpView.byte0 lo = t
          intro ht h16
          have := u8_all (P := fun t => ¬ t - 10 ≥ 9 → t ≥ 16 → t = 16 ∨ t = 17 ∨ t = 18) (by decide +kernel) t ht h16
          rcases this with rfl | rfl | rfl <;> rfl
        rw [hs]
        exact ih nb _
      · rename_i h16
        generalize htgt : (if (IrOpView.byte0 lo == 15) = true then IrOpView.word0 (baReadU64LE slots (16 * i.toNat + 8)) else
          jumpU32 i (Int16.ofUInt16 (IrOpView.half2 lo))) = tgt
        split
        · rename_i hok
          have hb := hbranch tgt hok
          have hltn : ¬ tgt.toNat ≥ n.toNat := by
            have := UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp hok).1); omega
          have hs : verifyRawMarkLeadersStepExact n.toNat slots perm i.toNat ⟨nb, bits⟩ =
              .ok ⟨nb, if i + 1 < n then setU32 (setU32 bits tgt) (i + 1) else setU32 bits tgt⟩ := by
            rw [hc]; unfold markControl
            dsimp only
            rw [ite_eq_left hfit, hrd _ (by omega), hrd _ (by omega), hlo, hnext, setU32_eq]
            clear hok
            revert ht h16 htgt
            generalize IrOpView.byte0 lo = t
            intro ht h16 htgt
            have := u8_all (P := fun t => ¬ t - 10 ≥ 9 → ¬ t ≥ 16 → t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15) (by decide +kernel) t ht h16
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl
            iterate 5
              · have e : jumpU32 i (Int16.ofUInt16 (IrOpView.half2 lo)) = tgt := htgt
                rw [e] at hj
                rw [← hj, hb]; rfl
            · have e : IrOpView.word0 (baReadU64LE slots (16 * i.toNat + 8)) = tgt := htgt
              rw [e, decide_eq_false hltn, Bool.and_false, ite_eq_right Bool.false_ne_true, hb]; rfl
          rw [hs]
          exact ih nb _
        · cases verifyRawMarkLeadersStepExact n.toNat slots perm i.toNat ⟨nb, bits⟩ with
          | error => rfl
          | ok b => cases b; exact ih _ _

private def markLeadersTop (numSlots : Nat) (slots : ByteArray) (permissive : Bool) (rem i : Nat) (bs : BitSet) : Except VerifyError BitSet :=
  if numSlots < 2 ^ 27 ∧ slots.size = 16 * numSlots ∧ i + rem = numSlots then
    match bs with | ⟨nb, bits⟩ => markLeadersU slots permissive numSlots.toUInt32 i.toUInt32 nb bits
  else markLeadersFast numSlots slots permissive rem i bs

@[csimp] theorem markLeaders_eq_fast : @verifyRawMarkLeadersLoopExact = @markLeadersTop := by
  funext n slots perm rem i bs
  unfold markLeadersTop
  split
  · rename_i h
    obtain ⟨h1, h2, h3⟩ := h
    have e1 := toUInt32_toNat h1
    have e2 : i.toUInt32.toNat = i := toUInt32_toNat (by omega)
    have := markLeadersU_eq slots perm n.toUInt32 (by omega) (by omega) rem i.toUInt32 bs.numBits bs.bytes (by omega)
    rw [e1, e2] at this
    exact this.symm
  · rw [markLeaders_eq_plain]

end Unboxed

#trjitt_verify_axioms markLeaders_eq_fast

-- Native compilation only. The decoder is also used by interpreted commands.
attribute [csimp] readRawWord_eq_fast decodeSlotsFast_eq

/-! ### The common instructions without the decoder

The decoder allocates an instruction, and its slot is then written from it. For the instructions below the slot's words come from the instruction's
own, and what the checks ask of them is asked of the fields. -/

/-- How the slot of an instruction with this opcode is written: the class, the slot's tag, and its second byte, from the lowest byte on.
    Classes: 1 arithmetic with a constant, 2 with a register, 3 load, 4 store, 5 store of a constant, 6 branch on a constant, 7 on a register, 8 and 9
    shift by a constant of 64 and of 32 bits, 10 jump, 11 exit. 0: by the decoder. -/
def wordClass (ver : Version) (opc : UInt8) : UInt32 :=
  match opc with
  | 0x07 => 0x000101
  | 0x17 => 0x010101
  | 0x47 => 0x040101
  | 0x57 => 0x050101
  | 0xa7 => 0x0a0101
  | 0xb7 => 0x0b0101
  | 0x04 => 0x000301
  | 0x14 => 0x010301
  | 0x44 => 0x040301
  | 0x54 => 0x050301
  | 0xa4 => 0x0a0301
  | 0xb4 => 0x0b0301
  | 0x27 => if ver.moveMemClasses then 0 else 0x020101
  | 0x24 => if ver.enablePqr then 0 else 0x020301
  | 0x67 => 0x060108
  | 0x77 => 0x070108
  | 0xc7 => 0x0c0108
  | 0x64 => 0x060309
  | 0x74 => 0x070309
  | 0xc4 => 0x0c0309
  | 0x0f => 0x000202
  | 0x1f => 0x010202
  | 0x4f => 0x040202
  | 0x5f => 0x050202
  | 0x6f => 0x060202
  | 0x7f => 0x070202
  | 0xaf => 0x0a0202
  | 0xbf => 0x0b0202
  | 0xcf => 0x0c0202
  | 0x0c => 0x000402
  | 0x1c => 0x010402
  | 0x4c => 0x040402
  | 0x5c => 0x050402
  | 0x6c => 0x060402
  | 0x7c => 0x070402
  | 0xac => 0x0a0402
  | 0xbc => 0x0b0402
  | 0xcc => 0x0c0402
  | 0x2f => if ver.moveMemClasses then 0 else 0x020202
  | 0x3f => if ver.moveMemClasses then 0 else 0x030202
  | 0x9f => if ver.moveMemClasses then 0 else 0x090202
  | 0x2c => if ver.moveMemClasses then 0 else 0x020402
  | 0x3c => if ver.moveMemClasses then 0 else 0x030402
  | 0x9c => if ver.moveMemClasses then 0 else 0x090402
  | 0x71 => if ver.moveMemClasses then 0 else 0x000703
  | 0x69 => if ver.moveMemClasses then 0 else 0x010703
  | 0x61 => if ver.moveMemClasses then 0 else 0x020703
  | 0x79 => if ver.moveMemClasses then 0 else 0x030703
  | 0x73 => if ver.moveMemClasses then 0 else 0x000804
  | 0x6b => if ver.moveMemClasses then 0 else 0x010804
  | 0x63 => if ver.moveMemClasses then 0 else 0x020804
  | 0x7b => if ver.moveMemClasses then 0 else 0x030804
  | 0x72 => if ver.moveMemClasses then 0 else 0x000905
  | 0x6a => if ver.moveMemClasses then 0 else 0x010905
  | 0x62 => if ver.moveMemClasses then 0 else 0x020905
  | 0x7a => if ver.moveMemClasses then 0 else 0x030905
  | 0x05 => 0x000a0a
  | 0x95 => 0x00120b
  | 0x15 => 0x000b06
  | 0x25 => 0x010b06
  | 0x35 => 0x020b06
  | 0x45 => 0x030b06
  | 0x55 => 0x040b06
  | 0x65 => 0x050b06
  | 0x75 => 0x060b06
  | 0xa5 => 0x070b06
  | 0xb5 => 0x080b06
  | 0xc5 => 0x090b06
  | 0xd5 => 0x0a0b06
  | 0x1d => 0x000c07
  | 0x2d => 0x010c07
  | 0x3d => 0x020c07
  | 0x4d => 0x030c07
  | 0x5d => 0x040c07
  | 0x6d => 0x050c07
  | 0x7d => 0x060c07
  | 0xad => 0x070c07
  | 0xbd => 0x080c07
  | 0xcd => 0x090c07
  | 0xdd => 0x0a0c07
  | _ => 0

/-- What the checks ask of an instruction of class `c` at `pc`. -/
@[inline] def wordOk (c : UInt8) (n pc : Nat) (dst src : UInt8) (off : Int16) (imm : UInt32) : Bool :=
  src ≤ 10 && (dst ≤ 9 || (dst == 10 && (c == 4 || c == 5))) && (c != 8 || imm < 64) && (c != 9 || imm < 32) &&
    ((c != 6 && c != 7 && c != 10) || (let t : Int := (pc : Int) + 1 + off.toInt; !(t < 0 || t ≥ n)))

/-- Whether class `c` is in the set `m`, a bit for each class. A chain of `||` allocates a closure for its last member here. -/
@[inline] def oneOf (m : UInt16) (c : UInt8) : Bool := (m >>> c.toUInt16) &&& 1 == 1

@[inline] def wordLo (k : UInt32) (dst src : UInt8) (off : Int16) : UInt64 :=
  let c := k.toUInt8
  -- 2, 3, 4, 7 name a source; 3 to 7 and 10 an offset; 10 and 11 no destination
  IrOpView.packLo (k >>> 8).toUInt8 (k >>> 16).toUInt8 (if oneOf 0xC00 c then 0 else dst) (if oneOf 0x9C c then src else 0)
    (if oneOf 0x4F8 c then off.toUInt16 else 0) 0

@[inline] def wordHi (k imm : UInt32) : UInt64 :=
  if oneOf 0xC9C k.toUInt8 then 0 else IrOpView.packHi imm 0

private theorem regs_ok (ver : Version) (pc : Nat) (w : RawWord) (i : Insn) (hs : w.src ≤ 10) (hd : w.dst ≤ 9) : checkRegistersRaw ver pc w i = .ok () := by
  unfold checkRegistersRaw
  rw [ite_eq_right (UInt8.not_lt.mpr hs)]
  simp [hd, bind, Except.bind, pure, Except.pure]

private theorem u8_ne10 {d : UInt8} (h : d ≤ 9) : ¬ d > 10 ∧ (d == 10) = false := by
  constructor
  · intro h2; have := UInt8.lt_iff_toNat_lt.mp h2; have := UInt8.le_iff_toNat_le.mp h
    have e1 : (10 : UInt8).toNat = 10 := rfl; have e2 : (9 : UInt8).toNat = 9 := rfl; omega
  · rw [beq_eq_false_iff_ne]; intro e; subst e; revert h; decide

private theorem le10 {d : UInt8} (h : d ≤ 9 ∨ d = 10) : ¬ d > 10 := by
  rcases h with h | rfl
  · exact (u8_ne10 h).1
  · decide

private theorem regs_store (ver : Version) (pc : Nat) (w : RawWord) (i : Insn) (hs : w.src ≤ 10) (hd : w.dst ≤ 9 ∨ w.dst = 10)
    (hi : (match i with | .stx _ _ _ _ | .stImm _ _ _ _ => true | _ => false) = true) : checkRegistersRaw ver pc w i = .ok () := by
  unfold checkRegistersRaw
  rw [ite_eq_right (UInt8.not_lt.mpr hs)]
  cases i <;> first
    | (rcases hd with hd | hd <;> simp [hd, bind, Except.bind, pure, Except.pure] <;> done)
    | exact Bool.noConfusion hi

theorem word_ok (ver : Version) (text : ByteArray) (n pc : Nat) (perm : Bool) (opc dst src : UInt8) (off : Int16) (imm : UInt32)
    (hr : readRawWord text pc = some ⟨opc, dst, src, off, imm⟩) (h0 : wordClass ver opc ≠ 0)
    (hk : wordOk (wordClass ver opc).toUInt8 n pc dst src off imm = true) :
    ∃ i, decodeAtWithMode ver text pc perm = .ok i ∧ i.slots = 1 ∧ checkRegistersRaw ver pc ⟨opc, dst, src, off, imm⟩ i = .ok () ∧
      checkInsnStaticWithMode ver pc n i perm = .ok () ∧
      (IrOpView.ofInsn i).encodeSlot = (wordLo (wordClass ver opc) dst src off, wordHi (wordClass ver opc) imm) := by
  unfold wordOk at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨hs, hd⟩, h8⟩, h9⟩, hj⟩ := hk
  have hs' : ¬ src > 10 := UInt8.not_lt.mpr hs
  have shift : ∀ b : UInt32, b ≤ 64 → imm < b → ((Int32.ofUInt32 imm).toInt < 0 || (Int32.ofUInt32 imm).toInt ≥ (b.toNat : Int)) = false := by
    intro b hb hi
    have h1 := UInt32.lt_iff_toNat_lt.mp hi
    have h2 := UInt32.le_iff_toNat_le.mp hb
    have e : (64 : UInt32).toNat = 64 := rfl
    have h3 : (Int32.ofUInt32 imm).toInt = imm.toNat := by
      change imm.toBitVec.toInt = _
      rw [BitVec.toInt_eq_toNat_of_lt (by change 2 * imm.toNat < 2 ^ 32; omega)]
      rfl
    rw [h3]
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  generalize hc : wordClass ver opc = c at h0 hd h8 h9 hj ⊢
  unfold wordClass at hc
  split at hc
  all_goals (try split at hc)
  all_goals (try exact absurd hc.symm h0)
  all_goals subst hc
  all_goals (try rename_i hv)
  all_goals (try rw [Bool.not_eq_true] at hv)
  -- loads, arithmetic and branches write no `r10`; stores may go through it
  all_goals
    refine ⟨_, by
      unfold decodeAtWithMode
      rw [hr]
      first
        | rfl
        | (dsimp only; rw [hv]; rfl), rfl, ?_, ?_, rfl⟩
  all_goals first
    | exact regs_ok ver pc _ _ hs (by simpa using hd)
    | exact regs_store ver pc _ _ hs (by simpa using hd) rfl
    | (have hd' : dst ≤ 9 := by simpa using hd
       obtain ⟨n1, n2⟩ := u8_ne10 hd'
       unfold checkInsnStaticWithMode
       simp only [n1, n2, hs', Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
       done)
    | (have hd' : dst ≤ 9 := by simpa using hd
       obtain ⟨n1, n2⟩ := u8_ne10 hd'
       have hj' : (decide ((pc : Int) + 1 + off.toInt < 0) || decide ((pc : Int) + 1 + off.toInt ≥ n)) = false := by simpa using hj
       unfold checkInsnStaticWithMode
       simp only [n1, n2, hs', hj', Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
       done)
    | (have hd' : dst ≤ 9 := by simpa using hd
       obtain ⟨n1, n2⟩ := u8_ne10 hd'
       have hb := shift 64 (by decide) (by simpa using h8)
       unfold checkInsnStaticWithMode
       simp only [n1, n2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
       exact ite_eq_right (by rw [show ((64 : Int)) = ((64 : UInt32).toNat : Int) from rfl, hb]; decide))
    | (have hd' : dst ≤ 9 := by simpa using hd
       obtain ⟨n1, n2⟩ := u8_ne10 hd'
       have hb := shift 32 (by decide) (by simpa using h9)
       unfold checkInsnStaticWithMode
       simp only [n1, n2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
       exact ite_eq_right (by rw [show ((32 : Int)) = ((32 : UInt32).toNat : Int) from rfl, hb]; decide))
    | (have hn : ¬ dst > 10 := le10 (by simpa using hd)
       unfold checkInsnStaticWithMode
       simp only [hn, hs', ↓reduceIte, bind, Except.bind, pure, Except.pure]
       done)

@[inline] def wordAt (text : ByteArray) (pc : Nat) : UInt64 := if pc * 8 + 8 ≤ text.size then FastByteSlab.baReadU64LE text (pc * 8) else 0
@[inline] def wDst (w : UInt64) : UInt8 := (w.toUInt32 >>> 8).toUInt8 &&& 15
@[inline] def wSrc (w : UInt64) : UInt8 := ((w.toUInt32 >>> 8).toUInt8 >>> 4) &&& 15
@[inline] def wOff (w : UInt64) : Int16 := Int16.ofUInt16 (w.toUInt32 >>> 16).toUInt16
@[inline] def wImm (w : UInt64) : UInt32 := (w >>> 32).toUInt32

/-- Where the internal call `w` at `pc` goes. -/
@[inline] def callTo (pc : Nat) (w : UInt64) : Int := (pc : Int) + 1 + (Int32.ofUInt32 (wImm w)).toInt

/-- Ordinary relative calls and syscalls use the same packed words in v3.
    Leave permissive sentinels and rejected encodings to the decoder. -/
@[inline] def callOk (ver : Version) (text : ByteArray) (n pc : Nat) (w : UInt64) : Bool :=
  w.toUInt32.toUInt8 == 0x85 && (!ver.staticSyscalls || wSrc w == 0 || wSrc w == 1) && wSrc w ≤ 10 && wDst w ≤ 9 &&
    (wSrc w != 1 || (!(callTo pc w < 0 || callTo pc w ≥ (text.size / 8 : Nat)) && decide ((callTo pc w).toNat < n)))

/-- `w` is an `lddw` that the checks let pass, and `v` its second word. -/
@[inline] def wideOk (ver : Version) (text : ByteArray) (pc : Nat) (w v : UInt64) : Bool :=
  w.toUInt32.toUInt8 == 0x18 && !ver.disableLddw && wSrc w ≤ 10 && wDst w ≤ 9 && decide ((pc + 1) * 8 + 8 ≤ text.size) && v.toUInt32.toUInt8 == 0

theorem read_words {text : ByteArray} {pc : Nat} (hz : pc * 8 + 8 ≤ text.size) :
    readRawWord text pc = some ⟨(wordAt text pc).toUInt32.toUInt8, wDst (wordAt text pc), wSrc (wordAt text pc), wOff (wordAt text pc), wImm (wordAt text pc)⟩ := by
  rw [readRawWord_eq_fast]; unfold readRawWordFast wordAt; dsimp only; rw [ite_eq_left hz, ite_eq_left hz]; rfl

theorem call_ok (ver : Version) (text : ByteArray) (n pc : Nat) (perm : Bool) (hz : pc * 8 + 8 ≤ text.size)
    (h : callOk ver text n pc (wordAt text pc) = true) :
    ∃ i, decodeAtWithMode ver text pc perm = .ok i ∧ i.slots = 1 ∧
      checkRegistersRaw ver pc ⟨(wordAt text pc).toUInt32.toUInt8, wDst (wordAt text pc), wSrc (wordAt text pc), wOff (wordAt text pc), wImm (wordAt text pc)⟩ i = .ok () ∧
      checkInsnStaticWithMode ver pc n i perm = .ok () ∧
      (IrOpView.ofInsn i).encodeSlot = (IrOpView.packLo (if wSrc (wordAt text pc) == 1 then 15 else 16) 0 0 0 0 0,
        IrOpView.packHi (if wSrc (wordAt text pc) == 1 then (callTo pc (wordAt text pc)).toNat.toUInt32 else wImm (wordAt text pc)) 0) := by
  have hr := read_words hz
  unfold callOk callTo at h
  unfold callTo
  generalize wordAt text pc = w at h hr ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨ho, hv⟩, hs⟩, hd⟩, ht⟩ := h
  rw [ho] at hr ⊢
  by_cases h1 : wSrc w = 1
  · obtain ⟨t1, t2⟩ := ht.resolve_left (fun h => h h1)
    refine ⟨.callImm ((pc : Int) + 1 + (Int32.ofUInt32 (wImm w)).toInt).toNat, ?_, rfl, regs_ok ver pc _ _ hs hd, ?_, ?_⟩
    · unfold decodeAtWithMode
      rw [hr]
      dsimp only
      cases hv3 : ver.staticSyscalls <;>
        simp only [hv3, h1, t1, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    · unfold checkInsnStaticWithMode
      simp only [show ¬ ((pc : Int) + 1 + (Int32.ofUInt32 (wImm w)).toInt).toNat ≥ n by omega, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        pure, Except.pure]
    · simp only [h1, beq_self_eq_true, ↓reduceIte]; rfl
  · have h1' : (wSrc w == 1) = false := beq_eq_false_iff_ne.mpr h1
    refine ⟨.callSyscall (wImm w), ?_, rfl, regs_ok ver pc _ _ hs hd, rfl, ?_⟩
    · unfold decodeAtWithMode
      rw [hr]
      dsimp only
      cases hv3 : ver.staticSyscalls
      · simp only [hv3, h1', bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte]
      · have h0 : (wSrc w == 0) = true := beq_iff_eq.mpr ((hv.resolve_right h1).resolve_left (by simp [hv3]))
        simp only [hv3, h1', h0, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    · simp only [h1', Bool.false_eq_true, ↓reduceIte]; rfl

theorem wide_ok (ver : Version) (text : ByteArray) (n pc : Nat) (perm : Bool) (hz : pc * 8 + 8 ≤ text.size)
    (h : wideOk ver text pc (wordAt text pc) (wordAt text (pc + 1)) = true) :
    ∃ i, decodeAtWithMode ver text pc perm = .ok i ∧ i.slots = 2 ∧
      checkRegistersRaw ver pc ⟨(wordAt text pc).toUInt32.toUInt8, wDst (wordAt text pc), wSrc (wordAt text pc), wOff (wordAt text pc), wImm (wordAt text pc)⟩ i = .ok () ∧
      checkInsnStaticWithMode ver pc n i perm = .ok () ∧
      (IrOpView.ofInsn i).encodeSlot = (IrOpView.packLo 6 0 (wDst (wordAt text pc)) 0 0 0,
        (wImm (wordAt text pc)).toUInt64 ||| ((wImm (wordAt text (pc + 1))).toUInt64 <<< 32)) := by
  have hr := read_words hz
  unfold wideOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ho, hv⟩, hs⟩, hd⟩, hz2⟩, h2⟩ := h
  have hr2 := read_words hz2
  generalize wordAt text pc = w at *
  generalize wordAt text (pc + 1) = v at *
  rw [ho] at hr ⊢
  rw [h2] at hr2
  obtain ⟨n1, n2⟩ := u8_ne10 hd
  refine ⟨.lddw (wDst w) ((wImm w).toUInt64 ||| ((wImm v).toUInt64 <<< 32)), ?_, rfl, regs_ok ver pc _ _ hs hd, ?_, rfl⟩
  · unfold decodeAtWithMode
    rw [hr]
    dsimp only
    rw [hr2]
    simp only [hv, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
  · unfold checkInsnStaticWithMode
    simp only [n1, n2, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

/-- Decode common instructions straight into the packed slab, falling back to
    the ordinary decoder for the remaining instructions and errors. -/
def decodeInto (ver : Version) (text : ByteArray) (n pc : Nat) (slots : ByteArray) (perm : Bool) : Except VerifyError ByteArray :=
  if h : pc < n then
    let w := wordAt text pc
    let k := wordClass ver w.toUInt32.toUInt8
    if k != 0 && wordOk k.toUInt8 n pc (wDst w) (wSrc w) (wOff w) (wImm w) then
      decodeInto ver text n (pc + 1) (writeU64LE (writeU64LE slots (16 * pc) (wordLo k (wDst w) (wSrc w) (wOff w))) (16 * pc + 8) (wordHi k (wImm w))) perm
    else if callOk ver text n pc w && decide (pc * 8 + 8 ≤ text.size) then
      let near := wSrc w == 1
      decodeInto ver text n (pc + 1) (writeU64LE (writeU64LE slots (16 * pc) (IrOpView.packLo (if near then 15 else 16) 0 0 0 0 0)) (16 * pc + 8)
        (IrOpView.packHi (if near then (callTo pc w).toNat.toUInt32 else wImm w) 0)) perm
    else if wideOk ver text pc w (wordAt text (pc + 1)) && decide (pc * 8 + 8 ≤ text.size) then
      decodeInto ver text n (pc + 2) (writeU64LE (writeU64LE slots (16 * pc) (IrOpView.packLo 6 0 (wDst w) 0 0 0)) (16 * pc + 8)
        ((wImm w).toUInt64 ||| ((wImm (wordAt text (pc + 1))).toUInt64 <<< 32))) perm
    else
      match readRawWord text pc with
      | none => .error (.invalidOpcode pc 0)
      | some w =>
        match decodeAtWithMode ver text pc perm with
        | .error e => .error e
        | .ok insn =>
          match checkRegistersRaw ver pc w insn with
          | .error e => .error e
          | .ok () =>
            match checkInsnStaticWithMode ver pc n insn perm with
            | .error e => .error e
            | .ok () =>
              let (lo, hi) := (IrOpView.ofInsn insn).encodeSlot
              let base := 16 * pc
              have : n - (pc + insn.slots) < n - pc := by
                have := insn.slots_pos; omega
              decodeInto ver text n (pc + insn.slots) (writeU64LE (writeU64LE slots base lo) (base + 8) hi) perm
  else .ok slots
termination_by n - pc

private theorem wordClass_zero (ver : Version) : wordClass ver 0 = 0 := rfl

/-- The unboxed loop agrees on the entire slab and on the first error for every input. -/
@[csimp] theorem decodeInto_eq : @verifyRawDecodeLoop = @decodeInto := by
  funext ver text n pc slots perm
  suffices ∀ k pc slots, n - pc = k →
      verifyRawDecodeLoop ver text n pc slots perm = decodeInto ver text n pc slots perm from
    this _ pc slots rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro pc slots hk
    rw [verifyRawDecodeLoop, decodeInto]
    by_cases h : pc < n
    · simp only [h, ↓reduceDIte, ↓reduceIte]
      by_cases hc : (wordClass ver (wordAt text pc).toUInt32.toUInt8 != 0 && wordOk (wordClass ver (wordAt text pc).toUInt32.toUInt8).toUInt8 n pc
          (wDst (wordAt text pc)) (wSrc (wordAt text pc)) (wOff (wordAt text pc)) (wImm (wordAt text pc))) = true
      · rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
        by_cases hz : pc * 8 + 8 ≤ text.size
        · have hr : readRawWord text pc = some ⟨(wordAt text pc).toUInt32.toUInt8, wDst (wordAt text pc), wSrc (wordAt text pc), wOff (wordAt text pc),
              wImm (wordAt text pc)⟩ := by
            rw [readRawWord_eq_fast]; unfold readRawWordFast wordAt; dsimp only; rw [ite_eq_left hz, ite_eq_left hz]; rfl
          obtain ⟨i, h1, h2, h3, h4, h5⟩ := word_ok ver text n pc perm _ _ _ _ _ hr hc.1 hc.2
          rw [h1]
          dsimp only
          rw [h4]
          dsimp only
          rw [hr]
          dsimp only
          rw [h3]
          dsimp only
          rw [h5, h2]
          exact ih (n - (pc + 1)) (by omega) _ _ rfl
        · unfold wordAt at hc
          rw [ite_eq_right hz] at hc
          exact absurd (wordClass_zero ver) hc.1
      · rw [ite_eq_right hc]
        by_cases hK : (callOk ver text n pc (wordAt text pc) && decide (pc * 8 + 8 ≤ text.size)) = true
        · rw [ite_eq_left hK]
          have hz := of_decide_eq_true (Bool.and_eq_true_iff.mp hK).2
          obtain ⟨i, h1, h2, h3, h4, h5⟩ := call_ok ver text n pc perm hz (Bool.and_eq_true_iff.mp hK).1
          rw [h1]
          dsimp only
          rw [h4]
          dsimp only
          rw [read_words hz]
          dsimp only
          rw [h3]
          dsimp only
          rw [h5, h2]
          exact ih (n - (pc + 1)) (by omega) _ _ rfl
        · rw [ite_eq_right hK]
          clear hK
          by_cases hK : (wideOk ver text pc (wordAt text pc) (wordAt text (pc + 1)) && decide (pc * 8 + 8 ≤ text.size)) = true
          · rw [ite_eq_left hK]
            have hz := of_decide_eq_true (Bool.and_eq_true_iff.mp hK).2
            obtain ⟨i, h1, h2, h3, h4, h5⟩ := wide_ok ver text n pc perm hz (Bool.and_eq_true_iff.mp hK).1
            rw [h1]
            dsimp only
            rw [h4]
            dsimp only
            rw [read_words hz]
            dsimp only
            rw [h3]
            dsimp only
            rw [h5, h2]
            exact ih (n - (pc + 2)) (by omega) _ _ rfl
          · rw [ite_eq_right hK]
            cases hr : readRawWord text pc with
            | none => unfold decodeAtWithMode; rw [hr]; rfl
            | some w =>
              cases decodeAtWithMode ver text pc perm with
              | error => rfl
              | ok insn =>
                dsimp only
                cases checkRegistersRaw ver pc w insn with
                | error => rfl
                | ok u =>
                  cases u
                  dsimp only
                  cases checkInsnStaticWithMode ver pc n insn perm with
                  | error => rfl
                  | ok u =>
                    cases u
                    exact ih (n - (pc + insn.slots)) (by have := insn.slots_pos; omega) _ _ rfl
    · simp only [h, ↓reduceDIte, ↓reduceIte]

/-- Slot words `lo` and `hi` are what the decoder writes for the instruction at `pc`. It says no where the decoder itself has to be asked. -/
def wordsAgree (ver : Version) (text : ByteArray) (n pc : Nat) (lo hi : UInt64) : Bool :=
  if pc * 8 + 8 ≤ text.size then
    let w := wordAt text pc
    let k := wordClass ver w.toUInt32.toUInt8
    if k != 0 then wordOk k.toUInt8 n pc (wDst w) (wSrc w) (wOff w) (wImm w) && lo == wordLo k (wDst w) (wSrc w) (wOff w) && hi == wordHi k (wImm w)
    else if w.toUInt32.toUInt8 == 0x18 then
      wideOk ver text pc w (wordAt text (pc + 1)) && lo == IrOpView.packLo 6 0 (wDst w) 0 0 0 &&
        hi == ((wImm w).toUInt64 ||| ((wImm (wordAt text (pc + 1))).toUInt64 <<< 32))
    else
      let near := wSrc w == 1
      callOk ver text n pc w && lo == IrOpView.packLo (if near then 15 else 16) 0 0 0 0 0 &&
        hi == IrOpView.packHi (if near then (callTo pc w).toNat.toUInt32 else wImm w) 0
  else false

theorem wordsAgree_sound {ver : Version} {text : ByteArray} {n pc : Nat} {lo hi : UInt64} (h : wordsAgree ver text n pc lo hi = true) (perm : Bool) :
    ∃ i, decodeAtWithMode ver text pc perm = .ok i ∧ IrOpView.decodeSlot lo hi = IrOpView.ofInsn i := by
  have done : ∀ {i : Insn} {a b : UInt64}, (IrOpView.ofInsn i).encodeSlot = (a, b) → lo = a → hi = b → IrOpView.decodeSlot lo hi = IrOpView.ofInsn i :=
    fun {i a b} he h1 h2 => by
      have := IrOpView.decodeSlot_encodeSlot (IrOpView.ofInsn i) (IrOpView.ofInsn_wf i)
      rw [he] at this
      rw [h1, h2]; exact this
  unfold wordsAgree at h
  split at h
  · rename_i hz
    dsimp only at h
    split at h
    · rename_i hk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨i, h1, -, -, -, h5⟩ := word_ok ver text n pc perm _ _ _ _ _ (read_words hz) (by simpa using hk) h.1.1
      exact ⟨i, h1, done h5 h.1.2 h.2⟩
    · split at h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨i, h1, -, -, -, h5⟩ := wide_ok ver text n pc perm hz h.1.1
        exact ⟨i, h1, done h5 h.1.2 h.2⟩
      · simp only [Bool.and_eq_true] at h
        obtain ⟨i, h1, -, -, -, h5⟩ := call_ok ver text n pc perm hz h.1.1
        exact ⟨i, h1, done h5 (beq_iff_eq.mp h.1.2) (beq_iff_eq.mp h.2)⟩
  · cases h

#trjitt_verify_axioms wordsAgree_sound

/-- One v3 instruction: a relative call back to slot zero. -/
def backCall : ByteArray := ⟨#[0x85, 0x10, 0, 0, 255, 255, 255, 255]⟩

/-- A v3 relative call back to slot zero takes the direct path in both modes. -/
theorem decodeInto_v3_call (perm : Bool) :
    callOk .v3 backCall 1 0 (wordAt backCall 0) = true ∧
      decodeInto .v3 backCall 1 0 (zeroByteArray 16) perm =
        .ok (writeU64LE (writeU64LE (zeroByteArray 16) 0 15) 8 0) := by
  refine ⟨by decide +kernel, ?_⟩
  have two {a b x y : UInt64} (h : a = x) (k : b = y) (s : ByteArray) :
      writeU64LE (writeU64LE s 0 a) 8 b = writeU64LE (writeU64LE s 0 x) 8 y := by rw [h, k]
  rw [decodeInto, dite_eq_left (by decide)]
  dsimp only
  rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel), decodeInto, dite_eq_right (by decide)]
  exact congrArg Except.ok (two (by decide +kernel) (by decide +kernel) _)

#trjitt_verify_axioms decodeInto_eq
#trjitt_verify_axioms decodeInto_v3_call

/-- **Zero-Boxing Exact Direct Verifier (`verifyRawToPackedExact`):**
    Decodes raw `.text` directly into the unboxed 16B/slot `ByteArray` slab + unboxed `BitSet`
    (`0` `Array (Option Insn)` boxes, `0` `Array Bool`, `0` discarded `BasicBlock`/`pcToBlock`),
    matching `verifyAndLiftPacked` identically on BOTH `.ok` and `.error` for ALL inputs! -/
def verifyRawToPackedExact (ver : Version) (cfg : AgaveConfig) (code : ByteArray)
    (entryPc : Nat := 0) : Except VerifyError PackedIrProg :=
  if code.size / 8 < 2 ^ 32 then do
    if code.size == 0 then throw .emptyProgram
    if code.size % 8 != 0 then throw .unalignedText
    let numSlots := code.size / 8
    if entryPc ≥ numSlots then throw (.callOutOfBounds 0 entryPc)
    let permissive := ver.staticSyscalls
    let slots ← verifyRawDecodeLoop ver code numSlots 0 (zeroByteArray (16 * numSlots)) permissive
    let bs0 := ((BitSet.empty numSlots).set 0).set entryPc
    let leaders ← verifyRawMarkLeadersLoopExact numSlots slots permissive numSlots 0 bs0
    return { version := ver, cfg, entryPc, numSlots, slots, leaders, rawText := code }
  else
    verifyAndLiftPacked ver cfg code entryPc

/-! ### Pass 1 Correspondence (`verifyDecodeLoopWithMode` ↔ `verifyRawDecodeLoop`) -/

theorem ofInsn_tag_ne_zero (insn : Insn) :
    IrOpView.byte0 (IrOpView.ofInsn insn).encodeSlot.1 ≠ 0 := by
  cases insn <;> simp [IrOpView.ofInsn, IrOpView.encodeSlot, IrOpView.byte0_packLo]

private theorem decodeAtWithMode_callImm_bound (ver : Version) (text : ByteArray) (pc tgt : Nat)
    (perm : Bool) (h : decodeAtWithMode ver text pc perm = .ok (.callImm tgt)) :
    tgt ≤ text.size / 8 := by
  unfold decodeAtWithMode at h
  cases hr : readRawWord text pc with
  | none => simp [hr, throw, throwThe, MonadExceptOf.throw] at h
  | some w =>
    simp only [hr, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    by_cases h85 : w.opc = 0x85
    · simp only [h85] at h
      split at h
      · split at h
        · split at h
          · split at h
            · injection h with h; injection h with h; omega
            · cases h
          · rename_i hok; simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
            injection h with h; injection h with h; omega
        · split at h; · injection h with h; cases h
          split at h
          · injection h with h; injection h with h; omega
          · cases h
      · split at h
        · split at h; · cases h
          rename_i hok; simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
          injection h with h; injection h with h; omega
        · injection h with h; cases h
    · split at h
      all_goals (try contradiction)
      all_goals (try cases h)
      all_goals (try (injection h with h; cases h))
      all_goals (try (split at h <;> (try cases h) <;> (try (injection h with h; cases h)) <;>
                      (try (split at h <;> (try cases h) <;> (try (injection h with h; cases h)) <;>
                            (try (split at h <;> (try cases h) <;> (try (injection h with h; cases h))))))))

/-- Pointwise slot invariant tying Pass 1's `Array (Option Insn)` to the unboxed 16B/slot slab. -/
private def Pass1Match (numSlots : Nat) (insns : Array (Id (Option Insn))) (slots : ByteArray) : Prop :=
  insns.size = numSlots ∧
  slots.size = 16 * numSlots ∧
  (∀ q < numSlots,
    (readU64LE slots (16 * q), readU64LE slots (16 * q + 8)) =
      match insns[q]! with
      | none      => (0, 0)
      | some insn => (IrOpView.ofInsn insn).encodeSlot) ∧
  (∀ q < numSlots, ∀ tgt, insns[q]! = some (.callImm tgt) → tgt ≤ numSlots)

private theorem pass1Match_init (numSlots : Nat) :
    Pass1Match numSlots (Array.replicate numSlots none) (zeroByteArray (16 * numSlots)) := by
  refine ⟨by simp, zeroByteArray_size _, fun q hq => ?_, fun q hq tgt hget => ?_⟩
  · have hn : (Array.replicate numSlots (none : Option Insn))[q]! = none := by
      simp [getElem!_pos, hq]
    rw [hn, readU64LE_zeroByteArray, readU64LE_zeroByteArray]
  · have hn : (Array.replicate numSlots (none : Option Insn))[q]! = none := by
      simp [getElem!_pos, hq]
    rw [hn] at hget; cases hget

private theorem pass1Match_step (numSlots : Nat) (insns) (slots : ByteArray)
    (pc : Nat) (insn : Insn) (hpc : pc < numSlots)
    (hcall : ∀ tgt, insn = .callImm tgt → tgt ≤ numSlots)
    (hm : Pass1Match numSlots insns slots) :
    let (lo, hi) := (IrOpView.ofInsn insn).encodeSlot
    Pass1Match numSlots (insns.set! pc (some insn))
      (writeU64LE (writeU64LE slots (16 * pc) lo) (16 * pc + 8) hi) := by
  obtain ⟨hszI, hszS, hslot, hcb⟩ := hm
  dsimp only
  refine ⟨by rw [array_set_bang_size]; exact hszI,
          by rw [writeU64LE_size, writeU64LE_size]; exact hszS,
          fun q hq => ?_, fun q hq tgt hget => ?_⟩
  · by_cases heq : q = pc
    · subst heq
      rw [getElem_bang_set_bang_self insns q (some insn) (by omega)]
      have h1 : 16 * q + 8 ≤ slots.size := by omega
      have h2 : 16 * q + 8 + 8 ≤ (writeU64LE slots (16 * q) (IrOpView.ofInsn insn).encodeSlot.1).size := by
        rw [writeU64LE_size]; omega
      rw [readU64LE_writeU64LE_disjoint _ (16 * q + 8) (16 * q) _ (Or.inr (by omega)),
          readU64LE_writeU64LE_self _ (16 * q) _ h1,
          readU64LE_writeU64LE_self _ (16 * q + 8) _ h2]
    · rw [getElem_bang_set_bang_ne insns pc q (some insn) (Ne.symm heq)]
      have hdisj1 : 16 * pc + 8 ≤ 16 * q ∨ 16 * q + 8 ≤ 16 * pc := by omega
      have hdisj2 : 16 * pc + 8 + 8 ≤ 16 * q ∨ 16 * q + 8 ≤ 16 * pc + 8 := by omega
      have hdisj3 : 16 * pc + 8 ≤ 16 * q + 8 ∨ 16 * q + 8 + 8 ≤ 16 * pc := by omega
      have hdisj4 : 16 * pc + 8 + 8 ≤ 16 * q + 8 ∨ 16 * q + 8 + 8 ≤ 16 * pc + 8 := by omega
      rw [readU64LE_writeU64LE_disjoint _ (16 * pc + 8) (16 * q) _ hdisj2,
          readU64LE_writeU64LE_disjoint _ (16 * pc) (16 * q) _ hdisj1,
          readU64LE_writeU64LE_disjoint _ (16 * pc + 8) (16 * q + 8) _ hdisj4,
          readU64LE_writeU64LE_disjoint _ (16 * pc) (16 * q + 8) _ hdisj3]
      exact hslot q hq
  · by_cases heq : q = pc
    · subst heq
      rw [getElem_bang_set_bang_self insns q (some insn) (by omega)] at hget
      injection hget with h1; exact hcall tgt h1
    · rw [getElem_bang_set_bang_ne insns pc q (some insn) (Ne.symm heq)] at hget
      exact hcb q hq tgt hget

private theorem verifyDecode_equiv (ver : Version) (text : ByteArray) (perm : Bool) :
    ∀ rem pc insns slots,
      text.size / 8 - pc = rem →
      Pass1Match (text.size / 8) insns slots →
      match verifyDecodeLoopWithMode ver text (text.size / 8) pc insns perm,
            verifyRawDecodeLoop ver text (text.size / 8) pc slots perm with
      | .error e1, .error e2 => e1 = e2
      | .ok insns', .ok slots' => Pass1Match (text.size / 8) insns' slots'
      | _, _ => False := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro pc insns slots hrem hm
    rw [verifyDecodeLoopWithMode, verifyRawDecodeLoop]
    by_cases hlt : pc < text.size / 8
    · simp only [hlt, ↓reduceDIte]
      cases hdec : decodeAtWithMode ver text pc perm with
      | error e => rfl
      | ok insn =>
        dsimp only
        cases hraw : readRawWord text pc with
        | none => rfl
        | some w =>
          dsimp only
          cases hreg : checkRegistersRaw ver pc w insn with
          | error e => rfl
          | ok u1 =>
            dsimp only
            cases hchk : checkInsnStaticWithMode ver pc (text.size / 8) insn perm with
            | error e => rfl
            | ok u2 =>
              dsimp only
              have hpos := insn.slots_pos
              have hcall : ∀ tgt, insn = .callImm tgt → tgt ≤ text.size / 8 := fun tgt heq => by
                subst heq; exact decodeAtWithMode_callImm_bound ver text pc tgt perm hdec
              exact ih (text.size / 8 - (pc + insn.slots)) (by omega)
                (pc + insn.slots) (insns.set! pc (some insn)) _ rfl
                (pass1Match_step (text.size / 8) insns slots pc insn hlt hcall hm)
    · simp only [hlt, ↓reduceDIte]
      exact hm

/-! ### Pass 2 Correspondence (`verifyMarkLeadersLoopWithMode` ↔ `verifyRawMarkLeadersLoopExact`) -/

private theorem pass1Match_rawSlotEmpty {numSlots : Nat} {insns}
    {slots : ByteArray} (hm : Pass1Match numSlots insns slots) (tgt : Nat) :
    rawSlotEmptyExact slots tgt = insns[tgt]!.isNone := by
  unfold rawSlotEmptyExact
  by_cases hlt : tgt < numSlots
  · have h16 : 16 * tgt + 16 ≤ slots.size := by rw [hm.2.1]; omega
    simp only [h16, ↓reduceIte]
    have hlo := congrArg Prod.fst (hm.2.2.1 tgt hlt)
    dsimp only at hlo
    cases hopt : insns[tgt]! with
    | none => rw [hopt] at hlo; rw [hlo]; rfl
    | some insn =>
      rw [hopt] at hlo; rw [hlo]
      have hne := ofInsn_tag_ne_zero insn
      simp [beq_false_of_ne hne]
  · have hge : ¬ (16 * tgt + 16 ≤ slots.size) := by rw [hm.2.1]; omega
    have hnone : insns[tgt]! = none := by rw [getElem!_neg insns tgt (by rw [hm.1]; omega)]; rfl
    simp [hge, hnone]

private theorem pass1Match_decodeSlot {numSlots : Nat} {insns}
    {slots : ByteArray} (hm : Pass1Match numSlots insns slots) (i : Nat) :
    (if 16 * i + 16 ≤ slots.size then
       IrOpView.decodeSlot (readU64LE slots (16 * i)) (readU64LE slots (16 * i + 8))
     else .empty) =
    match insns[i]! with
    | none      => .empty
    | some insn => IrOpView.ofInsn insn := by
  by_cases hlt : i < numSlots
  · have h16 : 16 * i + 16 ≤ slots.size := by rw [hm.2.1]; omega
    simp only [h16, ↓reduceIte]
    have hpair := hm.2.2.1 i hlt
    have hlo := congrArg Prod.fst hpair
    have hhi := congrArg Prod.snd hpair
    dsimp only at hlo hhi
    cases hopt : insns[i]! with
    | none => rw [hopt] at hlo hhi; rw [hlo, hhi]; rfl
    | some insn =>
      rw [hopt] at hlo hhi; rw [hlo, hhi]
      exact IrOpView.decodeSlot_encodeSlot (IrOpView.ofInsn insn) (IrOpView.ofInsn_wf insn)
  · have hge : ¬ (16 * i + 16 ≤ slots.size) := by rw [hm.2.1]; omega
    have hnone : insns[i]! = none := by rw [getElem!_neg insns i (by rw [hm.1]; omega)]; rfl
    simp [hge, hnone]

private def LeaderMatch (numSlots : Nat) (arr : Array Bool) (bs : BitSet) : Prop :=
  arr.size = numSlots ∧
  bs.numBits = numSlots ∧
  bs.bytes.size = (numSlots + 7) / 8 ∧
  ∀ idx : Nat, bs.test idx = if idx < numSlots then arr[idx]! else false

private theorem leaderMatch_set {numSlots : Nat} {arr : Array Bool} {bs : BitSet}
    (hm : LeaderMatch numSlots arr bs) (k : Nat) (hk : k < numSlots) :
    LeaderMatch numSlots (arr.set! k true) (bs.set k) := by
  obtain ⟨ha, hnb, hsz, ht⟩ := hm
  refine ⟨by rw [array_set_bang_size]; exact ha,
          by rw [BitSet.numBits_set]; exact hnb,
          by rw [BitSet.size_set]; exact hsz, fun idx => ?_⟩
  by_cases heq : idx = k
  · subst heq
    rw [BitSet.test_set_self bs idx (by rw [hsz]; omega),
        getElem_bang_set_bang_self arr idx true (by omega)]
    simp [hk]
  · rw [BitSet.test_set_ne bs k idx (Ne.symm heq), ht idx]
    by_cases hlt : idx < numSlots
    · simp only [hlt, ↓reduceIte]
      rw [getElem_bang_set_bang_ne arr k idx true (Ne.symm heq)]
    · simp [hlt]

private theorem leaderMatch_init (numSlots entryPc : Nat) (hent : entryPc < numSlots) :
    LeaderMatch numSlots
      (((Array.replicate numSlots false).set! 0 true).set! entryPc true)
      (((BitSet.empty numSlots).set 0).set entryPc) := by
  have h0 : LeaderMatch numSlots (Array.replicate numSlots false) (BitSet.empty numSlots) :=
    ⟨by simp, rfl, BitSet.size_empty numSlots, fun idx => by
      rw [bitSet_test_empty]
      split
      · rename_i hlt; simp [getElem!_pos, hlt]
      · rfl⟩
  exact leaderMatch_set (leaderMatch_set h0 0 (by omega)) entryPc hent

private theorem verifyMarkLeadersStep_equiv (numSlots : Nat) (hsmall : numSlots < 2 ^ 32)
    (insns) (slots : ByteArray) (hm : Pass1Match numSlots insns slots)
    (perm : Bool) (i : Nat) (arr : Array Bool) (bs : BitSet)
    (hl : LeaderMatch numSlots arr bs) :
    match verifyMarkLeadersStepWithMode numSlots insns i arr perm,
          verifyRawMarkLeadersStepExact numSlots slots perm i bs with
    | .error e1, .error e2 => e1 = e2
    | .ok arr', .ok bs' => LeaderMatch numSlots arr' bs'
    | _, _ => False := by
  have hmarkNext : ∀ {a : Array Bool} {b : BitSet}, LeaderMatch numSlots a b →
      LeaderMatch numSlots
        (if i + 1 < numSlots then a.set! (i + 1) true else a)
        (if i + 1 < numSlots then b.set (i + 1) else b) := fun h => by
    by_cases hlt : i + 1 < numSlots
    · simp only [hlt, ↓reduceIte]; exact leaderMatch_set h (i + 1) hlt
    · simp only [hlt, ↓reduceIte]; exact h
  have hchk : ∀ tgt,
      (if tgt ≥ numSlots then Except.error (VerifyError.jumpOutOfBounds i tgt)
       else if insns[tgt]!.isNone then .error (.jumpIntoLddwMiddle i tgt)
       else .ok ()) =
      rawCheckTgtExact numSlots slots i tgt := fun tgt => by
    unfold rawCheckTgtExact; rw [pass1Match_rawSlotEmpty hm tgt]
  unfold verifyMarkLeadersStepWithMode verifyRawMarkLeadersStepExact
  dsimp only
  rw [pass1Match_decodeSlot hm i]
  cases hopt : insns[i]! with
  | none => exact hl
  | some insn =>
    cases insn with
    | ja off | jcc64Imm _ _ off _ | jcc64Reg _ _ _ off | jcc32Imm _ _ off _ | jcc32Reg _ _ _ off =>
      dsimp only [IrOpView.ofInsn]
      rw [hchk (jumpTargetPc i off)]
      cases hc : rawCheckTgtExact numSlots slots i (jumpTargetPc i off) with
      | error e => rfl
      | ok u =>
        have htgtLt : jumpTargetPc i off < numSlots := by
          unfold rawCheckTgtExact at hc
          split at hc; · cases hc
          omega
        exact hmarkNext (leaderMatch_set hl (jumpTargetPc i off) htgtLt)
    | callImm tgt =>
      dsimp only [IrOpView.ofInsn]
      have hiLt : i < numSlots := by
        by_cases hlt : i < numSlots
        · exact hlt
        · rw [getElem!_neg insns i (by rw [hm.1]; omega)] at hopt; cases hopt
      have htgtLe : tgt ≤ numSlots := hm.2.2.2 i hiLt tgt hopt
      have htgtU32 : tgt.toUInt32.toNat = tgt := by
        simp [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show tgt < 2 ^ 32 by omega)]
      rw [htgtU32, hchk tgt]
      by_cases hp : (perm && decide (tgt ≥ numSlots)) = true
      · simp only [hp, ↓reduceIte]; exact hmarkNext hl
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        cases hc : rawCheckTgtExact numSlots slots i tgt with
        | error e => rfl
        | ok u =>
          have htgtLt : tgt < numSlots := by
            unfold rawCheckTgtExact at hc
            split at hc; · cases hc
            omega
          exact hmarkNext (leaderMatch_set hl tgt htgtLt)
    | callSyscall _ | callReg _ | exit =>
      dsimp only [IrOpView.ofInsn]; exact hmarkNext hl
    | alu64Imm _ _ _ | alu64Reg _ _ _ | alu32Imm _ _ _ | alu32Reg _ _ _
    | endian _ _ | lddw _ _ | ldx _ _ _ _ | stx _ _ _ _ | stImm _ _ _ _ =>
      dsimp only [IrOpView.ofInsn]; exact hl

private theorem verifyMarkLeadersLoop_equiv (numSlots : Nat) (hsmall : numSlots < 2 ^ 32)
    (insns) (slots : ByteArray) (hm : Pass1Match numSlots insns slots)
    (perm : Bool) :
    ∀ rem i arr bs,
      LeaderMatch numSlots arr bs →
      match verifyMarkLeadersLoopWithMode numSlots insns perm rem i arr,
            verifyRawMarkLeadersLoopExact numSlots slots perm rem i bs with
      | .error e1, .error e2 => e1 = e2
      | .ok arr', .ok bs' => LeaderMatch numSlots arr' bs'
      | _, _ => False
  | 0, _, _, _, hl => hl
  | rem + 1, i, arr, bs, hl => by
    unfold verifyMarkLeadersLoopWithMode verifyRawMarkLeadersLoopExact
    have hstep := verifyMarkLeadersStep_equiv numSlots hsmall insns slots hm perm i arr bs hl
    cases h1 : verifyMarkLeadersStepWithMode numSlots insns i arr perm with
    | error e1 =>
      cases h2 : verifyRawMarkLeadersStepExact numSlots slots perm i bs with
      | error e2 => rw [h1, h2] at hstep; exact hstep
      | ok _ => rw [h1, h2] at hstep; exact False.elim hstep
    | ok arr1 =>
      cases h2 : verifyRawMarkLeadersStepExact numSlots slots perm i bs with
      | error _ => rw [h1, h2] at hstep; exact False.elim hstep
      | ok bs1 =>
        rw [h1, h2] at hstep
        exact verifyMarkLeadersLoop_equiv numSlots hsmall insns slots hm perm rem (i + 1) arr1 bs1 hstep

/-! ### `liftSlotsLoop` Exact Raw-Word & `BitSet` Characterization -/

private theorem liftSlotsLoop_raw_eq (prog : VerifiedProgram) :
    ∀ rem i slots bs pc,
      i ≤ pc → pc < i + rem → 16 * pc + 16 ≤ slots.size →
      let out := (liftSlotsLoop prog rem i slots bs).1
      (readU64LE out (16 * pc), readU64LE out (16 * pc + 8)) =
        match prog.insns[pc]! with
        | none      => (0, 0)
        | some insn => (IrOpView.ofInsn insn).encodeSlot
  | 0, _, _, _, _, hle, hlt, _ => by omega
  | rem + 1, i, slots, bs, pc, hle, hlt, hsz => by
    dsimp only [liftSlotsLoop]
    let op := match prog.insns[i]! with | none => IrOpView.empty | some insn => IrOpView.ofInsn insn
    let slots' := writeU64LE (writeU64LE slots (16 * i) op.encodeSlot.1) (16 * i + 8) op.encodeSlot.2
    let bs' := if prog.isLeader[i]! then bs.set i else bs
    by_cases heq : pc = i
    · subst heq
      have hoth := liftSlotsLoop_raw_other prog rem (pc + 1) slots' bs' pc (by omega)
      have h1 : 16 * pc + 8 ≤ slots.size := by omega
      have h2 : 16 * pc + 8 + 8 ≤ (writeU64LE slots (16 * pc) op.encodeSlot.1).size := by
        rw [writeU64LE_size]; omega
      have hlo : readU64LE slots' (16 * pc) = op.encodeSlot.1 := by
        dsimp only [slots']
        rw [readU64LE_writeU64LE_disjoint _ (16 * pc + 8) (16 * pc) _ (Or.inr (by omega)),
            readU64LE_writeU64LE_self _ (16 * pc) _ h1]
      have hhi : readU64LE slots' (16 * pc + 8) = op.encodeSlot.2 := by
        dsimp only [slots']
        exact readU64LE_writeU64LE_self _ (16 * pc + 8) _ h2
      have hpair : (readU64LE (liftSlotsLoop prog rem (pc + 1) slots' bs').1 (16 * pc),
                    readU64LE (liftSlotsLoop prog rem (pc + 1) slots' bs').1 (16 * pc + 8)) =
                   op.encodeSlot := by
        rw [hoth.1, hoth.2, hlo, hhi]
      refine hpair.trans ?_
      dsimp only [op]
      cases prog.insns[pc]! <;> rfl
    · have hsz' : 16 * pc + 16 ≤ slots'.size := by
        dsimp only [slots']; rw [writeU64LE_size, writeU64LE_size]; exact hsz
      exact liftSlotsLoop_raw_eq prog rem (i + 1) slots' bs' pc (by omega) (by omega) hsz'

private theorem liftSlotsLoop_numBits (prog : VerifiedProgram) :
    ∀ rem i slots bs, (liftSlotsLoop prog rem i slots bs).2.numBits = bs.numBits
  | 0, _, _, _ => rfl
  | rem + 1, i, slots, bs => by
    dsimp only [liftSlotsLoop]
    rw [liftSlotsLoop_numBits]
    split
    · exact BitSet.numBits_set _ _
    · rfl

private theorem liftSlotsLoop_leader_test (prog : VerifiedProgram) :
    ∀ rem i slots bs idx,
      i + rem ≤ prog.numSlots →
      bs.bytes.size = (prog.numSlots + 7) / 8 →
      (liftSlotsLoop prog rem i slots bs).2.test idx =
        if i ≤ idx ∧ idx < i + rem then
          if prog.isLeader[idx]! then true else bs.test idx
        else bs.test idx
  | 0, i, _, bs, idx, _, _ => by
    have hnot : ¬ (i ≤ idx ∧ idx < i + 0) := by omega
    simp only [liftSlotsLoop, hnot, ↓reduceIte]
  | rem + 1, i, slots, bs, idx, hle, hsz => by
    dsimp only [liftSlotsLoop]
    let bs1 := if prog.isLeader[i]! then bs.set i else bs
    have hsz1 : bs1.bytes.size = (prog.numSlots + 7) / 8 := by
      dsimp only [bs1]; split <;> simp [BitSet.size_set, hsz]
    rw [liftSlotsLoop_leader_test prog rem (i + 1) _ bs1 idx (by omega) hsz1]
    by_cases heq : idx = i
    · subst heq
      have h1 : ¬ (idx + 1 ≤ idx ∧ idx < idx + 1 + rem) := by omega
      have h2 : idx ≤ idx ∧ idx < idx + (rem + 1) := by omega
      simp only [h1, h2, ↓reduceIte, bs1]
      cases hl : prog.isLeader[idx]! with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        exact BitSet.test_set_self bs idx (by rw [hsz]; omega)
    · have hbs1 : bs1.test idx = bs.test idx := by
        dsimp only [bs1]; split
        · exact BitSet.test_set_ne bs i idx (Ne.symm heq)
        · rfl
      have hiff : (i + 1 ≤ idx ∧ idx < i + 1 + rem) ↔ (i ≤ idx ∧ idx < i + (rem + 1)) := by omega
      by_cases hin : i + 1 ≤ idx ∧ idx < i + 1 + rem
      · simp only [hin, hiff.mp hin, hbs1]
      · simp only [hin, show ¬ (i ≤ idx ∧ idx < i + (rem + 1)) from fun h => hin (hiff.mpr h),
                   ↓reduceIte, hbs1]

/-- **Zero-Boxing `@[csimp]` Frontend Bridge (`verifyAndLiftPacked_eq_verifyRawToPackedExact`):**
    Proves `verifyAndLiftPacked = verifyRawToPackedExact` for ALL `(ver, cfg, code, entryPc)` on
    BOTH `.ok` (bit-for-bit identical `slots` slab and `leaders` `BitSet`) and `.error`! -/
@[csimp] theorem verifyAndLiftPacked_eq_verifyRawToPackedExact :
    @verifyAndLiftPacked = @verifyRawToPackedExact := by
  funext ver cfg code entryPc
  unfold verifyRawToPackedExact
  by_cases hsmall : code.size / 8 < 2 ^ 32
  · simp only [hsmall, ↓reduceIte]
    unfold verifyAndLiftPacked verifyProgramWithConfig
    dsimp only [Except.map, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    by_cases h0 : (code.size == 0) = true
    · simp [h0]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases hm8 : (code.size % 8 != 0) = true
      · simp [hm8]
      · simp only [hm8, Bool.false_eq_true, ↓reduceIte]
        by_cases hent : entryPc ≥ code.size / 8
        · simp [hent]
        · simp only [hent, ↓reduceIte]
          have hentLt : entryPc < code.size / 8 := by omega
          have hdec := verifyDecode_equiv ver code ver.staticSyscalls (code.size / 8) 0
            (Array.replicate (code.size / 8) none) (zeroByteArray (16 * (code.size / 8)))
            (by omega) (pass1Match_init (code.size / 8))
          cases h1 : verifyDecodeLoopWithMode ver code (code.size / 8) 0
              (Array.replicate (code.size / 8) none) ver.staticSyscalls with
          | error e1 =>
            cases h2 : verifyRawDecodeLoop ver code (code.size / 8) 0
                (zeroByteArray (16 * (code.size / 8))) ver.staticSyscalls with
            | error e2 => rw [h1, h2] at hdec; subst hdec; rfl
            | ok _ => rw [h1, h2] at hdec; exact False.elim hdec
          | ok insns =>
            cases h2 : verifyRawDecodeLoop ver code (code.size / 8) 0
                (zeroByteArray (16 * (code.size / 8))) ver.staticSyscalls with
            | error _ => rw [h1, h2] at hdec; exact False.elim hdec
            | ok slots =>
              rw [h1, h2] at hdec
              dsimp only
              have hmk := verifyMarkLeadersLoop_equiv (code.size / 8) hsmall insns slots hdec
                ver.staticSyscalls (code.size / 8) 0
                (((Array.replicate (code.size / 8) false).set! 0 true).set! entryPc true)
                (((BitSet.empty (code.size / 8)).set 0).set entryPc)
                (leaderMatch_init (code.size / 8) entryPc hentLt)
              cases hl1 : verifyMarkLeadersLoopWithMode (code.size / 8) insns ver.staticSyscalls
                  (code.size / 8) 0
                  (((Array.replicate (code.size / 8) false).set! 0 true).set! entryPc true) with
              | error e1 =>
                cases hl2 : verifyRawMarkLeadersLoopExact (code.size / 8) slots ver.staticSyscalls
                    (code.size / 8) 0 (((BitSet.empty (code.size / 8)).set 0).set entryPc) with
                | error e2 => rw [hl1, hl2] at hmk; subst hmk; rfl
                | ok _ => rw [hl1, hl2] at hmk; exact False.elim hmk
              | ok isLeader =>
                cases hl2 : verifyRawMarkLeadersLoopExact (code.size / 8) slots ver.staticSyscalls
                    (code.size / 8) 0 (((BitSet.empty (code.size / 8)).set 0).set entryPc) with
                | error _ => rw [hl1, hl2] at hmk; exact False.elim hmk
                | ok leaders =>
                  rw [hl1, hl2] at hmk
                  dsimp only [liftVerifiedProgramWithRaw]
                  let blkPair := verifyBuildBlocksLoop (code.size / 8) insns isLeader 0 #[]
                    (Array.replicate (code.size / 8) none)
                  let prog : VerifiedProgram := {
                    version := ver, entryPc := entryPc, numSlots := code.size / 8,
                    insns := insns, isLeader := isLeader,
                    blocks := blkPair.1, pcToBlock := blkPair.2, cfg := cfg
                  }
                  have hszLift := liftSlotsLoop_size prog (code.size / 8) 0
                    (zeroByteArray (16 * (code.size / 8))) (BitSet.empty (code.size / 8))
                  have hslotsEq : (liftSlotsLoop prog (code.size / 8) 0
                      (zeroByteArray (16 * (code.size / 8))) (BitSet.empty (code.size / 8))).1 = slots := by
                    apply byteArray_ext_slots16 (n := code.size / 8)
                    · rw [hszLift.1, zeroByteArray_size]
                    · exact hdec.2.1
                    · intro pc hpc
                      have hL := liftSlotsLoop_raw_eq prog (code.size / 8) 0
                        (zeroByteArray (16 * (code.size / 8))) (BitSet.empty (code.size / 8))
                        pc (Nat.zero_le _) (by omega) (by rw [zeroByteArray_size]; omega)
                      have hR := hdec.2.2.1 pc hpc
                      have hboth : (readU64LE (liftSlotsLoop prog (code.size / 8) 0
                          (zeroByteArray (16 * (code.size / 8))) (BitSet.empty (code.size / 8))).1 (16 * pc),
                          readU64LE (liftSlotsLoop prog (code.size / 8) 0
                          (zeroByteArray (16 * (code.size / 8))) (BitSet.empty (code.size / 8))).1 (16 * pc + 8)) =
                          (readU64LE slots (16 * pc), readU64LE slots (16 * pc + 8)) :=
                        hL.trans hR.symm
                      exact ⟨congrArg Prod.fst hboth, congrArg Prod.snd hboth⟩
                  have hleadersEq : (liftSlotsLoop prog (code.size / 8) 0
                      (zeroByteArray (16 * (code.size / 8))) (BitSet.empty (code.size / 8))).2 = leaders := by
                    apply bitSet_ext
                    · rw [liftSlotsLoop_numBits]; exact hmk.2.1.symm
                    · rw [hszLift.2, BitSet.size_empty]; exact hmk.2.2.1.symm
                    · intro idx
                      rw [liftSlotsLoop_leader_test prog (code.size / 8) 0
                            (zeroByteArray (16 * (code.size / 8))) (BitSet.empty (code.size / 8))
                            idx (by dsimp only [prog]; omega) (BitSet.size_empty _),
                          bitSet_test_empty, hmk.2.2.2 idx]
                      by_cases hlt : idx < code.size / 8
                      · simp only [Nat.zero_le, Nat.zero_add, hlt, and_self, ↓reduceIte]
                        cases isLeader[idx]! <;> rfl
                      · simp [hlt]
                  exact congrArg Except.ok (by
                    change ({ version := ver, cfg := cfg, entryPc := entryPc, numSlots := code.size / 8,
                              slots := (liftSlotsLoop prog (code.size / 8) 0
                                (zeroByteArray (16 * (code.size / 8))) (BitSet.empty (code.size / 8))).1,
                              leaders := (liftSlotsLoop prog (code.size / 8) 0
                                (zeroByteArray (16 * (code.size / 8))) (BitSet.empty (code.size / 8))).2,
                              rawText := code } : PackedIrProg) =
                           { version := ver, cfg := cfg, entryPc := entryPc, numSlots := code.size / 8,
                             slots := slots, leaders := leaders, rawText := code }
                    rw [hslotsEq, hleadersEq])
  · simp only [hsmall, ↓reduceIte]

/-- Structural well-formedness directly from `verifyRawToPackedExact`. -/
theorem verifyRawToPackedExact_wf (ver : Version) (cfg : AgaveConfig) (code : ByteArray)
    (entryPc : Nat) (p : PackedIrProg)
    (h : verifyRawToPackedExact ver cfg code entryPc = .ok p) :
    PackedIrWf p := by
  rw [← verifyAndLiftPacked_eq_verifyRawToPackedExact] at h
  unfold verifyAndLiftPacked at h
  cases hv : verifyProgramWithConfig ver code entryPc cfg with
  | error e => rw [hv] at h; cases h
  | ok prog =>
    rw [hv] at h; injection h with hp; subst hp
    exact verifyProgramWithConfig_liftWithRaw_wf ver code entryPc cfg prog hv

/-- Direct end-to-end operational semantics equivalence between `verifyRawToPackedExact` and
    consensus `Sbpf.runFuel` (`0` extra hypotheses beyond `numSlots + 1 < 2 ^ 32`). -/
theorem verifyRawToPackedExact_eq_sbpf (ver : Version) (cfg : AgaveConfig) (code : ByteArray)
    (entryPc : Nat) (prog : VerifiedProgram) (p : PackedIrProg)
    (hv : verifyProgramWithConfig ver code entryPc cfg = .ok prog)
    (hp : verifyRawToPackedExact ver cfg code entryPc = .ok p)
    (hslots : code.size / 8 + 1 < 2 ^ 32)
    (sys : SyscallHandler) (fuel : Nat) (vm : VmState) :
    packedSemantics.runFuel p sys fuel vm = Sbpf.runFuel prog sys fuel vm := by
  rw [← verifyAndLiftPacked_eq_verifyRawToPackedExact] at hp
  unfold verifyAndLiftPacked at hp
  rw [hv] at hp; injection hp with heq; subst heq
  exact verifyProgramWithConfig_liftWithRaw_eq_sbpf ver code entryPc cfg prog hv hslots sys fuel vm

/-! ## 3. 1-Pass No-Liveness `MachPlan` CFG Builder (`buildBlockBoundsCfg`) -/

private def slotTag (p : PackedIrProg) (pc : Nat) := IrOpView.byte0 (p.getSlotRaw pc).1

@[inline] private def slotTagFast (p : PackedIrProg) (pc : Nat) : UInt8 :=
  let base := 16 * pc
  if base + 16 ≤ p.slots.size then IrOpView.byte0 (readU64LE p.slots base) else 0

private theorem readU64LE_tag (p : PackedIrProg) {pc : Nat} (h : 16 * pc + 16 ≤ p.slots.size) :
    slotTagFast p pc = IrOpView.byte0 (FastByteSlab.baReadU64LE p.slots (16 * pc)) := by
  unfold slotTagFast
  dsimp only
  rw [ite_eq_left h, readU64LE_eq_fast]; unfold readU64LEFast; rw [ite_eq_left (by omega)]

@[csimp] private theorem slotTag_eq : slotTag = slotTagFast := by
  funext p pc
  unfold slotTag slotTagFast PackedIrProg.getSlotRaw
  dsimp only
  split <;> rfl

#trjitt_verify_axioms slotTag_eq

/-- Single linear pass over `0 .. p.numSlots - 1` simultaneously partitioning `p.isLeader` into
    `(blockStart, blockEnd)` and classifying `(hasInternalCalls, hasSyscalls, hasCallReg)` via
    a 1-byte tag read per slot (`0` `pcToBlock`, `0` successor arrays, `0` RPO, `0` liveness!). -/
def partitionBlocksAndFlagsLoop (p : PackedIrProg) :
    Nat → Nat → Array UInt32 → Array UInt32 → Bool → Bool → Bool →
    Array UInt32 × Array UInt32 × Bool × Bool × Bool
  | 0, _, starts, ends, hInt, hSys, hCReg => (starts, ends, hInt, hSys, hCReg)
  | rem + 1, pc, starts, ends, hInt, hSys, hCReg =>
    let tag := slotTag p pc
    let indirect := tag == 17
    let hInt' := hInt || (tag == 15) || indirect
    let hSys' := hSys || (tag == 16)
    let hCReg' := hCReg || indirect
    if p.isLeader pc then
      let ends1 :=
        if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32
        else ends
      let starts' := starts.push pc.toUInt32
      let ends' := ends1.push p.numSlots.toUInt32
      partitionBlocksAndFlagsLoop p rem (pc + 1) starts' ends' hInt' hSys' hCReg'
    else
      partitionBlocksAndFlagsLoop p rem (pc + 1) starts ends hInt' hSys' hCReg'

/-- **1-Pass No-Liveness `MachPlan` CFG Builder (`buildBlockBoundsCfg`):**
    Computes exact `(numBlocks, blockStart, blockEnd)` and exact call classification flags
    `(hasInternalCalls, hasSyscalls, hasCallReg)` in one linear pass over `p`, skipping the
    entire `pcToBlock`, successor scan, RPO DFS, and backward liveness fixpoint. -/
def buildBlockBoundsCfg (p : PackedIrProg) : CfgSummary :=
  let (starts, ends, hInt, hSys, hCReg) :=
    partitionBlocksAndFlagsLoop p p.numSlots 0 #[] #[] false false false
  { numBlocks        := starts.size
    blockStart       := starts
    blockEnd         := ends
    pcToBlock        := ByteArray.empty
    rpoOrder         := #[]
    predCount        := ByteArray.empty
    singlePred       := ByteArray.empty
    liveIn           := ByteArray.empty
    liveOut          := ByteArray.empty
    hasInternalCalls := hInt
    hasSyscalls      := hSys
    hasCallReg       := hCReg }

/-- The three flags of `partitionBlocksAndFlagsLoop` alone. It stops when it has seen all, which is soon in most programs. -/
def callFlagsLoop (p : PackedIrProg) : Nat → Nat → Bool → Bool → Bool → Bool × Bool × Bool
  | 0, _, hInt, hSys, hCReg => (hInt, hSys, hCReg)
  | rem + 1, pc, hInt, hSys, hCReg =>
    if hInt && hSys && hCReg then (hInt, hSys, hCReg) else
    let tag := slotTag p pc
    let indirect := tag == 17
    callFlagsLoop p rem (pc + 1) (hInt || (tag == 15) || indirect) (hSys || (tag == 16)) (hCReg || indirect)

/-- A summary with the flags and no blocks, for a planner that cuts the blocks itself. -/
def buildCallFlagsCfg (p : PackedIrProg) : CfgSummary :=
  let (hInt, hSys, hCReg) := callFlagsLoop p p.numSlots 0 false false false
  { numBlocks := 0, blockStart := #[], blockEnd := #[], pcToBlock := ByteArray.empty, rpoOrder := #[], predCount := ByteArray.empty,
    singlePred := ByteArray.empty, liveIn := ByteArray.empty, liveOut := ByteArray.empty,
    hasInternalCalls := hInt, hasSyscalls := hSys, hasCallReg := hCReg }

private theorem byte0_read (b : ByteArray) (off : Nat) : IrOpView.byte0 (readU64LE b off) = b.get! off := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have e : (IrOpView.byte0 (readU64LE b off)).toBitVec = (readU64LE b off).toBitVec.setWidth 8 := rfl
  rw [e, BitVec.getLsbD_setWidth]
  unfold readU64LE
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_shl32_getLsbD _ k (by omega), u32_toUInt64_getLsbD, readU32LE_getLsbD b off k (by omega)]
  simp [hk, show ¬ 32 ≤ k by omega, show k < 32 by omega]

/-- `callFlagsLoop` over the bare slab, a byte a slot. Three tags of thirty say something, and only behind one of them can all be known. -/
private def callFlagsU (slots : ByteArray) (n pc : UInt32) (hsz : slots.size = 16 * n.toNat) (hn : n.toNat < 2 ^ 27) (hInt hSys hCReg : Bool) : Bool × Bool × Bool :=
  if h : pc < n then
    let tag := slots.uget (pc <<< 4 + 0).toUSize (SlabCursor.slot_byte_lt h hn hsz (by decide))
    if tag - 15 ≥ 3 then callFlagsU slots n (pc + 1) hsz hn hInt hSys hCReg
    else
      let hInt := hInt || tag != 16
      let hSys := hSys || tag == 16
      let hCReg := hCReg || tag == 17
      if hInt && hSys && hCReg then (true, true, true) else callFlagsU slots n (pc + 1) hsz hn hInt hSys hCReg
  else (hInt, hSys, hCReg)
termination_by n.toNat - pc.toNat
decreasing_by all_goals exact SlabCursor.next_lt h

private theorem callFlagsLoop_all (p : PackedIrProg) : ∀ rem pc, callFlagsLoop p rem pc true true true = (true, true, true)
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem callFlagsU_eq (p : PackedIrProg) (n : UInt32) (hn : n.toNat < 2 ^ 27) (hsz : p.slots.size = 16 * n.toNat) :
    ∀ rem pc a b c, n.toNat - pc.toNat = rem → callFlagsU p.slots n pc hsz hn a b c = callFlagsLoop p rem pc.toNat a b c
  | 0, pc, a, b, c, hrem => by
    rw [callFlagsU, dite_eq_right (fun h => by have := UInt32.lt_iff_toNat_lt.mp h; omega)]; rfl
  | rem + 1, pc, a, b, c, hrem => by
    have hlt : pc < n := UInt32.lt_iff_toNat_lt.mpr (by omega)
    have hpc1 : (pc + 1).toNat = pc.toNat + 1 := SlabCursor.u32_add_toNat (by show pc.toNat + 1 < 2 ^ 32; omega)
    have ih := fun a b c => callFlagsU_eq p n hn hsz rem (pc + 1) a b c (by omega)
    simp only [hpc1] at ih
    have hp := SlabCursor.u32_shl4_toNat (pc := pc) (by omega)
    have ht : slotTag p pc.toNat = p.slots.uget (pc <<< 4 + 0).toUSize (SlabCursor.slot_byte_lt hlt hn hsz (by decide)) := by
      rw [slotTag_eq, SlabCursor.uget_eq_get!, SlabCursor.u32_toUSize_toNat, UInt32.add_zero, hp]
      unfold slotTagFast
      rw [ite_eq_left (by omega : 16 * pc.toNat + 16 ≤ p.slots.size), byte0_read]
    rw [callFlagsU, dite_eq_left hlt]
    unfold callFlagsLoop
    rw [ht]
    generalize p.slots.uget (pc <<< 4 + 0).toUSize _ = t
    dsimp only
    have done : (a && b && c) = true → callFlagsLoop p rem (pc.toNat + 1) a b c = (a, b, c) := fun h => by
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact callFlagsLoop_all p _ _
    split
    · rename_i h3
      obtain ⟨h1, h2, h3⟩ := SlabCursor.u8_all (P := fun t => t - 15 ≥ 3 → (t == 15) = false ∧ (t == 16) = false ∧ (t == 17) = false)
        (by decide +kernel) t h3
      simp only [h1, h2, h3, Bool.or_false]
      rw [ih]
      split
      · rename_i h; exact done h
      · rfl
    · rename_i h3
      have := SlabCursor.u8_all (P := fun t => ¬ t - 15 ≥ 3 → t = 15 ∨ t = 16 ∨ t = 17) (by decide +kernel) t h3
      have all := callFlagsLoop_all p rem (pc.toNat + 1)
      rcases this with rfl | rfl | rfl <;> cases a <;> cases b <;> cases c <;> simp [ih, all]

private def buildCallFlagsCfgFast (p : PackedIrProg) : CfgSummary :=
  let (hInt, hSys, hCReg) :=
    if h : p.numSlots.toUInt32.toNat < 2 ^ 27 ∧ p.numSlots < 2 ^ 27 ∧ p.slots.size = 16 * p.numSlots.toUInt32.toNat then
      callFlagsU p.slots p.numSlots.toUInt32 0 h.2.2 h.1 false false false
    else callFlagsLoop p p.numSlots 0 false false false
  { numBlocks := 0, blockStart := #[], blockEnd := #[], pcToBlock := ByteArray.empty, rpoOrder := #[], predCount := ByteArray.empty,
    singlePred := ByteArray.empty, liveIn := ByteArray.empty, liveOut := ByteArray.empty,
    hasInternalCalls := hInt, hasSyscalls := hSys, hasCallReg := hCReg }

@[csimp] private theorem buildCallFlagsCfg_eq_fast : @buildCallFlagsCfg = @buildCallFlagsCfgFast := by
  funext p
  have h : (if h : p.numSlots.toUInt32.toNat < 2 ^ 27 ∧ p.numSlots < 2 ^ 27 ∧ p.slots.size = 16 * p.numSlots.toUInt32.toNat then
      callFlagsU p.slots p.numSlots.toUInt32 0 h.2.2 h.1 false false false
      else callFlagsLoop p p.numSlots 0 false false false) = callFlagsLoop p p.numSlots 0 false false false := by
    split
    · rename_i hg
      exact callFlagsU_eq p _ hg.1 hg.2.2 p.numSlots 0 _ _ _ (by rw [SlabCursor.toUInt32_toNat hg.2.1]; rfl)
    · rfl
  unfold buildCallFlagsCfg buildCallFlagsCfgFast
  rw [h]

#trjitt_verify_axioms buildCallFlagsCfg_eq_fast

private theorem flags_true (p : PackedIrProg) : ∀ rem pc starts ends,
    (partitionBlocksAndFlagsLoop p rem pc starts ends true true true).2.2 = (true, true, true)
  | 0, _, _, _ => rfl
  | rem + 1, pc, starts, ends => by
    unfold partitionBlocksAndFlagsLoop
    simp only [Bool.true_or]
    split <;> exact flags_true p rem _ _ _

private theorem callFlagsLoop_eq (p : PackedIrProg) : ∀ rem pc starts ends hInt hSys hCReg,
    (partitionBlocksAndFlagsLoop p rem pc starts ends hInt hSys hCReg).2.2 = callFlagsLoop p rem pc hInt hSys hCReg
  | 0, _, _, _, _, _, _ => rfl
  | rem + 1, pc, starts, ends, hInt, hSys, hCReg => by
    unfold callFlagsLoop
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact flags_true p _ _ _ _
    · unfold partitionBlocksAndFlagsLoop
      dsimp only
      split <;> exact callFlagsLoop_eq p rem _ _ _ _ _ _

theorem buildCallFlagsCfg_flags (p : PackedIrProg) :
    (buildCallFlagsCfg p).hasInternalCalls = (buildBlockBoundsCfg p).hasInternalCalls ∧
    (buildCallFlagsCfg p).hasSyscalls = (buildBlockBoundsCfg p).hasSyscalls ∧
    (buildCallFlagsCfg p).hasCallReg = (buildBlockBoundsCfg p).hasCallReg := by
  have h := callFlagsLoop_eq p p.numSlots 0 #[] #[] false false false
  unfold buildCallFlagsCfg buildBlockBoundsCfg
  dsimp only
  rw [← h]
  exact ⟨rfl, rfl, rfl⟩

#trjitt_verify_axioms buildCallFlagsCfg_flags

private theorem partitionBlocksAndFlagsLoop_bounds_eq (p : PackedIrProg) :
    ∀ rem pc starts ends p2b hInt hSys hCReg,
      let r1 := partitionBlocksAndFlagsLoop p rem pc starts ends hInt hSys hCReg
      let r2 := partitionBlocksLoop p rem pc starts ends p2b
      r1.1 = r2.1 ∧ r1.2.1 = r2.2.1
  | 0, _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | rem + 1, pc, starts, ends, p2b, hInt, hSys, hCReg => by
    unfold partitionBlocksAndFlagsLoop partitionBlocksLoop
    dsimp only
    by_cases hl : p.isLeader pc = true
    · simp only [hl, ↓reduceIte]
      exact partitionBlocksAndFlagsLoop_bounds_eq p rem (pc + 1) _ _ _ _ _ _
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      exact partitionBlocksAndFlagsLoop_bounds_eq p rem (pc + 1) starts ends _ _ _ _

/-- `buildBlockBoundsCfg` produces the EXACT same `blockStart` array as `buildCfgSummary`. -/
theorem buildBlockBoundsCfg_blockStart_eq (p : PackedIrProg) :
    (buildBlockBoundsCfg p).blockStart = (buildCfgSummary p).blockStart :=
  (partitionBlocksAndFlagsLoop_bounds_eq p p.numSlots 0 #[] #[] (zeroByteArray (4 * p.numSlots))
    false false false).1

/-- `buildBlockBoundsCfg` produces the EXACT same `blockEnd` array as `buildCfgSummary`. -/
theorem buildBlockBoundsCfg_blockEnd_eq (p : PackedIrProg) :
    (buildBlockBoundsCfg p).blockEnd = (buildCfgSummary p).blockEnd :=
  (partitionBlocksAndFlagsLoop_bounds_eq p p.numSlots 0 #[] #[] (zeroByteArray (4 * p.numSlots))
    false false false).2

/-- `buildBlockBoundsCfg` produces the EXACT same `numBlocks` count as `buildCfgSummary`. -/
theorem buildBlockBoundsCfg_numBlocks_eq (p : PackedIrProg) :
    (buildBlockBoundsCfg p).numBlocks = (buildCfgSummary p).numBlocks :=
  congrArg Array.size (buildBlockBoundsCfg_blockStart_eq p)

/-- Structural block-bounds well-formedness for `buildBlockBoundsCfg`. -/
theorem buildBlockBoundsCfg_blocks_wf (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 32) :
    let cfg := buildBlockBoundsCfg p
    cfg.blockStart.size = cfg.numBlocks ∧
    cfg.blockEnd.size = cfg.numBlocks ∧
    ∀ i, i < cfg.numBlocks →
      cfg.blockStart[i]!.toNat < cfg.blockEnd[i]!.toNat ∧
      cfg.blockEnd[i]!.toNat ≤ p.numSlots ∧
      p.isLeader cfg.blockStart[i]!.toNat = true := by
  have hfull := buildCfgSummary_blocks_wf p hsmall
  dsimp only at hfull ⊢
  rw [buildBlockBoundsCfg_blockStart_eq, buildBlockBoundsCfg_blockEnd_eq,
      buildBlockBoundsCfg_numBlocks_eq]
  exact ⟨hfull.1, hfull.2.1, hfull.2.2.2⟩

/-- Pairwise basic-block disjointness for `buildBlockBoundsCfg`. -/
theorem buildBlockBoundsCfg_blocks_disjoint (p : PackedIrProg) (hsmall : p.numSlots < 2 ^ 32) :
    let cfg := buildBlockBoundsCfg p
    ∀ b1 b2, b1 < cfg.numBlocks → b2 < cfg.numBlocks → b1 ≠ b2 →
      cfg.blockEnd[b1]!.toNat ≤ cfg.blockStart[b2]!.toNat ∨
      cfg.blockEnd[b2]!.toNat ≤ cfg.blockStart[b1]!.toNat := by
  have hfull := buildCfgSummary_blocks_disjoint p hsmall
  dsimp only at hfull ⊢
  rw [buildBlockBoundsCfg_blockStart_eq, buildBlockBoundsCfg_blockEnd_eq,
      buildBlockBoundsCfg_numBlocks_eq]
  exact hfull

private theorem slotTag_callImm_iff (p : PackedIrProg) (pc : Nat) :
    (IrOpView.byte0 (p.getSlotRaw pc).1 == 15) = true ↔ ∃ tgt, p.getSlot pc = .callImm tgt := by
  unfold PackedIrProg.getSlot IrOpView.decodeSlot
  cases hraw : p.getSlotRaw pc with
  | mk lo hi =>
    dsimp only
    constructor
    · intro h
      have heq : IrOpView.byte0 lo = 15 := beq_iff_eq.mp h
      rw [heq]; exact ⟨_, rfl⟩
    · rintro ⟨tgt, heq⟩
      generalize hw : IrOpView.byte0 lo = b at heq ⊢
      by_cases h15 : b = 15
      · exact beq_iff_eq.mpr h15
      · exfalso
        split at heq
        all_goals try exact h15 rfl
        all_goals cases heq

private theorem slotTag_callSyscall_iff (p : PackedIrProg) (pc : Nat) :
    (IrOpView.byte0 (p.getSlotRaw pc).1 == 16) = true ↔ ∃ h, p.getSlot pc = .callSyscall h := by
  unfold PackedIrProg.getSlot IrOpView.decodeSlot
  cases hraw : p.getSlotRaw pc with
  | mk lo hi =>
    dsimp only
    constructor
    · intro h
      have heq : IrOpView.byte0 lo = 16 := beq_iff_eq.mp h
      rw [heq]; exact ⟨_, rfl⟩
    · rintro ⟨hash, heq⟩
      generalize hw : IrOpView.byte0 lo = b at heq ⊢
      by_cases h16 : b = 16
      · exact beq_iff_eq.mpr h16
      · exfalso
        split at heq
        all_goals try exact h16 rfl
        all_goals cases heq

private theorem slotTag_callReg_iff (p : PackedIrProg) (pc : Nat) :
    (IrOpView.byte0 (p.getSlotRaw pc).1 == 17) = true ↔ ∃ r, p.getSlot pc = .callReg r := by
  unfold PackedIrProg.getSlot IrOpView.decodeSlot
  cases hraw : p.getSlotRaw pc with
  | mk lo hi =>
    dsimp only
    constructor
    · intro h
      have heq : IrOpView.byte0 lo = 17 := beq_iff_eq.mp h
      rw [heq]; exact ⟨_, rfl⟩
    · rintro ⟨r, heq⟩
      generalize hw : IrOpView.byte0 lo = b at heq ⊢
      by_cases h17 : b = 17
      · exact beq_iff_eq.mpr h17
      · exfalso
        split at heq
        all_goals try exact h17 rfl
        all_goals cases heq

private theorem partitionBlocksAndFlagsLoop_flags_iff (p : PackedIrProg) :
    ∀ rem pc starts ends hInt hSys hCReg,
      let r := partitionBlocksAndFlagsLoop p rem pc starts ends hInt hSys hCReg
      (r.2.2.1 = true ↔ hInt = true ∨ ∃ q, pc ≤ q ∧ q < pc + rem ∧
        ((∃ tgt, p.getSlot q = .callImm tgt) ∨ (∃ reg, p.getSlot q = .callReg reg))) ∧
      (r.2.2.2.1 = true ↔ hSys = true ∨ ∃ q, pc ≤ q ∧ q < pc + rem ∧
        ∃ hash, p.getSlot q = .callSyscall hash) ∧
      (r.2.2.2.2 = true ↔ hCReg = true ∨ ∃ q, pc ≤ q ∧ q < pc + rem ∧
        ∃ reg, p.getSlot q = .callReg reg)
  | 0, pc, _, _, hInt, hSys, hCReg => by
    simp only [partitionBlocksAndFlagsLoop]
    refine ⟨⟨fun h => Or.inl h, fun h => h.elim id fun ⟨_, h1, h2, _⟩ => by omega⟩,
            ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨_, h1, h2, _⟩ => by omega⟩,
            ⟨fun h => Or.inl h, fun h => h.elim id fun ⟨_, h1, h2, _⟩ => by omega⟩⟩
  | rem + 1, pc, starts, ends, hInt, hSys, hCReg => by
    unfold partitionBlocksAndFlagsLoop
    dsimp only
    have combine :
        ∀ (R1 R2 R3 : Prop),
        (R1 ↔ (hInt || (IrOpView.byte0 (p.getSlotRaw pc).1 == 15) || (IrOpView.byte0 (p.getSlotRaw pc).1 == 17)) = true ∨
              ∃ q, pc + 1 ≤ q ∧ q < pc + 1 + rem ∧ ((∃ tgt, p.getSlot q = .callImm tgt) ∨ (∃ reg, p.getSlot q = .callReg reg))) →
        (R2 ↔ (hSys || (IrOpView.byte0 (p.getSlotRaw pc).1 == 16)) = true ∨
              ∃ q, pc + 1 ≤ q ∧ q < pc + 1 + rem ∧ ∃ hash, p.getSlot q = .callSyscall hash) →
        (R3 ↔ (hCReg || (IrOpView.byte0 (p.getSlotRaw pc).1 == 17)) = true ∨
              ∃ q, pc + 1 ≤ q ∧ q < pc + 1 + rem ∧ ∃ reg, p.getSlot q = .callReg reg) →
        (R1 ↔ hInt = true ∨ ∃ q, pc ≤ q ∧ q < pc + (rem + 1) ∧ ((∃ tgt, p.getSlot q = .callImm tgt) ∨ (∃ reg, p.getSlot q = .callReg reg))) ∧
        (R2 ↔ hSys = true ∨ ∃ q, pc ≤ q ∧ q < pc + (rem + 1) ∧ ∃ hash, p.getSlot q = .callSyscall hash) ∧
        (R3 ↔ hCReg = true ∨ ∃ q, pc ≤ q ∧ q < pc + (rem + 1) ∧ ∃ reg, p.getSlot q = .callReg reg) := by
      intro R1 R2 R3 hR1 hR2 hR3
      refine ⟨?_, ?_, ?_⟩
      · rw [hR1]; simp only [Bool.or_eq_true, slotTag_callImm_iff, slotTag_callReg_iff]
        constructor
        · rintro (((hi | h15) | h17) | ⟨q, h1, h2, hq⟩)
          · exact Or.inl hi
          · exact Or.inr ⟨pc, Nat.le_refl _, by omega, Or.inl h15⟩
          · exact Or.inr ⟨pc, Nat.le_refl _, by omega, Or.inr h17⟩
          · exact Or.inr ⟨q, by omega, by omega, hq⟩
        · rintro (hi | ⟨q, h1, h2, hq⟩)
          · exact Or.inl (Or.inl (Or.inl hi))
          · by_cases heq : q = pc
            · subst heq; rcases hq with h15 | h17
              · exact Or.inl (Or.inl (Or.inr h15))
              · exact Or.inl (Or.inr h17)
            · exact Or.inr ⟨q, by omega, by omega, hq⟩
      · rw [hR2]; simp only [Bool.or_eq_true, slotTag_callSyscall_iff]
        constructor
        · rintro ((hs | h16) | ⟨q, h1, h2, hq⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨pc, Nat.le_refl _, by omega, h16⟩
          · exact Or.inr ⟨q, by omega, by omega, hq⟩
        · rintro (hs | ⟨q, h1, h2, hq⟩)
          · exact Or.inl (Or.inl hs)
          · by_cases heq : q = pc
            · subst heq; exact Or.inl (Or.inr hq)
            · exact Or.inr ⟨q, by omega, by omega, hq⟩
      · rw [hR3]; simp only [Bool.or_eq_true, slotTag_callReg_iff]
        constructor
        · rintro ((hc | h17) | ⟨q, h1, h2, hq⟩)
          · exact Or.inl hc
          · exact Or.inr ⟨pc, Nat.le_refl _, by omega, h17⟩
          · exact Or.inr ⟨q, by omega, by omega, hq⟩
        · rintro (hc | ⟨q, h1, h2, hq⟩)
          · exact Or.inl (Or.inl hc)
          · by_cases heq : q = pc
            · subst heq; exact Or.inl (Or.inr hq)
            · exact Or.inr ⟨q, by omega, by omega, hq⟩
    by_cases hl : p.isLeader pc = true
    · simp only [hl, ↓reduceIte]
      have ih := partitionBlocksAndFlagsLoop_flags_iff p rem (pc + 1)
        (starts.push pc.toUInt32)
        ((if starts.size > 0 then ends.set! (starts.size - 1) pc.toUInt32 else ends).push p.numSlots.toUInt32)
        (hInt || (IrOpView.byte0 (p.getSlotRaw pc).1 == 15) || (IrOpView.byte0 (p.getSlotRaw pc).1 == 17))
        (hSys || (IrOpView.byte0 (p.getSlotRaw pc).1 == 16))
        (hCReg || (IrOpView.byte0 (p.getSlotRaw pc).1 == 17))
      exact combine _ _ _ ih.1 ih.2.1 ih.2.2
    · simp only [hl, Bool.false_eq_true, ↓reduceIte]
      have ih := partitionBlocksAndFlagsLoop_flags_iff p rem (pc + 1) starts ends
        (hInt || (IrOpView.byte0 (p.getSlotRaw pc).1 == 15) || (IrOpView.byte0 (p.getSlotRaw pc).1 == 17))
        (hSys || (IrOpView.byte0 (p.getSlotRaw pc).1 == 16))
        (hCReg || (IrOpView.byte0 (p.getSlotRaw pc).1 == 17))
      exact combine _ _ _ ih.1 ih.2.1 ih.2.2

/-- Exact completeness and soundness of `buildBlockBoundsCfg`'s call classification flags:
    `.callSyscall` NEVER poisons `hasInternalCalls`! -/
theorem buildBlockBoundsCfg_callFlags_iff (p : PackedIrProg) :
    ((buildBlockBoundsCfg p).hasInternalCalls = true ↔
      ∃ pc < p.numSlots, (∃ tgt, p.getSlot pc = .callImm tgt) ∨ (∃ reg, p.getSlot pc = .callReg reg)) ∧
    ((buildBlockBoundsCfg p).hasSyscalls = true ↔
      ∃ pc < p.numSlots, ∃ hash, p.getSlot pc = .callSyscall hash) ∧
    ((buildBlockBoundsCfg p).hasCallReg = true ↔
      ∃ pc < p.numSlots, ∃ reg, p.getSlot pc = .callReg reg) := by
  have h := partitionBlocksAndFlagsLoop_flags_iff p p.numSlots 0 #[] #[] false false false
  dsimp only [buildBlockBoundsCfg]
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]; simp
  · rw [h.2.1]; simp
  · rw [h.2.2]; simp

/-- **Universal Structural Coherence for No-Liveness `MachPlan` (`buildMachPlan_blockBounds_wf`):**
    Building `MachPlan` with `buildBlockBoundsCfg` satisfies `MachPlanWf` directly via
    `MachPlan.buildMachPlan_wf`, skipping the entire backward liveness fixpoint! -/
theorem buildMachPlan_blockBounds_wf (p : PackedIrProg)
    (hwf : PackedIrWf p) (hsize : p.numSlots < 2 ^ 32) :
    MachPlanWf p (buildMachPlan p (buildBlockBoundsCfg p)) :=
  buildMachPlan_wf p (buildBlockBoundsCfg p) hwf hsize

#trjitt_verify_axioms byteArray_ext_slots16
#trjitt_verify_axioms bitSet_ext
#trjitt_verify_axioms verifyAndLiftPacked_eq_verifyRawToPackedExact
#trjitt_verify_axioms verifyRawToPackedExact_wf
#trjitt_verify_axioms verifyRawToPackedExact_eq_sbpf
#trjitt_verify_axioms buildBlockBoundsCfg_blockStart_eq
#trjitt_verify_axioms buildBlockBoundsCfg_blockEnd_eq
#trjitt_verify_axioms buildBlockBoundsCfg_numBlocks_eq
#trjitt_verify_axioms buildBlockBoundsCfg_blocks_wf
#trjitt_verify_axioms buildBlockBoundsCfg_blocks_disjoint
#trjitt_verify_axioms buildBlockBoundsCfg_callFlags_iff
#trjitt_verify_axioms buildMachPlan_blockBounds_wf

end Trjitt.Ir.FastFrontend
