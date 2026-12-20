import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.PassBase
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

/-- Authoritative single-source frontend: verifies raw `.text` with `verifyProgramWithConfig`
    and lifts directly to `PackedIrProg` via `liftVerifiedProgramWithRaw`. -/
def verifyAndLiftPacked (ver : Version) (cfg : AgaveConfig) (code : ByteArray)
    (entryPc : Nat := 0) : Except VerifyError PackedIrProg :=
  (verifyProgramWithConfig ver code entryPc cfg).map (fun prog => liftVerifiedProgramWithRaw prog code)

@[inline] private def rawSlotEmptyExact (slots : ByteArray) (tgt : Nat) : Bool :=
  let b := 16 * tgt
  if b + 16 ≤ slots.size then IrOpView.byte0 (readU64LE slots b) == 0 else true

@[inline] private def rawCheckTgtExact (numSlots : Nat) (slots : ByteArray)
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
    if permissive && (tgt ≥ numSlots || rawSlotEmptyExact slots tgt) then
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
@[inline] private def markControl (numSlots : Nat) (slots : ByteArray) (permissive : Bool)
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
      if permissive && (tgt ≥ numSlots || rawSlotEmptyExact slots tgt) then .ok (markNext bs)
      else branch tgt
    | 16 | 17 | 18 => .ok (markNext bs)
    | _ => .ok bs
  else .ok bs

@[csimp] private theorem markControl_eq : verifyRawMarkLeadersStepExact = markControl := by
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

-- Native compilation only. The decoder is also used by interpreted commands.
attribute [csimp] readRawWord_eq_fast decodeSlotsFast_eq

/-- Read the first word before decoding so the inlined decoder and raw
    register check share one bounds check and one machine load. -/
private def decodeInto (ver : Version) (text : ByteArray) (n pc : Nat)
    (slots : ByteArray) (perm : Bool) : Except VerifyError ByteArray :=
  if h : pc < n then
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
            decodeInto ver text n (pc + insn.slots)
              (writeU64LE (writeU64LE slots base lo) (base + 8) hi) perm
  else .ok slots
termination_by n - pc

@[csimp] private theorem decodeInto_eq : @verifyRawDecodeLoop = @decodeInto := by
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

#trjitt_verify_axioms decodeInto_eq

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

private theorem ofInsn_tag_ne_zero (insn : Insn) :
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
      rw [htgtU32, pass1Match_rawSlotEmpty hm tgt, hchk tgt]
      by_cases hp : (perm && (tgt ≥ numSlots || insns[tgt]!.isNone)) = true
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
