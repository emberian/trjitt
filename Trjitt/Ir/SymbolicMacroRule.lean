import Trjitt.AxiomGate
import Trjitt.Sbpf
import Trjitt.SbpfSem
import Trjitt.Ir.FrameOps
import Trjitt.Ir.PackedIr
import Trjitt.Ir.PackedCodec
import Trjitt.Ir.PackedSem
import Trjitt.Ir.CfgSummary
import Trjitt.Ir.PassBase
import Trjitt.Ir.MacroLiveness
import Trjitt.Ir.FastLiveness
import Trjitt.Backend.BitVecBridges

/-!
# Certified Symbolic Macro & Branch Fusion Combinators (`Trjitt.Ir.SymbolicMacroRule`)

Provides a compositional, zero-boilerplate McBride–McKinna certified view architecture for
multi-slot IR macro and branch fusion passes (`0 sorry`, `0` custom `axiom`, `0 bv_decide`,
`0 native_decide`, `0 Lean.ofReduceBool`, `0` runtime validators, `0` boxed `Array (Option ...)`):

1. **Certified View Combinators (`guardP`, `orElseCert`, `CertifiedSpanRule`):**
   - `guardP (p : Prop) [Decidable p] : Option (PLift p)` carries decidable match conditions
     directly into the proof context without boolean re-inversion.
   - `CertifiedSpanRule p1 fl exitMask live pc` bundles `(op2, span, clrInteriorLeaders)` with
     erased `Prop` proofs of well-formedness, bounds, leader-clearing safety, and local
     `PackedStepSim` refinement — 100% erased at runtime by Lean 4.
2. **Zero-Allocation Dominating Window Spec (`winSpecAt`):**
   - Tracks intra-block dominating `.checkedWindow` expectations in `O(1)` register state with
     automatic chain-preservation lemmas (`winSpecAt_straight_afterWrite`, `winSpecAt_diamond`).
3. **Generic Greedy Non-Overlapping Rewriter (`applyCertifiedScanner_sound`):**
   - Proves ONCE that any certified scanner applied greedily left-to-right (overlaying `r.op2` at
     `pc` while preserving interior tail slots `pc + 1 .. pc + r.span - 1` intact) yields a
     `VerifiedPackedPass packedSemantics.runFuel`.
4. **Universal Symbolic Execution Engine & Master Span Combinators:**
   - `SymExec` + `symExec_lockstep` discharges ALL backward liveness chaining, register agreement,
     `cost`/`oocPc` congruence, and `PureTrace` OOC/fuel-truncation lifting ONCE.
   - Exports `mkCertPureMacro1`, `mkCertPureChain`, `mkCertPureDiamond`, `mkCertPure2Out`, `mkCertFusedCmpBranch`,
     `mkCertWinLoadPair64`, `mkCertWinStorePair64`, and `mkCertPubkeyEqBranch`.
-/

namespace Trjitt.Ir

open Trjitt.Sbpf
open Trjitt.Backend
open Trjitt.Backend.BitVecBridges

/-! ## 1. McBride–McKinna Certified View Combinators & `BitSet` / Leader Helpers -/

/-- Certified decidable guard: checks `p` at runtime and exposes `h : p` as an erased `PLift`. -/
@[inline] def guardP (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

/-- Lazy prioritized choice over certified matchers (`0` proof glue needed to compose matchers!). -/
@[inline] def orElseCert {α : Type} (a : Option α) (b : Unit → Option α) : Option α :=
  match a with
  | some v => some v
  | none   => b ()

/-- Check whether register `r` is dead at slot `q` in `live`. -/
@[inline] def isRegDeadAt (live : ByteArray) (n q : Nat) (r : Reg) : Bool :=
  (getSlotLive live n q &&& regBit r) == 0

/-- Check that no slot in `[pc + 1, pc + k]` has its leader bit set. -/
def noInteriorLeaders (p : PackedIrProg) (pc : Nat) : Nat → Bool
  | 0     => true
  | j + 1 => !p.isLeader (pc + j + 1) && noInteriorLeaders p pc j

private theorem smr_u8_shl_getLsbD (x s : UInt8) (hs : s.toNat < 8) (i : Nat) (hi : i < 8) :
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

private theorem smr_u8_shr_getLsbD (x s : UInt8) (hs : s.toNat < 8) (i : Nat) :
    (x >>> s).toBitVec.getLsbD i = x.toBitVec.getLsbD (s.toNat + i) := by
  have hmod : (s.toBitVec % 8#8).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 8 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt8.toBitVec_shiftRight]
  change (x.toBitVec >>> (s.toBitVec % 8#8).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_ushiftRight]

/-- Tail-recursive fallback for `noInteriorLeadersFast` near the end of `.text` or for `k > 56`. -/
def noInteriorLeadersLoop (p : PackedIrProg) (pc : Nat) : Nat → Bool
  | 0     => true
  | j + 1 => if p.isLeader (pc + j + 1) then false else noInteriorLeadersLoop p pc j

private theorem noInteriorLeadersLoop_eq (p : PackedIrProg) (pc : Nat) :
    ∀ k, noInteriorLeadersLoop p pc k = noInteriorLeaders p pc k
  | 0     => rfl
  | j + 1 => by
    unfold noInteriorLeadersLoop noInteriorLeaders
    rw [noInteriorLeadersLoop_eq p pc j]
    cases p.isLeader (pc + j + 1) <;> rfl

/-- `O(1)` 64-bit word-mask fast path for `noInteriorLeaders` (`1` unaligned `UInt64` load +
    shift + mask whenever `[pc + 1, pc + k]` fits in an in-bounds 8-byte `BitSet` window,
    covering >99% of calls for all `k ≤ 15`). -/
@[inline] def noInteriorLeadersFast (p : PackedIrProg) (pc k : Nat) : Bool :=
  if k == 0 then true
  else
    let lo := pc + 1
    let byteIdx := lo / 8
    let bitOff := lo % 8
    if bitOff + k ≤ 64 && byteIdx + 8 ≤ p.leaders.bytes.size then
      let w := FastByteSlab.baReadU64LE p.leaders.bytes byteIdx
      let mask : UInt64 := 0xFFFFFFFFFFFFFFFF >>> (64 - k).toUInt64
      ((w >>> bitOff.toUInt64) &&& mask) == 0
    else
      noInteriorLeadersLoop p pc k

section NoInteriorLeadersProof

private theorem smr_u8_testBit_iff (x : UInt8) (k : Nat) (hk : k < 8) :
    (((x >>> k.toUInt8) &&& (1 : UInt8)) == 1) = x.toBitVec.getLsbD k := by
  have hkn : k.toUInt8.toNat = k := by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k < 256 by omega)]
  have h1bit : ∀ j : Fin 8, (1 : UInt8).toBitVec.getLsbD j.val = decide (j.val = 0) := by decide
  have hiff : (((x >>> k.toUInt8) &&& (1 : UInt8)) == 1) = true ↔ x.toBitVec.getLsbD k = true := by
    constructor
    · intro h
      have heq := beq_iff_eq.mp h
      have h0 := congrArg (fun u : UInt8 => u.toBitVec.getLsbD 0) heq
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, smr_u8_shr_getLsbD _ k.toUInt8 (by omega) 0,
          hkn, Nat.add_zero, h1bit ⟨0, by omega⟩] at h0
      simpa using h0
    · intro h
      apply beq_iff_eq.mpr
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [UInt8.toBitVec_and, BitVec.getLsbD_and, smr_u8_shr_getLsbD _ k.toUInt8 (by omega) j,
          hkn, h1bit ⟨j, hj⟩]
      by_cases hj0 : j = 0
      · subst hj0; simpa using h
      · simp [hj0]
  cases hb : x.toBitVec.getLsbD k with
  | true => exact hiff.mpr hb
  | false =>
    cases h2 : (((x >>> k.toUInt8) &&& (1 : UInt8)) == 1) with
    | false => rfl
    | true => rw [hiff] at h2; rw [hb] at h2; cases h2

private theorem smr_u8_toUInt32_getLsbD (x : UInt8) (i : Nat) :
    x.toUInt32.toBitVec.getLsbD i = (decide (i < 8) && x.toBitVec.getLsbD i) := by
  have h : x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 256 := x.toBitVec.isLt
    change x.toUInt32.toNat = x.toNat % 2 ^ 32
    rw [UInt8.toNat_toUInt32]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hi : i < 8
  · simp [hi, show i < 32 by omega]
  · simp [hi, BitVec.getLsbD_of_ge x.toBitVec i (by omega)]

private theorem smr_u32_shl_getLsbD (x s : UInt32) (hs : s.toNat < 32) (i : Nat) (hi : i < 32) :
    (x <<< s).toBitVec.getLsbD i = (decide (s.toNat ≤ i) && x.toBitVec.getLsbD (i - s.toNat)) := by
  have hm : (s.toBitVec % 32#32).toNat = s.toNat := by
    rw [BitVec.toNat_umod]; change s.toNat % 32 = s.toNat; exact Nat.mod_eq_of_lt hs
  rw [UInt32.toBitVec_shiftLeft]
  change (x.toBitVec <<< (s.toBitVec % 32#32).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < s.toNat
  · simp [hi, hlt, show ¬ (s.toNat ≤ i) by omega]
  · simp [hi, hlt, show s.toNat ≤ i by omega]

private theorem smr_u32_toUInt64_getLsbD (x : UInt32) (i : Nat) :
    x.toUInt64.toBitVec.getLsbD i = (decide (i < 32) && x.toBitVec.getLsbD i) := by
  have h : x.toUInt64.toBitVec = x.toBitVec.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    change x.toUInt64.toNat = x.toNat % 2 ^ 64
    rw [UInt32.toNat_toUInt64]; exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, BitVec.getLsbD_setWidth]
  by_cases hi : i < 32
  · simp [hi, show i < 64 by omega]
  · simp [hi, BitVec.getLsbD_of_ge x.toBitVec i (by omega)]

private theorem smr_u64_shl32_getLsbD (x : UInt64) (i : Nat) (hi : i < 64) :
    (x <<< 32).toBitVec.getLsbD i = (decide (32 ≤ i) && x.toBitVec.getLsbD (i - 32)) := by
  have hm : ((32 : UInt64).toBitVec % 64#64).toNat = 32 := by decide
  rw [UInt64.toBitVec_shiftLeft]
  change (x.toBitVec <<< ((32 : UInt64).toBitVec % 64#64).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_shiftLeft]
  by_cases hlt : i < 32
  · simp [hi, hlt, show ¬ (32 ≤ i) by omega]
  · simp [hi, hlt, show 32 ≤ i by omega]

private theorem smr_u64_shr_getLsbD (x : UInt64) (s : Nat) (hs : s < 64) (i : Nat) :
    (x >>> s.toUInt64).toBitVec.getLsbD i = x.toBitVec.getLsbD (s + i) := by
  have hsn : s.toUInt64.toNat = s := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega)]
  have hm : (s.toUInt64.toBitVec % 64#64).toNat = s := by
    rw [BitVec.toNat_umod]; change s.toUInt64.toNat % 64 = s; rw [hsn]; exact Nat.mod_eq_of_lt hs
  rw [UInt64.toBitVec_shiftRight]
  change (x.toBitVec >>> (s.toUInt64.toBitVec % 64#64).toNat).getLsbD i = _
  rw [hm, BitVec.getLsbD_ushiftRight]

private theorem smr_baReadU32LE_getLsbD (b : ByteArray) (off : Nat) (hsz : off + 4 ≤ b.size)
    (m : Nat) (hm : m < 32) :
    (FastByteSlab.baReadU32LE b off).toBitVec.getLsbD m =
      (b.get! (off + m / 8)).toBitVec.getLsbD (m % 8) := by
  unfold FastByteSlab.baReadU32LE
  simp only [hsz, ↓reduceIte, UInt32.toBitVec_or, BitVec.getLsbD_or]
  rw [smr_u32_shl_getLsbD _ 8 (by decide) m hm,
      smr_u32_shl_getLsbD _ 16 (by decide) m hm,
      smr_u32_shl_getLsbD _ 24 (by decide) m hm,
      smr_u8_toUInt32_getLsbD, smr_u8_toUInt32_getLsbD,
      smr_u8_toUInt32_getLsbD, smr_u8_toUInt32_getLsbD]
  have h8 : (8 : UInt32).toNat = 8 := rfl
  have h16 : (16 : UInt32).toNat = 16 := rfl
  have h24 : (24 : UInt32).toNat = 24 := rfl
  simp only [h8, h16, h24]
  by_cases c1 : m < 8
  · have hd : m / 8 = 0 := by omega
    have hr : m % 8 = m := by omega
    simp [c1, hd, hr, show ¬ (8 ≤ m) by omega, show ¬ (16 ≤ m) by omega, show ¬ (24 ≤ m) by omega]
  · by_cases c2 : m < 16
    · have hd : m / 8 = 1 := by omega
      have hr : m % 8 = m - 8 := by omega
      simp [c1, hd, hr, show 8 ≤ m by omega, show m - 8 < 8 by omega,
            show ¬ (16 ≤ m) by omega, show ¬ (24 ≤ m) by omega]
    · by_cases c3 : m < 24
      · have hd : m / 8 = 2 := by omega
        have hr : m % 8 = m - 16 := by omega
        simp [c1, hd, hr, show ¬ (m - 8 < 8) by omega, show 16 ≤ m by omega,
              show m - 16 < 8 by omega, show ¬ (24 ≤ m) by omega]
      · have hd : m / 8 = 3 := by omega
        have hr : m % 8 = m - 24 := by omega
        simp [c1, hd, hr, show ¬ (m - 8 < 8) by omega, show ¬ (m - 16 < 8) by omega,
              show 24 ≤ m by omega, show m - 24 < 8 by omega]

private theorem smr_baReadU64LE_getLsbD (b : ByteArray) (off : Nat) (hsz : off + 8 ≤ b.size)
    (m : Nat) (hm : m < 64) :
    (FastByteSlab.baReadU64LE b off).toBitVec.getLsbD m =
      (b.get! (off + m / 8)).toBitVec.getLsbD (m % 8) := by
  unfold FastByteSlab.baReadU64LE
  simp only [hsz, ↓reduceIte, UInt64.toBitVec_or, BitVec.getLsbD_or]
  rw [smr_u64_shl32_getLsbD _ m hm, smr_u32_toUInt64_getLsbD, smr_u32_toUInt64_getLsbD]
  by_cases hm32 : m < 32
  · simp only [hm32, decide_true, Bool.true_and, show ¬ (32 ≤ m) by omega,
               decide_false, Bool.false_and, Bool.or_false]
    exact smr_baReadU32LE_getLsbD b off (by omega) m hm32
  · have hsub : m - 32 < 32 := by omega
    simp only [hm32, decide_false, Bool.false_and, Bool.false_or,
               show 32 ≤ m by omega, decide_true, Bool.true_and, hsub]
    rw [smr_baReadU32LE_getLsbD b (off + 4) (by omega) (m - 32) hsub]
    have hdiv : off + 4 + (m - 32) / 8 = off + m / 8 := by omega
    have hmod : (m - 32) % 8 = m % 8 := by omega
    rw [hdiv, hmod]

private theorem smr_lowMask64_getLsbD (k : Nat) (hk0 : 0 < k) (hk64 : k ≤ 64)
    (i : Nat) (hi : i < 64) :
    ((0xFFFFFFFFFFFFFFFF : UInt64) >>> (64 - k).toUInt64).toBitVec.getLsbD i = decide (i < k) := by
  rw [smr_u64_shr_getLsbD _ (64 - k) (by omega) i]
  have hall : ∀ m : Fin 64, (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec.getLsbD m.val = true := by decide
  by_cases hlt : i < k
  · have hpos : (64 - k) + i < 64 := by omega
    rw [hall ⟨(64 - k) + i, hpos⟩]; simp [hlt]
  · rw [BitVec.getLsbD_of_ge _ ((64 - k) + i) (by omega)]; simp [hlt]

private theorem noInteriorLeaders_iff_all_false (p : PackedIrProg) (pc : Nat) :
    ∀ k, noInteriorLeaders p pc k = true ↔ ∀ j < k, p.isLeader (pc + j + 1) = false
  | 0 => ⟨fun _ _ hj => absurd hj (by omega), fun _ => rfl⟩
  | m + 1 => by
    unfold noInteriorLeaders
    rw [Bool.and_eq_true, Bool.not_eq_true', noInteriorLeaders_iff_all_false p pc m]
    constructor
    · rintro ⟨hm, hprev⟩ j hj
      by_cases heq : j = m
      · subst heq; exact hm
      · exact hprev j (by omega)
    · intro hall
      exact ⟨hall m (by omega), fun j hj => hall j (by omega)⟩

@[csimp] theorem noInteriorLeaders_eq_fast : @noInteriorLeaders = @noInteriorLeadersFast := by
  funext p pc k
  unfold noInteriorLeadersFast
  by_cases hk0 : (k == 0) = true
  · have hk : k = 0 := beq_iff_eq.mp hk0
    subst hk; rfl
  · simp only [hk0, Bool.false_eq_true, ↓reduceIte]
    have hkPos : 0 < k := by
      cases k with
      | zero => exact absurd rfl hk0
      | succ n => omega
    by_cases hwin : ((pc + 1) % 8 + k ≤ 64 && (pc + 1) / 8 + 8 ≤ p.leaders.bytes.size) = true
    · simp only [hwin, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
      obtain ⟨hfit, hsz⟩ := hwin
      have hk64 : k ≤ 64 := by omega
      have hbitOffLt : (pc + 1) % 8 < 64 := by omega
      let w := FastByteSlab.baReadU64LE p.leaders.bytes ((pc + 1) / 8)
      let mask : UInt64 := 0xFFFFFFFFFFFFFFFF >>> (64 - k).toUInt64
      have hleadEq : ∀ j < k, p.isLeader (pc + j + 1) = w.toBitVec.getLsbD ((pc + 1) % 8 + j) := by
        intro j hj
        dsimp only [w]
        rw [smr_baReadU64LE_getLsbD p.leaders.bytes ((pc + 1) / 8) hsz ((pc + 1) % 8 + j) (by omega)]
        unfold PackedIrProg.isLeader BitSet.test
        have hdiv : (pc + j + 1) / 8 = (pc + 1) / 8 + ((pc + 1) % 8 + j) / 8 := by omega
        have hmod : (pc + j + 1) % 8 = ((pc + 1) % 8 + j) % 8 := by omega
        have hinB : (pc + j + 1) / 8 < p.leaders.bytes.size := by omega
        simp only [hinB, ↓reduceIte]
        rw [smr_u8_testBit_iff _ ((pc + j + 1) % 8) (Nat.mod_lt _ (by omega)), hdiv, hmod]
      have hrhs : (((w >>> ((pc + 1) % 8).toUInt64) &&& mask) == 0) = true ↔
          ∀ j < k, p.isLeader (pc + j + 1) = false := by
        constructor
        · intro hz j hj
          rw [hleadEq j hj]
          have heq0 := beq_iff_eq.mp hz
          have hb := congrArg (fun u : UInt64 => u.toBitVec.getLsbD j) heq0
          rw [UInt64.toBitVec_and, BitVec.getLsbD_and,
              smr_u64_shr_getLsbD w ((pc + 1) % 8) hbitOffLt j,
              smr_lowMask64_getLsbD k hkPos hk64 j (by omega)] at hb
          simpa [hj] using hb
        · intro hall
          apply beq_iff_eq.mpr
          apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
          rw [UInt64.toBitVec_and, BitVec.getLsbD_and,
              smr_u64_shr_getLsbD w ((pc + 1) % 8) hbitOffLt j,
              smr_lowMask64_getLsbD k hkPos hk64 j hj]
          by_cases hjk : j < k
          · have hf := hall j hjk
            rw [hleadEq j hjk] at hf
            simp [hjk, hf]
          · simp [hjk]
      apply Bool.eq_iff_iff.mpr
      rw [noInteriorLeaders_iff_all_false, hrhs]
    · simp only [hwin, Bool.false_eq_true, ↓reduceIte]
      exact (noInteriorLeadersLoop_eq p pc k).symm

end NoInteriorLeadersProof

#trjitt_verify_axioms noInteriorLeaders_eq_fast

/-- Check interior incoming-edge safety for diamond/branching macros:
    every interior slot `pc + j` (`1 ≤ j < span`) must not be `entryPc` and must have
    `inDeg == 1` (or `== 2` at `allowDeg2Idx` when `allowDeg2Idx ≠ 0`). -/
def diamondInteriorSafe (p : PackedIrProg) (flow : ExactFlow) (pc span allowDeg2Idx : Nat) : Bool :=
  let rec go : Nat → Bool
    | 0 => true
    | rem + 1 =>
      let j := rem + 1
      let q := pc + j
      let maxDeg : UInt8 := if allowDeg2Idx != 0 && j == allowDeg2Idx then 2 else 1
      (q != p.entryPc) && (flow.inDegOf q == maxDeg) && go rem
  (!flow.hasCallReg || noInteriorLeaders p pc (span - 1)) && go (span - 1)

private theorem smr_u8_clear_other_bit (cur : UInt8) (k1 k2 : Nat)
    (hk1 : k1 < 8) (hk2 : k2 < 8) (hne : k1 ≠ k2) :
    (((cur &&& ~~~((1 : UInt8) <<< k1.toUInt8)) >>> k2.toUInt8) &&& (1 : UInt8)) =
      ((cur >>> k2.toUInt8) &&& (1 : UInt8)) := by
  have hk1n : k1.toUInt8.toNat = k1 := by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k1 < 256 by omega)]
  have hk2n : k2.toUInt8.toNat = k2 := by
    simp [Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show k2 < 256 by omega)]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [UInt8.toBitVec_and, UInt8.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_and,
      smr_u8_shr_getLsbD _ k2.toUInt8 (by omega) j, smr_u8_shr_getLsbD _ k2.toUInt8 (by omega) j, hk2n]
  have h1 : ∀ m : Fin 8, (1 : UInt8).toBitVec.getLsbD m.val = decide (m.val = 0) := by decide
  rw [h1 ⟨j, hj⟩]
  by_cases hj0 : j = 0
  · subst hj0
    rw [Nat.add_zero, UInt8.toBitVec_and, UInt8.toBitVec_not, BitVec.getLsbD_and,
        BitVec.getLsbD_not, smr_u8_shl_getLsbD _ k1.toUInt8 (by omega) k2 hk2, hk1n]
    by_cases hle : k1 ≤ k2
    · rw [h1 ⟨k2 - k1, by omega⟩]; simp [hle, hk2, show k2 - k1 ≠ 0 by omega]
    · simp [hle, hk2]
  · simp [hj0]

theorem bitSet_test_clear_ne_smr (bs : BitSet) (idx1 idx2 : Nat) (hne : idx1 ≠ idx2) :
    (bs.clear idx1).test idx2 = bs.test idx2 := by
  unfold BitSet.test BitSet.clear
  by_cases h1 : idx1 / 8 < bs.bytes.size
  · simp only [h1, ↓reduceIte, ByteArray.size_set!]
    by_cases h2 : idx2 / 8 < bs.bytes.size
    · simp only [h2, ↓reduceIte]
      by_cases hbyte : idx1 / 8 = idx2 / 8
      · change (((bs.bytes.data.set! (idx1 / 8) _)[idx2 / 8]! >>> (idx2 % 8).toUInt8) &&& 1 == 1) = _
        rw [← hbyte, getElem_bang_set_bang_self _ _ _ h1]
        rw [smr_u8_clear_other_bit _ (idx1 % 8) (idx2 % 8)
              (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (by omega)]
      · change (((bs.bytes.data.set! (idx1 / 8) _)[idx2 / 8]! >>> (idx2 % 8).toUInt8) &&& 1 == 1) = _
        rw [getElem_bang_set_bang_ne _ _ _ _ hbyte]; rfl
    · simp only [h2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

/-- Clear interior leader bits `[pc + 1, pc + rem]` without ever clearing `entryPc`. -/
def clearLeadersSpan (entryPc : Nat) (bs : BitSet) (pc : Nat) : Nat → BitSet
  | 0       => bs
  | rem + 1 =>
    let q := pc + rem + 1
    let bs' := if q != entryPc then bs.clear q else bs
    clearLeadersSpan entryPc bs' pc rem

theorem clearLeadersSpan_test_entry (entryPc : Nat) (pc : Nat) :
    ∀ rem bs, (clearLeadersSpan entryPc bs pc rem).test entryPc = bs.test entryPc
  | 0, _       => rfl
  | rem + 1, bs => by
    unfold clearLeadersSpan; dsimp only
    rw [clearLeadersSpan_test_entry entryPc pc rem]
    split
    · rename_i hne; exact bitSet_test_clear_ne_smr bs (pc + rem + 1) entryPc (bne_iff_ne.mp hne)
    · rfl

/-! ## 2. Zero-Allocation Dominating Window Spec (`winSpecAt`) -/

section DominatingWinSpec

@[inline] def WinExpect.clearIf (r : Reg) : WinExpect → WinExpect
  | .exact wf => if wf.baseReg == r then .any else .exact wf
  | .any => .any
  | .empty => .empty

/-- Empty windows stay empty through ordinary instructions. Only a checked
    window can install a runtime pointer. An empty incoming edge therefore
    imposes no restriction on a guard synthesized for a later access. -/
@[inline] def WinExpect.joinSpec : WinExpect → WinExpect → WinExpect
  | .empty, y            => y
  | x, .empty            => x
  | .exact w1, .exact w2 => if w1 = w2 then .exact w1 else .any
  | _, _                 => .any

@[inline] def winPairGet (wp : WinExpect × WinExpect) (ws : UInt8) : WinExpect :=
  if ws == 0 then wp.1 else wp.2

@[inline] def winTransfer1 (cur : WinExpect × WinExpect) (op : IrOpView) : WinExpect × WinExpect :=
  match op with
  | .alu64Imm _ dst _ | .alu64Reg _ dst _ | .alu32Imm _ dst _ | .alu32Reg _ dst _
  | .endian _ dst | .ldx _ dst _ _ | .fastFrameLoad _ dst _ | .fastWinLoad _ _ dst _ _ _ =>
    (cur.1.clearIf dst, cur.2.clearIf dst)
  | .frameBump _ =>
    (cur.1.clearIf 10, cur.2.clearIf 10)
  | .nop _ | .stx _ _ _ _ | .stImm _ _ _ _
  | .fastFrameStoreReg _ _ _ | .fastFrameStoreImm _ _ _
  | .fastWinStoreReg _ _ _ _ _ _ | .fastWinStoreImm _ _ _ _ _ _ =>
    cur
  | .checkedWindow ws wr base minOff span =>
    let wf : WinFact := ⟨base, minOff, span, wr⟩
    if ws == 0 then (.exact wf, cur.2)
    else (cur.1, .exact wf)
  | _ => cur

@[inline] def winScanStep (p : PackedIrProg) (pc : Nat)
    (st : (WinExpect × WinExpect) × (WinExpect × WinExpect)) :
    (WinExpect × WinExpect) × (WinExpect × WinExpect) :=
  let cur := st.1
  let pend := st.2
  match p.getSlot pc with
  | .lddw dst _ =>
    (pend, (cur.1.clearIf dst, cur.2.clearIf dst))
  | .empty =>
    (pend, (.empty, .empty))
  | op =>
    let out1 := winTransfer1 cur op
    ((pend.1.joinSpec out1.1, pend.2.joinSpec out1.2), (.empty, .empty))

def winScanState (p : PackedIrProg) : Nat → (WinExpect × WinExpect) × (WinExpect × WinExpect)
  | 0      => ((.empty, .empty), (.empty, .empty))
  | pc + 1 => winScanStep p pc (winScanState p pc)

def winSpecAt (p : PackedIrProg) (pc : Nat) : WinExpect × WinExpect :=
  (winScanState p pc).1

def winScanAdvance (p : PackedIrProg) :
    Nat → Nat → (WinExpect × WinExpect) × (WinExpect × WinExpect) →
    (WinExpect × WinExpect) × (WinExpect × WinExpect)
  | 0, _, st       => st
  | k + 1, pc, st  => winScanAdvance p k (pc + 1) (winScanStep p pc st)

theorem winScanAdvance_eq (p : PackedIrProg) :
    ∀ k pc, winScanAdvance p k pc (winScanState p pc) = winScanState p (pc + k)
  | 0, _     => rfl
  | k + 1, pc => by
    unfold winScanAdvance
    have h1 : winScanStep p pc (winScanState p pc) = winScanState p (pc + 1) := rfl
    rw [h1, winScanAdvance_eq p k (pc + 1)]; congr 1; omega

theorem winExpect_le_refl (x : WinExpect) : x.le x := by cases x <;> simp [WinExpect.le]
theorem winExpect_le_any (x : WinExpect) : x.le .any := by cases x <;> trivial
theorem winExpect_empty_le (x : WinExpect) : WinExpect.empty.le x := by cases x <;> trivial

theorem winExpect_le_trans {a b c : WinExpect} (h1 : a.le b) (h2 : b.le c) : a.le c := by
  cases a with
  | any => cases b <;> first | exact False.elim h1 | (cases c <;> first | trivial | exact False.elim h2)
  | empty => exact winExpect_empty_le c
  | exact w1 =>
    cases b with
    | any => cases c <;> first | trivial | exact False.elim h2
    | empty => exact False.elim h1
    | exact w2 => cases c <;> first | trivial | exact False.elim h2 | exact h1.trans h2

theorem winExpect_le_clearIf (x : WinExpect) (r : Reg) : x.le (x.clearIf r) := by
  cases x with
  | any | empty => trivial
  | exact wf =>
    unfold WinExpect.clearIf
    by_cases h : (wf.baseReg == r) = true
    · simp only [h, ↓reduceIte]; trivial
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact winExpect_le_refl _

theorem winExpect_afterWrite_le_clearIf (x : WinExpect) (r : Reg) :
    (x.afterWrite r).le (x.clearIf r) := by
  cases x with
  | any | empty => trivial
  | exact wf =>
    unfold WinExpect.afterWrite WinExpect.clearIf
    by_cases h : (wf.baseReg == r) = true
    · simp only [h, ↓reduceIte]; trivial
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact winExpect_le_refl _

theorem winExpect_afterWrite_mono {a b : WinExpect} (r : Reg) (h : a.le b) :
    (a.afterWrite r).le (b.afterWrite r) := by
  cases a with
  | any => cases b <;> first | trivial | exact False.elim h
  | empty => exact winExpect_empty_le _
  | exact w1 =>
    cases b with
    | any => trivial
    | empty => exact False.elim h
    | exact w2 => have heq : w1 = w2 := h; rw [heq]; exact winExpect_le_refl _

theorem winExpect_le_joinSpec_left (x y : WinExpect) : x.le (x.joinSpec y) := by
  cases x with
  | any => cases y <;> trivial
  | empty => exact winExpect_empty_le _
  | exact w1 =>
    cases y with
    | any => trivial
    | empty => exact winExpect_le_refl _
    | exact w2 =>
      unfold WinExpect.joinSpec; by_cases h : w1 = w2
      · simp only [h, ↓reduceIte]; exact winExpect_le_refl _
      · simp only [h, ↓reduceIte]; trivial

theorem winExpect_le_joinSpec_right (x y : WinExpect) : y.le (x.joinSpec y) := by
  cases x with
  | any => cases y <;> trivial
  | empty => exact winExpect_le_refl y
  | exact w1 =>
    cases y with
    | any => trivial
    | empty => exact winExpect_empty_le _
    | exact w2 =>
      unfold WinExpect.joinSpec; by_cases h : w1 = w2
      · subst h; simp only [↓reduceIte]; exact winExpect_le_refl _
      · simp only [h, ↓reduceIte]; trivial

theorem winExpect_joinSpec_any (x : WinExpect) : x.joinSpec .any = .any := by
  cases x <;> rfl

theorem winSpecAt_winStepOk (p : PackedIrProg) (hnoMacro : (scanProgFlags p).hasMacroOp = false)
    (pc : Nat) (hpc : pc < p.numSlots) :
    WinStepOk (winSpecAt p) pc (p.getSlot pc) := by
  have hnoM := scanProgFlags_noMacroOp hnoMacro hpc
  unfold WinStepOk
  generalize hop : p.getSlot pc = op
  cases op with
  | empty | ja _ | jcc64Imm _ _ _ _ | jcc64Reg _ _ _ _ | jcc32Imm _ _ _ _ | jcc32Reg _ _ _ _
  | callImm _ | callSyscall _ | callReg _ | exit => trivial
  | fusedCmpBranch b1 b2 op c d s o i1 i2 => exact absurd hop (hnoM.2 b1 b2 op c d s o i1 i2)
  | macroOp k sp ct ca r0 r1 r2 r3 a0 a1 => exact absurd hop (hnoM.1 k sp ct ca r0 r1 r2 r3 a0 a1)
  | lddw dst imm64 =>
    dsimp only [IrOpView.slotSpan, winSpecAt]
    have h1 : winScanState p (pc + 1) =
        (((winScanState p pc).2.1, (winScanState p pc).2.2),
         ((winScanState p pc).1.1.clearIf dst, (winScanState p pc).1.2.clearIf dst)) := by
      simp only [winScanState, winScanStep, hop]
    have h2 : (winScanState p (pc + 2)).1 = (winScanStep p (pc + 1) (winScanState p (pc + 1))).1 := rfl
    rw [h2, h1]; unfold winScanStep; dsimp only
    cases p.getSlot (pc + 1) with
    | lddw _ _ | empty =>
      exact ⟨winExpect_afterWrite_le_clearIf _ dst,
             winExpect_afterWrite_le_clearIf _ dst⟩
    | _ =>
      exact ⟨winExpect_le_trans (winExpect_afterWrite_le_clearIf _ dst) (winExpect_le_joinSpec_left _ _),
             winExpect_le_trans (winExpect_afterWrite_le_clearIf _ dst) (winExpect_le_joinSpec_left _ _)⟩
  | alu64Imm _ dst _ | alu64Reg _ dst _ | alu32Imm _ dst _ | alu32Reg _ dst _
  | endian _ dst | ldx _ dst _ _ | fastFrameLoad _ dst _ | fastWinLoad _ _ dst _ _ _ =>
    dsimp only [IrOpView.slotSpan, winSpecAt]; simp only [winScanState, winScanStep, hop, winTransfer1]
    exact ⟨winExpect_le_trans (winExpect_afterWrite_le_clearIf _ dst) (winExpect_le_joinSpec_right _ _),
           winExpect_le_trans (winExpect_afterWrite_le_clearIf _ dst) (winExpect_le_joinSpec_right _ _)⟩
  | frameBump _ =>
    dsimp only [IrOpView.slotSpan, winSpecAt]; simp only [winScanState, winScanStep, hop, winTransfer1]
    exact ⟨winExpect_le_trans (winExpect_afterWrite_le_clearIf _ 10) (winExpect_le_joinSpec_right _ _),
           winExpect_le_trans (winExpect_afterWrite_le_clearIf _ 10) (winExpect_le_joinSpec_right _ _)⟩
  | nop _ | stx _ _ _ _ | stImm _ _ _ _
  | fastFrameStoreReg _ _ _ | fastFrameStoreImm _ _ _
  | fastWinStoreReg _ _ _ _ _ _ | fastWinStoreImm _ _ _ _ _ _ =>
    dsimp only [IrOpView.slotSpan, winSpecAt]; simp only [winScanState, winScanStep, hop, winTransfer1]
    exact ⟨winExpect_le_joinSpec_right _ _,
           winExpect_le_joinSpec_right _ _⟩
  | checkedWindow ws wr base minOff span =>
    dsimp only [IrOpView.slotSpan, winSpecAt]; simp only [winScanState, winScanStep, hop, winTransfer1]
    split
    · exact ⟨winExpect_le_joinSpec_right _ _,
             winExpect_le_joinSpec_right _ _⟩
    · exact ⟨winExpect_le_joinSpec_right _ _,
             winExpect_le_joinSpec_right _ _⟩

/-- Pure single-slot write classifier used to automate `winSpecAt` chaining across spans. -/
def pureWriteDst? : IrOpView → Option Reg
  | .alu64Imm _ d _ | .alu64Reg _ d _ | .alu32Imm _ d _ | .alu32Reg _ d _
  | .fastWinLoad _ _ d _ _ _ => some d
  | _ => none

theorem winSpecAt_le_of_pureWrite {p : PackedIrProg} {pc : Nat} {r : Reg}
    (h : pureWriteDst? (p.getSlot pc) = some r) :
    (winSpecAt p pc).1.le (winSpecAt p (pc + 1)).1 ∧
    (winSpecAt p pc).2.le (winSpecAt p (pc + 1)).2 ∧
    ((winSpecAt p pc).1.afterWrite r).le (winSpecAt p (pc + 1)).1 ∧
    ((winSpecAt p pc).2.afterWrite r).le (winSpecAt p (pc + 1)).2 := by
  dsimp only [winSpecAt]
  cases hop : p.getSlot pc <;> rw [hop] at h <;> try cases h
  all_goals
    simp only [winScanState, winScanStep, hop, winTransfer1]
    exact ⟨winExpect_le_trans (winExpect_le_clearIf _ _) (winExpect_le_joinSpec_right _ _),
           winExpect_le_trans (winExpect_le_clearIf _ _) (winExpect_le_joinSpec_right _ _),
           winExpect_le_trans (winExpect_afterWrite_le_clearIf _ _) (winExpect_le_joinSpec_right _ _),
           winExpect_le_trans (winExpect_afterWrite_le_clearIf _ _) (winExpect_le_joinSpec_right _ _)⟩

theorem winSpecAt_le_of_pureWrites {p : PackedIrProg} :
    ∀ k pc, (∀ j < k, (pureWriteDst? (p.getSlot (pc + j))).isSome = true) →
      (winSpecAt p pc).1.le (winSpecAt p (pc + k)).1 ∧
      (winSpecAt p pc).2.le (winSpecAt p (pc + k)).2
  | 0, _, _ => ⟨winExpect_le_refl _, winExpect_le_refl _⟩
  | k + 1, pc, hall => by
    have h0 := hall 0 (by omega)
    cases hd : pureWriteDst? (p.getSlot pc) with
    | none => rw [Nat.add_zero, hd] at h0; cases h0
    | some r =>
      have hw := winSpecAt_le_of_pureWrite hd
      have ih := winSpecAt_le_of_pureWrites k (pc + 1) (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hall (j + 1) (by omega))
      have heq : pc + 1 + k = pc + (k + 1) := by omega
      rw [heq] at ih
      exact ⟨winExpect_le_trans hw.1 ih.1, winExpect_le_trans hw.2.1 ih.2⟩

/-- Automatic `winSpecAt` framing across ANY straight-line chain of pure writes containing `dst`! -/
theorem winSpecAt_straight_afterWrite {p : PackedIrProg} {pc span : Nat} {dst : Reg}
    (hall : ∀ j < span, (pureWriteDst? (p.getSlot (pc + j))).isSome = true)
    (hhit : ∃ j < span, pureWriteDst? (p.getSlot (pc + j)) = some dst) :
    ((winSpecAt p pc).1.afterWrite dst).le (winSpecAt p (pc + span)).1 ∧
    ((winSpecAt p pc).2.afterWrite dst).le (winSpecAt p (pc + span)).2 := by
  obtain ⟨j, hj, hdst⟩ := hhit
  have hpre := winSpecAt_le_of_pureWrites j pc (fun i hi => hall i (by omega))
  have hmid := winSpecAt_le_of_pureWrite hdst
  have hpost := winSpecAt_le_of_pureWrites (span - (j + 1)) (pc + j + 1) (fun i hi => by
    simpa [Nat.add_assoc] using hall (j + 1 + i) (by omega))
  have heq : pc + j + 1 + (span - (j + 1)) = pc + span := by omega
  rw [heq] at hpost
  exact ⟨winExpect_le_trans (winExpect_afterWrite_mono dst hpre.1) (winExpect_le_trans hmid.2.2.1 hpost.1),
         winExpect_le_trans (winExpect_afterWrite_mono dst hpre.2) (winExpect_le_trans hmid.2.2.2 hpost.2)⟩

theorem winSpecAt_le_of_store {p : PackedIrProg} {pc : Nat}
    (h : match p.getSlot pc with | .fastWinStoreReg _ _ _ _ _ _ => True | _ => False) :
    (winSpecAt p pc).1.le (winSpecAt p (pc + 1)).1 ∧
    (winSpecAt p pc).2.le (winSpecAt p (pc + 1)).2 := by
  dsimp only [winSpecAt]
  cases hop : p.getSlot pc <;> rw [hop] at h <;> try exact False.elim h
  simp only [winScanState, winScanStep, hop, winTransfer1]
  exact ⟨winExpect_le_joinSpec_right _ _,
         winExpect_le_joinSpec_right _ _⟩

/-- Branch or pure ALU classifier for tracking window facts across diamonds. -/
def isPureAluOrBranch : IrOpView → Bool
  | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
  | .ja _ | .jcc64Imm _ _ _ _ | .jcc64Reg _ _ _ _ | .jcc32Imm _ _ _ _ | .jcc32Reg _ _ _ _ => true
  | _ => false

def WinWeaken (p : PackedIrProg) (pc span : Nat) : Prop :=
  (winSpecAt p pc).1.le (winSpecAt p (pc + span)).1 ∧
  (winSpecAt p pc).2.le (winSpecAt p (pc + span)).2

/-- A diamond may bypass any of its writes. Keep the incoming expectation
    as a lower bound on both paths, including the no-window case. -/
theorem winSpecAt_diamond {p : PackedIrProg} {pc span : Nat}
    (hall : ∀ j < span, isPureAluOrBranch (p.getSlot (pc + j)) = true) :
    WinWeaken p pc span := by
  induction span with
  | zero => exact ⟨winExpect_le_refl _, winExpect_le_refl _⟩
  | succ k ih =>
    have pre := ih (fun j hj => hall j (by omega))
    have step : ∀ q, isPureAluOrBranch (p.getSlot q) = true → WinWeaken p q 1 := by
      intro q h
      dsimp only [WinWeaken, winSpecAt]
      cases hop : p.getSlot q <;> rw [hop] at h <;> try cases h
      all_goals
        simp only [winScanState, winScanStep, hop, winTransfer1]
        constructor <;> first | exact winExpect_le_joinSpec_right _ _
                              | exact winExpect_le_trans (winExpect_le_clearIf _ _) (winExpect_le_joinSpec_right _ _)
    have post := step (pc + k) (hall k (by omega))
    exact ⟨winExpect_le_trans pre.1 post.1, winExpect_le_trans pre.2 post.2⟩

theorem winExpect_afterWrite_le (x : WinExpect) (r : Reg) : (x.afterWrite r).le x := by
  cases x with
  | any | empty => trivial
  | exact wf =>
    simp only [WinExpect.afterWrite]
    split
    · exact winExpect_empty_le _
    · exact winExpect_le_refl _

end DominatingWinSpec

/-! ## 3. `CertifiedSpanRule` & Generic Greedy Rewriter (`applyCertifiedScanner_sound`) -/

/-- **McBride–McKinna Certified Local Span Rewrite Rule (`CertifiedSpanRule`):**
    All `Prop` fields (`span_pos`, `pc_end_le`, `op2_wf`, `op2_nonEmpty`, `p1_nonEmpty`,
    `clr_noCallReg`, `local_sim`) are 100% erased at runtime by Lean 4. -/
structure CertifiedSpanRule (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (pc : Nat) where
  op2                : IrOpView
  span               : Nat
  clrInteriorLeaders : Bool
  span_pos           : 1 ≤ span
  pc_end_le          : pc + span ≤ p1.numSlots
  op2_wf             : op2.WellFormed
  op2_nonEmpty       : (op2 == .empty) = false
  op2_notFrame       : op2.isFrameOp = false := by rfl
  p1_nonEmpty        : (p1.getSlot pc == .empty) = false
  clr_noCallReg      : clrInteriorLeaders = true → fl.hasCallReg = false
  local_sim :
    ∀ {p2 : PackedIrProg} {sys : SyscallHandler} {s2 s1 : PackedIrState},
      MacroHeaderEq p2 p1 fl.hasCallReg →
      (∀ q < p1.numSlots, maskSub (slotLiveReq p1 exitMask live q) (getSlotLive live p1.numSlots q)) →
      LiveRel p1 fl live (winSpecAt p1) s2 s1 →
      ¬ s1.vm.cu ≤ 0 →
      s1.vm.pc = pc →
      ¬ (s1.coldMidBlock && !p1.isLeader pc) = true →
      p2.getSlot pc = op2 →
      (∀ k, 1 ≤ k → k < span → p2.getSlot (pc + k) = p1.getSlot (pc + k)) →
      PackedStepSim p2 p1 sys (LiveRel p1 fl live (winSpecAt p1)) s2 s1

/-- Signature of a certified left-to-right scanner receiving `curWin = winSpecAt p1 pc` in `O(1)`. -/
abbrev CertifiedScanner (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) :=
  (pc : Nat) → (curWin : WinExpect × WinExpect) → curWin = winSpecAt p1 pc →
    Option (CertifiedSpanRule p1 fl exitMask live pc)

/-- Greedy non-overlapping left-to-right application of any `CertifiedScanner`.
    Overlays `r.op2` at `pc`, preserves interior tail slots `pc + 1 .. pc + r.span - 1` untouched,
    and optionally clears interior diamond leader bits (preserving `entryPc` and `hasCallReg` leaders). -/
def applyCertifiedScannerLoop (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (scanAt : CertifiedScanner p1 fl exitMask live) :
    (fuel pc : Nat) → (winSt : (WinExpect × WinExpect) × (WinExpect × WinExpect)) →
    winSt = winScanState p1 pc → PackedIrProg → PackedIrProg
  | 0, _, _, _, p2 => p2
  | fuel + 1, pc, winSt, hWinSt, p2 =>
    if pc ≥ p1.numSlots then p2
    else
      match scanAt pc winSt.1 (by rw [hWinSt]; rfl) with
      | some r =>
        let p2' := p2.setSlot pc r.op2
        let p2'' :=
          if r.clrInteriorLeaders then
            { p2' with leaders := clearLeadersSpan p1.entryPc p2'.leaders pc (r.span - 1) }
          else p2'
        applyCertifiedScannerLoop p1 fl exitMask live scanAt fuel (pc + r.span)
          (winScanAdvance p1 r.span pc winSt) (by rw [hWinSt, winScanAdvance_eq]) p2''
      | none =>
        applyCertifiedScannerLoop p1 fl exitMask live scanAt fuel (pc + 1)
          (winScanStep p1 pc winSt) (by rw [hWinSt]; rfl) p2

/-- A scanner may inspect any part of its original input. Keep just its
    successful decisions until that input and the scanner closure are dead. -/
private structure ScanEdit where
  pc : Nat
  op : IrOpView
  span : Nat
  clear : Bool

@[inline] private def ScanEdit.write (entry : Nat) (p : PackedIrProg) (e : ScanEdit) : PackedIrProg :=
  let q := p.setSlot e.pc e.op
  if e.clear then
    { q with leaders := clearLeadersSpan entry q.leaders e.pc (e.span - 1) }
  else q

private theorem winScanStep_allEmpty (p : PackedIrProg) (pc : Nat) (lo hi : UInt64)
    (hslot : p.getSlot pc = IrOpView.decodeSlot lo hi)
    (hne24 : (IrOpView.byte0 lo == 24) = false) :
    ((WinExpect.empty, WinExpect.empty), (WinExpect.empty, WinExpect.empty)) =
      winScanStep p pc ((WinExpect.empty, WinExpect.empty), (WinExpect.empty, WinExpect.empty)) := by
  unfold winScanStep; rw [hslot]
  generalize hop : IrOpView.decodeSlot lo hi = op
  cases op <;> try rfl
  unfold IrOpView.decodeSlot at hop
  split at hop <;> first | (rename_i h; rw [h] at hne24; exact absurd hne24 (by decide)) | cases hop

private theorem winScanStep_writeDst (p : PackedIrProg) (pc : Nat) (lo hi : UInt64)
    (c0 c1 p0 p1 : WinExpect)
    (hslot : p.getSlot pc = IrOpView.decodeSlot lo hi)
    (ht : IrOpView.byte0 lo = 1 ∨ IrOpView.byte0 lo = 2 ∨ IrOpView.byte0 lo = 3 ∨
          IrOpView.byte0 lo = 4 ∨ IrOpView.byte0 lo = 5 ∨ IrOpView.byte0 lo = 7 ∨
          IrOpView.byte0 lo = 21 ∨ IrOpView.byte0 lo = 25) :
    let dst := IrOpView.byte2 lo
    ((p0.joinSpec (c0.clearIf dst), p1.joinSpec (c1.clearIf dst)), (WinExpect.empty, WinExpect.empty)) =
      winScanStep p pc ((c0, c1), (p0, p1)) := by
  unfold winScanStep; rw [hslot]; unfold IrOpView.decodeSlot
  rcases ht with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl

private theorem winScanStep_other (p : PackedIrProg) (pc : Nat) (lo hi : UInt64)
    (c0 c1 p0 p1 : WinExpect)
    (hslot : p.getSlot pc = IrOpView.decodeSlot lo hi)
    (h0 : IrOpView.byte0 lo ≠ 0) (h1 : IrOpView.byte0 lo ≠ 1) (h2 : IrOpView.byte0 lo ≠ 2)
    (h3 : IrOpView.byte0 lo ≠ 3) (h4 : IrOpView.byte0 lo ≠ 4) (h5 : IrOpView.byte0 lo ≠ 5)
    (h6 : IrOpView.byte0 lo ≠ 6) (h7 : IrOpView.byte0 lo ≠ 7) (h20 : IrOpView.byte0 lo ≠ 20)
    (h21 : IrOpView.byte0 lo ≠ 21) (h24 : IrOpView.byte0 lo ≠ 24) (h25 : IrOpView.byte0 lo ≠ 25) :
    ((p0.joinSpec c0, p1.joinSpec c1), (WinExpect.empty, WinExpect.empty)) =
      winScanStep p pc ((c0, c1), (p0, p1)) := by
  unfold winScanStep; rw [hslot]
  generalize hop : IrOpView.decodeSlot lo hi = op
  unfold IrOpView.decodeSlot at hop
  split at hop <;> rename_i ht <;> subst hop <;> first
    | exact absurd ht h0
    | exact absurd ht h1
    | exact absurd ht h2
    | exact absurd ht h3
    | exact absurd ht h4
    | exact absurd ht h5
    | exact absurd ht h6
    | exact absurd ht h7
    | exact absurd ht h20
    | exact absurd ht h21
    | exact absurd ht h24
    | exact absurd ht h25
    | rfl

private def collectScanEditsFlat (p : PackedIrProg) (fl : ProgFlags) (m : UInt16) (live : ByteArray)
    (scan : CertifiedScanner p fl m live) :
    (fuel pc : Nat) → (c0 c1 p0 p1 : WinExpect) →
    ((c0, c1), (p0, p1)) = winScanState p pc → Array ScanEdit → Array ScanEdit
  | 0, _, _, _, _, _, _, edits => edits
  | fuel + 1, pc, c0, c1, p0, p1, hs, edits =>
    if pc ≥ p.numSlots then edits
    else
      match scan pc (c0, c1) (congrArg Prod.fst hs) with
      | some r =>
        let adv := winScanAdvance p r.span pc ((c0, c1), (p0, p1))
        collectScanEditsFlat p fl m live scan fuel (pc + r.span)
          adv.1.1 adv.1.2 adv.2.1 adv.2.2 (by dsimp only [adv]; rw [hs, winScanAdvance_eq])
          (edits.push ⟨pc, r.op2, r.span, r.clrInteriorLeaders⟩)
      | none =>
        let base := 16 * pc
        if hsz : base + 16 ≤ p.slots.size then
          let lo := FastByteSlab.baReadU64LE p.slots base
          have hslot : p.getSlot pc =
              IrOpView.decodeSlot lo (FastByteSlab.baReadU64LE p.slots (base + 8)) := by
            unfold PackedIrProg.getSlot
            rw [PackedIrProg.getSlotRaw_eq_fast]
            unfold PackedIrProg.getSlotRawFast
            simp only [base, hsz, ↓reduceIte, lo]
          if h24 : IrOpView.byte0 lo == 24 then
            let hi := FastByteSlab.baReadU64LE p.slots (base + 8)
            let f := IrOpView.byte1 lo
            let ws : UInt8 := f &&& (1 : UInt8)
            let wr : Bool := ((f >>> 1) &&& (1 : UInt8)) == 1
            let wf : WinFact := ⟨IrOpView.byte2 lo, Int32.ofUInt32 (IrOpView.word0 hi), IrOpView.word1 hi, wr⟩
            let o0 := if ws == 0 then .exact wf else c0
            let o1 := if ws == 0 then c1 else .exact wf
            collectScanEditsFlat p fl m live scan fuel (pc + 1)
              (p0.joinSpec o0) (p1.joinSpec o1) .empty .empty
              (by
                change _ = winScanStep p pc (winScanState p pc)
                rw [← hs]
                have ht : IrOpView.byte0 lo = 24 := beq_iff_eq.mp h24
                simp only [winScanStep, hslot, IrOpView.decodeSlot, ht, winTransfer1, hi, f, ws, wr, wf, o0, o1]
                split <;> rfl) edits
          else
            match c0, c1, p0, p1, hs with
            | .empty, .empty, .empty, .empty, hs =>
              collectScanEditsFlat p fl m live scan fuel (pc + 1) .empty .empty .empty .empty
                (by
                  change _ = winScanStep p pc (winScanState p pc)
                  rw [← hs]
                  exact winScanStep_allEmpty p pc lo _ hslot (Bool.eq_false_iff.mpr h24)) edits
            | c0, c1, p0, p1, hs =>
              let t := IrOpView.byte0 lo
              if h0 : t == 0 then
                collectScanEditsFlat p fl m live scan fuel (pc + 1) p0 p1 .empty .empty
                  (by
                    change _ = winScanStep p pc (winScanState p pc)
                    rw [← hs]; unfold winScanStep; rw [hslot]; unfold IrOpView.decodeSlot
                    rw [show IrOpView.byte0 lo = 0 from beq_iff_eq.mp h0]; rfl) edits
              else if h6 : t == 6 then
                let dst := IrOpView.byte2 lo
                collectScanEditsFlat p fl m live scan fuel (pc + 1) p0 p1 (c0.clearIf dst) (c1.clearIf dst)
                  (by
                    change _ = winScanStep p pc (winScanState p pc)
                    rw [← hs]; unfold winScanStep; rw [hslot]; unfold IrOpView.decodeSlot
                    rw [show IrOpView.byte0 lo = 6 from beq_iff_eq.mp h6]; rfl) edits
              else if hwr : t == 1 || t == 2 || t == 3 || t == 4 || t == 5 || t == 7 || t == 21 || t == 25 then
                let dst := IrOpView.byte2 lo
                collectScanEditsFlat p fl m live scan fuel (pc + 1)
                  (p0.joinSpec (c0.clearIf dst)) (p1.joinSpec (c1.clearIf dst)) .empty .empty
                  (by
                    change _ = winScanStep p pc (winScanState p pc)
                    rw [← hs]
                    apply winScanStep_writeDst p pc lo _ c0 c1 p0 p1 hslot
                    simp only [t, Bool.or_eq_true, beq_iff_eq] at hwr
                    rcases hwr with (((((((h | h) | h) | h) | h) | h) | h) | h) <;> simp [h]) edits
              else if h20 : t == 20 then
                collectScanEditsFlat p fl m live scan fuel (pc + 1)
                  (p0.joinSpec (c0.clearIf 10)) (p1.joinSpec (c1.clearIf 10)) .empty .empty
                  (by
                    change _ = winScanStep p pc (winScanState p pc)
                    rw [← hs]; unfold winScanStep; rw [hslot]; unfold IrOpView.decodeSlot
                    rw [show IrOpView.byte0 lo = 20 from beq_iff_eq.mp h20]; rfl) edits
              else
                collectScanEditsFlat p fl m live scan fuel (pc + 1)
                  (p0.joinSpec c0) (p1.joinSpec c1) .empty .empty
                  (by
                    change _ = winScanStep p pc (winScanState p pc)
                    rw [← hs]
                    simp only [t, Bool.or_eq_true, beq_iff_eq, not_or] at h0 h6 hwr h20 h24
                    exact winScanStep_other p pc lo _ c0 c1 p0 p1 hslot
                      h0 hwr.1.1.1.1.1.1.1 hwr.1.1.1.1.1.1.2 hwr.1.1.1.1.1.2
                      hwr.1.1.1.1.2 hwr.1.1.1.2 h6 hwr.1.1.2 h20 hwr.1.2 h24 hwr.2) edits
        else
          collectScanEditsFlat p fl m live scan fuel (pc + 1) p0 p1 .empty .empty
            (by
              change _ = winScanStep p pc (winScanState p pc)
              rw [← hs]; unfold winScanStep
              have hslot : p.getSlot pc = .empty := by
                unfold PackedIrProg.getSlot
                rw [PackedIrProg.getSlotRaw_eq_fast]
                unfold PackedIrProg.getSlotRawFast
                simp only [base, hsz, ↓reduceIte]; rfl
              rw [hslot]) edits

attribute [specialize scan] collectScanEditsFlat

private theorem collectScanEditsFlat_eq (p : PackedIrProg) (fl : ProgFlags) (m : UInt16) (live : ByteArray)
    (scan : CertifiedScanner p fl m live) (fuel pc : Nat) (c0 c1 p0 p1 : WinExpect)
    (hs : ((c0, c1), (p0, p1)) = winScanState p pc) (edits : Array ScanEdit) (acc : PackedIrProg) :
    (collectScanEditsFlat p fl m live scan fuel pc c0 c1 p0 p1 hs edits).foldl (ScanEdit.write p.entryPc) acc =
      applyCertifiedScannerLoop p fl m live scan fuel pc ((c0, c1), (p0, p1)) hs (edits.foldl (ScanEdit.write p.entryPc) acc) := by
  induction fuel generalizing pc c0 c1 p0 p1 edits with
  | zero => rfl
  | succ fuel ih =>
    rw [collectScanEditsFlat, applyCertifiedScannerLoop]
    split
    · rfl
    · cases scan pc (c0, c1) (congrArg Prod.fst hs) with
      | some r =>
        dsimp only
        rw [ih, Array.foldl_push]
        rfl
      | none =>
        have stepEq : ∀ c0' c1' p0' p1' (h' : ((c0', c1'), (p0', p1')) = winScanState p (pc + 1)),
            (collectScanEditsFlat p fl m live scan fuel (pc + 1) c0' c1' p0' p1' h' edits).foldl (ScanEdit.write p.entryPc) acc =
            applyCertifiedScannerLoop p fl m live scan fuel (pc + 1) (winScanStep p pc ((c0, c1), (p0, p1))) (by rw [hs]; rfl)
              (edits.foldl (ScanEdit.write p.entryPc) acc) := by
          intro c0' c1' p0' p1' h'
          refine (ih (pc + 1) c0' c1' p0' p1' h' edits).trans ?_
          have hcongr : ∀ s1 s2 (h1 : s1 = winScanState p (pc + 1)) (h2 : s2 = winScanState p (pc + 1)), s1 = s2 →
              applyCertifiedScannerLoop p fl m live scan fuel (pc + 1) s1 h1 (edits.foldl (ScanEdit.write p.entryPc) acc) =
              applyCertifiedScannerLoop p fl m live scan fuel (pc + 1) s2 h2 (edits.foldl (ScanEdit.write p.entryPc) acc) := by
            intro s1 s2 h1 h2 he; subst he; rfl
          exact hcongr _ _ h' (by rw [hs]; rfl) (h'.trans (by rw [hs]; rfl))
        dsimp only
        split
        · split
          · exact stepEq _ _ _ _ _
          · split
            · exact stepEq _ _ _ _ _
            · split
              · exact stepEq _ _ _ _ _
              · split
                · exact stepEq _ _ _ _ _
                · split
                  · exact stepEq _ _ _ _ _
                  · split
                    · exact stepEq _ _ _ _ _
                    · exact stepEq _ _ _ _ _
        · exact stepEq _ _ _ _ _

/-- Project the entry before the fold. A late projection would keep the
    original program alive while its slots and leaders are being updated. -/
@[noinline, specialize scan] private def scanInput (p : PackedIrProg) (fl : ProgFlags) (m : UInt16) (live : ByteArray)
    (scan : CertifiedScanner p fl m live) (fuel pc : Nat) (st : (WinExpect × WinExpect) × (WinExpect × WinExpect))
    (hs : st = winScanState p pc) : Nat × Array ScanEdit :=
  (p.entryPc, collectScanEditsFlat p fl m live scan fuel pc st.1.1 st.1.2 st.2.1 st.2.2 hs #[])

@[inline] private def scanThenWrite (p : PackedIrProg) (fl : ProgFlags) (m : UInt16) (live : ByteArray)
    (scan : CertifiedScanner p fl m live) (fuel pc : Nat) (st : (WinExpect × WinExpect) × (WinExpect × WinExpect))
    (hs : st = winScanState p pc) (acc : PackedIrProg) : PackedIrProg :=
  let (entry, edits) := scanInput p fl m live scan fuel pc st hs
  edits.foldl (ScanEdit.write entry) acc

@[csimp] theorem applyCertifiedScannerLoop_eq_scanThenWrite :
    @applyCertifiedScannerLoop = @scanThenWrite := by
  funext p fl m live scan fuel pc st hs acc
  exact (collectScanEditsFlat_eq p fl m live scan fuel pc st.1.1 st.1.2 st.2.1 st.2.2 hs #[] acc).symm

#trjitt_verify_axioms applyCertifiedScannerLoop_eq_scanThenWrite

private structure ScannerLoopInv (p1 : PackedIrProg) (fl : ProgFlags) (exitMask : UInt16)
    (live : ByteArray) (curPc : Nat) (p2 : PackedIrProg) : Prop where
  hdr          : MacroHeaderEq p2 p1 fl.hasCallReg
  slotsSz      : p2.slots.size = p1.slots.size
  entryLead    : p1.isLeader p1.entryPc = true → p2.isLeader p2.entryPc = true
  hemp         : ∀ q, (p2.getSlot q == .empty) = (p1.getSlot q == .empty)
  tailEq       : ∀ q, curPc ≤ q → p2.getSlot q = p1.getSlot q
  rewrittenOk  : ∀ q < curPc, p2.getSlot q ≠ p1.getSlot q →
    ∃ r : CertifiedSpanRule p1 fl exitMask live q,
      p2.getSlot q = r.op2 ∧
      q + r.span ≤ curPc ∧
      (∀ k, 1 ≤ k → k < r.span → p2.getSlot (q + k) = p1.getSlot (q + k))

private theorem applyCertifiedScannerLoop_inv (p1 : PackedIrProg) (fl : ProgFlags)
    (exitMask : UInt16) (live : ByteArray)
    (scanAt : CertifiedScanner p1 fl exitMask live)
    (hsz1 : p1.slots.size = 16 * p1.numSlots) :
    ∀ fuel pc winSt hWinSt p2,
      pc ≤ p1.numSlots →
      pc + fuel ≥ p1.numSlots →
      ScannerLoopInv p1 fl exitMask live pc p2 →
      ScannerLoopInv p1 fl exitMask live p1.numSlots
        (applyCertifiedScannerLoop p1 fl exitMask live scanAt fuel pc winSt hWinSt p2)
  | 0, pc, _, _, p2, hle, hge, hinv => by
    unfold applyCertifiedScannerLoop
    have hpcEq : pc = p1.numSlots := by omega
    rwa [hpcEq] at hinv
  | fuel + 1, pc, winSt, hWinSt, p2, hle, hge, hinv => by
    unfold applyCertifiedScannerLoop
    by_cases hdone : pc ≥ p1.numSlots
    · simp only [hdone, ↓reduceIte]
      have hpcEq : pc = p1.numSlots := by omega
      rwa [hpcEq] at hinv
    · simp only [hdone, ↓reduceIte]
      have hpcLt : pc < p1.numSlots := by omega
      cases hm : scanAt pc winSt.1 (by rw [hWinSt]; rfl) with
      | none =>
        dsimp only
        have hinv' : ScannerLoopInv p1 fl exitMask live (pc + 1) p2 := {
          hdr := hinv.hdr, slotsSz := hinv.slotsSz, entryLead := hinv.entryLead, hemp := hinv.hemp
          tailEq := fun q hq => hinv.tailEq q (by omega)
          rewrittenOk := fun q hq hdiff => by
            by_cases hqp : q = pc
            · subst hqp; exact absurd (hinv.tailEq q (Nat.le_refl _)) hdiff
            · obtain ⟨r, h1, h2, h3⟩ := hinv.rewrittenOk q (by omega) hdiff
              exact ⟨r, h1, by omega, h3⟩
        }
        exact applyCertifiedScannerLoop_inv p1 fl exitMask live scanAt hsz1
          fuel (pc + 1) (winScanStep p1 pc winSt) (by rw [hWinSt]; rfl) p2 (by omega) (by omega) hinv'
      | some r =>
        dsimp only
        have hspPos : 1 ≤ r.span := r.span_pos
        have hspIn : pc + r.span ≤ p1.numSlots := r.pc_end_le
        let p2' := p2.setSlot pc r.op2
        let p2'' :=
          if r.clrInteriorLeaders then
            { p2' with leaders := clearLeadersSpan p1.entryPc p2'.leaders pc (r.span - 1) }
          else p2'
        have hgetP2'' : ∀ q, p2''.getSlot q = p2'.getSlot q := fun q => by dsimp only [p2'']; split <;> rfl
        have hszP2 : p2.slots.size = 16 * p1.numSlots := by rw [hinv.slotsSz, hsz1]
        have hgetSelf : p2''.getSlot pc = r.op2 := by
          rw [hgetP2'']; exact PackedIrProg.getSlot_setSlot_self p2 pc r.op2 (by omega) r.op2_wf
        have hgetNe : ∀ q, q ≠ pc → p2''.getSlot q = p2.getSlot q := fun q hne => by
          rw [hgetP2'']; exact PackedIrProg.getSlot_setSlot_ne p2 pc q r.op2 (Ne.symm hne)
        have hhdr'' : MacroHeaderEq p2'' p1 fl.hasCallReg := {
          versionEq  := by dsimp only [p2'', p2']; split <;> (rw [PackedIrProg.setSlot_version]; exact hinv.hdr.versionEq)
          cfgEq      := by dsimp only [p2'', p2']; split <;> (rw [PackedIrProg.setSlot_cfg]; exact hinv.hdr.cfgEq)
          numSlotsEq := by dsimp only [p2'', p2']; split <;> (rw [PackedIrProg.setSlot_numSlots]; exact hinv.hdr.numSlotsEq)
          entryPcEq  := by dsimp only [p2'', p2']; split <;> (rw [PackedIrProg.setSlot_entryPc]; exact hinv.hdr.entryPcEq)
          rawTextEq  := by dsimp only [p2'', p2']; split <;> (rw [PackedIrProg.setSlot_rawText]; exact hinv.hdr.rawTextEq)
          leadersEq  := fun hcr => by
            have hclrF : r.clrInteriorLeaders = false := by
              cases hc : r.clrInteriorLeaders
              · rfl
              · have := r.clr_noCallReg hc; rw [hcr] at this; cases this
            dsimp only [p2'', p2']
            simp only [hclrF, Bool.false_eq_true, ↓reduceIte, PackedIrProg.setSlot_leaders]
            exact hinv.hdr.leadersEq hcr
        }
        have hsz'' : p2''.slots.size = p1.slots.size := by
          have hs : p2'.slots.size = p2.slots.size := PackedIrProg.setSlot_slots_size p2 pc r.op2
          dsimp only [p2'']; split <;> exact hs.trans hinv.slotsSz
        have hentry'' : p1.isLeader p1.entryPc = true → p2''.isLeader p2''.entryPc = true := by
          intro hlead; have hl2 := hinv.entryLead hlead
          dsimp only [p2'', p2', PackedIrProg.isLeader] at hl2 ⊢
          rw [hinv.hdr.entryPcEq] at hl2
          split
          · dsimp only
            rw [PackedIrProg.setSlot_entryPc, PackedIrProg.setSlot_leaders,
                hinv.hdr.entryPcEq, clearLeadersSpan_test_entry]
            exact hl2
          · rw [PackedIrProg.setSlot_entryPc, PackedIrProg.setSlot_leaders, hinv.hdr.entryPcEq]
            exact hl2
        have hemp'' : ∀ q, (p2''.getSlot q == .empty) = (p1.getSlot q == .empty) := fun q => by
          by_cases hqp : q = pc
          · subst hqp; rw [hgetSelf, r.op2_nonEmpty, r.p1_nonEmpty]
          · rw [hgetNe q hqp]; exact hinv.hemp q
        have hinv' : ScannerLoopInv p1 fl exitMask live (pc + r.span) p2'' := {
          hdr := hhdr'', slotsSz := hsz'', entryLead := hentry'', hemp := hemp''
          tailEq := fun q hq => by rw [hgetNe q (by omega)]; exact hinv.tailEq q (by omega)
          rewrittenOk := fun q hq hdiff => by
            by_cases hlt : q < pc
            · rw [hgetNe q (by omega)] at hdiff
              obtain ⟨rQ, h1, h2, h3⟩ := hinv.rewrittenOk q hlt hdiff
              exact ⟨rQ, by rw [hgetNe q (by omega)]; exact h1, by omega,
                fun k hk1 hk2 => by rw [hgetNe (q + k) (by omega)]; exact h3 k hk1 hk2⟩
            · by_cases heq : q = pc
              · subst heq
                exact ⟨r, hgetSelf, Nat.le_refl _,
                  fun k hk1 hk2 => by rw [hgetNe (q + k) (by omega)]; exact hinv.tailEq (q + k) (by omega)⟩
              · exfalso; apply hdiff; rw [hgetNe q (by omega)]; exact hinv.tailEq q (by omega)
        }
        exact applyCertifiedScannerLoop_inv p1 fl exitMask live scanAt hsz1
          fuel (pc + r.span) (winScanAdvance p1 r.span pc winSt) (by rw [hWinSt, winScanAdvance_eq])
          p2'' (by omega) (by omega) hinv'

/-- Share a single flag scan with callers that already need it for flow analysis. -/
@[inline] def applyCertifiedScannerWithFlags
    (mkScanner : (p : PackedIrProg) → (fl : ProgFlags) → (exitMask : UInt16) → (live : ByteArray) →
      CertifiedScanner p fl exitMask live)
    (p : PackedIrProg) (fl : ProgFlags) (_ : fl = scanProgFlags p) : PackedIrProg :=
  if fl.hasMacroOp then p
  else
    let (exitMask, live) := computeVerifiedLiveness p fl
    applyCertifiedScannerLoop p fl exitMask live (mkScanner p fl exitMask live)
      p.numSlots 0 ((.empty, .empty), (.empty, .empty)) (show ((.empty, .empty), (.empty, .empty)) = winScanState p 0 from rfl) p

/-- Top-level driver applying a certified scanner builder to any `PackedIrProg`. -/
def applyCertifiedScanner
    (mkScanner : (p : PackedIrProg) → (fl : ProgFlags) → (exitMask : UInt16) → (live : ByteArray) →
      CertifiedScanner p fl exitMask live)
    (p : PackedIrProg) : PackedIrProg :=
  if p.slots.size = 16 * p.numSlots then
    applyCertifiedScannerWithFlags mkScanner p (scanProgFlags p) rfl
  else p

/-- **Generic Greedy Rewriter Soundness Theorem (`applyCertifiedScanner_sound`):**
    ANY certified scanner applied via `applyCertifiedScanner` preserves `entryPc`, `numSlots`,
    `PackedIrWf`, and full arbitrary-fuel `OutcomeObsEq` under `packedSemantics.runFuel`! -/
theorem applyCertifiedScanner_sound
    (mkScanner : (p : PackedIrProg) → (fl : ProgFlags) → (exitMask : UInt16) → (live : ByteArray) →
      CertifiedScanner p fl exitMask live)
    (p : PackedIrProg) :
    (applyCertifiedScanner mkScanner p).entryPc = p.entryPc ∧
    (applyCertifiedScanner mkScanner p).numSlots = p.numSlots ∧
    (PackedIrWf p → PackedIrWf (applyCertifiedScanner mkScanner p)) ∧
    (∀ (sys : SyscallHandler), SyscallPcWf sys → ∀ (fuel : Nat) (st : VmState), EntryState p st →
      OutcomeObsEq (packedSemantics.runFuel (applyCertifiedScanner mkScanner p) sys fuel st)
                   (packedSemantics.runFuel p sys fuel st)) := by
  unfold applyCertifiedScanner applyCertifiedScannerWithFlags
  split
  · rename_i hsz
    split
    · exact ⟨rfl, rfl, id, fun _ _ _ _ _ => OutcomeObsEq.refl _⟩
    · rename_i hmacro
      have hnoM : (scanProgFlags p).hasMacroOp = false := by
        cases hm : (scanProgFlags p).hasMacroOp <;> first | rfl | exact absurd hm hmacro
      let fl := scanProgFlags p
      have hflDef : fl = scanProgFlags p := rfl
      have hliveAll := computeVerifiedLiveness_sound p fl
      let exitMask := (computeVerifiedLiveness p fl).1
      let live := (computeVerifiedLiveness p fl).2
      have hinv0 : ScannerLoopInv p fl exitMask live 0 p := {
        hdr := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
        slotsSz := rfl, entryLead := id, hemp := fun _ => rfl
        tailEq := fun _ _ => rfl, rewrittenOk := fun _ h => by omega
      }
      have hinv := applyCertifiedScannerLoop_inv p fl exitMask live
        (mkScanner p fl exitMask live) hsz p.numSlots 0 ((.empty, .empty), (.empty, .empty)) rfl p
        (Nat.zero_le _) (by omega) hinv0
      refine ⟨hinv.hdr.entryPcEq, hinv.hdr.numSlotsEq, fun hwf => {
        slotsSize := by rw [hinv.slotsSz, hinv.hdr.numSlotsEq]; exact hwf.slotsSize
        rawSize   := by rw [hinv.hdr.rawTextEq, hinv.hdr.numSlotsEq]; exact hwf.rawSize
        entryLt   := by rw [hinv.hdr.entryPcEq, hinv.hdr.numSlotsEq]; exact hwf.entryLt
        entryLead := hinv.entryLead hwf.entryLead
      }, fun sys hsys fuel st hentry => ?_⟩
      apply packedStepSim_runState (LiveRel p fl live (winSpecAt p))
        (fun _ _ hR => liveRel_vmObsEq hR) _ fuel { vm := st } { vm := st }
        (liveRel_init p fl live (winSpecAt p) st hentry)
      intro s2 s1 hR
      by_cases hbd : s1.vm.cu ≤ 0 ∨ s1.vm.pc ≥ p.numSlots ∨ (s1.coldMidBlock && !p.isLeader s1.vm.pc) = true
      · exact liveStep_boundary_or_cold hinv.hdr hinv.hemp hsys hR hbd
      · have hcu : ¬ s1.vm.cu ≤ 0 := fun h => hbd (Or.inl h)
        have hpc : s1.vm.pc < p.numSlots := by
          have : ¬ s1.vm.pc ≥ p.numSlots := fun h => hbd (Or.inr (Or.inl h)); omega
        have hcold : ¬ (s1.coldMidBlock && !p.isLeader s1.vm.pc) = true :=
          fun h => hbd (Or.inr (Or.inr h))
        let p2 := applyCertifiedScannerLoop p fl exitMask live (mkScanner p fl exitMask live)
          p.numSlots 0 ((.empty, .empty), (.empty, .empty)) rfl p
        by_cases hsame : p2.getSlot s1.vm.pc = p.getSlot s1.vm.pc
        · exact liveStep_untouched_op hinv.hdr hinv.hemp hsys hflDef hnoM
            ⟨hliveAll.2.1, hliveAll.2.2.1⟩ hcu hpc hcold (hliveAll.2.2.2 s1.vm.pc hpc)
            hR hsame (winSpecAt_winStepOk p hnoM s1.vm.pc hpc)
        · obtain ⟨r, hget, _, htails⟩ := hinv.rewrittenOk s1.vm.pc hpc hsame
          exact r.local_sim hinv.hdr hliveAll.2.2.2 hR hcu rfl hcold hget htails
  · exact ⟨rfl, rfl, id, fun _ _ _ _ _ => OutcomeObsEq.refl _⟩

/-! ## 4. Universal `PureTrace`, Symbolic Execution (`SymExec`), & Pure/Diamond Master Combinators -/

section SymbolicPureEngine

theorem stepPackedIr_p2_at {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {fl : ProgFlags} {live : ByteArray} {wsSpec : WinSpecFn} {s2 s1 : PackedIrState}
    {op2 : IrOpView}
    (hhdr : MacroHeaderEq p2 p1 fl.hasCallReg)
    (hR : LiveRel p1 fl live wsSpec s2 s1)
    (hcu : ¬ s1.vm.cu ≤ 0) (hpc : s1.vm.pc < p1.numSlots)
    (hcold : ¬ (s1.coldMidBlock && !p1.isLeader s1.vm.pc) = true)
    (hget2 : p2.getSlot s1.vm.pc = op2) :
    stepPackedIr p2 sys s2 = stepOpView p2 sys op2 { s2 with coldMidBlock := false } false := by
  have hcu2 : ¬ s2.vm.cu ≤ 0 := fun h => hcu (hR.cuEq ▸ h)
  have hpc2 : ¬ s2.vm.pc ≥ p2.numSlots := by rw [hR.pcEq, hhdr.numSlotsEq]; omega
  have hcold2 : ¬ (s2.coldMidBlock && !p2.isLeader s2.vm.pc) = true := by
    cases hcr : fl.hasCallReg with
    | false => rw [hR.coldEq, hR.noCold hcr]; simp
    | true  => rw [hR.coldEq, hR.pcEq, hhdr.isLeader_eq hcr]; exact hcold
  unfold stepPackedIr
  simp only [hcu2, hpc2, hcold2, Bool.false_eq_true, ↓reduceIte]
  rw [hR.pcEq, hget2]

/-- Single-branch inductive trace of `rem` pure `.cont` steps in `p1` (handles BOTH `cu < cost`
    OOC truncation and `cu ≥ cost` full completion without requiring `oocPc` on the final step). -/
inductive PureTrace (p1 : PackedIrProg) (sys : SyscallHandler)
    (oocPc : Nat → Nat) (baseVm : VmState) (R : PackedIrState → Prop) :
    Nat → Nat → PackedIrState → Prop where
  | done {j : Nat} {s : PackedIrState} : R s → PureTrace p1 sys oocPc baseVm R j 0 s
  | step {j rem : Nat} {s s' : PackedIrState} :
      (¬ s.vm.cu ≤ 0 →
        stepPackedIr p1 sys s = .cont s' ∧
        (rem ≠ 0 → s'.vm.pc = oocPc (j + 1)) ∧
        s'.vm.cu = baseVm.cu - Int64.ofInt ((j + 1 : Nat) : Int) ∧
        s'.vm.frames = baseVm.frames ∧
        s'.vm.mem = baseVm.mem) →
      (¬ s.vm.cu ≤ 0 → PureTrace p1 sys oocPc baseVm R (j + 1) rem s') →
      PureTrace p1 sys oocPc baseVm R j (rem + 1) s

private theorem cu_not_le_zero_of_sub {cu : Int64} {j : Nat}
    (hj : (j : Int) < cu.toInt) : ¬ (cu - Int64.ofInt (j : Int)) ≤ 0 := by
  have hc_lt : cu.toInt < 2 ^ 63 := cu.toBitVec.toInt_lt
  have htoInt : (cu - Int64.ofInt (j : Int)).toInt = cu.toInt - (j : Int) := by
    change (cu.toBitVec - BitVec.ofInt 64 (j : Int)).toInt = cu.toInt - (j : Int)
    rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_toInt (x := cu.toBitVec),
        ← BitVec.ofInt_neg, ← BitVec.ofInt_add, BitVec.toInt_ofInt, Int.bmod_def]
    have hdiv : ((2 ^ 64 : Nat) + 1 : Int) / 2 = 2 ^ 63 := by decide
    have hcv : cu.toBitVec.toInt = cu.toInt := rfl
    rw [hdiv, hcv, Int.emod_eq_of_lt (by omega) (by omega)]; simp; omega
  intro hle
  have := Int64.le_iff_toInt_le.mp hle
  have hz : (0 : Int64).toInt = 0 := rfl
  omega

private theorem pureTrace_ge {p1 : PackedIrProg} {sys : SyscallHandler}
    {oocPc : Nat → Nat} {baseVm : VmState} {R : PackedIrState → Prop} :
    ∀ {j rem : Nat} {s : PackedIrState},
      PureTrace p1 sys oocPc baseVm R j rem s →
      (j + rem : Int) ≤ baseVm.cu.toInt →
      s.vm.cu = baseVm.cu - Int64.ofInt (j : Int) →
      ∀ n, rem ≤ n →
        ∃ sFin : PackedIrState, R sFin ∧
          packedSemantics.runState p1 sys n s = packedSemantics.runState p1 sys (n - rem) sFin
  | _, 0, s, .done hR, _, _, n, _ => ⟨s, hR, by simp⟩
  | j, rem + 1, s, @PureTrace.step _ _ _ _ _ _ _ _ s' hstep hrest, hcuLe, hcuEq, n, hle => by
    have hpos : ¬ s.vm.cu ≤ 0 := by rw [hcuEq]; exact cu_not_le_zero_of_sub (by omega)
    obtain ⟨hst, _, hcu', _, _⟩ := hstep hpos
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hstepRun : packedSemantics.runState p1 sys (m + 1) s = packedSemantics.runState p1 sys m s' := by
      rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hst]
    rw [hstepRun]
    obtain ⟨sFin, hR, hrun⟩ := pureTrace_ge (hrest hpos) (by omega) hcu' m (by omega)
    exact ⟨sFin, hR, by rw [hrun]; congr 1; omega⟩

private theorem pureTrace_lt {p1 : PackedIrProg} {sys : SyscallHandler}
    {oocPc : Nat → Nat} {baseVm : VmState} {R : PackedIrState → Prop} :
    ∀ {j rem : Nat} {s : PackedIrState},
      PureTrace p1 sys oocPc baseVm R j rem s →
      s.vm.cu = baseVm.cu - Int64.ofInt (j : Int) →
      ∀ n, 1 ≤ n → n < rem → (j + n : Int) ≤ baseVm.cu.toInt →
        ∃ sn : PackedIrState, packedSemantics.runState p1 sys n s = .halt .outOfCompute sn.vm ∧
          sn.vm.pc = oocPc (j + n) ∧
          sn.vm.cu = baseVm.cu - Int64.ofInt ((j + n : Nat) : Int) ∧
          sn.vm.frames = baseVm.frames ∧
          sn.vm.mem = baseVm.mem
  | _, 0, _, .done _, _, n, h1, hlt, _ => by omega
  | j, rem + 1, s, @PureTrace.step _ _ _ _ _ _ _ _ s' hstep hrest, hcuEq, n, h1, hlt, hcuLe => by
    have hpos : ¬ s.vm.cu ≤ 0 := by rw [hcuEq]; exact cu_not_le_zero_of_sub (by omega)
    obtain ⟨hst, hpc', hcu', hfr', hmem'⟩ := hstep hpos
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hstepRun : packedSemantics.runState p1 sys (m + 1) s = packedSemantics.runState p1 sys m s' := by
      rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hst]
    rw [hstepRun]
    cases m with
    | zero =>
      rw [PackedSemantics.runState]
      exact ⟨s', rfl, hpc' (by omega), hcu', hfr', hmem'⟩
    | succ m' =>
      obtain ⟨sn, hrun, hp, hc, hf, hm⟩ :=
        pureTrace_lt (hrest hpos) hcu' (m' + 1) (by omega) (by omega) (by omega)
      have ha : j + 1 + (m' + 1) = j + (m' + 1 + 1) := by omega
      exact ⟨sn, hrun, ha ▸ hp, ha ▸ hc, hf, hm⟩

private theorem pureTrace_ooc {p1 : PackedIrProg} {sys : SyscallHandler}
    {oocPc : Nat → Nat} {baseVm : VmState} {R : PackedIrState → Prop} :
    ∀ {j rem : Nat} {s : PackedIrState},
      PureTrace p1 sys oocPc baseVm R j rem s →
      s.vm.cu = baseVm.cu - Int64.ofInt (j : Int) →
      (j : Int) < baseVm.cu.toInt →
      baseVm.cu.toInt < (j + rem : Int) →
      ∀ m, baseVm.cu.toInt.toNat - j ≤ m →
        ∃ sEnd : PackedIrState, packedSemantics.runState p1 sys m s = .halt .outOfCompute sEnd.vm ∧
          sEnd.vm.pc = oocPc baseVm.cu.toInt.toNat ∧
          sEnd.vm.cu = 0 ∧
          sEnd.vm.frames = baseVm.frames ∧
          sEnd.vm.mem = baseVm.mem
  | _, 0, _, .done _, _, hj, hlt, _, _ => by omega
  | j, rem + 1, s, @PureTrace.step _ _ _ _ _ _ _ _ s' hstep hrest, hcuEq, hj, hlt, m, hm => by
    have hpos : ¬ s.vm.cu ≤ 0 := by rw [hcuEq]; exact cu_not_le_zero_of_sub hj
    obtain ⟨hst, hpc', hcu', hfr', hmem'⟩ := hstep hpos
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hstepRun : packedSemantics.runState p1 sys (m' + 1) s = packedSemantics.runState p1 sys m' s' := by
      rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hst]
    rw [hstepRun]
    by_cases hlast : j + 1 = baseVm.cu.toInt.toNat
    · have hcuZ : baseVm.cu - Int64.ofInt ((j + 1 : Nat) : Int) = 0 :=
        int64_sub_zero_of_eq baseVm.cu (j + 1) (by omega)
      have hcu0 : s'.vm.cu = 0 := hcu'.trans hcuZ
      cases m' with
      | zero =>
        rw [PackedSemantics.runState]
        exact ⟨s', rfl, by rw [← hlast]; exact hpc' (by omega), hcu0, hfr', hmem'⟩
      | succ m'' =>
        rw [runState_cu_le_zero p1 sys s' (by rw [hcu0]; decide)]
        exact ⟨s', rfl, by rw [← hlast]; exact hpc' (by omega), hcu0, hfr', hmem'⟩
    · exact pureTrace_ooc (hrest hpos) hcu' (by omega) (by omega) m' (by omega)

/-- Universal `PureTrace` → `PackedStepSim` lifter (handles ALL `cu` and `fuel` regimes in 1 call). -/
theorem sim_pureTrace {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {R : PackedIrState → PackedIrState → Prop}
    {s2 s1 nextSt : PackedIrState} {cost : Nat} {oocPc : Nat → Nat}
    (hcost : 1 ≤ cost) (hcuPos : ¬ s1.vm.cu ≤ 0) (hobs : VmObsEq s2.vm s1.vm)
    (hstep2 : stepPackedIr p2 sys s2 = stepMacroCond s2 cost oocPc nextSt)
    (htrace : PureTrace p1 sys oocPc s1.vm (R nextSt) 0 cost s1) :
    PackedStepSim p2 p1 sys R s2 s1 := by
  obtain ⟨hpcEq, hcuEq, hfrEq, hmemEq⟩ := hobs
  have hcuGt : 0 < s1.vm.cu.toInt := by
    have : ¬ s1.vm.cu.toInt ≤ 0 := fun h => hcuPos (Int64.le_iff_toInt_le.mpr h); omega
  have hcu0 : s1.vm.cu = s1.vm.cu - Int64.ofInt (0 : Nat) := by
    change s1.vm.cu = s1.vm.cu - 0; simp
  have hmax : Nat.max 1 cost = cost := Nat.max_eq_right hcost
  unfold PackedStepSim; rw [hstep2]; dsimp only [stepMacroCond]; rw [hmax, hcuEq]
  by_cases hlt : s1.vm.cu.toInt < (cost : Int)
  · simp only [hlt, ↓reduceIte]
    by_cases hk1 : s1.vm.cu.toInt.toNat ≤ 1
    · simp only [hk1, ↓reduceIte]; intro n
      obtain ⟨sEnd, hrun, hp, hc, hf, hm⟩ := pureTrace_ooc htrace hcu0 hcuGt (by omega) (n + 1) (by omega)
      rw [hrun]; exact ⟨rfl, hp.symm, hc.symm, hfrEq.trans hf.symm, hmemEq.trans hm.symm, fun h => by cases h⟩
    · simp only [hk1, ↓reduceIte]; intro n
      by_cases hle : s1.vm.cu.toInt.toNat - 1 ≤ n
      · simp only [hle, ↓reduceIte]
        obtain ⟨sEnd, hrun, hp, hc, hf, hm⟩ := pureTrace_ooc htrace hcu0 hcuGt (by omega) (n + 1) (by omega)
        rw [hrun]; exact ⟨rfl, hp.symm, hc.symm, hfrEq.trans hf.symm, hmemEq.trans hm.symm, fun h => by cases h⟩
      · simp only [hle, ↓reduceIte]
        obtain ⟨sn, hrun, hp, hc, hf, hm⟩ := pureTrace_lt htrace hcu0 (n + 1) (by omega) (by omega) (by omega)
        rw [hrun]; exact ⟨rfl, by simpa using hp.symm, by simpa using hc.symm,
          hfrEq.trans hf.symm, hmemEq.trans hm.symm, fun h => by cases h⟩
  · simp only [hlt, ↓reduceIte]
    by_cases hc1 : cost ≤ 1
    · simp only [hc1, ↓reduceIte]
      have hcost1 : cost = 1 := by omega
      subst hcost1
      cases htrace with
      | step hstep hrest =>
        obtain ⟨hst, _, _, _, _⟩ := hstep hcuPos
        cases hrest hcuPos with
        | done hR => exact ⟨_, hst, hR⟩
    · simp only [hc1, ↓reduceIte]; intro n
      by_cases hle : cost - 1 ≤ n
      · simp only [hle, ↓reduceIte]
        obtain ⟨sFin, hR, hrun⟩ := pureTrace_ge htrace (by omega) hcu0 (n + 1) (by omega)
        exact ⟨sFin, hR, by rw [hrun]; congr 1; omega⟩
      · simp only [hle, ↓reduceIte]
        obtain ⟨sn, hrun, hp, hc, hf, hm⟩ := pureTrace_lt htrace hcu0 (n + 1) (by omega) (by omega) (by omega)
        rw [hrun]; exact ⟨rfl, by simpa using hp.symm, by simpa using hc.symm,
          hfrEq.trans hf.symm, hmemEq.trans hm.symm, fun h => by cases h⟩

/-! ### 4.1 Pure Register-File Symbolic Stepper (`stepPureSym`, `SymExec`, `symExec_lockstep`) -/

/-- Functional register-file update `rf[r := v]`. -/
@[inline] def rfSet (rf : Reg → UInt64) (r : Reg) (v : UInt64) : Reg → UInt64 :=
  fun q => if q == r then v else rf q

@[simp] theorem rfSet_self (rf : Reg → UInt64) (r : Reg) (v : UInt64) :
    rfSet rf r v r = v := by simp [rfSet]

@[simp] theorem rfSet_ne (rf : Reg → UInt64) {r q : Reg} (v : UInt64) (hne : q ≠ r) :
    rfSet rf r v q = rf q := by simp [rfSet, hne]

/-- Single-slot symbolic step for any pure ALU or conditional/unconditional branch op.
    Returns `some (nextPc, nextRf, writtenReg?, clearedWins)`. -/
def stepPureSym (p : PackedIrProg) (curPc : Nat) (rf : Reg → UInt64) :
    Option (Nat × (Reg → UInt64) × Option Reg × Bool) :=
  match p.getSlot curPc with
  | .alu64Imm aop dst imm =>
    (evalAlu64 p.version aop true (rf dst) (sext32To64 imm)).map fun v =>
      (curPc + 1, rfSet rf dst v, some dst, false)
  | .alu64Reg aop dst src =>
    (evalAlu64 p.version aop false (rf dst) (rf src)).map fun v =>
      (curPc + 1, rfSet rf dst v, some dst, false)
  | .alu32Imm aop dst imm =>
    (evalAlu32 p.version aop true (rf dst) (sext32To64 imm)).map fun v =>
      (curPc + 1, rfSet rf dst v, some dst, false)
  | .alu32Reg aop dst src =>
    (evalAlu32 p.version aop false (rf dst) (rf src)).map fun v =>
      (curPc + 1, rfSet rf dst v, some dst, false)
  | .ja off =>
    some (jumpTargetPc curPc off, rf, none, true)
  | .jcc64Imm c dst off imm =>
    let tgt := if evalJcc64 c (rf dst) (sext32To64 imm) then jumpTargetPc curPc off else curPc + 1
    some (tgt, rf, none, true)
  | .jcc64Reg c dst src off =>
    let tgt := if evalJcc64 c (rf dst) (rf src) then jumpTargetPc curPc off else curPc + 1
    some (tgt, rf, none, true)
  | .jcc32Imm c dst off imm =>
    let tgt := if evalJcc32 c (rf dst) (sext32To64 imm) then jumpTargetPc curPc off else curPc + 1
    some (tgt, rf, none, true)
  | .jcc32Reg c dst src off =>
    let tgt := if evalJcc32 c (rf dst) (rf src) then jumpTargetPc curPc off else curPc + 1
    some (tgt, rf, none, true)
  | _ => none

/-- Multi-step symbolic execution certificate of `rem` pure/branch steps in `p1`,
    verifying interior bounds (`curPc < numSlots`, `curPc ≠ endPc`), `oocPc`, and `writeOk`. -/
def SymExec (p1 : PackedIrProg) (oocPc : Nat → Nat) (writeOk : Reg → Prop)
    (endPc : Nat) : Nat → Nat → Nat → (Reg → UInt64) → (Reg → UInt64) → Prop
  | _, 0, curPc, rf, rfFin => curPc = endPc ∧ rfFin = rf
  | j, rem + 1, curPc, rf, rfFin =>
    curPc < p1.numSlots ∧ curPc ≠ endPc ∧
    ∃ nxtPc rf' w? clr,
      stepPureSym p1 curPc rf = some (nxtPc, rf', w?, clr) ∧
      (rem ≠ 0 → nxtPc = oocPc (j + 1)) ∧
      (∀ w, w? = some w → w.toNat < 10 ∧ writeOk w) ∧
      SymExec p1 oocPc writeOk endPc (j + 1) rem nxtPc rf' rfFin

/-- Helper to construct one `SymExec` step cleanly in rules. -/
theorem SymExec.cons {p1 : PackedIrProg} {oocPc : Nat → Nat} {writeOk : Reg → Prop}
    {endPc j rem curPc nxtPc : Nat} {rf rf' rfFin : Reg → UInt64} {w? : Option Reg} {clr : Bool}
    (hlt : curPc < p1.numSlots) (hne : curPc ≠ endPc)
    (hstep : stepPureSym p1 curPc rf = some (nxtPc, rf', w?, clr))
    (hooc : rem ≠ 0 → nxtPc = oocPc (j + 1))
    (hw : ∀ w, w? = some w → w.toNat < 10 ∧ writeOk w)
    (hrest : SymExec p1 oocPc writeOk endPc (j + 1) rem nxtPc rf' rfFin) :
    SymExec p1 oocPc writeOk endPc j (rem + 1) curPc rf rfFin :=
  ⟨hlt, hne, nxtPc, rf', w?, clr, hstep, hooc, hw, hrest⟩

/-- Pointwise register-file agreement on `live[pc]` (and all `r ≥ 11`). -/
def RfLiveAgree (live : ByteArray) (n pc : Nat) (rf2 rf1 : Reg → UInt64) : Prop :=
  (∀ r : Reg, r.toNat < 11 → (getSlotLive live n pc &&& regBit r) ≠ 0 → rf2 r = rf1 r) ∧
  (∀ r : Reg, 11 ≤ r.toNat → rf2 r = rf1 r)

private theorem rfLiveAgree_getReg {live : ByteArray} {n pc : Nat} {rf2 rf1 : Reg → UInt64}
    (hag : RfLiveAgree live n pc rf2 rf1) (r : Reg)
    (hsub : r.toNat < 11 → maskSub (regBit r) (getSlotLive live n pc)) :
    rf2 r = rf1 r := by
  by_cases hr : r.toNat < 11
  · apply hag.1 r hr
    apply regBit_live_of_maskSub hr (hsub hr)
    rw [regBit_ne_zero_iff r (regBit r) hr]
    unfold regBit IrOpView.regBit; simp only [hr, ↓reduceIte]
    have hsh : ((1 : UInt16) <<< r.toUInt16).toBitVec.getLsbD r.toNat =
        (1#16 <<< (r.toUInt16.toBitVec.toNat % 16)).getLsbD r.toNat := rfl
    rw [hsh, BitVec.getLsbD_shiftLeft]
    have hrMod : r.toUInt16.toBitVec.toNat % 16 = r.toNat := by
      change r.toNat % 16 = r.toNat; exact Nat.mod_eq_of_lt (by omega)
    rw [hrMod]; simp [show r.toNat < 16 by omega]
  · exact hag.2 r (by omega)

private theorem maskSub_req_use_smr {u d outM cur : UInt16}
    (h : maskSub ((u ||| (outM &&& ~~~d)) &&& allRegsMask) cur)
    (hu : (u &&& allRegsMask) = u) : maskSub u cur := by
  have h1 : maskSub u ((u ||| (outM &&& ~~~d)) &&& allRegsMask) := by
    unfold maskSub; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hui := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) hu
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hui ⊢
    cases hu' : u.toBitVec.getLsbD i
    · simp
    · rw [hu'] at hui; simp at hui; simp [hui]
  exact maskSub_trans h1 h

private theorem maskSub_req_out_smr {u d outM cur : UInt16}
    (h : maskSub ((u ||| (outM &&& ~~~d)) &&& allRegsMask) cur)
    (ho : (outM &&& allRegsMask) = outM) : maskSub (outM &&& ~~~d) cur := by
  have h1 : maskSub (outM &&& ~~~d) ((u ||| (outM &&& ~~~d)) &&& allRegsMask) := by
    unfold maskSub; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hoi := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) ho
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, UInt16.toBitVec_not,
               BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not] at hoi ⊢
    cases ha : outM.toBitVec.getLsbD i
    · simp
    · rw [ha] at hoi; simp at hoi; cases d.toBitVec.getLsbD i <;> simp [hoi, hi]
  exact maskSub_trans h1 h

private theorem getSlotLive_allRegs_smr (live : ByteArray) (n pc : Nat) :
    (getSlotLive live n pc &&& allRegsMask) = getSlotLive live n pc := by
  unfold getSlotLive; split
  · apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
    simp only [UInt16.toBitVec_and, BitVec.getLsbD_and]; cases allRegsMask.toBitVec.getLsbD i <;> simp
  · rfl

private theorem u16_or_allRegs_smr {a b : UInt16}
    (ha : (a &&& allRegsMask) = a) (hb : (b &&& allRegsMask) = b) :
    ((a ||| b) &&& allRegsMask) = (a ||| b) := by
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
  have hao := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) ha
  have hbo := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) hb
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hao hbo ⊢
  cases hm : allRegsMask.toBitVec.getLsbD i
  · rw [hm] at hao hbo; cases h1 : a.toBitVec.getLsbD i <;> cases h2 : b.toBitVec.getLsbD i <;> simp [h1, h2] at hao hbo ⊢
  · simp

private theorem rfLiveAgree_setReg_smr {live : ByteArray} {n pc1 pc2 : Nat}
    {rf2 rf1 : Reg → UInt64} {dst : Reg} {v : UInt64}
    (hdst : dst.toNat < 10)
    (hsub : maskSub (getSlotLive live n pc2 &&& ~~~regBit dst) (getSlotLive live n pc1))
    (hag : RfLiveAgree live n pc1 rf2 rf1) :
    RfLiveAgree live n pc2 (rfSet rf2 dst v) (rfSet rf1 dst v) := by
  refine ⟨fun r hr hbit => ?_, fun r hr => ?_⟩
  · by_cases heq : r = dst
    · subst heq; simp [rfSet]
    · simp only [rfSet, heq, beq_iff_eq, ↓reduceIte]
      exact hag.1 r hr (regBit_live_of_maskSub hr hsub ((regBit_test_and_not_def r dst _ hr heq).mpr hbit))
  · have hne : r ≠ dst := fun h => by subst h; omega
    simp only [rfSet, hne, beq_iff_eq, ↓reduceIte]; exact hag.2 r hr

/-- **Single-Step Symbolic Congruence (`stepPureSym_congr`):**
    If `rf2` and `rf1` agree on `live[curPc]`, then `stepPureSym` takes the EXACT SAME branch/result
    on `rf2` and `rf1` and preserves `RfLiveAgree` to `nxtPc`! -/
private theorem stepPureSym_congr {p1 : PackedIrProg} {exitMask : UInt16} {live : ByteArray}
    {curPc nxtPc : Nat} {rf2 rf1 rf1' : Reg → UInt64} {w? : Option Reg} {clr : Bool}
    (hlive : maskSub (slotLiveReq p1 exitMask live curPc) (getSlotLive live p1.numSlots curPc))
    (hag : RfLiveAgree live p1.numSlots curPc rf2 rf1)
    (hstep1 : stepPureSym p1 curPc rf1 = some (nxtPc, rf1', w?, clr))
    (hw : ∀ w, w? = some w → w.toNat < 10) :
    ∃ rf2', stepPureSym p1 curPc rf2 = some (nxtPc, rf2', w?, clr) ∧
      RfLiveAgree live p1.numSlots nxtPc rf2' rf1' ∧
      (∀ r, (∀ w, w? = some w → r ≠ w) → rf2' r = rf2 r ∧ rf1' r = rf1 r) := by
  unfold stepPureSym at hstep1 ⊢
  unfold slotLiveReq liveSlotUseDef at hlive
  generalize hop : p1.getSlot curPc = op at hstep1 hlive ⊢
  cases op with
  | alu64Imm aop dst imm =>
    dsimp only [IrOpView.slotSpan] at hlive hstep1 ⊢
    cases hv : evalAlu64 p1.version aop true (rf1 dst) (sext32To64 imm) with
    | none => rw [hv] at hstep1; cases hstep1
    | some v =>
      rw [hv] at hstep1; injection hstep1 with h1; cases h1
      have hdst : dst.toNat < 10 := hw dst rfl
      have hsub : maskSub (getSlotLive live p1.numSlots (curPc + 1) &&& ~~~regBit dst)
          (getSlotLive live p1.numSlots curPc) := by
        by_cases hm : (aop == .mov) = true
        · simp only [hm, ↓reduceIte] at hlive
          exact maskSub_req_out_smr hlive (getSlotLive_allRegs_smr live p1.numSlots (curPc + 1))
        · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hlive
          exact maskSub_req_out_smr hlive (getSlotLive_allRegs_smr live p1.numSlots (curPc + 1))
      have heval2 : evalAlu64 p1.version aop true (rf2 dst) (sext32To64 imm) = some v := by
        by_cases hm : aop = .mov
        · subst hm; exact hv
        · have hmF : (aop == .mov) = false := by cases aop <;> first | rfl | exact absurd rfl hm
          simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hlive
          have hdEq : rf2 dst = rf1 dst :=
            rfLiveAgree_getReg hag dst (fun _ => maskSub_req_use_smr hlive (regBit_and_allRegs dst))
          rw [hdEq]; exact hv
      rw [heval2]
      exact ⟨rfSet rf2 dst v, rfl, rfLiveAgree_setReg_smr hdst hsub hag,
        fun r hne => ⟨rfSet_ne rf2 v (hne dst rfl), rfSet_ne rf1 v (hne dst rfl)⟩⟩
  | alu64Reg aop dst src =>
    dsimp only [IrOpView.slotSpan] at hlive hstep1 ⊢
    cases hv : evalAlu64 p1.version aop false (rf1 dst) (rf1 src) with
    | none => rw [hv] at hstep1; cases hstep1
    | some v =>
      rw [hv] at hstep1; injection hstep1 with h1; cases h1
      have hdst : dst.toNat < 10 := hw dst rfl
      have hsub : maskSub (getSlotLive live p1.numSlots (curPc + 1) &&& ~~~regBit dst)
          (getSlotLive live p1.numSlots curPc) := by
        split at hlive
        · exact maskSub_req_out_smr hlive (getSlotLive_allRegs_smr _ _ _)
        · split at hlive <;> exact maskSub_req_out_smr hlive (getSlotLive_allRegs_smr _ _ _)
      have heval2 : evalAlu64 p1.version aop false (rf2 dst) (rf2 src) = some v := by
        by_cases hm : aop = .mov
        · subst hm
          have hmv : (AluOp.mov == .mov) = true := rfl
          simp only [hmv, ↓reduceIte] at hlive
          have hsEq : rf2 src = rf1 src :=
            rfLiveAgree_getReg hag src (fun _ => maskSub_req_use_smr hlive (regBit_and_allRegs src))
          simpa [evalAlu64, hsEq] using hv
        · by_cases hn : aop = .neg
          · subst hn
            have hmF : (AluOp.neg == .mov) = false := rfl
            have hnT : (AluOp.neg == .neg) = true := rfl
            simp only [hmF, hnT, Bool.false_eq_true, ↓reduceIte] at hlive
            have hdEq : rf2 dst = rf1 dst :=
              rfLiveAgree_getReg hag dst (fun _ => maskSub_req_use_smr hlive (regBit_and_allRegs dst))
            simpa [evalAlu64, hdEq] using hv
          · have hmF : (aop == .mov) = false := by cases aop <;> first | rfl | exact absurd rfl hm
            have hnF : (aop == .neg) = false := by cases aop <;> first | rfl | exact absurd rfl hn
            simp only [hmF, hnF, Bool.false_eq_true, ↓reduceIte] at hlive
            have hu := maskSub_req_use_smr hlive (u16_or_allRegs_smr (regBit_and_allRegs dst) (regBit_and_allRegs src))
            have hdEq : rf2 dst = rf1 dst :=
              rfLiveAgree_getReg hag dst (fun _ => maskSub_trans (maskSub_or_left _ _) hu)
            have hsEq : rf2 src = rf1 src :=
              rfLiveAgree_getReg hag src (fun _ => maskSub_trans (maskSub_or_right _ _) hu)
            rw [hdEq, hsEq]; exact hv
      rw [heval2]
      exact ⟨rfSet rf2 dst v, rfl, rfLiveAgree_setReg_smr hdst hsub hag,
        fun r hne => ⟨rfSet_ne rf2 v (hne dst rfl), rfSet_ne rf1 v (hne dst rfl)⟩⟩
  | alu32Imm aop dst imm =>
    dsimp only [IrOpView.slotSpan] at hlive hstep1 ⊢
    cases hv : evalAlu32 p1.version aop true (rf1 dst) (sext32To64 imm) with
    | none => rw [hv] at hstep1; cases hstep1
    | some v =>
      rw [hv] at hstep1; injection hstep1 with h1; cases h1
      have hdst : dst.toNat < 10 := hw dst rfl
      have hsub : maskSub (getSlotLive live p1.numSlots (curPc + 1) &&& ~~~regBit dst)
          (getSlotLive live p1.numSlots curPc) := by
        split at hlive <;> exact maskSub_req_out_smr hlive (getSlotLive_allRegs_smr _ _ _)
      have heval2 : evalAlu32 p1.version aop true (rf2 dst) (sext32To64 imm) = some v := by
        by_cases hm : aop = .mov
        · subst hm; exact hv
        · have hmF : (aop == .mov) = false := by cases aop <;> first | rfl | exact absurd rfl hm
          simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hlive
          have hdEq : rf2 dst = rf1 dst :=
            rfLiveAgree_getReg hag dst (fun _ => maskSub_req_use_smr hlive (regBit_and_allRegs dst))
          rw [hdEq]; exact hv
      rw [heval2]
      exact ⟨rfSet rf2 dst v, rfl, rfLiveAgree_setReg_smr hdst hsub hag,
        fun r hne => ⟨rfSet_ne rf2 v (hne dst rfl), rfSet_ne rf1 v (hne dst rfl)⟩⟩
  | alu32Reg aop dst src =>
    dsimp only [IrOpView.slotSpan] at hlive hstep1 ⊢
    cases hv : evalAlu32 p1.version aop false (rf1 dst) (rf1 src) with
    | none => rw [hv] at hstep1; cases hstep1
    | some v =>
      rw [hv] at hstep1; injection hstep1 with h1; cases h1
      have hdst : dst.toNat < 10 := hw dst rfl
      have hsub : maskSub (getSlotLive live p1.numSlots (curPc + 1) &&& ~~~regBit dst)
          (getSlotLive live p1.numSlots curPc) := by
        split at hlive
        · exact maskSub_req_out_smr hlive (getSlotLive_allRegs_smr _ _ _)
        · split at hlive <;> exact maskSub_req_out_smr hlive (getSlotLive_allRegs_smr _ _ _)
      have heval2 : evalAlu32 p1.version aop false (rf2 dst) (rf2 src) = some v := by
        by_cases hm : aop = .mov
        · subst hm
          have hmv : (AluOp.mov == .mov) = true := rfl
          simp only [hmv, ↓reduceIte] at hlive
          have hsEq : rf2 src = rf1 src :=
            rfLiveAgree_getReg hag src (fun _ => maskSub_req_use_smr hlive (regBit_and_allRegs src))
          simpa [evalAlu32, hsEq] using hv
        · by_cases hn : aop = .neg
          · subst hn
            have hmF : (AluOp.neg == .mov) = false := rfl
            have hnT : (AluOp.neg == .neg) = true := rfl
            simp only [hmF, hnT, Bool.false_eq_true, ↓reduceIte] at hlive
            have hdEq : rf2 dst = rf1 dst :=
              rfLiveAgree_getReg hag dst (fun _ => maskSub_req_use_smr hlive (regBit_and_allRegs dst))
            simpa [evalAlu32, hdEq] using hv
          · have hmF : (aop == .mov) = false := by cases aop <;> first | rfl | exact absurd rfl hm
            have hnF : (aop == .neg) = false := by cases aop <;> first | rfl | exact absurd rfl hn
            simp only [hmF, hnF, Bool.false_eq_true, ↓reduceIte] at hlive
            have hu := maskSub_req_use_smr hlive (u16_or_allRegs_smr (regBit_and_allRegs dst) (regBit_and_allRegs src))
            have hdEq : rf2 dst = rf1 dst :=
              rfLiveAgree_getReg hag dst (fun _ => maskSub_trans (maskSub_or_left _ _) hu)
            have hsEq : rf2 src = rf1 src :=
              rfLiveAgree_getReg hag src (fun _ => maskSub_trans (maskSub_or_right _ _) hu)
            rw [hdEq, hsEq]; exact hv
      rw [heval2]
      exact ⟨rfSet rf2 dst v, rfl, rfLiveAgree_setReg_smr hdst hsub hag,
        fun r hne => ⟨rfSet_ne rf2 v (hne dst rfl), rfSet_ne rf1 v (hne dst rfl)⟩⟩
  | ja off =>
    dsimp only at hlive hstep1 ⊢; injection hstep1 with h1; cases h1
    have hout := maskSub_req_out_smr hlive (getSlotLive_allRegs_smr live p1.numSlots (jumpTargetPc curPc off))
    have hnot0 : (getSlotLive live p1.numSlots (jumpTargetPc curPc off) &&& ~~~(0 : UInt16)) =
        getSlotLive live p1.numSlots (jumpTargetPc curPc off) := by
      apply UInt16.eq_of_toBitVec_eq; simp
    rw [hnot0] at hout
    exact ⟨rf2, rfl, ⟨fun r hr hb => hag.1 r hr (regBit_live_of_maskSub hr hout hb), hag.2⟩,
      fun _ _ => ⟨rfl, rfl⟩⟩
  | jcc64Imm c dst off imm =>
    dsimp only at hlive hstep1 ⊢; injection hstep1 with h1; cases h1
    have hdEq : rf2 dst = rf1 dst :=
      rfLiveAgree_getReg hag dst (fun _ => maskSub_req_use_smr hlive (regBit_and_allRegs dst))
    have hout := maskSub_req_out_smr hlive
      (u16_or_allRegs_smr (getSlotLive_allRegs_smr _ _ _) (getSlotLive_allRegs_smr _ _ _))
    have hnot0 : ((getSlotLive live p1.numSlots (jumpTargetPc curPc off) |||
        getSlotLive live p1.numSlots (curPc + 1)) &&& ~~~(0 : UInt16)) =
        (getSlotLive live p1.numSlots (jumpTargetPc curPc off) |||
        getSlotLive live p1.numSlots (curPc + 1)) := by apply UInt16.eq_of_toBitVec_eq; simp
    rw [hnot0] at hout
    have hsubNxt : maskSub (getSlotLive live p1.numSlots
        (if evalJcc64 c (rf1 dst) (sext32To64 imm) then jumpTargetPc curPc off else curPc + 1))
        (getSlotLive live p1.numSlots curPc) := by
      split
      · exact maskSub_trans (maskSub_or_left _ _) hout
      · exact maskSub_trans (maskSub_or_right _ _) hout
    rw [hdEq]
    exact ⟨rf2, rfl, ⟨fun r hr hb => hag.1 r hr (regBit_live_of_maskSub hr hsubNxt hb), hag.2⟩,
      fun _ _ => ⟨rfl, rfl⟩⟩
  | jcc32Imm c dst off imm =>
    dsimp only at hlive hstep1 ⊢; injection hstep1 with h1; cases h1
    have hdEq : rf2 dst = rf1 dst :=
      rfLiveAgree_getReg hag dst (fun _ => maskSub_req_use_smr hlive (regBit_and_allRegs dst))
    have hout := maskSub_req_out_smr hlive
      (u16_or_allRegs_smr (getSlotLive_allRegs_smr _ _ _) (getSlotLive_allRegs_smr _ _ _))
    have hnot0 : ((getSlotLive live p1.numSlots (jumpTargetPc curPc off) |||
        getSlotLive live p1.numSlots (curPc + 1)) &&& ~~~(0 : UInt16)) =
        (getSlotLive live p1.numSlots (jumpTargetPc curPc off) |||
        getSlotLive live p1.numSlots (curPc + 1)) := by apply UInt16.eq_of_toBitVec_eq; simp
    rw [hnot0] at hout
    have hsubNxt : maskSub (getSlotLive live p1.numSlots
        (if evalJcc32 c (rf1 dst) (sext32To64 imm) then jumpTargetPc curPc off else curPc + 1))
        (getSlotLive live p1.numSlots curPc) := by
      split
      · exact maskSub_trans (maskSub_or_left _ _) hout
      · exact maskSub_trans (maskSub_or_right _ _) hout
    rw [hdEq]
    exact ⟨rf2, rfl, ⟨fun r hr hb => hag.1 r hr (regBit_live_of_maskSub hr hsubNxt hb), hag.2⟩,
      fun _ _ => ⟨rfl, rfl⟩⟩
  | jcc64Reg c dst src off =>
    dsimp only at hlive hstep1 ⊢; injection hstep1 with h1; cases h1
    have hu := maskSub_req_use_smr hlive (u16_or_allRegs_smr (regBit_and_allRegs dst) (regBit_and_allRegs src))
    have hdEq : rf2 dst = rf1 dst :=
      rfLiveAgree_getReg hag dst (fun _ => maskSub_trans (maskSub_or_left _ _) hu)
    have hsEq : rf2 src = rf1 src :=
      rfLiveAgree_getReg hag src (fun _ => maskSub_trans (maskSub_or_right _ _) hu)
    have hout := maskSub_req_out_smr hlive
      (u16_or_allRegs_smr (getSlotLive_allRegs_smr _ _ _) (getSlotLive_allRegs_smr _ _ _))
    have hnot0 : ((getSlotLive live p1.numSlots (jumpTargetPc curPc off) |||
        getSlotLive live p1.numSlots (curPc + 1)) &&& ~~~(0 : UInt16)) =
        (getSlotLive live p1.numSlots (jumpTargetPc curPc off) |||
        getSlotLive live p1.numSlots (curPc + 1)) := by apply UInt16.eq_of_toBitVec_eq; simp
    rw [hnot0] at hout
    have hsubNxt : maskSub (getSlotLive live p1.numSlots
        (if evalJcc64 c (rf1 dst) (rf1 src) then jumpTargetPc curPc off else curPc + 1))
        (getSlotLive live p1.numSlots curPc) := by
      split
      · exact maskSub_trans (maskSub_or_left _ _) hout
      · exact maskSub_trans (maskSub_or_right _ _) hout
    rw [hdEq, hsEq]
    exact ⟨rf2, rfl, ⟨fun r hr hb => hag.1 r hr (regBit_live_of_maskSub hr hsubNxt hb), hag.2⟩,
      fun _ _ => ⟨rfl, rfl⟩⟩
  | jcc32Reg c dst src off =>
    dsimp only at hlive hstep1 ⊢; injection hstep1 with h1; cases h1
    have hu := maskSub_req_use_smr hlive (u16_or_allRegs_smr (regBit_and_allRegs dst) (regBit_and_allRegs src))
    have hdEq : rf2 dst = rf1 dst :=
      rfLiveAgree_getReg hag dst (fun _ => maskSub_trans (maskSub_or_left _ _) hu)
    have hsEq : rf2 src = rf1 src :=
      rfLiveAgree_getReg hag src (fun _ => maskSub_trans (maskSub_or_right _ _) hu)
    have hout := maskSub_req_out_smr hlive
      (u16_or_allRegs_smr (getSlotLive_allRegs_smr _ _ _) (getSlotLive_allRegs_smr _ _ _))
    have hnot0 : ((getSlotLive live p1.numSlots (jumpTargetPc curPc off) |||
        getSlotLive live p1.numSlots (curPc + 1)) &&& ~~~(0 : UInt16)) =
        (getSlotLive live p1.numSlots (jumpTargetPc curPc off) |||
        getSlotLive live p1.numSlots (curPc + 1)) := by apply UInt16.eq_of_toBitVec_eq; simp
    rw [hnot0] at hout
    have hsubNxt : maskSub (getSlotLive live p1.numSlots
        (if evalJcc32 c (rf1 dst) (rf1 src) then jumpTargetPc curPc off else curPc + 1))
        (getSlotLive live p1.numSlots curPc) := by
      split
      · exact maskSub_trans (maskSub_or_left _ _) hout
      · exact maskSub_trans (maskSub_or_right _ _) hout
    rw [hdEq, hsEq]
    exact ⟨rf2, rfl, ⟨fun r hr hb => hag.1 r hr (regBit_live_of_maskSub hr hsubNxt hb), hag.2⟩,
      fun _ _ => ⟨rfl, rfl⟩⟩
  | _ => cases hstep1

/-- **Universal Lockstep Congruence of `SymExec` (`symExec_lockstep`):**
    Automatically proves ONCE for ALL pure & diamond rules that:
    1. `rem2 = rem1` (identical CU cost on `s2` and `s1`),
    2. `ooc2 (j + k) = ooc1 (j + k)` on every strictly intermediate step `1 ≤ k < rem1`,
    3. `RfLiveAgree live n endPc rf2Fin rf1Fin` (full live register agreement at exit!),
    4. Every register `r` with `¬ writeOk r` is completely preserved (`rf2Fin r = rf2 r ∧ rf1Fin r = rf1 r`). -/
private theorem symExec_lockstep {p1 : PackedIrProg} {exitMask : UInt16} {live : ByteArray}
    {ooc2 ooc1 : Nat → Nat} {writeOk : Reg → Prop} {endPc : Nat}
    (hlive : ∀ q < p1.numSlots, maskSub (slotLiveReq p1 exitMask live q) (getSlotLive live p1.numSlots q)) :
    ∀ {j rem2 rem1 curPc : Nat} {rf2 rf1 rf2Fin rf1Fin : Reg → UInt64},
      SymExec p1 ooc2 writeOk endPc j rem2 curPc rf2 rf2Fin →
      SymExec p1 ooc1 writeOk endPc j rem1 curPc rf1 rf1Fin →
      RfLiveAgree live p1.numSlots curPc rf2 rf1 →
      rem2 = rem1 ∧
      (∀ k, 1 ≤ k → k < rem1 → ooc2 (j + k) = ooc1 (j + k)) ∧
      RfLiveAgree live p1.numSlots endPc rf2Fin rf1Fin ∧
      (∀ r, ¬ writeOk r → rf2Fin r = rf2 r ∧ rf1Fin r = rf1 r)
  | _, 0, 0, _, _, _, _, _, ⟨_, rfl⟩, ⟨rfl, rfl⟩, hag =>
    ⟨rfl, fun _ h1 h2 => by omega, hag, fun _ _ => ⟨rfl, rfl⟩⟩
  | _, 0, _ + 1, _, _, _, _, _, ⟨heq, _⟩, ⟨_, hne, _⟩, _ => absurd heq hne
  | _, _ + 1, 0, _, _, _, _, _, ⟨_, hne, _⟩, ⟨heq, _⟩, _ => absurd heq hne
  | j, rem2 + 1, rem1 + 1, curPc, rf2, rf1, rf2Fin, rf1Fin,
    ⟨_, _, nxt2, rf2', w2?, clr2, hst2, hooc2, _, hrest2⟩,
    ⟨hlt1, _, nxt1, rf1', w1?, clr1, hst1, hooc1, hw1, hrest1⟩, hag => by
    obtain ⟨rf2b, hst2b, hag', hpres⟩ :=
      stepPureSym_congr (hlive curPc hlt1) hag hst1 (fun w hw => (hw1 w hw).1)
    rw [hst2b] at hst2; injection hst2 with heq; cases heq
    obtain ⟨hrem, hooc, hagFin, hpresFin⟩ := symExec_lockstep hlive hrest2 hrest1 hag'
    refine ⟨congrArg Nat.succ hrem, fun k hk1 hklt => ?_, hagFin, fun r hnw => ?_⟩
    · by_cases hk : k = 1
      · subst hk; rw [← hooc2 (by omega), ← hooc1 (by omega)]
      · have := hooc (k - 1) (by omega) (by omega)
        have ha : j + 1 + (k - 1) = j + k := by omega
        rwa [ha] at this
    · have h1 := hpresFin r hnw
      have h2 := hpres r (fun w hw heq => hnw (heq ▸ (hw1 w hw).2))
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Concrete 1-step soundness of `stepPureSym` against `stepPackedIr`. -/
private theorem stepPureSym_stepPackedIr {p1 : PackedIrProg} {sys : SyscallHandler}
    {s : PackedIrState} {nxtPc : Nat} {rf' : Reg → UInt64} {w? : Option Reg} {clr : Bool}
    (hcu : ¬ s.vm.cu ≤ 0) (hlt : s.vm.pc < p1.numSlots)
    (hcold : ¬ (s.coldMidBlock && !p1.isLeader s.vm.pc) = true)
    (hwf : RegsWf s.vm) (hval : PackedIrStateValid s)
    (hstep : stepPureSym p1 s.vm.pc s.vm.getReg = some (nxtPc, rf', w?, clr))
    (hw : ∀ w, w? = some w → w.toNat < 10) :
    ∃ s', stepPackedIr p1 sys s = .cont s' ∧
      s'.vm.pc = nxtPc ∧
      s'.vm.cu = s.vm.cu - 1 ∧
      s'.vm.frames = s.vm.frames ∧
      s'.vm.mem = s.vm.mem ∧
      s'.vm.faultVaddr = s.vm.faultVaddr ∧
      s'.vm.faultLen = s.vm.faultLen ∧
      s'.vm.faultKind = s.vm.faultKind ∧
      s'.vm.returnData = s.vm.returnData ∧
      s'.vm.returnProgramId = s.vm.returnProgramId ∧
      s'.vm.regs.size = s.vm.regs.size ∧
      (∀ i, 11 ≤ i → i < s.vm.regs.size → s'.vm.regs[i]! = s.vm.regs[i]!) ∧
      s'.vm.getReg = rf' ∧
      s'.coldMidBlock = false ∧
      RegsWf s'.vm ∧
      PackedIrStateValid s' := by
  have hnorm : stepPackedIr p1 sys s = stepOpView p1 sys (p1.getSlot s.vm.pc) { s with coldMidBlock := false } false := by
    unfold stepPackedIr; simp only [hcu, show ¬ s.vm.pc ≥ p1.numSlots by omega, hcold, Bool.false_eq_true, ↓reduceIte]
  rw [hnorm]
  unfold stepPureSym at hstep
  have hmkSet : ∀ (dst : Reg) (v : UInt64), dst.toNat < 10 →
      let s' := ({ s with vm := { s.vm with cu := s.vm.cu - 1 }, coldMidBlock := false } : PackedIrState).setReg dst v (s.vm.pc + 1)
      s'.vm.pc = s.vm.pc + 1 ∧ s'.vm.cu = s.vm.cu - 1 ∧ s'.vm.frames = s.vm.frames ∧
      s'.vm.mem = s.vm.mem ∧ s'.vm.faultVaddr = s.vm.faultVaddr ∧ s'.vm.faultLen = s.vm.faultLen ∧
      s'.vm.faultKind = s.vm.faultKind ∧ s'.vm.returnData = s.vm.returnData ∧
      s'.vm.returnProgramId = s.vm.returnProgramId ∧ s'.vm.regs.size = s.vm.regs.size ∧
      (∀ i, 11 ≤ i → i < s.vm.regs.size → s'.vm.regs[i]! = s.vm.regs[i]!) ∧
      s'.vm.getReg = rfSet s.vm.getReg dst v ∧ s'.coldMidBlock = false ∧
      RegsWf s'.vm ∧ PackedIrStateValid s' := by
    intro dst v hdst
    have hget : (({ s with vm := { s.vm with cu := s.vm.cu - 1 }, coldMidBlock := false } : PackedIrState).setReg dst v (s.vm.pc + 1)).vm.getReg =
        rfSet s.vm.getReg dst v := by
      funext q; by_cases hq : q = dst
      · subst hq
        change (s.vm.setReg q v).getReg q = rfSet s.vm.getReg q v q
        simp [rfSet, vmState_getReg_setReg_self s.vm q v (by unfold RegsWf at hwf; omega)]
      · change (s.vm.setReg dst v).getReg q = rfSet s.vm.getReg dst v q
        simp [rfSet, hq, vmState_getReg_setReg_ne s.vm dst q v hq]
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, array_set_bang_size _ _ _,
      fun i hi hlti => getElem_bang_set_bang_ne _ _ _ _ (by omega),
      hget, rfl,
      setReg_preserves_regsWf _ _ _ hwf,
      PackedIrState.valid_setReg (PackedIrState.valid_of_vm_update hval rfl (memLayoutEq_refl _)) dst v (s.vm.pc + 1)⟩
  have hmkClr : ∀ (tgt : Nat),
      let s' := PackedIrState.clearWins { s.vm with cu := s.vm.cu - 1, pc := tgt } false
      s'.vm.pc = tgt ∧ s'.vm.cu = s.vm.cu - 1 ∧ s'.vm.frames = s.vm.frames ∧
      s'.vm.mem = s.vm.mem ∧ s'.vm.faultVaddr = s.vm.faultVaddr ∧ s'.vm.faultLen = s.vm.faultLen ∧
      s'.vm.faultKind = s.vm.faultKind ∧ s'.vm.returnData = s.vm.returnData ∧
      s'.vm.returnProgramId = s.vm.returnProgramId ∧ s'.vm.regs.size = s.vm.regs.size ∧
      (∀ i, 11 ≤ i → i < s.vm.regs.size → s'.vm.regs[i]! = s.vm.regs[i]!) ∧
      s'.vm.getReg = s.vm.getReg ∧ s'.coldMidBlock = false ∧
      RegsWf s'.vm ∧ PackedIrStateValid s' := fun tgt =>
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, rfl, rfl, hwf,
     PackedIrState.valid_clearWins _ false⟩
  cases hop : p1.getSlot s.vm.pc <;> rw [hop] at hstep <;> dsimp only at hstep
  case alu64Imm aop dst imm =>
    cases hv : evalAlu64 p1.version aop true (s.vm.getReg dst) (sext32To64 imm) with
    | none => rw [hv] at hstep; cases hstep
    | some v =>
      rw [hv] at hstep; injection hstep with h1; cases h1
      have hv' : evalAlu64 p1.version aop true ({ s.vm with cu := s.vm.cu - 1 }.getReg dst) (sext32To64 imm) = some v := hv
      exact ⟨_, by simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv'], hmkSet dst v (hw dst rfl)⟩
  case alu64Reg aop dst src =>
    cases hv : evalAlu64 p1.version aop false (s.vm.getReg dst) (s.vm.getReg src) with
    | none => rw [hv] at hstep; cases hstep
    | some v =>
      rw [hv] at hstep; injection hstep with h1; cases h1
      have hv' : evalAlu64 p1.version aop false ({ s.vm with cu := s.vm.cu - 1 }.getReg dst) ({ s.vm with cu := s.vm.cu - 1 }.getReg src) = some v := hv
      exact ⟨_, by simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv'], hmkSet dst v (hw dst rfl)⟩
  case alu32Imm aop dst imm =>
    cases hv : evalAlu32 p1.version aop true (s.vm.getReg dst) (sext32To64 imm) with
    | none => rw [hv] at hstep; cases hstep
    | some v =>
      rw [hv] at hstep; injection hstep with h1; cases h1
      have hv' : evalAlu32 p1.version aop true ({ s.vm with cu := s.vm.cu - 1 }.getReg dst) (sext32To64 imm) = some v := hv
      exact ⟨_, by simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv'], hmkSet dst v (hw dst rfl)⟩
  case alu32Reg aop dst src =>
    cases hv : evalAlu32 p1.version aop false (s.vm.getReg dst) (s.vm.getReg src) with
    | none => rw [hv] at hstep; cases hstep
    | some v =>
      rw [hv] at hstep; injection hstep with h1; cases h1
      have hv' : evalAlu32 p1.version aop false ({ s.vm with cu := s.vm.cu - 1 }.getReg dst) ({ s.vm with cu := s.vm.cu - 1 }.getReg src) = some v := hv
      exact ⟨_, by simp only [stepOpView, IrOpView.slotSpan, Bool.false_and, hv'], hmkSet dst v (hw dst rfl)⟩
  case ja off =>
    injection hstep with h1; cases h1
    exact ⟨_, by simp [stepOpView], hmkClr _⟩
  case jcc64Imm c dst off imm =>
    injection hstep with h1; cases h1
    exact ⟨_, by simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]; rfl, hmkClr _⟩
  case jcc64Reg c dst src off =>
    injection hstep with h1; cases h1
    exact ⟨_, by simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]; rfl, hmkClr _⟩
  case jcc32Imm c dst off imm =>
    injection hstep with h1; cases h1
    exact ⟨_, by simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]; rfl, hmkClr _⟩
  case jcc32Reg c dst src off =>
    injection hstep with h1; cases h1
    exact ⟨_, by simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]; rfl, hmkClr _⟩
  all_goals cases hstep

/-- Concrete end-state invariant preserved by `symExec_to_pureTrace`. -/
private structure SymEndInv (baseVm : VmState) (endPc endStep : Nat)
    (rfFin : Reg → UInt64) (sFin : PackedIrState) : Prop where
  pcEq     : sFin.vm.pc = endPc
  cuEq     : sFin.vm.cu = baseVm.cu - Int64.ofInt (endStep : Int)
  framesEq : sFin.vm.frames = baseVm.frames
  memEq    : sFin.vm.mem = baseVm.mem
  fvEq     : sFin.vm.faultVaddr = baseVm.faultVaddr
  flEq     : sFin.vm.faultLen = baseVm.faultLen
  fkEq     : sFin.vm.faultKind = baseVm.faultKind
  rdEq     : sFin.vm.returnData = baseVm.returnData
  rpEq     : sFin.vm.returnProgramId = baseVm.returnProgramId
  rSzEq    : sFin.vm.regs.size = baseVm.regs.size
  rHiEq    : ∀ i, 11 ≤ i → i < baseVm.regs.size → sFin.vm.regs[i]! = baseVm.regs[i]!
  getRegEq : sFin.vm.getReg = rfFin
  coldF    : sFin.coldMidBlock = false
  wf       : RegsWf sFin.vm
  valid    : PackedIrStateValid sFin

private theorem symExec_to_pureTrace {p1 : PackedIrProg} {sys : SyscallHandler}
    {ooc1 ooc2 : Nat → Nat} {writeOk : Reg → Prop} {endPc : Nat} {baseVm : VmState} :
    ∀ {j rem curPc : Nat} {s : PackedIrState} {rfFin : Reg → UInt64},
      SymExec p1 ooc1 writeOk endPc j rem curPc s.vm.getReg rfFin →
      (∀ k, 1 ≤ k → k < rem → ooc2 (j + k) = ooc1 (j + k)) →
      s.vm.pc = curPc →
      s.vm.cu = baseVm.cu - Int64.ofInt (j : Int) →
      s.vm.frames = baseVm.frames → s.vm.mem = baseVm.mem →
      s.vm.faultVaddr = baseVm.faultVaddr → s.vm.faultLen = baseVm.faultLen →
      s.vm.faultKind = baseVm.faultKind → s.vm.returnData = baseVm.returnData →
      s.vm.returnProgramId = baseVm.returnProgramId →
      s.vm.regs.size = baseVm.regs.size →
      (∀ i, 11 ≤ i → i < baseVm.regs.size → s.vm.regs[i]! = baseVm.regs[i]!) →
      ¬ (s.coldMidBlock && !p1.isLeader curPc) = true →
      (rem = 0 → s.coldMidBlock = false) →
      RegsWf s.vm → PackedIrStateValid s →
      PureTrace p1 sys ooc2 baseVm (SymEndInv baseVm endPc (j + rem) rfFin) j rem s
  | j, 0, _, s, _, ⟨hpc, hrf⟩, _, hsPc, hcu, hfr, hmem, hfv, hfl, hfk, hrd, hrp, hsz, hhi, _, hc0, hwf, hval =>
    .done ⟨hsPc.trans hpc, hcu, hfr, hmem, hfv, hfl, hfk, hrd, hrp, hsz, hhi, hrf.symm, hc0 rfl, hwf, hval⟩
  | j, rem + 1, curPc, s, rfFin, ⟨hlt, _, nxtPc, rf', w?, clr, hst, hooc1, hw, hrest⟩,
    hoocEq, hsPc, hcu, hfr, hmem, hfv, hfl, hfk, hrd, hrp, hsz, hhi, hcold, _, hwf, hval => by
    -- Extract the successor state by classical choice when `¬ s.vm.cu ≤ 0`, else `s`
    by_cases hpos : ¬ s.vm.cu ≤ 0
    · obtain ⟨s', hstep, hpc', hcu', hfr', hmem', hfv', hfl', hfk', hrd', hrp', hsz', hhi', hgr', hcold', hwf', hval'⟩ :=
        stepPureSym_stepPackedIr (sys := sys) hpos (hsPc ▸ hlt) (hsPc ▸ hcold) hwf hval (hsPc ▸ hst)
          (fun w h => (hw w h).1)
      have hcuNext : s'.vm.cu = baseVm.cu - Int64.ofInt ((j + 1 : Nat) : Int) := by
        rw [hcu', hcu, int64_sub_succ]
      have hrest' : SymExec p1 ooc1 writeOk endPc (j + 1) rem nxtPc s'.vm.getReg rfFin := by
        rwa [hgr']
      have ha : j + 1 + rem = j + (rem + 1) := by omega
      refine PureTrace.step (s' := s') (fun _ => ⟨hstep, fun hne => ?_, hcuNext, hfr'.trans hfr, hmem'.trans hmem⟩)
        (fun _ => ha ▸ symExec_to_pureTrace hrest'
          (fun k hk1 hk2 => by
            have ha' : j + 1 + k = j + (k + 1) := by omega
            rw [ha']; exact hoocEq (k + 1) (by omega) (by omega))
          hpc' hcuNext (hfr'.trans hfr) (hmem'.trans hmem)
          (hfv'.trans hfv) (hfl'.trans hfl) (hfk'.trans hfk) (hrd'.trans hrd) (hrp'.trans hrp)
          (hsz'.trans hsz) (fun i hi hlti => (hhi' i hi (hsz ▸ hlti)).trans (hhi i hi hlti))
          (by simp [hcold']) (fun _ => hcold') hwf' hval')
      rw [hpc', hooc1 hne, ← hoocEq 1 (by omega) (by omega)]
    · exact PureTrace.step (s' := s) (fun h => absurd h hpos) (fun h => absurd h hpos)

private theorem liveRel_rfLiveAgree {p1 : PackedIrProg} {fl : ProgFlags} {live : ByteArray}
    {wsSpec : WinSpecFn} {s2 s1 : PackedIrState}
    (hR : LiveRel p1 fl live wsSpec s2 s1) (pc : Nat) (hpc : s1.vm.pc = pc) :
    RfLiveAgree live p1.numSlots pc s2.vm.getReg s1.vm.getReg := by
  have hRc := liveRel_clearCold hR
  refine ⟨fun r hr hbit => ?_, fun r hr => ?_⟩
  · have hrl : RegAgreeOn (getSlotLive live p1.numSlots pc) s2.vm s1.vm := by
      have := hRc.regsLive; simpa [hpc] using this
    exact hrl r hr hbit
  · unfold VmState.getReg
    by_cases hlt : r.toNat < s1.vm.regs.size
    · exact hR.regsHiEq r.toNat hr hlt
    · rw [getElem!_neg s2.vm.regs r.toNat (by rw [hR.regsSizeEq]; omega), getElem!_neg s1.vm.regs r.toNat hlt]

/-! ### 4.2 Master Combinators 1 & 2 (`mkCertPureMacro1`, `mkCertPureChain*`, `mkCertPureDiamond`, `mkCertPure2Out`) -/

/-- **Universal 1-Output Pure / Diamond Macro Combinator (`mkCertPureMacro1`):**
    Discharges ALL backward liveness, register agreement, `cost`/`oocPc` congruence, `winSpecAt`,
    and OOC/fuel-truncation `PackedStepSim` obligations from ONE symbolic execution certificate `hsym`! -/
def mkCertPureMacro1 {p1 : PackedIrProg} {fl : ProgFlags} {exitMask : UInt16}
    {live : ByteArray} {pc : Nat}
    (op2 : IrOpView) (span : Nat) (clr : Bool) (dst : Reg)
    (costFn : (Reg → UInt64) → Nat)
    (oocPcFn : (Reg → UInt64) → Nat → Nat)
    (valFn : (Reg → UInt64) → UInt64)
    (hSpanPos : 1 ≤ span) (hEndLe : pc + span ≤ p1.numSlots)
    (hOpWf : op2.WellFormed) (hOpNE : (op2 == .empty) = false)
    (hP1NE : (p1.getSlot pc == .empty) = false)
    (hClrGuard : clr = true → fl.hasCallReg = false)
    (hDstLt : dst.toNat < 10)
    (hCostPos : ∀ rf, 1 ≤ costFn rf)
    (hWin : ((winSpecAt p1 pc).1.afterWrite dst).le (winSpecAt p1 (pc + span)).1 ∧
            ((winSpecAt p1 pc).2.afterWrite dst).le (winSpecAt p1 (pc + span)).2)
    (hStep2 : ∀ {p2 : PackedIrProg} {sys : SyscallHandler} {s2 : PackedIrState},
      p2.version = p1.version → s2.vm.pc = pc →
      (∀ k, 1 ≤ k → k < span → p2.getSlot (pc + k) = p1.getSlot (pc + k)) →
      stepOpView p2 sys op2 { s2 with coldMidBlock := false } false =
        stepMacroCond s2 (costFn s2.vm.getReg) (oocPcFn s2.vm.getReg)
          ({ s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) },
                     coldMidBlock := false }.setReg dst (valFn s2.vm.getReg) (pc + span)))
    (hSym : ∀ rf : Reg → UInt64,
      ∃ rfFin,
        SymExec p1 (oocPcFn rf)
          (fun w => w = dst ∨ (getSlotLive live p1.numSlots (pc + span) &&& regBit w) = 0)
          (pc + span) 0 (costFn rf) pc rf rfFin ∧
        rfFin dst = valFn rf)
    (hOpFr : op2.isFrameOp = false := by rfl) :
    CertifiedSpanRule p1 fl exitMask live pc where
  op2 := op2
  span := span
  clrInteriorLeaders := clr
  span_pos := hSpanPos
  pc_end_le := hEndLe
  op2_wf := hOpWf
  op2_nonEmpty := hOpNE
  op2_notFrame := hOpFr
  p1_nonEmpty := hP1NE
  clr_noCallReg := hClrGuard
  local_sim := fun {p2 sys s2 s1} hhdr hlive hR hcu hpc hcold hget2 htails => by
    have hp2 : stepPackedIr p2 sys s2 =
        stepMacroCond s2 (costFn s2.vm.getReg) (oocPcFn s2.vm.getReg)
          ({ s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) },
                     coldMidBlock := false }.setReg dst (valFn s2.vm.getReg) (pc + span)) := by
      rw [stepPackedIr_p2_at hhdr hR hcu (by omega) (hpc.symm ▸ hcold) (hpc.symm ▸ hget2)]
      exact hStep2 hhdr.versionEq (hR.pcEq.trans hpc) htails
    obtain ⟨rf2Fin, hsym2, hval2⟩ := hSym s2.vm.getReg
    obtain ⟨rf1Fin, hsym1, hval1⟩ := hSym s1.vm.getReg
    have hag0 := liveRel_rfLiveAgree hR pc hpc
    obtain ⟨hcostEq, hoocEq, hagFin, hpresFin⟩ := symExec_lockstep hlive hsym2 hsym1 hag0
    have hcu0 : s1.vm.cu = s1.vm.cu - Int64.ofInt (0 : Nat) := by change s1.vm.cu = s1.vm.cu - 0; simp
    have htrace0 := symExec_to_pureTrace (sys := sys) (ooc2 := oocPcFn s2.vm.getReg) (baseVm := s1.vm)
      hsym1 (fun k hk1 hk2 => by simpa using hoocEq k hk1 hk2) hpc hcu0 rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ _ _ => rfl) (hpc ▸ hcold) (fun h => by have := hCostPos s1.vm.getReg; omega) hR.wf1 hR.valid1
    rw [← hcostEq] at htrace0
    have htrace : PureTrace p1 sys (oocPcFn s2.vm.getReg) s1.vm
        (LiveRel p1 fl live (winSpecAt p1)
          ({ s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) },
                     coldMidBlock := false }.setReg dst (valFn s2.vm.getReg) (pc + span)))
        0 (costFn s2.vm.getReg) s1 := by
      -- Map `SymEndInv` to `LiveRel` via `PureTrace.imp` inline
      let rec mapTrace {j rem : Nat} {s : PackedIrState}
          {P Q : PackedIrState → Prop} (himp : ∀ x, P x → Q x) :
          PureTrace p1 sys (oocPcFn s2.vm.getReg) s1.vm P j rem s →
          PureTrace p1 sys (oocPcFn s2.vm.getReg) s1.vm Q j rem s
        | .done h => .done (himp _ h)
        | .step hs hr => .step hs (fun hp => mapTrace himp (hr hp))
      apply mapTrace _ htrace0
      intro sFin hEnd
      have hRc := liveRel_clearCold hR
      let nextSt := ({ s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) },
                               coldMidBlock := false } : PackedIrState).setReg dst (valFn s2.vm.getReg) (pc + span)
      have hwinNext : WinSpecHolds (winSpecAt p1) nextSt := by
        intro _
        have hws := hRc.winSpec2 rfl
        have hpc2 : s2.vm.pc = pc := hR.pcEq.trans hpc
        have hws' : WinExpectHolds { s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) }, coldMidBlock := false } 0 (winSpecAt p1 pc).1 ∧
            WinExpectHolds { s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) }, coldMidBlock := false } 1 (winSpecAt p1 pc).2 := by
          simpa [hpc2, WinExpectHolds, PackedIrState.getWin] using hws
        exact ⟨winExpectHolds_mono hWin.1 (winExpectHolds_setReg dst (valFn s2.vm.getReg) (pc + span) hws'.1),
               winExpectHolds_mono hWin.2 (winExpectHolds_setReg dst (valFn s2.vm.getReg) (pc + span) hws'.2)⟩
      refine {
        pcEq := hEnd.pcEq.symm
        cuEq := by change s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) = sFin.vm.cu
                   rw [hR.cuEq, hEnd.cuEq, Nat.zero_add, hcostEq]
        framesEq := hR.framesEq.trans hEnd.framesEq.symm
        memEq := hR.memEq.trans hEnd.memEq.symm
        faultVaddrEq := hR.faultVaddrEq.trans hEnd.fvEq.symm
        faultLenEq := hR.faultLenEq.trans hEnd.flEq.symm
        faultKindEq := hR.faultKindEq.trans hEnd.fkEq.symm
        returnDataEq := hR.returnDataEq.trans hEnd.rdEq.symm
        returnProgramIdEq := hR.returnProgramIdEq.trans hEnd.rpEq.symm
        regsSizeEq := by change (s2.vm.regs.set! dst.toNat _).size = sFin.vm.regs.size
                         rw [array_set_bang_size, hR.regsSizeEq, hEnd.rSzEq]
        regsHiEq := fun i hi hlti => by
          change (s2.vm.regs.set! dst.toNat _)[i]! = sFin.vm.regs[i]!
          rw [getElem_bang_set_bang_ne _ _ _ _ (by omega)]
          exact (hR.regsHiEq i hi (hEnd.rSzEq ▸ hlti)).trans (hEnd.rHiEq i hi (hEnd.rSzEq ▸ hlti)).symm
        coldEq := hEnd.coldF.symm
        coldWinsNone := fun h => by cases h
        wf2 := setReg_preserves_regsWf _ _ _ hR.wf2
        wf1 := hEnd.wf
        valid2 := PackedIrState.valid_setReg (PackedIrState.valid_of_vm_update hR.valid2 rfl (memLayoutEq_refl _)) dst _ (pc + span)
        valid1 := hEnd.valid
        noFrames := fun h => hEnd.framesEq.trans (hR.noFrames h)
        noCold := fun _ => hEnd.coldF
        regsLive := by
          simp only [hEnd.coldF, Bool.false_eq_true, ↓reduceIte, hEnd.pcEq]
          intro r hr hbit
          rw [show sFin.vm.getReg r = rf1Fin r from congrFun hEnd.getRegEq r]
          by_cases hrd : r = dst
          · subst hrd
            have h2g : nextSt.vm.getReg r = valFn s2.vm.getReg := by
              change ({ s2.vm with cu := _ }.setReg r (valFn s2.vm.getReg)).getReg r = _
              have hw2 := hR.wf2; unfold RegsWf at hw2
              exact vmState_getReg_setReg_self _ r _ (by change r.toNat < s2.vm.regs.size; omega)
            rw [h2g, ← hval2]; exact hagFin.1 r hr hbit
          · have h2g : nextSt.vm.getReg r = s2.vm.getReg r := vmState_getReg_setReg_ne _ dst r _ hrd
            have hnw : ¬ (r = dst ∨ (getSlotLive live p1.numSlots (pc + span) &&& regBit r) = 0) :=
              fun h => h.elim hrd hbit
            rw [h2g, ← (hpresFin r hnw).1]; exact hagFin.1 r hr hbit
        winSpec2 := hwinNext
      }
    exact sim_pureTrace (hCostPos s2.vm.getReg) hcu (liveRel_vmObsEq hR) hp2 htrace

/-- Straight-line fixed-cost pure ALU macro combinator (any span `1..5`, automatic `winSpecAt`!). -/
def mkCertPureChain {p1 : PackedIrProg} {fl : ProgFlags} {exitMask : UInt16}
    {live : ByteArray} {pc : Nat}
    (op2 : IrOpView) (span : Nat) (dst : Reg) (valFn : (Reg → UInt64) → UInt64)
    (hSpanPos : 1 ≤ span) (hEndLe : pc + span ≤ p1.numSlots)
    (hOpWf : op2.WellFormed) (hOpNE : (op2 == .empty) = false)
    (hP1NE : (p1.getSlot pc == .empty) = false)
    (hDstLt : dst.toNat < 10)
    (hAllPure : ∀ j < span, (pureWriteDst? (p1.getSlot (pc + j))).isSome = true)
    (hHitDst : ∃ j < span, pureWriteDst? (p1.getSlot (pc + j)) = some dst)
    (hStep2 : ∀ {p2 : PackedIrProg} {sys : SyscallHandler} {s2 : PackedIrState},
      p2.version = p1.version → s2.vm.pc = pc →
      stepOpView p2 sys op2 { s2 with coldMidBlock := false } false =
        stepMacroFixed s2 span
          ({ s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt span },
                     coldMidBlock := false }.setReg dst (valFn s2.vm.getReg) (pc + span)))
    (hSym : ∀ rf : Reg → UInt64,
      ∃ rfFin,
        SymExec p1 (fun k => pc + k)
          (fun w => w = dst ∨ (getSlotLive live p1.numSlots (pc + span) &&& regBit w) = 0)
          (pc + span) 0 span pc rf rfFin ∧
        rfFin dst = valFn rf)
    (hOpFr : op2.isFrameOp = false := by rfl) :
    CertifiedSpanRule p1 fl exitMask live pc :=
  mkCertPureMacro1 op2 span false dst (fun _ => span) (fun _ k => pc + k) valFn
    hSpanPos hEndLe hOpWf hOpNE hP1NE (fun h => by cases h) hDstLt (fun _ => hSpanPos)
    (winSpecAt_straight_afterWrite hAllPure hHitDst)
    (fun {p2 sys s2} hV hPc _ => by
      have hs := hStep2 (p2 := p2) (sys := sys) (s2 := s2) hV hPc
      simpa [stepMacroFixed, hPc] using hs)
    hSym hOpFr

private theorem symExec_widen_writeOk {p1 : PackedIrProg} {oocPc : Nat → Nat}
    {w1 w2 : Reg → Prop} {endPc : Nat} (himp : ∀ r, w1 r → w2 r) :
    ∀ {j rem cur : Nat} {r rF : Reg → UInt64},
      SymExec p1 oocPc w1 endPc j rem cur r rF → SymExec p1 oocPc w2 endPc j rem cur r rF
  | _, 0, _, _, _, h => h
  | _, _ + 1, _, _, _, ⟨h1, h2, np, r', w?, cl, hst, ho, hw, hr⟩ =>
    ⟨h1, h2, np, r', w?, cl, hst, ho, fun w hww => ⟨(hw w hww).1, himp w (hw w hww).2⟩,
     symExec_widen_writeOk himp hr⟩

/-- Diamond/branching single-dest macro combinator (retain every indirect rejoin). -/
def mkCertPureDiamond {p1 : PackedIrProg} {fl : ProgFlags} {exitMask : UInt16}
    {live : ByteArray} {pc : Nat}
    (op2 : IrOpView) (span : Nat) (dst : Reg)
    (costFn : (Reg → UInt64) → Nat)
    (oocPcFn : (Reg → UInt64) → Nat → Nat)
    (valFn : (Reg → UInt64) → UInt64)
    (hSpanPos : 1 ≤ span) (hEndLe : pc + span ≤ p1.numSlots)
    (hOpWf : op2.WellFormed) (hOpNE : (op2 == .empty) = false)
    (hP1NE : (p1.getSlot pc == .empty) = false)
    (hDstLt : dst.toNat < 10)
    (hCostPos : ∀ rf, 1 ≤ costFn rf)
    (hWin : WinWeaken p1 pc span)
    (hStep2 : ∀ {p2 : PackedIrProg} {sys : SyscallHandler} {s2 : PackedIrState},
      p2.version = p1.version → s2.vm.pc = pc →
      (∀ k, 1 ≤ k → k < span → p2.getSlot (pc + k) = p1.getSlot (pc + k)) →
      stepOpView p2 sys op2 { s2 with coldMidBlock := false } false =
        stepMacroCond s2 (costFn s2.vm.getReg) (oocPcFn s2.vm.getReg)
          ({ s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) },
                     coldMidBlock := false }.setReg dst (valFn s2.vm.getReg) (pc + span)))
    (hSym : ∀ rf : Reg → UInt64,
      ∃ rfFin,
        SymExec p1 (oocPcFn rf) (fun w => w = dst) (pc + span) 0 (costFn rf) pc rf rfFin ∧
        rfFin dst = valFn rf)
    (hOpFr : op2.isFrameOp = false := by rfl) :
    CertifiedSpanRule p1 fl exitMask live pc :=
  mkCertPureMacro1 op2 span (!fl.hasCallReg) dst costFn oocPcFn valFn
    hSpanPos hEndLe hOpWf hOpNE hP1NE (fun h => by simpa using h) hDstLt hCostPos
    ⟨winExpect_le_trans (winExpect_afterWrite_le _ dst) hWin.1,
     winExpect_le_trans (winExpect_afterWrite_le _ dst) hWin.2⟩ hStep2
    (fun rf => by
      obtain ⟨rfFin, hs, hv⟩ := hSym rf
      exact ⟨rfFin, symExec_widen_writeOk (fun _ h => Or.inl h) hs, hv⟩) hOpFr

/-- **Master Combinator 2 (`mkCertPure2Out`):**
    Universal 2-output diamond macro combinator (`u128Add`, `u128Sub`, writing `d1 ≠ d2`)! -/
def mkCertPure2Out {p1 : PackedIrProg} {fl : ProgFlags} {exitMask : UInt16}
    {live : ByteArray} {pc : Nat}
    (op2 : IrOpView) (span : Nat) (d1 d2 : Reg)
    (costFn : (Reg → UInt64) → Nat)
    (oocPcFn : (Reg → UInt64) → Nat → Nat)
    (val1Fn val2Fn : (Reg → UInt64) → UInt64)
    (hSpanPos : 1 ≤ span) (hEndLe : pc + span ≤ p1.numSlots)
    (hOpWf : op2.WellFormed) (hOpNE : (op2 == .empty) = false)
    (hP1NE : (p1.getSlot pc == .empty) = false)
    (hd1Lt : d1.toNat < 10) (hd2Lt : d2.toNat < 10) (hdNe : d1 ≠ d2)
    (hCostPos : ∀ rf, 1 ≤ costFn rf)
    (hWin : WinWeaken p1 pc span)
    (hStep2 : ∀ {p2 : PackedIrProg} {sys : SyscallHandler} {s2 : PackedIrState},
      p2.version = p1.version → s2.vm.pc = pc →
      (∀ k, 1 ≤ k → k < span → p2.getSlot (pc + k) = p1.getSlot (pc + k)) →
      stepOpView p2 sys op2 { s2 with coldMidBlock := false } false =
        stepMacroCond s2 (costFn s2.vm.getReg) (oocPcFn s2.vm.getReg)
          ({ s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) },
                     coldMidBlock := false }.setReg2 d1 (val1Fn s2.vm.getReg) d2 (val2Fn s2.vm.getReg) (pc + span)))
    (hSym : ∀ rf : Reg → UInt64,
      ∃ rfFin,
        SymExec p1 (oocPcFn rf) (fun w => w = d1 ∨ w = d2) (pc + span) 0 (costFn rf) pc rf rfFin ∧
        rfFin d1 = val1Fn rf ∧ rfFin d2 = val2Fn rf)
    (hOpFr : op2.isFrameOp = false := by rfl) :
    CertifiedSpanRule p1 fl exitMask live pc where
  op2 := op2
  span := span
  clrInteriorLeaders := !fl.hasCallReg
  span_pos := hSpanPos
  pc_end_le := hEndLe
  op2_wf := hOpWf
  op2_nonEmpty := hOpNE
  op2_notFrame := hOpFr
  p1_nonEmpty := hP1NE
  clr_noCallReg := fun h => by simpa using h
  local_sim := fun {p2 sys s2 s1} hhdr hlive hR hcu hpc hcold hget2 htails => by
    have hp2 : stepPackedIr p2 sys s2 =
        stepMacroCond s2 (costFn s2.vm.getReg) (oocPcFn s2.vm.getReg)
          ({ s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) },
                     coldMidBlock := false }.setReg2 d1 (val1Fn s2.vm.getReg) d2 (val2Fn s2.vm.getReg) (pc + span)) := by
      rw [stepPackedIr_p2_at hhdr hR hcu (by omega) (hpc.symm ▸ hcold) (hpc.symm ▸ hget2)]
      exact hStep2 hhdr.versionEq (hR.pcEq.trans hpc) htails
    obtain ⟨rf2Fin, hsym2, hv21, hv22⟩ := hSym s2.vm.getReg
    obtain ⟨rf1Fin, hsym1, _, _⟩ := hSym s1.vm.getReg
    obtain ⟨hcostEq, hoocEq, hagFin, hpresFin⟩ := symExec_lockstep hlive hsym2 hsym1 (liveRel_rfLiveAgree hR pc hpc)
    have hcu0 : s1.vm.cu = s1.vm.cu - Int64.ofInt (0 : Nat) := by change s1.vm.cu = s1.vm.cu - 0; simp
    have htrace0 := symExec_to_pureTrace (sys := sys) (ooc2 := oocPcFn s2.vm.getReg) (baseVm := s1.vm)
      hsym1 (fun k hk1 hk2 => by simpa using hoocEq k hk1 hk2) hpc hcu0 rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ _ _ => rfl) (hpc ▸ hcold) (fun h => by have := hCostPos s1.vm.getReg; omega) hR.wf1 hR.valid1
    rw [← hcostEq] at htrace0
    let nextSt := ({ s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) },
                             coldMidBlock := false } : PackedIrState).setReg2
      d1 (val1Fn s2.vm.getReg) d2 (val2Fn s2.vm.getReg) (pc + span)
    have htrace : PureTrace p1 sys (oocPcFn s2.vm.getReg) s1.vm (LiveRel p1 fl live (winSpecAt p1) nextSt)
        0 (costFn s2.vm.getReg) s1 := by
      let rec mapTrace {j rem : Nat} {s : PackedIrState} {P Q : PackedIrState → Prop} (himp : ∀ x, P x → Q x) :
          PureTrace p1 sys (oocPcFn s2.vm.getReg) s1.vm P j rem s →
          PureTrace p1 sys (oocPcFn s2.vm.getReg) s1.vm Q j rem s
        | .done h => .done (himp _ h)
        | .step hs hr => .step hs (fun hp => mapTrace himp (hr hp))
      apply mapTrace _ htrace0
      intro sFin hEnd
      have hwf2' := setReg_preserves_regsWf _ d1 (val1Fn s2.vm.getReg) hR.wf2
      refine {
        pcEq := hEnd.pcEq.symm
        cuEq := by change s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) = sFin.vm.cu
                   rw [hR.cuEq, hEnd.cuEq, Nat.zero_add, hcostEq]
        framesEq := hR.framesEq.trans hEnd.framesEq.symm
        memEq := hR.memEq.trans hEnd.memEq.symm
        faultVaddrEq := hR.faultVaddrEq.trans hEnd.fvEq.symm
        faultLenEq := hR.faultLenEq.trans hEnd.flEq.symm
        faultKindEq := hR.faultKindEq.trans hEnd.fkEq.symm
        returnDataEq := hR.returnDataEq.trans hEnd.rdEq.symm
        returnProgramIdEq := hR.returnProgramIdEq.trans hEnd.rpEq.symm
        regsSizeEq := by change ((s2.vm.regs.set! d1.toNat _).set! d2.toNat _).size = sFin.vm.regs.size
                         rw [array_set_bang_size, array_set_bang_size, hR.regsSizeEq, hEnd.rSzEq]
        regsHiEq := fun i hi hlti => by
          change ((s2.vm.regs.set! d1.toNat _).set! d2.toNat _)[i]! = sFin.vm.regs[i]!
          rw [getElem_bang_set_bang_ne _ _ _ _ (by omega), getElem_bang_set_bang_ne _ _ _ _ (by omega)]
          exact (hR.regsHiEq i hi (hEnd.rSzEq ▸ hlti)).trans (hEnd.rHiEq i hi (hEnd.rSzEq ▸ hlti)).symm
        coldEq := hEnd.coldF.symm
        coldWinsNone := fun h => by cases h
        wf2 := setReg_preserves_regsWf _ d2 (val2Fn s2.vm.getReg) hwf2'
        wf1 := hEnd.wf
        valid2 := PackedIrState.valid_setReg2 (PackedIrState.valid_of_vm_update hR.valid2 rfl (memLayoutEq_refl _)) d1 _ d2 _ (pc + span)
        valid1 := hEnd.valid
        noFrames := fun h => hEnd.framesEq.trans (hR.noFrames h)
        noCold := fun _ => hEnd.coldF
        regsLive := by
          simp only [hEnd.coldF, Bool.false_eq_true, ↓reduceIte, hEnd.pcEq]
          intro r hr hbit
          rw [show sFin.vm.getReg r = rf1Fin r from congrFun hEnd.getRegEq r]
          by_cases hr2 : r = d2
          · subst hr2
            have h2g : nextSt.vm.getReg r = val2Fn s2.vm.getReg := by
              change (({ s2.vm with cu := _ }.setReg d1 (val1Fn s2.vm.getReg)).setReg r (val2Fn s2.vm.getReg)).getReg r = _
              have hw2 := hR.wf2; unfold RegsWf at hw2
              exact vmState_getReg_setReg_self _ r _ (by change r.toNat < (s2.vm.regs.set! d1.toNat _).size; rw [array_set_bang_size]; omega)
            rw [h2g, ← hv22]; exact hagFin.1 r hr hbit
          · by_cases hr1 : r = d1
            · subst hr1
              have h2g : nextSt.vm.getReg r = val1Fn s2.vm.getReg := by
                change (({ s2.vm with cu := _ }.setReg r (val1Fn s2.vm.getReg)).setReg d2 (val2Fn s2.vm.getReg)).getReg r = _
                have hw2 := hR.wf2; unfold RegsWf at hw2
                rw [vmState_getReg_setReg_ne _ d2 r _ hr2,
                    vmState_getReg_setReg_self _ r _ (by change r.toNat < s2.vm.regs.size; omega)]
              rw [h2g, ← hv21]; exact hagFin.1 r hr hbit
            · have h2g : nextSt.vm.getReg r = s2.vm.getReg r := by
                change (({ s2.vm with cu := _ }.setReg d1 (val1Fn s2.vm.getReg)).setReg d2 (val2Fn s2.vm.getReg)).getReg r = _
                rw [vmState_getReg_setReg_ne _ d2 r _ hr2, vmState_getReg_setReg_ne _ d1 r _ hr1]; rfl
              have hnw : ¬ (r = d1 ∨ r = d2) := fun h => h.elim hr1 hr2
              rw [h2g, ← (hpresFin r hnw).1]; exact hagFin.1 r hr hbit
        winSpec2 := fun _ => by
          have hs := (liveRel_clearCold hR).winSpec2 rfl
          have hpc2 := hR.pcEq.trans hpc
          let init : PackedIrState := { s2 with vm := { s2.vm with cu := s2.vm.cu - Int64.ofInt (costFn s2.vm.getReg) }, coldMidBlock := false }
          have step : ∀ ws x y, WinExpect.le x y → WinExpectHolds init ws x →
              WinExpectHolds nextSt ws y := by
            intro ws x y h h0
            have h1 := winExpectHolds_setReg d1 (val1Fn s2.vm.getReg) (pc + span) h0
            have h2 := winExpectHolds_setReg d2 (val2Fn s2.vm.getReg) (pc + span) h1
            have he := winExpect_le_trans (winExpect_afterWrite_le (x.afterWrite d1) d2)
              (winExpect_le_trans (winExpect_afterWrite_le x d1) h)
            simpa [nextSt, init, PackedIrState.setReg2, PackedIrState.setReg, WinExpectHolds, PackedIrState.getWin]
              using winExpectHolds_mono he h2
          exact ⟨step 0 _ _ hWin.1 (by simpa [init, hpc2, WinExpectHolds, PackedIrState.getWin] using hs.1),
                 step 1 _ _ hWin.2 (by simpa [init, hpc2, WinExpectHolds, PackedIrState.getWin] using hs.2)⟩
      }
    exact sim_pureTrace (hCostPos s2.vm.getReg) hcu (liveRel_vmObsEq hR) hp2 htrace

end SymbolicPureEngine

/-! ## 5. Master Combinators 3 & 4: `fusedCmpBranch`, `winLoadPair64`, `winStorePair64`, & `pubkeyEqBranch` -/

section SpecializedCombinators

private theorem runState_succ_cont (p : PackedIrProg) (sys : SyscallHandler) (n : Nat)
    {s s' : PackedIrState} (h : stepPackedIr p sys s = .cont s') :
    packedSemantics.runState p sys (n + 1) s = packedSemantics.runState p sys n s' := by
  rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [h]

private theorem runState_zero (p : PackedIrProg) (sys : SyscallHandler) (s : PackedIrState) :
    packedSemantics.runState p sys 0 s = .halt .outOfCompute s.vm := by
  rw [PackedSemantics.runState]

/-- Shared helper lifting a `PureTrace` of `slotIdx` non-faulting steps followed by a `.halt` at
    `pc + slotIdx` directly to `PackedStepSim` for `stepMacroFaultAt` (all `cu` and `fuel` cases!). -/
theorem sim_stepMacroFaultAt_pure {p2 p1 : PackedIrProg} {sys : SyscallHandler}
    {R : PackedIrState → PackedIrState → Prop}
    {s2 s1 : PackedIrState} {slotIdx : Nat} {code : ExitCode}
    {faultVm : VmState}
    (hcuPos : ¬ s1.vm.cu ≤ 0) (hobs : VmObsEq s2.vm s1.vm)
    (hstep2 : stepPackedIr p2 sys s2 = stepMacroFaultAt s2 slotIdx code faultVm)
    (htrace : PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm
      (fun sAt =>
        sAt.vm.pc = s1.vm.pc + slotIdx ∧
        sAt.vm.cu = s1.vm.cu - Int64.ofInt (slotIdx : Int) ∧
        sAt.vm.frames = s1.vm.frames ∧
        sAt.vm.mem = s1.vm.mem ∧
        (¬ sAt.vm.cu ≤ 0 →
          ∃ fVm1, stepPackedIr p1 sys sAt = .halt code fVm1 ∧
            OutcomeObsEq (.halt code faultVm) (.halt code fVm1)))
      0 slotIdx s1) :
    PackedStepSim p2 p1 sys R s2 s1 := by
  obtain ⟨hpcEq, hcuEq, hfrEq, hmemEq⟩ := hobs
  have hcuGt : 0 < s1.vm.cu.toInt := by
    have : ¬ s1.vm.cu.toInt ≤ 0 := fun h => hcuPos (Int64.le_iff_toInt_le.mpr h); omega
  have hcu0 : s1.vm.cu = s1.vm.cu - Int64.ofInt (0 : Nat) := by change s1.vm.cu = s1.vm.cu - 0; simp
  unfold PackedStepSim; rw [hstep2]; dsimp only [stepMacroFaultAt]; rw [hcuEq]
  by_cases hlt : s1.vm.cu.toInt < ((slotIdx + 1 : Nat) : Int)
  · simp only [hlt, ↓reduceIte]
    have hOocAt : ∀ m, s1.vm.cu.toInt.toNat ≤ m →
        ∃ sEnd : PackedIrState, packedSemantics.runState p1 sys m s1 = .halt .outOfCompute sEnd.vm ∧
          sEnd.vm.pc = s1.vm.pc + s1.vm.cu.toInt.toNat ∧ sEnd.vm.cu = 0 ∧
          sEnd.vm.frames = s1.vm.frames ∧ sEnd.vm.mem = s1.vm.mem := by
      intro m hm
      by_cases hltS : s1.vm.cu.toInt < (slotIdx : Int)
      · exact pureTrace_ooc htrace hcu0 hcuGt (by omega) m (by omega)
      · have heqS : s1.vm.cu.toInt.toNat = slotIdx := by omega
        obtain ⟨sAt, ⟨hp, hc, hf, hmem, _⟩, hrun⟩ := pureTrace_ge htrace (by omega) hcu0 m (by omega)
        have hc0 : sAt.vm.cu = 0 := hc.trans (int64_sub_zero_of_eq s1.vm.cu slotIdx (by omega))
        rw [hrun]
        cases hrem : m - slotIdx with
        | zero =>
          rw [PackedSemantics.runState]
          exact ⟨sAt, rfl, by rw [heqS]; exact hp, hc0, hf, hmem⟩
        | succ r =>
          rw [runState_cu_le_zero p1 sys sAt (by rw [hc0]; decide)]
          exact ⟨sAt, rfl, by rw [heqS]; exact hp, hc0, hf, hmem⟩
    by_cases hk1 : s1.vm.cu.toInt.toNat ≤ 1
    · simp only [hk1, ↓reduceIte]; intro n
      obtain ⟨sEnd, hrun, hp, hc, hf, hm⟩ := hOocAt (n + 1) (by omega)
      rw [hrun]; exact ⟨rfl, by rw [hpcEq]; exact hp.symm, hc.symm, hfrEq.trans hf.symm, hmemEq.trans hm.symm, fun h => by cases h⟩
    · simp only [hk1, ↓reduceIte]; intro n
      by_cases hle : s1.vm.cu.toInt.toNat - 1 ≤ n
      · simp only [hle, ↓reduceIte]
        obtain ⟨sEnd, hrun, hp, hc, hf, hm⟩ := hOocAt (n + 1) (by omega)
        rw [hrun]; exact ⟨rfl, by rw [hpcEq]; exact hp.symm, hc.symm, hfrEq.trans hf.symm, hmemEq.trans hm.symm, fun h => by cases h⟩
      · simp only [hle, ↓reduceIte]
        obtain ⟨sn, hrun, hp, hc, hf, hm⟩ := pureTrace_lt htrace hcu0 (n + 1) (by omega) (by omega) (by omega)
        rw [hrun]; exact ⟨rfl, by simpa [hpcEq] using hp.symm, by simpa [hcuEq] using hc.symm,
          hfrEq.trans hf.symm, hmemEq.trans hm.symm, fun h => by cases h⟩
  · simp only [hlt, ↓reduceIte]
    by_cases hz : slotIdx = 0
    · subst hz; simp only [beq_self_eq_true, ↓reduceIte]; intro n
      cases htrace with
      | done hAt =>
        obtain ⟨fVm1, hhalt, hobsF⟩ := hAt.2.2.2.2 hcuPos
        rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hhalt]
        exact hobsF
    · have hzF : (slotIdx == 0) = false := beq_false_of_ne hz
      simp only [hzF, Bool.false_eq_true, ↓reduceIte]; intro n
      by_cases hle : slotIdx ≤ n
      · simp only [hle, ↓reduceIte]
        obtain ⟨sAt, ⟨_, hc, _, _, hHalt⟩, hrun⟩ := pureTrace_ge htrace (by omega) hcu0 (n + 1) (by omega)
        have hposAt : ¬ sAt.vm.cu ≤ 0 := by rw [hc]; exact cu_not_le_zero_of_sub (by omega)
        obtain ⟨fVm1, hhalt, hobsF⟩ := hHalt hposAt
        have hrun' : packedSemantics.runState p1 sys (n + 1) s1 = packedSemantics.runState p1 sys (n + 1 - slotIdx) sAt := hrun
        rw [hrun', show n + 1 - slotIdx = (n - slotIdx) + 1 by omega, PackedSemantics.runState]
        dsimp only [packedSemantics]; rw [hhalt]; exact hobsF
      · simp only [hle, ↓reduceIte]
        by_cases heq : n + 1 = slotIdx
        · obtain ⟨sAt, ⟨hp, hc, hf, hm, _⟩, hrun⟩ := pureTrace_ge htrace (by omega) hcu0 (n + 1) (by omega)
          rw [hrun, show n + 1 - slotIdx = 0 by omega, PackedSemantics.runState]
          exact ⟨rfl, by rw [hpcEq, heq]; exact hp.symm, by rw [heq]; exact hc.symm,
            hfrEq.trans hf.symm, hmemEq.trans hm.symm, fun h => by cases h⟩
        · obtain ⟨sn, hrun, hp, hc, hf, hm⟩ := pureTrace_lt htrace hcu0 (n + 1) (by omega) (by omega) (by omega)
          rw [hrun]; exact ⟨rfl, by simpa [hpcEq] using hp.symm, by simpa [hcuEq] using hc.symm,
            hfrEq.trans hf.symm, hmemEq.trans hm.symm, fun h => by cases h⟩

/-- Pure flag-setting ALU ops eligible for `.fusedCmpBranch` (never fault / divide). -/
@[inline] def isFlagAluOp (aop : AluOp) : Bool :=
  aop == .add || aop == .sub || aop == .or || aop == .and || aop == .xor

private theorem flagAlu_eval64_isSome (ver : Version) (aop : AluOp) (isImm : Bool) (a b : UInt64)
    (h : isFlagAluOp aop = true) : ∃ v, evalAlu64 ver aop isImm a b = some v := by
  cases aop <;> first
    | (exfalso; revert h; decide)
    | (simp only [evalAlu64]; first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩))

private theorem flagAlu_eval32_isSome (ver : Version) (aop : AluOp) (isImm : Bool) (a b : UInt64)
    (h : isFlagAluOp aop = true) : ∃ v, evalAlu32 ver aop isImm a b = some v := by
  cases aop <;> first
    | (exfalso; revert h; decide)
    | exact ⟨_, rfl⟩

/-- **Master Combinator 3 (`mkCertFusedCmpBranch`):**
    Covers ALL 4 `(is32, isImm)` variants of 2-slot `ALU + Jcc -> .fusedCmpBranch` in ONE proof!
    A writing op (`fusedWritesDst aop`) is the pair itself, so nothing is asked of `dst`. The
    test op `and` drops the write, which is sound only where `dst` is dead at both successors. -/
def mkCertFusedCmpBranch {p1 : PackedIrProg} {fl : ProgFlags} {exitMask : UInt16}
    {live : ByteArray} {pc : Nat}
    (is32 isImm : Bool) (aop : AluOp) (cond : JmpCond) (dst src : Reg)
    (brOff : Int16) (aluImm cmpImm : Int32)
    (hEndLe : pc + 2 ≤ p1.numSlots)
    (hFlag : isFlagAluOp aop = true)
    (hDstLt : dst.toNat < 10) (_hSrcLt : src.toNat < 11)
    (hDeadTgt : fusedWritesDst aop = false →
      isRegDeadAt live p1.numSlots (jumpTargetPc (pc + 1) brOff) dst = true)
    (hDeadFall : fusedWritesDst aop = false → isRegDeadAt live p1.numSlots (pc + 2) dst = true)
    (hSlot0 : p1.getSlot pc =
      match is32, isImm with
      | false, true  => .alu64Imm aop dst aluImm
      | false, false => .alu64Reg aop dst src
      | true,  true  => .alu32Imm aop dst aluImm
      | true,  false => .alu32Reg aop dst src)
    (hSlot1 : p1.getSlot (pc + 1) =
      if is32 then .jcc32Imm cond dst brOff cmpImm else .jcc64Imm cond dst brOff cmpImm) :
    CertifiedSpanRule p1 fl exitMask live pc where
  op2 := .fusedCmpBranch is32 isImm aop cond dst src brOff aluImm cmpImm
  span := 2
  clrInteriorLeaders := false
  span_pos := by omega
  pc_end_le := hEndLe
  op2_wf := trivial
  op2_nonEmpty := rfl
  p1_nonEmpty := by rw [hSlot0]; cases is32 <;> cases isImm <;> rfl
  clr_noCallReg := fun h => by cases h
  local_sim := fun {p2 sys s2 s1} hhdr hlive hR hcu hpc hcold hget2 _ => by
    have hpc1Lt : pc < p1.numSlots := by omega
    have hpc2Lt : pc + 1 < p1.numSlots := by omega
    have hRc := liveRel_clearCold hR
    have hag0 := liveRel_rfLiveAgree hR pc hpc
    -- Step 0 in `p1` via `stepPureSym` (guaranteed `some` since `isFlagAluOp aop`)
    have hvEx : ∃ v, (if is32 then evalAlu32 p1.version aop isImm (s1.vm.getReg dst)
          (if isImm then sext32To64 aluImm else s1.vm.getReg src)
        else evalAlu64 p1.version aop isImm (s1.vm.getReg dst)
          (if isImm then sext32To64 aluImm else s1.vm.getReg src)) = some v := by
      cases is32
      · exact flagAlu_eval64_isSome _ _ _ _ _ hFlag
      · exact flagAlu_eval32_isSome _ _ _ _ _ hFlag
    obtain ⟨v, hv1⟩ := hvEx
    have hsym0 : stepPureSym p1 pc s1.vm.getReg = some (pc + 1, rfSet s1.vm.getReg dst v, some dst, false) := by
      unfold stepPureSym; rw [hSlot0]
      cases is32 <;> cases isImm <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv1 ⊢ <;> simp [hv1]
    obtain ⟨rf2', hsym0_2, hag1, hpres0⟩ :=
      stepPureSym_congr (hlive pc hpc1Lt) hag0 hsym0 (fun w hw => by injection hw with h; subst h; exact hDstLt)
    have hneM : (aop == .mov) = false := by cases aop <;> first | rfl | (exfalso; revert hFlag; decide)
    have hneN : (aop == .neg) = false := by cases aop <;> first | rfl | (exfalso; revert hFlag; decide)
    have hv2 : (if is32 then evalAlu32 p1.version aop isImm (s2.vm.getReg dst)
          (if isImm then sext32To64 aluImm else s2.vm.getReg src)
        else evalAlu64 p1.version aop isImm (s2.vm.getReg dst)
          (if isImm then sext32To64 aluImm else s2.vm.getReg src)) = some v := by
      have hL0 := hlive pc hpc1Lt; unfold slotLiveReq liveSlotUseDef at hL0; rw [hSlot0] at hL0
      cases is32 <;> cases isImm <;> simp only [hneM, hneN, Bool.false_eq_true, ↓reduceIte] at hL0 hv1 ⊢
      · have hu := maskSub_req_use_smr hL0 (u16_or_allRegs_smr (regBit_and_allRegs dst) (regBit_and_allRegs src))
        have hdEq : s2.vm.getReg dst = s1.vm.getReg dst :=
          rfLiveAgree_getReg hag0 dst (fun _ => maskSub_trans (maskSub_or_left _ _) hu)
        have hsEq : s2.vm.getReg src = s1.vm.getReg src :=
          rfLiveAgree_getReg hag0 src (fun _ => maskSub_trans (maskSub_or_right _ _) hu)
        rw [hdEq, hsEq]; exact hv1
      · have hdEq : s2.vm.getReg dst = s1.vm.getReg dst :=
          rfLiveAgree_getReg hag0 dst (fun _ => maskSub_req_use_smr hL0 (regBit_and_allRegs dst))
        rw [hdEq]; exact hv1
      · have hu := maskSub_req_use_smr hL0 (u16_or_allRegs_smr (regBit_and_allRegs dst) (regBit_and_allRegs src))
        have hdEq : s2.vm.getReg dst = s1.vm.getReg dst :=
          rfLiveAgree_getReg hag0 dst (fun _ => maskSub_trans (maskSub_or_left _ _) hu)
        have hsEq : s2.vm.getReg src = s1.vm.getReg src :=
          rfLiveAgree_getReg hag0 src (fun _ => maskSub_trans (maskSub_or_right _ _) hu)
        rw [hdEq, hsEq]; exact hv1
      · have hdEq : s2.vm.getReg dst = s1.vm.getReg dst :=
          rfLiveAgree_getReg hag0 dst (fun _ => maskSub_req_use_smr hL0 (regBit_and_allRegs dst))
        rw [hdEq]; exact hv1
    -- Concrete step 0 in `p1`
    obtain ⟨st1, hst0, hpc1, hcu1, hfr1, hmem1, hfv1, hfl1, hfk1, hrd1, hrp1, hsz1, hhi1, hgr1, hcold1, hwf1, hval1⟩ :=
      stepPureSym_stepPackedIr (sys := sys) hcu (hpc.symm ▸ hpc1Lt) (hpc.symm ▸ hcold) hR.wf1 hR.valid1
        (hpc.symm ▸ hsym0) (fun w hw => by injection hw with h; subst h; exact hDstLt)
    have hpc1' : st1.vm.pc = pc + 1 := hpc1.trans (congrArg (· + 1) hpc)
    -- Compute `stepPackedIr p2 sys s2`. `regsA` is the register file after the ALU half.
    obtain ⟨regsA, hAsz, hAhi, hAne, hAdst, hp2⟩ : ∃ regsA : Array UInt64,
        regsA.size = s2.vm.regs.size ∧
        (∀ i, 11 ≤ i → regsA[i]! = s2.vm.regs[i]!) ∧
        (∀ r : Reg, r ≠ dst → regsA[r.toNat]! = s2.vm.getReg r) ∧
        (fusedWritesDst aop = true → regsA[dst.toNat]! = v) ∧
        stepPackedIr p2 sys s2 =
          if s2.vm.cu - 1 ≤ 0 then
            .halt .outOfCompute { s2.vm with regs := regsA, cu := s2.vm.cu - 1, pc := pc + 1 }
          else
            let tgt := if (if is32 then evalJcc32 cond v (sext32To64 cmpImm) else evalJcc64 cond v (sext32To64 cmpImm))
                       then jumpTargetPc (pc + 1) brOff else pc + 2
            .contSpan 1 (PackedIrState.clearWins { s2.vm with regs := regsA, cu := s2.vm.cu - 1 - 1, pc := tgt })
              (fun _ => { s2.vm with regs := regsA, cu := s2.vm.cu - 1, pc := pc + 1 }) := by
      refine ⟨if fusedWritesDst aop then (({ s2.vm with cu := s2.vm.cu - 1 } : VmState).setReg dst v).regs
          else s2.vm.regs, ?_, ?_, ?_, ?_, ?_⟩
      · split
        · exact array_set_bang_size _ _ _
        · rfl
      · intro i hi; split
        · exact getElem_bang_set_bang_ne s2.vm.regs dst.toNat i v (by omega)
        · rfl
      · intro r hr; split
        · exact vmState_getReg_setReg_ne { s2.vm with cu := s2.vm.cu - 1 } dst r v hr
        · rfl
      · intro hw; rw [ite_eq_left hw]
        exact getElem_bang_set_bang_self s2.vm.regs dst.toNat v (by have := hR.wf2; unfold RegsWf at this; omega)
      rw [stepPackedIr_p2_at hhdr hR hcu (hpc.symm ▸ hpc1Lt) (hpc.symm ▸ hcold) (hpc.symm ▸ hget2)]
      have hv2' : (if is32 then evalAlu32 p1.version aop isImm ({ s2.vm with cu := s2.vm.cu - 1 }.getReg dst)
            (if isImm then sext32To64 aluImm else { s2.vm with cu := s2.vm.cu - 1 }.getReg src)
          else evalAlu64 p1.version aop isImm ({ s2.vm with cu := s2.vm.cu - 1 }.getReg dst)
            (if isImm then sext32To64 aluImm else { s2.vm with cu := s2.vm.cu - 1 }.getReg src)) = some v := hv2
      have hpc2 : s2.vm.pc = pc := hR.pcEq.trans hpc
      simp only [stepOpView, IrOpView.slotSpan, hhdr.versionEq, hv2']
      by_cases hle1 : s2.vm.cu - 1 ≤ 0 <;> simp [hle1, hpc2]
    unfold PackedStepSim; rw [hp2]
    by_cases hcu1Le : s2.vm.cu - 1 ≤ 0
    · simp only [hcu1Le, ↓reduceIte]; intro n
      have hrun0 : packedSemantics.runState p1 sys (n + 1) s1 = packedSemantics.runState p1 sys n st1 := by
        rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hst0]
      rw [hrun0]
      have hst1Cu : st1.vm.cu ≤ 0 := by rw [hcu1, ← hR.cuEq]; exact hcu1Le
      cases n with
      | zero =>
        rw [PackedSemantics.runState]
        exact ⟨rfl, hpc1'.symm, by rw [hcu1, hR.cuEq], hR.framesEq.trans hfr1.symm, hR.memEq.trans hmem1.symm, fun h => by cases h⟩
      | succ m =>
        rw [runState_cu_le_zero p1 sys st1 hst1Cu]
        exact ⟨rfl, hpc1'.symm, by rw [hcu1, hR.cuEq], hR.framesEq.trans hfr1.symm, hR.memEq.trans hmem1.symm, fun h => by cases h⟩
    · simp only [hcu1Le, ↓reduceIte]
      -- Step 1 in `p1` (the `jcc` at `pc + 1`)
      have hcu1Pos : ¬ st1.vm.cu ≤ 0 := fun h => hcu1Le (by rwa [hcu1, ← hR.cuEq] at h)
      let taken := if is32 then evalJcc32 cond v (sext32To64 cmpImm) else evalJcc64 cond v (sext32To64 cmpImm)
      let tgt := if taken then jumpTargetPc (pc + 1) brOff else pc + 2
      have hsym1 : stepPureSym p1 (pc + 1) st1.vm.getReg = some (tgt, st1.vm.getReg, none, true) := by
        unfold stepPureSym; rw [hSlot1]
        have hdst1 : st1.vm.getReg dst = v := by rw [hgr1]; simp [rfSet]
        cases is32 <;> simp [taken, tgt, hdst1]
      obtain ⟨rf2'', hsym1_2, hag2, _⟩ := stepPureSym_congr (hlive (pc + 1) hpc2Lt)
        (by simpa [hgr1] using hag1) hsym1 (fun _ h => by cases h)
      obtain ⟨st2, hst1, hpc2, hcu2, hfr2, hmem2, hfv2, hfl2, hfk2, hrd2, hrp2, hsz2, hhi2, hgr2, hcold2, hwf2, hval2⟩ :=
        stepPureSym_stepPackedIr (sys := sys) hcu1Pos (hpc1'.symm ▸ hpc2Lt) (by simp [hcold1]) hwf1 hval1
          (hpc1'.symm ▸ hsym1) (fun _ h => by cases h)
      have hdeadTgt : fusedWritesDst aop = false →
          (getSlotLive live p1.numSlots tgt &&& regBit dst) = 0 := by
        intro hwd; dsimp only [tgt]; split
        · exact beq_iff_eq.mp (hDeadTgt hwd)
        · exact beq_iff_eq.mp (hDeadFall hwd)
      have hR2 : LiveRel p1 fl live (winSpecAt p1)
          (PackedIrState.clearWins { s2.vm with regs := regsA, cu := s2.vm.cu - 1 - 1, pc := tgt }) st2 := {
        pcEq := hpc2.symm
        cuEq := by change s2.vm.cu - 1 - 1 = st2.vm.cu; rw [hcu2, hcu1, hR.cuEq]
        framesEq := hR.framesEq.trans (hfr1.symm.trans hfr2.symm)
        memEq := hR.memEq.trans (hmem1.symm.trans hmem2.symm)
        faultVaddrEq := hR.faultVaddrEq.trans (hfv1.symm.trans hfv2.symm)
        faultLenEq := hR.faultLenEq.trans (hfl1.symm.trans hfl2.symm)
        faultKindEq := hR.faultKindEq.trans (hfk1.symm.trans hfk2.symm)
        returnDataEq := hR.returnDataEq.trans (hrd1.symm.trans hrd2.symm)
        returnProgramIdEq := hR.returnProgramIdEq.trans (hrp1.symm.trans hrp2.symm)
        regsSizeEq := hAsz.trans (hR.regsSizeEq.trans (hsz1.symm.trans hsz2.symm))
        regsHiEq := fun i hi hlti => by
          have h1 := hR.regsHiEq i hi (hsz1 ▸ hsz2 ▸ hlti)
          have h2 := hhi1 i hi (hsz1 ▸ hsz2 ▸ hlti)
          have h3 := hhi2 i hi (hsz2 ▸ hlti)
          exact (hAhi i hi).trans (h1.trans (h2.symm.trans h3.symm))
        coldEq := hcold2.symm
        coldWinsNone := fun h => by cases h
        wf2 := by
          have h11 : 11 ≤ s2.vm.regs.size := hR.wf2
          exact show 11 ≤ regsA.size from hAsz ▸ h11
        wf1 := hwf2
        valid2 := PackedIrState.valid_clearWins _ false, valid1 := hval2
        noFrames := fun h => hfr2.trans (hfr1.trans (hR.noFrames h))
        noCold := fun _ => hcold2
        regsLive := by
          simp only [hcold2, Bool.false_eq_true, ↓reduceIte, hpc2]
          intro r hr hbit
          have hg1 : st2.vm.getReg r = st1.vm.getReg r := congrFun hgr2 r
          change regsA[r.toNat]! = st2.vm.getReg r
          by_cases hrd : r = dst
          · -- `dst` itself: a writing op put `v` there on both sides; for `and` it is dead here.
            rw [hrd] at hbit hg1 ⊢
            cases hwd : fusedWritesDst aop
            · exact absurd (hdeadTgt hwd) hbit
            · rw [hAdst hwd, hg1, hgr1]; simp [rfSet]
          · have hrf2Eq : rf2'' r = rf2' r := by
              unfold stepPureSym at hsym1_2; rw [hSlot1] at hsym1_2
              cases is32 <;> simp at hsym1_2 <;> rw [← hsym1_2.2]
            have hg2 : s2.vm.getReg r = rf2' r := (hpres0 r (fun w hw => by injection hw with h; subst h; exact hrd)).1.symm
            rw [hAne r hrd, hg1, show s2.vm.getReg r = rf2'' r from hg2.trans hrf2Eq.symm]
            exact hag2.1 r hr hbit
        winSpec2 := winSpecHolds_clearWins _ _ false
      }
      intro n
      by_cases h1le : 1 ≤ n
      · simp only [h1le, ↓reduceIte]
        refine ⟨st2, hR2, ?_⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hst0]; dsimp only
        rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hst1]; dsimp only
        congr 1
      · simp only [h1le, ↓reduceIte]
        have hn0 : n = 0 := by omega
        subst hn0
        rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hst0]; dsimp only
        rw [PackedSemantics.runState]
        exact ⟨rfl, hpc1'.symm, by rw [hcu1, hR.cuEq], hR.framesEq.trans hfr1.symm, hR.memEq.trans hmem1.symm, fun h => by cases h⟩

/-- Concrete 1-step lemma for `.fastWinLoad` under `PackedIrStateValid`. -/
private theorem step1_fastWinLoad {p1 : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    {ws : UInt8} {dst base : Reg} {off : Int16} {delta : UInt16}
    (hcu : ¬ s.vm.cu ≤ 0) (hlt : s.vm.pc < p1.numSlots)
    (hcold : ¬ (s.coldMidBlock && !p1.isLeader s.vm.pc) = true)
    (hval : PackedIrStateValid s)
    (hop : p1.getSlot s.vm.pc = .fastWinLoad ws .b8 dst base off delta) :
    let addr := s.vm.getReg base + sextInt64 off.toInt
    stepPackedIr p1 sys s =
      match s.vm.mem.loadWithCfg p1.cfg .b8 addr with
      | none   => .halt .accessViolation (loadFaultVm p1.cfg { s.vm with cu := s.vm.cu - 1 } .b8 addr)
      | some v => .cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 }, coldMidBlock := false }.setReg dst v (s.vm.pc + 1)) := by
  have hnorm : stepPackedIr p1 sys s = stepOpView p1 sys (.fastWinLoad ws .b8 dst base off delta) { s with coldMidBlock := false } false := by
    unfold stepPackedIr; simp only [hcu, show ¬ s.vm.pc ≥ p1.numSlots by omega, hcold, Bool.false_eq_true, ↓reduceIte, hop]
  rw [hnorm]; simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  have hloadEq : (if p1.cfg.enableStackFrameGaps then s.vm.mem.loadWithCfg p1.cfg .b8 ({ s.vm with cu := s.vm.cu - 1 }.getReg base + sextInt64 off.toInt)
      else execFastWinLoad { s.vm with cu := s.vm.cu - 1 } ({ s with coldMidBlock := false }.getWin ws) .b8 base off delta) =
      s.vm.mem.loadWithCfg p1.cfg .b8 (s.vm.getReg base + sextInt64 off.toInt) := by
    cases hgap : p1.cfg.enableStackFrameGaps with
    | true => rfl
    | false =>
      have hwv : ∀ lw, ({ s with coldMidBlock := false } : PackedIrState).getWin ws = some lw → WinValid { s.vm with cu := s.vm.cu - 1 } lw := fun lw hlw => by
        unfold PackedIrState.getWin at hlw
        have hv0 := if h0 : ws == 0 then (by simp [h0] at hlw; exact hval.1 lw hlw) else (by simp [h0] at hlw; exact hval.2 lw hlw)
        exact winValid_of_memLayoutEq hv0 rfl (memLayoutEq_refl _)
      rw [execFastWinLoad_eq_load _ _ hwv]
      unfold GuestMem.loadWithCfg; simp [hgap, VmState.getReg]
  simp only [hloadEq]; rfl

/-- Concrete 1-step lemma for `.fastWinStoreReg` under `PackedIrStateValid`. -/
private theorem step1_fastWinStoreReg {p1 : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    {ws : UInt8} {base src : Reg} {off : Int16} {delta : UInt16}
    (hcu : ¬ s.vm.cu ≤ 0) (hlt : s.vm.pc < p1.numSlots)
    (hcold : ¬ (s.coldMidBlock && !p1.isLeader s.vm.pc) = true)
    (hval : PackedIrStateValid s)
    (hop : p1.getSlot s.vm.pc = .fastWinStoreReg ws .b8 base src off delta) :
    let addr := s.vm.getReg base + sextInt64 off.toInt
    stepPackedIr p1 sys s =
      match s.vm.mem.storeWithCfg p1.cfg .b8 addr (s.vm.getReg src) with
      | none      => .halt .accessViolation (storeFaultVm p1.cfg { s.vm with cu := s.vm.cu - 1 } .b8 addr)
      | some mem' => .cont { s with vm := { s.vm with cu := s.vm.cu - 1, mem := mem', pc := s.vm.pc + 1 }, coldMidBlock := false } := by
  have hnorm : stepPackedIr p1 sys s = stepOpView p1 sys (.fastWinStoreReg ws .b8 base src off delta) { s with coldMidBlock := false } false := by
    unfold stepPackedIr; simp only [hcu, show ¬ s.vm.pc ≥ p1.numSlots by omega, hcold, Bool.false_eq_true, ↓reduceIte, hop]
  rw [hnorm]; simp only [stepOpView, IrOpView.slotSpan, Bool.false_and]
  have hstEq : (if p1.cfg.enableStackFrameGaps then s.vm.mem.storeWithCfg p1.cfg .b8 ({ s.vm with cu := s.vm.cu - 1 }.getReg base + sextInt64 off.toInt) ({ s.vm with cu := s.vm.cu - 1 }.getReg src)
      else execFastWinStore { s.vm with cu := s.vm.cu - 1 } ({ s with coldMidBlock := false }.getWin ws) .b8 base off delta ({ s.vm with cu := s.vm.cu - 1 }.getReg src)) =
      s.vm.mem.storeWithCfg p1.cfg .b8 (s.vm.getReg base + sextInt64 off.toInt) (s.vm.getReg src) := by
    cases hgap : p1.cfg.enableStackFrameGaps with
    | true => rfl
    | false =>
      have hwv : ∀ lw, ({ s with coldMidBlock := false } : PackedIrState).getWin ws = some lw → WinValid { s.vm with cu := s.vm.cu - 1 } lw := fun lw hlw => by
        unfold PackedIrState.getWin at hlw
        have hv0 := if h0 : ws == 0 then (by simp [h0] at hlw; exact hval.1 lw hlw) else (by simp [h0] at hlw; exact hval.2 lw hlw)
        exact winValid_of_memLayoutEq hv0 rfl (memLayoutEq_refl _)
      rw [execFastWinStore_eq_store _ _ hwv]
      unfold GuestMem.storeWithCfg; simp [hgap, VmState.getReg]
  simp only [hstEq]; rfl

private theorem live_out_fastWinLoad {p1 : PackedIrProg} {exitMask : UInt16} {live : ByteArray}
    {q : Nat} {ws : UInt8} {dst base : Reg} {off : Int16} {delta : UInt16}
    (h : maskSub (slotLiveReq p1 exitMask live q) (getSlotLive live p1.numSlots q))
    (hop : p1.getSlot q = .fastWinLoad ws .b8 dst base off delta) :
    maskSub (getSlotLive live p1.numSlots (q + 1) &&& ~~~regBit dst) (getSlotLive live p1.numSlots q) ∧
    maskSub (regBit base) (getSlotLive live p1.numSlots q) := by
  unfold slotLiveReq liveSlotUseDef at h; rw [hop] at h; dsimp only [IrOpView.slotSpan] at h
  exact ⟨maskSub_req_out_smr h (getSlotLive_allRegs_smr _ _ _), maskSub_req_use_smr h (regBit_and_allRegs base)⟩

private theorem live_out_fastWinStoreReg {p1 : PackedIrProg} {exitMask : UInt16} {live : ByteArray}
    {q : Nat} {ws : UInt8} {base src : Reg} {off : Int16} {delta : UInt16}
    (h : maskSub (slotLiveReq p1 exitMask live q) (getSlotLive live p1.numSlots q))
    (hop : p1.getSlot q = .fastWinStoreReg ws .b8 base src off delta) :
    maskSub (getSlotLive live p1.numSlots (q + 1)) (getSlotLive live p1.numSlots q) ∧
    maskSub (regBit base) (getSlotLive live p1.numSlots q) ∧
    maskSub (regBit src) (getSlotLive live p1.numSlots q) := by
  unfold slotLiveReq liveSlotUseDef at h; rw [hop] at h; dsimp only [IrOpView.slotSpan] at h
  have hu := maskSub_req_use_smr h (u16_or_allRegs_smr (regBit_and_allRegs base) (regBit_and_allRegs src))
  have ho := maskSub_req_out_smr h (getSlotLive_allRegs_smr _ _ _)
  have h0 : (getSlotLive live p1.numSlots (q + 1) &&& ~~~(0 : UInt16)) = getSlotLive live p1.numSlots (q + 1) := by
    apply UInt16.eq_of_toBitVec_eq; simp
  rw [h0] at ho
  exact ⟨ho, maskSub_trans (maskSub_or_left _ _) hu, maskSub_trans (maskSub_or_right _ _) hu⟩

private theorem maskSub_back_reg {live : ByteArray} {n q1 q2 : Nat} {w r : Reg}
    (hr : r.toNat < 11) (hne : r ≠ w)
    (hr2 : maskSub (regBit r) (getSlotLive live n q2))
    (hsub : maskSub (getSlotLive live n q2 &&& ~~~regBit w) (getSlotLive live n q1)) :
    maskSub (regBit r) (getSlotLive live n q1) := by
  refine maskSub_trans ?_ hsub
  unfold maskSub; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) hr2
  simp only [UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not] at h1 ⊢
  have hrb : ∀ x : Reg, x.toNat < 11 → (regBit x).toBitVec.getLsbD i = decide (i = x.toNat) := fun x hx => by
    unfold regBit IrOpView.regBit; simp only [hx, ↓reduceIte]
    have hsh : ((1 : UInt16) <<< x.toUInt16).toBitVec.getLsbD i =
        (1#16 <<< (x.toUInt16.toBitVec.toNat % 16)).getLsbD i := rfl
    rw [hsh, BitVec.getLsbD_shiftLeft]
    have hxM : x.toUInt16.toBitVec.toNat % 16 = x.toNat := by change x.toNat % 16 = x.toNat; exact Nat.mod_eq_of_lt (by omega)
    rw [hxM]; by_cases hlt : i < x.toNat
    · simp [hi, hlt, show i ≠ x.toNat by omega]
    · by_cases heq : i = x.toNat
      · subst heq; simp [hi]
      · have hne0 : i - x.toNat ≠ 0 := by omega
        have h1b : (1#16 : BitVec 16).getLsbD (i - x.toNat) = false := by
          have : ∀ k : Fin 16, k.val ≠ 0 → (1#16 : BitVec 16).getLsbD k.val = false := by decide
          exact this ⟨i - x.toNat, by omega⟩ hne0
        simp [hi, hlt, heq, h1b]
  by_cases hri : (regBit r).toBitVec.getLsbD i = true
  · rw [hri] at h1 ⊢; simp at h1
    rw [hrb r hr] at hri; have hiEq : i = r.toNat := of_decide_eq_true hri
    have hwf : (regBit w).toBitVec.getLsbD i = false := by
      by_cases hw11 : w.toNat < 11
      · rw [hrb w hw11]; exact decide_eq_false (fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hiEq.symm.trans h))))
      · unfold regBit IrOpView.regBit; simp [hw11]
    rw [hwf]; simp [hi, h1]
  · simp [hri]

private theorem winExpect_from_winPairGet {wp : WinExpect × WinExpect} {ws : UInt8} {wf : WinFact}
    {st : PackedIrState}
    (hspec : WinExpectHolds st 0 wp.1 ∧ WinExpectHolds st 1 wp.2)
    (hws : ws.toNat < 2) (hget : (winPairGet wp ws).le (.exact wf)) :
    WinExpectHolds st ws (.exact wf) := by
  unfold winPairGet at hget
  by_cases h0 : ws == 0
  · have hws0 : ws = 0 := beq_iff_eq.mp h0
    subst hws0; simp only [beq_self_eq_true, ↓reduceIte] at hget; exact winExpectHolds_mono hget hspec.1
  · have hws1 : ws = 1 := by
      have hne : ws ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have : ws.toNat ≠ 0 := fun h => hne (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
      have h1 : (1 : UInt8).toBitVec.toNat = 1 := rfl
      change ws.toNat = (1 : UInt8).toBitVec.toNat; omega
    subst hws1; simp only [h0, Bool.false_eq_true, ↓reduceIte] at hget; exact winExpectHolds_mono hget hspec.2

/-- **Master Combinator 4a (`mkCertWinLoadPair64`):**
    2-slot adjacent `.b8` `fastWinLoad` pair under dominating `WinFact` → `.macroOp .winLoadPair64`. -/
def mkCertWinLoadPair64 {p1 : PackedIrProg} {fl : ProgFlags} {exitMask : UInt16}
    {live : ByteArray} {pc : Nat}
    (ws : UInt8) (dst1 dst2 base : Reg) (off1 off2 : Int16) (d1 d2 : UInt16) (wf : WinFact)
    (hEndLe : pc + 2 ≤ p1.numSlots) (hWs : ws.toNat < 2)
    (hd1Lt : dst1.toNat < 10) (hd2Lt : dst2.toNat < 10) (_hBaseLt : base.toNat < 11)
    (hd1NeB : dst1 ≠ base) (_hd1Ne2 : dst1 ≠ dst2)
    (hOff2 : off2.toInt = off1.toInt + 8) (_hD2 : d2.toNat = d1.toNat + 8)
    (hWin : (winPairGet (winSpecAt p1 pc) ws).le (.exact wf))
    (hWfBase : wf.baseReg = base) (hWfMin : wf.minOff.toInt + (d1.toNat : Int) = off1.toInt)
    (hSlot0 : p1.getSlot pc = .fastWinLoad ws .b8 dst1 base off1 d1)
    (hSlot1 : p1.getSlot (pc + 1) = .fastWinLoad ws .b8 dst2 base off2 d2) :
    CertifiedSpanRule p1 fl exitMask live pc where
  op2 := .macroOp .winLoadPair64 2 2 2 ws dst1 dst2 0 d1.toUInt32 0
  span := 2
  clrInteriorLeaders := false
  span_pos := by omega
  pc_end_le := hEndLe
  op2_wf := by dsimp only [IrOpView.WellFormed]; decide
  op2_nonEmpty := rfl
  p1_nonEmpty := by rw [hSlot0]; rfl
  clr_noCallReg := fun h => by cases h
  local_sim := fun {p2 sys s2 s1} hhdr hlive hR hcu hpc hcold hget2 htails => by
    have hL0 := live_out_fastWinLoad (hlive pc (by omega)) hSlot0
    have hL1 := live_out_fastWinLoad (hlive (pc + 1) (by omega)) hSlot1
    have hRc := liveRel_clearCold hR
    have hrl : RegAgreeOn (getSlotLive live p1.numSlots pc) s2.vm s1.vm := by simpa [hpc] using hRc.regsLive
    have hbaseEq : s2.vm.getReg base = s1.vm.getReg base := liveRel_getReg_any hRc hrl base (fun _ => hL0.2)
    have ht1 : p2.getSlot (pc + 1) = .fastWinLoad ws .b8 dst2 base off2 d2 :=
      (htails 1 (by omega) (by omega)).trans hSlot1
    have hoffSub : off2.toInt - 8 = off1.toInt := by omega
    have hws2 : WinExpectHolds s2 ws (.exact wf) := by
      have hpc2 : s2.vm.pc = pc := hR.pcEq.trans hpc
      have hs := hRc.winSpec2 rfl
      rw [show ({ s2 with coldMidBlock := false } : PackedIrState).vm.pc = pc from hpc2] at hs
      simpa [WinExpectHolds, PackedIrState.getWin] using winExpect_from_winPairGet hs hWs hWin
    have hVal2 : ∀ lw, s2.getWin ws = some lw → WinValid s2.vm lw := fun lw hlw => by
      unfold PackedIrState.getWin at hlw
      by_cases h0 : ws == 0
      · simp [h0] at hlw; exact hR.valid2.1 lw hlw
      · simp [h0] at hlw; exact hR.valid2.2 lw hlw
    let addr1 := s1.vm.getReg base + sextInt64 off1.toInt
    let addr2 := s1.vm.getReg base + sextInt64 off2.toInt
    -- Show fast-path and cold-path `(v1?, v2?)` in `p2` BOTH equal `s1.vm.mem.loadWithCfg`!
    have hpairEq :
        let win? := if p1.cfg.enableStackFrameGaps then none else s2.getWin ws
        (match win? with
         | some lw =>
           if d1.toNat + 16 ≤ lw.span then
             (some (readRegionBytes (getRegion s2.vm.mem lw.region) .b8 (lw.hostOff + d1.toNat)),
              some (readRegionBytes (getRegion s2.vm.mem lw.region) .b8 (lw.hostOff + d1.toNat + 8)),
              (0 : UInt64), (0 : UInt64))
           else
             (s2.vm.mem.loadWithCfg p1.cfg .b8 (s2.vm.getReg base + sextInt64 (off2.toInt - 8)),
              s2.vm.mem.loadWithCfg p1.cfg .b8 (s2.vm.getReg base + sextInt64 off2.toInt),
              s2.vm.getReg base + sextInt64 (off2.toInt - 8), s2.vm.getReg base + sextInt64 off2.toInt)
         | none =>
           (s2.vm.mem.loadWithCfg p1.cfg .b8 (s2.vm.getReg base + sextInt64 (off2.toInt - 8)),
            s2.vm.mem.loadWithCfg p1.cfg .b8 (s2.vm.getReg base + sextInt64 off2.toInt),
            s2.vm.getReg base + sextInt64 (off2.toInt - 8), s2.vm.getReg base + sextInt64 off2.toInt)).1 =
          s1.vm.mem.loadWithCfg p1.cfg .b8 addr1 ∧
        (match win? with
         | some lw =>
           if d1.toNat + 16 ≤ lw.span then
             (some (readRegionBytes (getRegion s2.vm.mem lw.region) .b8 (lw.hostOff + d1.toNat)),
              some (readRegionBytes (getRegion s2.vm.mem lw.region) .b8 (lw.hostOff + d1.toNat + 8)),
              (0 : UInt64), (0 : UInt64))
           else
             (s2.vm.mem.loadWithCfg p1.cfg .b8 (s2.vm.getReg base + sextInt64 (off2.toInt - 8)),
              s2.vm.mem.loadWithCfg p1.cfg .b8 (s2.vm.getReg base + sextInt64 off2.toInt),
              s2.vm.getReg base + sextInt64 (off2.toInt - 8), s2.vm.getReg base + sextInt64 off2.toInt)
         | none =>
           (s2.vm.mem.loadWithCfg p1.cfg .b8 (s2.vm.getReg base + sextInt64 (off2.toInt - 8)),
            s2.vm.mem.loadWithCfg p1.cfg .b8 (s2.vm.getReg base + sextInt64 off2.toInt),
            s2.vm.getReg base + sextInt64 (off2.toInt - 8), s2.vm.getReg base + sextInt64 off2.toInt)).2.1 =
          s1.vm.mem.loadWithCfg p1.cfg .b8 addr2 := by
      cases hgap : p1.cfg.enableStackFrameGaps with
      | true => simp [hR.memEq, hbaseEq, hoffSub, addr1, addr2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hlw : s2.getWin ws with
        | none => simp [hR.memEq, hbaseEq, hoffSub, addr1, addr2]
        | some lw =>
          dsimp only; split
          · rename_i hsp
            obtain ⟨hbr, hmin, hspEq, _⟩ := hws2 lw hlw
            have hv1 := winFact_load_eq_loadWithCfg (cfg := p1.cfg) hgap (hVal2 lw hlw)
              ⟨hbr, hmin, hspEq⟩ d1.toNat off1.toInt hWfMin (by omega)
            have hv2 := winFact_load_eq_loadWithCfg (cfg := p1.cfg) hgap (hVal2 lw hlw)
              ⟨hbr, hmin, hspEq⟩ (d1.toNat + 8) off2.toInt (by omega) (by omega)
            rw [hWfBase, hbaseEq] at hv1 hv2
            exact ⟨hv1.trans (by rw [hR.memEq]), by simpa [Nat.add_assoc] using hv2.trans (by rw [hR.memEq])⟩
          · simp [hR.memEq, hbaseEq, hoffSub, addr1, addr2]
    have hstep0 := step1_fastWinLoad (sys := sys) hcu (hpc.symm ▸ by omega) (hpc.symm ▸ hcold) hR.valid1 (hpc.symm ▸ hSlot0)
    dsimp only at hstep0
    have hd1Eq : d1.toUInt32.toNat = d1.toNat := UInt16.toNat_toUInt32 d1
    have hp2Base := stepPackedIr_p2_at (sys := sys) hhdr hR hcu (hpc.symm ▸ by omega) (hpc.symm ▸ hcold) (hpc.symm ▸ hget2)
    have hstep2Eq : stepPackedIr p2 sys s2 =
        match s1.vm.mem.loadWithCfg p1.cfg .b8 addr1 with
        | none => .halt .accessViolation (loadFaultVm p1.cfg { s2.vm with cu := s2.vm.cu - 1 } .b8 addr1)
        | some v1 =>
          if s2.vm.cu.toInt < 2 then
            .halt .outOfCompute { s2.vm.setReg dst1 v1 with cu := 0, pc := pc + 1 }
          else
            match s1.vm.mem.loadWithCfg p1.cfg .b8 addr2 with
            | none =>
              stepMacroFaultAt s2 1 .accessViolation
                (loadFaultVm p1.cfg { s2.vm.setReg dst1 v1 with cu := s2.vm.cu - 2, pc := pc + 1 } .b8 addr2)
            | some v2 =>
              .contSpan 1 ({ s2 with vm := { s2.vm with cu := s2.vm.cu - 2 }, coldMidBlock := false }.setReg2 dst1 v1 dst2 v2 (pc + 2))
                (fun _ => { s2.vm.setReg dst1 v1 with cu := s2.vm.cu - 1, pc := pc + 1 }) := by
      rw [hp2Base]
      have hpc2 : s2.vm.pc = pc := hR.pcEq.trans hpc
      have hsp2 : (if (2 : UInt8) == 0 then 1 else (2 : UInt8).toNat) = 2 := rfl
      simp only [stepOpView, stepMacroOp, hhdr.cfgEq, hpc2, ht1, hd1Eq,
        PackedIrState.getWin]
      have hpr1 := hpairEq.1; have hpr2 := hpairEq.2
      dsimp only [PackedIrState.getWin] at hpr1 hpr2
      cases hgap : p1.cfg.enableStackFrameGaps <;> simp only [hgap, Bool.false_eq_true, ↓reduceIte] at hpr1 hpr2 ⊢
      · cases hlw : (if ws == 0 then s2.win0 else s2.win1) with
        | none =>
          simp only [hlw, hR.memEq, hbaseEq, hoffSub] at hpr1 hpr2 ⊢
          cases s1.vm.mem.loadWithCfg p1.cfg .b8 addr1 with
          | none => rfl
          | some v1 =>
            dsimp only
            by_cases hlt2 : s2.vm.cu.toInt < 2
            · simp only [hlt2, ↓reduceIte]
            · simp only [hlt2, ↓reduceIte]
              cases s1.vm.mem.loadWithCfg p1.cfg .b8 addr2 with
              | none => simp [stepMacroFaultAt, hlt2, hpc2, addr2]
              | some v2 => simp [hpc2]
        | some lw =>
          simp only [hlw] at hpr1 hpr2 ⊢
          by_cases hsp : d1.toNat + 16 ≤ lw.span
          · simp only [hsp, ↓reduceIte] at hpr1 hpr2 ⊢
            rw [← hpr1, ← hpr2]
            by_cases hlt2 : s2.vm.cu.toInt < 2
            · simp [hlt2]
            · simp [hlt2, hpc2]
          · simp only [hsp, ↓reduceIte, hR.memEq, hbaseEq, hoffSub] at hpr1 hpr2 ⊢
            cases s1.vm.mem.loadWithCfg p1.cfg .b8 addr1 with
            | none => rfl
            | some v1 =>
              dsimp only
              by_cases hlt2 : s2.vm.cu.toInt < 2
              · simp only [hlt2, ↓reduceIte]
              · simp only [hlt2, ↓reduceIte]
                cases s1.vm.mem.loadWithCfg p1.cfg .b8 addr2 with
                | none => simp [stepMacroFaultAt, hlt2, hpc2, addr2]
                | some v2 => simp [hpc2]
      · simp only [hR.memEq, hbaseEq, hoffSub]
        cases s1.vm.mem.loadWithCfg p1.cfg .b8 addr1 with
        | none => rfl
        | some v1 =>
          dsimp only
          by_cases hlt2 : s2.vm.cu.toInt < 2
          · simp only [hlt2, ↓reduceIte]
          · simp only [hlt2, ↓reduceIte]
            cases s1.vm.mem.loadWithCfg p1.cfg .b8 addr2 with
            | none => simp [stepMacroFaultAt, hlt2, hpc2, addr2]
            | some v2 => simp [hpc2]
    cases hm1 : s1.vm.mem.loadWithCfg p1.cfg .b8 addr1 with
    | none =>
      rw [hm1] at hstep0 hstep2Eq
      unfold PackedStepSim; rw [hstep2Eq]; intro n
      rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hstep0]
      exact ⟨rfl, hR.pcEq, by simp [loadFaultVm, hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
    | some v1 =>
      rw [hm1] at hstep0 hstep2Eq
      let st1 := ({ s1 with vm := { s1.vm with cu := s1.vm.cu - 1 }, coldMidBlock := false } : PackedIrState).setReg dst1 v1 (pc + 1)
      have hst0' : stepPackedIr p1 sys s1 = .cont st1 := by simpa [st1, hpc] using hstep0
      have hval1 : PackedIrStateValid st1 :=
        PackedIrState.valid_setReg (PackedIrState.valid_of_vm_update hR.valid1 rfl (memLayoutEq_refl _)) dst1 v1 (pc + 1)
      have hwf1 : RegsWf st1.vm := setReg_preserves_regsWf _ dst1 v1 hR.wf1
      by_cases hlt2 : s2.vm.cu.toInt < 2
      · simp only [hlt2, ↓reduceIte] at hstep2Eq
        have hcuGt : 0 < s1.vm.cu.toInt := by have : ¬ s1.vm.cu.toInt ≤ 0 := fun h => hcu (Int64.le_iff_toInt_le.mpr h); omega
        have hcuEq1 : s1.vm.cu.toInt = 1 := by rw [hR.cuEq] at hlt2; omega
        have hst1Cu : st1.vm.cu = 0 := int64_sub_zero_of_eq s1.vm.cu 1 hcuEq1
        unfold PackedStepSim; rw [hstep2Eq]; intro n
        rw [runState_succ_cont p1 sys n hst0']
        cases n with
        | zero =>
          rw [runState_zero]
          exact ⟨rfl, rfl, hst1Cu.symm, hR.framesEq, hR.memEq, fun h => by cases h⟩
        | succ m =>
          rw [runState_cu_le_zero p1 sys st1 (by rw [hst1Cu]; decide)]
          exact ⟨rfl, rfl, hst1Cu.symm, hR.framesEq, hR.memEq, fun h => by cases h⟩
      · simp only [hlt2, ↓reduceIte] at hstep2Eq
        have hcu1Pos : ¬ st1.vm.cu ≤ 0 := by
          change ¬ (s1.vm.cu - Int64.ofInt (1 : Nat)) ≤ 0
          exact cu_not_le_zero_of_sub (by rw [← hR.cuEq]; omega)
        have hbase1 : st1.vm.getReg base = s1.vm.getReg base := vmState_getReg_setReg_ne _ dst1 base v1 hd1NeB.symm
        have hstep1 := step1_fastWinLoad (sys := sys) hcu1Pos (by change pc + 1 < p1.numSlots; omega)
          (by simp [st1, PackedIrState.setReg]) hval1 (by change p1.getSlot (pc + 1) = _; exact hSlot1)
        dsimp only at hstep1
        have hmem1 : st1.vm.mem = s1.vm.mem := rfl
        rw [hmem1, show st1.vm.getReg base + sextInt64 off2.toInt = addr2 from by rw [hbase1]] at hstep1
        cases hm2 : s1.vm.mem.loadWithCfg p1.cfg .b8 addr2 with
        | none =>
          rw [hm2] at hstep1 hstep2Eq
          apply sim_stepMacroFaultAt_pure hcu (liveRel_vmObsEq hR) (by simpa [hR.pcEq, hpc] using hstep2Eq)
          refine PureTrace.step (s' := st1) (fun _ => ⟨hst0', fun h => absurd rfl h, rfl, rfl, rfl⟩)
            (fun _ => PureTrace.done ⟨by rw [hpc]; rfl, rfl, rfl, rfl, fun hpos =>
              ⟨loadFaultVm p1.cfg { st1.vm with cu := st1.vm.cu - 1 } .b8 addr2, hstep1,
                ⟨rfl, rfl, by change s2.vm.cu - 2 = s1.vm.cu - 1 - 1
                              rw [hR.cuEq, show (2 : Int64) = Int64.ofInt ((1 + 1 : Nat) : Int) from rfl, ← int64_sub_succ]; rfl,
                 hR.framesEq, hR.memEq, fun h => by cases h⟩⟩⟩)
        | some v2 =>
          rw [hm2] at hstep1 hstep2Eq
          let st2 := ({ st1 with vm := { st1.vm with cu := st1.vm.cu - 1 }, coldMidBlock := false } : PackedIrState).setReg dst2 v2 (pc + 2)
          have hst1' : stepPackedIr p1 sys st1 = .cont st2 := by rw [← hmem1] at hstep1; exact hstep1
          let nextSt := ({ s2 with vm := { s2.vm with cu := s2.vm.cu - 2 }, coldMidBlock := false } : PackedIrState).setReg2 dst1 v1 dst2 v2 (pc + 2)
          have hsub : maskSub ((getSlotLive live p1.numSlots (pc + 2) &&& ~~~regBit dst2) &&& ~~~regBit dst1)
              (getSlotLive live p1.numSlots pc) := by
            refine maskSub_trans ?_ hL0.1
            unfold maskSub; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i _
            have h1 := congrArg (fun x : UInt16 => x.toBitVec.getLsbD i) hL1.1
            simp only [UInt16.toBitVec_and, UInt16.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not] at h1 ⊢
            cases hA : (getSlotLive live p1.numSlots (pc + 2)).toBitVec.getLsbD i <;>
            cases hB : (regBit dst2).toBitVec.getLsbD i <;>
            cases hC : (regBit dst1).toBitVec.getLsbD i <;> simp_all
          have hwin0 := winSpecAt_le_of_pureWrite (show pureWriteDst? (p1.getSlot pc) = some dst1 by rw [hSlot0]; rfl)
          have hwin1 := winSpecAt_le_of_pureWrite (show pureWriteDst? (p1.getSlot (pc + 1)) = some dst2 by rw [hSlot1]; rfl)
          have hsz2 : st2.vm.regs.size = s1.vm.regs.size := by
            change ((s1.vm.regs.set! dst1.toNat v1).set! dst2.toNat v2).size = s1.vm.regs.size
            simp
          have hR2 : LiveRel p1 fl live (winSpecAt p1) nextSt st2 := {
            pcEq := rfl
            cuEq := by change s2.vm.cu - 2 = s1.vm.cu - 1 - 1
                       rw [hR.cuEq, show (2 : Int64) = Int64.ofInt ((1 + 1 : Nat) : Int) from rfl, ← int64_sub_succ]; rfl
            framesEq := hR.framesEq, memEq := hR.memEq
            faultVaddrEq := hR.faultVaddrEq, faultLenEq := hR.faultLenEq, faultKindEq := hR.faultKindEq
            returnDataEq := hR.returnDataEq, returnProgramIdEq := hR.returnProgramIdEq
            regsSizeEq := by change ((s2.vm.regs.set! dst1.toNat v1).set! dst2.toNat v2).size =
                                    ((s1.vm.regs.set! dst1.toNat v1).set! dst2.toNat v2).size
                             simp [hR.regsSizeEq]
            regsHiEq := fun i hi hlti => by
              change ((s2.vm.regs.set! dst1.toNat v1).set! dst2.toNat v2)[i]! =
                     ((s1.vm.regs.set! dst1.toNat v1).set! dst2.toNat v2)[i]!
              rw [getElem_bang_set_bang_ne _ _ _ _ (by omega), getElem_bang_set_bang_ne _ _ _ _ (by omega),
                  getElem_bang_set_bang_ne _ _ _ _ (by omega), getElem_bang_set_bang_ne _ _ _ _ (by omega)]
              exact hR.regsHiEq i hi (hsz2 ▸ hlti)
            coldEq := rfl, coldWinsNone := fun h => by cases h
            wf2 := setReg_preserves_regsWf _ dst2 v2 (setReg_preserves_regsWf _ dst1 v1 hR.wf2)
            wf1 := setReg_preserves_regsWf _ dst2 v2 hwf1
            valid2 := PackedIrState.valid_setReg2 (PackedIrState.valid_of_vm_update hR.valid2 rfl (memLayoutEq_refl _)) dst1 v1 dst2 v2 (pc + 2)
            valid1 := PackedIrState.valid_setReg
              (PackedIrState.valid_of_vm_update (vm' := { st1.vm with cu := st1.vm.cu - 1 }) (cold := false) hval1 rfl (memLayoutEq_refl _))
              dst2 v2 (pc + 2)
            noFrames := hR.noFrames, noCold := fun _ => rfl
            regsLive := by
              apply regAgreeOn_setReg_any dst2 v2 v2 (setReg_preserves_regsWf _ dst1 v1 hR.wf2) hwf1 (fun _ _ => rfl)
              exact regAgreeOn_setReg_any dst1 v1 v1 hR.wf2 hR.wf1 (fun _ _ => rfl) (regAgreeOn_mono hsub hrl)
            winSpec2 := by
              intro _
              have hws := hRc.winSpec2 rfl
              rw [show ({ s2 with coldMidBlock := false } : PackedIrState).vm.pc = pc from hR.pcEq.trans hpc] at hws
              have h0s : WinExpectHolds { s2 with vm := { s2.vm with cu := s2.vm.cu - 2 }, coldMidBlock := false } 0 (winSpecAt p1 pc).1 ∧
                         WinExpectHolds { s2 with vm := { s2.vm with cu := s2.vm.cu - 2 }, coldMidBlock := false } 1 (winSpecAt p1 pc).2 := by
                simpa [WinExpectHolds, PackedIrState.getWin] using hws
              have hset1_0 := winExpectHolds_mono hwin0.2.2.1 (winExpectHolds_setReg dst1 v1 (pc + 2) h0s.1)
              have hset1_1 := winExpectHolds_mono hwin0.2.2.2 (winExpectHolds_setReg dst1 v1 (pc + 2) h0s.2)
              have hset2_0 := winExpectHolds_mono hwin1.2.2.1 (winExpectHolds_setReg dst2 v2 (pc + 2) hset1_0)
              have hset2_1 := winExpectHolds_mono hwin1.2.2.2 (winExpectHolds_setReg dst2 v2 (pc + 2) hset1_1)
              exact ⟨by simpa [nextSt, PackedIrState.setReg2, PackedIrState.setReg, WinExpectHolds, PackedIrState.getWin] using hset2_0,
                     by simpa [nextSt, PackedIrState.setReg2, PackedIrState.setReg, WinExpectHolds, PackedIrState.getWin] using hset2_1⟩
          }
          unfold PackedStepSim; rw [hstep2Eq]; intro n
          by_cases h1le : 1 ≤ n
          · simp only [h1le, ↓reduceIte]
            refine ⟨st2, hR2, ?_⟩
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            rw [runState_succ_cont p1 sys (m + 1) hst0', runState_succ_cont p1 sys m hst1']
            congr 1
          · simp only [h1le, ↓reduceIte]
            have hn0 : n = 0 := by omega
            subst hn0
            rw [show (1 : Nat) = 0 + 1 from rfl, runState_succ_cont p1 sys 0 hst0', runState_zero]
            exact ⟨rfl, rfl, by rw [hR.cuEq]; rfl, hR.framesEq, hR.memEq, fun h => by cases h⟩

/-- **Master Combinator 4b (`mkCertWinStorePair64`):**
    2-slot adjacent `.b8` `fastWinStoreReg` pair under dominating `WinFact` → `.macroOp .winStorePair64`. -/
def mkCertWinStorePair64 {p1 : PackedIrProg} {fl : ProgFlags} {exitMask : UInt16}
    {live : ByteArray} {pc : Nat}
    (ws : UInt8) (base src1 src2 : Reg) (off1 off2 : Int16) (d1 d2 : UInt16) (wf : WinFact)
    (hEndLe : pc + 2 ≤ p1.numSlots) (hWs : ws.toNat < 2)
    (_hBaseLt : base.toNat < 11) (_hS1Lt : src1.toNat < 11) (_hS2Lt : src2.toNat < 11)
    (hOff2 : off2.toInt = off1.toInt + 8) (_hD2 : d2.toNat = d1.toNat + 8)
    (hWin : (winPairGet (winSpecAt p1 pc) ws).le (.exact wf))
    (hWfBase : wf.baseReg = base) (hWfMin : wf.minOff.toInt + (d1.toNat : Int) = off1.toInt)
    (hSlot0 : p1.getSlot pc = .fastWinStoreReg ws .b8 base src1 off1 d1)
    (hSlot1 : p1.getSlot (pc + 1) = .fastWinStoreReg ws .b8 base src2 off2 d2) :
    CertifiedSpanRule p1 fl exitMask live pc where
  op2 := .macroOp .winStorePair64 2 2 2 ws src1 src2 0 d1.toUInt32 0
  span := 2
  clrInteriorLeaders := false
  span_pos := by omega
  pc_end_le := hEndLe
  op2_wf := by dsimp only [IrOpView.WellFormed]; decide
  op2_nonEmpty := rfl
  p1_nonEmpty := by rw [hSlot0]; rfl
  clr_noCallReg := fun h => by cases h
  local_sim := fun {p2 sys s2 s1} hhdr hlive hR hcu hpc hcold hget2 htails => by
    have hL0 := live_out_fastWinStoreReg (hlive pc (by omega)) hSlot0
    have hL1 := live_out_fastWinStoreReg (hlive (pc + 1) (by omega)) hSlot1
    have hRc := liveRel_clearCold hR
    have hrl : RegAgreeOn (getSlotLive live p1.numSlots pc) s2.vm s1.vm := by simpa [hpc] using hRc.regsLive
    have hbaseEq : s2.vm.getReg base = s1.vm.getReg base := liveRel_getReg_any hRc hrl base (fun _ => hL0.2.1)
    have hs1Eq : s2.vm.getReg src1 = s1.vm.getReg src1 := liveRel_getReg_any hRc hrl src1 (fun _ => hL0.2.2)
    have hs2Eq : s2.vm.getReg src2 = s1.vm.getReg src2 :=
      liveRel_getReg_any hRc hrl src2 (fun _ => maskSub_trans hL1.2.2 hL0.1)
    have ht1 : p2.getSlot (pc + 1) = .fastWinStoreReg ws .b8 base src2 off2 d2 :=
      (htails 1 (by omega) (by omega)).trans hSlot1
    have hoffSub : off2.toInt - 8 = off1.toInt := by omega
    have hws2 : WinExpectHolds s2 ws (.exact wf) := by
      have hs := hRc.winSpec2 rfl
      rw [show ({ s2 with coldMidBlock := false } : PackedIrState).vm.pc = pc from hR.pcEq.trans hpc] at hs
      simpa [WinExpectHolds, PackedIrState.getWin] using winExpect_from_winPairGet hs hWs hWin
    have hVal2 : ∀ lw, s2.getWin ws = some lw → WinValid s2.vm lw := fun lw hlw => by
      unfold PackedIrState.getWin at hlw
      by_cases h0 : ws == 0
      · simp [h0] at hlw; exact hR.valid2.1 lw hlw
      · simp [h0] at hlw; exact hR.valid2.2 lw hlw
    let addr1 := s1.vm.getReg base + sextInt64 off1.toInt
    let addr2 := s1.vm.getReg base + sextInt64 off2.toInt
    have hstep0 := step1_fastWinStoreReg (sys := sys) hcu (hpc.symm ▸ by omega) (hpc.symm ▸ hcold) hR.valid1 (hpc.symm ▸ hSlot0)
    dsimp only at hstep0
    have hd1Eq : d1.toUInt32.toNat = d1.toNat := UInt16.toNat_toUInt32 d1
    -- Both fast path and cold path reduce to the exact same `storeWithCfg` sequence!
    have hstep2Eq : stepPackedIr p2 sys s2 =
        match s1.vm.mem.storeWithCfg p1.cfg .b8 addr1 (s1.vm.getReg src1) with
        | none => .halt .accessViolation (storeFaultVm p1.cfg { s2.vm with cu := s2.vm.cu - 1 } .b8 addr1)
        | some mem1 =>
          if s2.vm.cu.toInt < 2 then
            .halt .outOfCompute { s2.vm with cu := 0, pc := pc + 1, mem := mem1 }
          else
            match mem1.storeWithCfg p1.cfg .b8 addr2 (s1.vm.getReg src2) with
            | none =>
              stepMacroFaultAt s2 1 .accessViolation
                (storeFaultVm p1.cfg { s2.vm with cu := s2.vm.cu - 2, pc := pc + 1, mem := mem1 } .b8 addr2)
                (fun _ => mem1)
            | some mem2 =>
              .contSpan 1 { s2 with vm := { s2.vm with cu := s2.vm.cu - 2, pc := pc + 2, mem := mem2 }, coldMidBlock := false }
                (fun _ => { s2.vm with cu := s2.vm.cu - 1, pc := pc + 1, mem := mem1 }) := by
      rw [stepPackedIr_p2_at hhdr hR hcu (hpc.symm ▸ by omega) (hpc.symm ▸ hcold) (hpc.symm ▸ hget2)]
      have hpc2 : s2.vm.pc = pc := hR.pcEq.trans hpc
      have hsp2 : (if (2 : UInt8) == 0 then 1 else (2 : UInt8).toNat) = 2 := rfl
      simp only [stepOpView, stepMacroOp, hhdr.cfgEq, hpc2, hsp2, hd1Eq,
        PackedIrState.getWin]
      have hcoldEq : stepWinStorePairCold p2 { s2 with coldMidBlock := false } src1 src2 (pc + 2) =
          match s1.vm.mem.storeWithCfg p1.cfg .b8 addr1 (s1.vm.getReg src1) with
          | none => .halt .accessViolation (storeFaultVm p1.cfg { s2.vm with pc := pc, cu := s2.vm.cu - 1 } .b8 addr1)
          | some mem1 =>
            if s2.vm.cu.toInt < 2 then
              .halt .outOfCompute { s2.vm with cu := 0, pc := pc + 1, mem := mem1 }
            else
              match mem1.storeWithCfg p1.cfg .b8 addr2 (s1.vm.getReg src2) with
              | none =>
                stepMacroFaultAt s2 1 .accessViolation
                  (storeFaultVm p1.cfg { s2.vm with cu := s2.vm.cu - 2, pc := pc + 1, mem := mem1 } .b8 addr2)
                  (fun _ => mem1)
              | some mem2 =>
                .contSpan 1 { s2 with vm := { s2.vm with cu := s2.vm.cu - 2, pc := pc + 2, mem := mem2 }, coldMidBlock := false }
                  (fun _ => { s2.vm with cu := s2.vm.cu - 1, pc := pc + 1, mem := mem1 }) := by
        unfold stepWinStorePairCold
        simp only [hpc2, ht1, hhdr.cfgEq, hR.memEq, hbaseEq, hs1Eq, hs2Eq, hoffSub, addr1, addr2]
        cases s1.vm.mem.storeWithCfg p1.cfg .b8 (s1.vm.getReg base + sextInt64 off1.toInt) (s1.vm.getReg src1) with
        | none => rfl
        | some mem1 =>
          dsimp only
          by_cases hlt2 : s2.vm.cu.toInt < 2
          · simp only [hlt2, ↓reduceIte]
          · simp only [hlt2, ↓reduceIte]
            cases mem1.storeWithCfg p1.cfg .b8 (s1.vm.getReg base + sextInt64 off2.toInt) (s1.vm.getReg src2) with
            | none => simp [stepMacroFaultAt, hlt2, hpc2]
            | some mem2 => rfl
      cases hgap : p1.cfg.enableStackFrameGaps with
      | true => simpa [hgap] using hcoldEq
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hlw : (if ws == 0 then s2.win0 else s2.win1) with
        | none => exact hcoldEq
        | some lw =>
          dsimp only; split
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            have hlw' : s2.getWin ws = some lw := hlw
            obtain ⟨hbr, hmin, hspEq, _⟩ := hws2 lw hlw'
            have hst1 := winFact_store_eq_storeWithCfg (cfg := p1.cfg) hgap (hVal2 lw hlw')
              ⟨hbr, hmin, hspEq⟩ hcond.1 d1.toNat off1.toInt (s2.vm.getReg src1) hWfMin (by omega)
            let mem1 := writeRegionBytes s2.vm.mem lw.region (lw.hostOff + d1.toNat) .b8 (s2.vm.getReg src1)
            have hst1' : some mem1 = s1.vm.mem.storeWithCfg p1.cfg .b8 addr1 (s1.vm.getReg src1) := by
              simpa [mem1, hWfBase, hR.memEq, hbaseEq, hs1Eq, addr1] using hst1
            have hvalM1 : WinValid { s2.vm with mem := mem1 } lw :=
              winValid_of_memLayoutEq (hVal2 lw hlw') rfl
                (by rw [hR.memEq]; exact memLayoutEq_guestMem_storeWithCfg hst1'.symm)
            have hst2 := winFact_store_eq_storeWithCfg (cfg := p1.cfg) hgap hvalM1
              ⟨hbr, hmin, hspEq⟩ hcond.1 (d1.toNat + 8) off2.toInt (s2.vm.getReg src2) (by omega) (by omega)
            have hst2' : some (writeRegionBytes mem1 lw.region (lw.hostOff + d1.toNat + 8) .b8 (s2.vm.getReg src2)) =
                mem1.storeWithCfg p1.cfg .b8 addr2 (s1.vm.getReg src2) := by
              rw [show lw.hostOff + d1.toNat + 8 = lw.hostOff + (d1.toNat + 8) by omega]
              change some _ = mem1.storeWithCfg p1.cfg .b8 (s2.vm.getReg wf.baseReg + sextInt64 off2.toInt) (s2.vm.getReg src2) at hst2
              simpa [hWfBase, hbaseEq, hs2Eq, addr2] using hst2
            rw [← hst1']; dsimp only
            by_cases hlt2 : s2.vm.cu.toInt < 2
            · simp [hlt2, mem1]
            · simp [hlt2, ← hst2', mem1, hpc2]
          · exact hcoldEq
    cases hm1 : s1.vm.mem.storeWithCfg p1.cfg .b8 addr1 (s1.vm.getReg src1) with
    | none =>
      rw [hm1] at hstep0 hstep2Eq
      unfold PackedStepSim; rw [hstep2Eq]; intro n
      rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hstep0]
      exact ⟨rfl, hR.pcEq, by simp [storeFaultVm, hR.cuEq], hR.framesEq, hR.memEq, fun h => by cases h⟩
    | some mem1 =>
      rw [hm1] at hstep0 hstep2Eq
      let st1 : PackedIrState := { s1 with vm := { s1.vm with cu := s1.vm.cu - 1, mem := mem1, pc := pc + 1 }, coldMidBlock := false }
      have hst0' : stepPackedIr p1 sys s1 = .cont st1 := by simpa [st1, hpc] using hstep0
      have hlay1 : MemLayoutEq s1.vm.mem mem1 := memLayoutEq_guestMem_storeWithCfg hm1
      have hval1 : PackedIrStateValid st1 := PackedIrState.valid_of_vm_update hR.valid1 rfl hlay1
      by_cases hlt2 : s2.vm.cu.toInt < 2
      · simp only [hlt2, ↓reduceIte] at hstep2Eq
        have hcuGt : 0 < s1.vm.cu.toInt := by have : ¬ s1.vm.cu.toInt ≤ 0 := fun h => hcu (Int64.le_iff_toInt_le.mpr h); omega
        have hst1Cu : st1.vm.cu = 0 := int64_sub_zero_of_eq s1.vm.cu 1 (by rw [hR.cuEq] at hlt2; omega)
        unfold PackedStepSim; rw [hstep2Eq]; intro n
        have hrun0 : packedSemantics.runState p1 sys (n + 1) s1 = packedSemantics.runState p1 sys n st1 := by
          rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hst0']
        rw [hrun0]
        cases n with
        | zero => rw [PackedSemantics.runState]; exact ⟨rfl, rfl, hst1Cu.symm, hR.framesEq, rfl, fun h => by cases h⟩
        | succ m => rw [runState_cu_le_zero p1 sys st1 (by rw [hst1Cu]; decide)]; exact ⟨rfl, rfl, hst1Cu.symm, hR.framesEq, rfl, fun h => by cases h⟩
      · simp only [hlt2, ↓reduceIte] at hstep2Eq
        have hcu1Pos : ¬ st1.vm.cu ≤ 0 := by
          change ¬ (s1.vm.cu - Int64.ofInt (1 : Nat)) ≤ 0
          exact cu_not_le_zero_of_sub (by rw [← hR.cuEq]; omega)
        have hstep1 := step1_fastWinStoreReg (sys := sys) hcu1Pos (by change pc + 1 < p1.numSlots; omega)
          (by simp [st1]) hval1 (by change p1.getSlot (pc + 1) = _; exact hSlot1)
        dsimp only at hstep1
        have hgb1 : st1.vm.getReg base = s1.vm.getReg base := rfl
        have hgs1 : st1.vm.getReg src2 = s1.vm.getReg src2 := rfl
        have hmem1 : st1.vm.mem = mem1 := rfl
        rw [hgb1, hgs1, hmem1] at hstep1
        cases hm2 : mem1.storeWithCfg p1.cfg .b8 addr2 (s1.vm.getReg src2) with
        | none =>
          rw [hm2] at hstep1 hstep2Eq
          unfold PackedStepSim; rw [hstep2Eq]; dsimp only [stepMacroFaultAt]
          have hge2 : ¬ s2.vm.cu.toInt < ((1 + 1 : Nat) : Int) := by omega
          simp only [hge2, ↓reduceIte]; intro n
          by_cases h1le : 1 ≤ n
          · simp only [h1le, ↓reduceIte]
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hst0']; dsimp only
            rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hstep1]; dsimp only
            exact ⟨rfl, rfl, by change s2.vm.cu - 2 = s1.vm.cu - 1 - 1; rw [hR.cuEq, show (2 : Int64) = Int64.ofInt ((1 + 1 : Nat) : Int) from rfl, ← int64_sub_succ]; rfl,
                   hR.framesEq, rfl, fun h => by cases h⟩
          · simp only [h1le, ↓reduceIte]
            have hn0 : n = 0 := by omega
            subst hn0
            rw [show (1 : Nat) = 0 + 1 from rfl, runState_succ_cont p1 sys 0 hst0', runState_zero]
            exact ⟨rfl, by change s2.vm.pc + (0 + (0 + 1)) = pc + 1; rw [hR.pcEq, hpc], by rw [hR.cuEq]; rfl, hR.framesEq, rfl, fun h => by cases h⟩
        | some mem2 =>
          rw [hm2] at hstep1 hstep2Eq
          let st2 : PackedIrState := { st1 with vm := { st1.vm with cu := st1.vm.cu - 1, mem := mem2, pc := pc + 2 }, coldMidBlock := false }
          have hst1' : stepPackedIr p1 sys st1 = .cont st2 := by simpa [st2] using hstep1
          let nextSt : PackedIrState := { s2 with vm := { s2.vm with cu := s2.vm.cu - 2, pc := pc + 2, mem := mem2 }, coldMidBlock := false }
          have hlay2 : MemLayoutEq s1.vm.mem mem2 := memLayoutEq_trans hlay1 (memLayoutEq_guestMem_storeWithCfg hm2)
          have hwin0 := winSpecAt_le_of_store (p := p1) (pc := pc) (by rw [hSlot0]; trivial)
          have hwin1 := winSpecAt_le_of_store (p := p1) (pc := pc + 1) (by rw [hSlot1]; trivial)
          have hR2 : LiveRel p1 fl live (winSpecAt p1) nextSt st2 := {
            pcEq := rfl
            cuEq := by change s2.vm.cu - 2 = s1.vm.cu - 1 - 1
                       rw [hR.cuEq, show (2 : Int64) = Int64.ofInt ((1 + 1 : Nat) : Int) from rfl, ← int64_sub_succ]; rfl
            framesEq := hR.framesEq, memEq := rfl
            faultVaddrEq := hR.faultVaddrEq, faultLenEq := hR.faultLenEq, faultKindEq := hR.faultKindEq
            returnDataEq := hR.returnDataEq, returnProgramIdEq := hR.returnProgramIdEq
            regsSizeEq := hR.regsSizeEq, regsHiEq := hR.regsHiEq
            coldEq := rfl, coldWinsNone := fun h => by cases h
            wf2 := hR.wf2, wf1 := hR.wf1
            valid2 := PackedIrState.valid_of_vm_update hR.valid2 rfl (hR.memEq ▸ hlay2)
            valid1 := PackedIrState.valid_of_vm_update hval1 rfl (memLayoutEq_guestMem_storeWithCfg hm2)
            noFrames := hR.noFrames, noCold := fun _ => rfl
            regsLive := regAgreeOn_mono (maskSub_trans hL1.1 hL0.1) hrl
            winSpec2 := by
              intro _
              have hws := hRc.winSpec2 rfl
              rw [show ({ s2 with coldMidBlock := false } : PackedIrState).vm.pc = pc from hR.pcEq.trans hpc] at hws
              exact ⟨winExpectHolds_mono (winExpect_le_trans hwin0.1 hwin1.1) (by simpa [WinExpectHolds, PackedIrState.getWin] using hws.1),
                     winExpectHolds_mono (winExpect_le_trans hwin0.2 hwin1.2) (by simpa [WinExpectHolds, PackedIrState.getWin] using hws.2)⟩
          }
          unfold PackedStepSim; rw [hstep2Eq]; intro n
          by_cases h1le : 1 ≤ n
          · simp only [h1le, ↓reduceIte]
            refine ⟨st2, hR2, ?_⟩
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            have hrun0 : packedSemantics.runState p1 sys (m + 2) s1 = packedSemantics.runState p1 sys (m + 1) st1 := by
              rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hst0']
            have hrun1 : packedSemantics.runState p1 sys (m + 1) st1 = packedSemantics.runState p1 sys m st2 := by
              rw [PackedSemantics.runState]; dsimp only [packedSemantics]; rw [hst1']
            rw [hrun0, hrun1]; congr 1
          · simp only [h1le, ↓reduceIte]
            have hn0 : n = 0 := by omega
            subst hn0
            rw [show (1 : Nat) = 0 + 1 from rfl, runState_succ_cont p1 sys 0 hst0', runState_zero]
            exact ⟨rfl, rfl, by rw [hR.cuEq], hR.framesEq, rfl, fun h => by cases h⟩

/-- Packed bit-unpacking roundtrips for `csel64`, `boolCset64`, and `pubkeyEqBranch`. -/
theorem int32_ofUInt32_toUInt32 (x : Int32) : Int32.ofUInt32 x.toUInt32 = x := by
  cases x; rfl

theorem int16_ofUInt16_toUInt16 (x : Int16) : Int16.ofUInt16 x.toUInt16 = x := by
  cases x; rfl

theorem pubkeyEq_arg0_unpack (dA dB : UInt16) :
    let arg0 : UInt32 := dA.toUInt32 ||| (dB.toUInt32 <<< 16)
    (arg0 &&& 0xFFFF).toNat = dA.toNat ∧
    (arg0 >>> 16).toNat = dB.toNat := by
  dsimp only
  have hshl16 : ∀ x : UInt32, (x <<< 16).toBitVec = x.toBitVec <<< 16 := fun x => by
    rw [UInt32.toBitVec_shiftLeft]; have h : (16 : UInt32).toBitVec % 32 = 16#32 := by decide
    rw [h]; rfl
  have hshr16 : ∀ x : UInt32, (x >>> 16).toBitVec = x.toBitVec >>> 16 := fun x => by
    rw [UInt32.toBitVec_shiftRight]; have h : (16 : UInt32).toBitVec % 32 = 16#32 := by decide
    rw [h]; rfl
  have hu16 : ∀ (x : UInt16) (i : Nat), x.toUInt32.toBitVec.getLsbD i = (decide (i < 16) && x.toBitVec.getLsbD i) := by
    intro x i
    have : x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
      change x.toUInt32.toNat = x.toBitVec.toNat % 2 ^ 32
      rw [UInt16.toNat_toUInt32]; change x.toBitVec.toNat = x.toBitVec.toNat % 2 ^ 32
      have := x.toBitVec.isLt; exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [this, BitVec.getLsbD_setWidth]; by_cases hlt : i < 16
    · simp [hlt, show i < 32 by omega]
    · simp [hlt, BitVec.getLsbD_of_ge x.toBitVec i (by omega)]
  have h1 : ((dA.toUInt32 ||| (dB.toUInt32 <<< 16)) &&& 0xFFFF) = dA.toUInt32 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, hshl16,
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have hff : ∀ k : Fin 32, (0xFFFF : UInt32).toBitVec.getLsbD k.val = decide (k.val < 16) := by decide
    rw [hff ⟨i, hi⟩, hu16]; by_cases hlt : i < 16 <;> simp [hlt, hi]
  have h2 : ((dA.toUInt32 ||| (dB.toUInt32 <<< 16)) >>> 16) = dB.toUInt32 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [hshr16, UInt32.toBitVec_or, hshl16,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hu16]
    by_cases hlt : i < 16
    · simp [hlt, show ¬ (16 + i < 16) by omega, show 16 + i < 32 by omega, show 16 + i - 16 = i by omega]
    · simp [hlt, show ¬ (16 + i < 16) by omega, show ¬ (16 + i < 32) by omega]
  rw [h1, h2, UInt16.toNat_toUInt32, UInt16.toNat_toUInt32]; exact ⟨rfl, rfl⟩

theorem csel64_arg0_unpack (cond : JmpCond) (isImm : Bool) (cmpRhs : UInt8) :
    let arg0 : UInt32 := (jmpCondToU8 cond).toUInt32 ||| ((if isImm then (1 : UInt32) else 0) <<< 8) ||| (cmpRhs.toUInt32 <<< 16)
    jmpCondOfU8 (arg0 &&& 0xFF).toUInt8 = cond ∧
    (((arg0 >>> 8) &&& 1) == 1) = isImm ∧
    ((arg0 >>> 16) &&& 0xFF).toUInt8 = cmpRhs := by
  dsimp only
  have hshl8 : ∀ x : UInt32, (x <<< 8).toBitVec = x.toBitVec <<< 8 := fun x => by
    rw [UInt32.toBitVec_shiftLeft]; have h : (8 : UInt32).toBitVec % 32 = 8#32 := by decide
    rw [h]; rfl
  have hshl16 : ∀ x : UInt32, (x <<< 16).toBitVec = x.toBitVec <<< 16 := fun x => by
    rw [UInt32.toBitVec_shiftLeft]; have h : (16 : UInt32).toBitVec % 32 = 16#32 := by decide
    rw [h]; rfl
  have hshr8 : ∀ x : UInt32, (x >>> 8).toBitVec = x.toBitVec >>> 8 := fun x => by
    rw [UInt32.toBitVec_shiftRight]; have h : (8 : UInt32).toBitVec % 32 = 8#32 := by decide
    rw [h]; rfl
  have hshr16 : ∀ x : UInt32, (x >>> 16).toBitVec = x.toBitVec >>> 16 := fun x => by
    rw [UInt32.toBitVec_shiftRight]; have h : (16 : UInt32).toBitVec % 32 = 16#32 := by decide
    rw [h]; rfl
  have hu8 : ∀ (x : UInt8) (i : Nat), x.toUInt32.toBitVec.getLsbD i = (decide (i < 8) && x.toBitVec.getLsbD i) := by
    intro x i
    have : x.toUInt32.toBitVec = x.toBitVec.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]
      change x.toUInt32.toNat = x.toBitVec.toNat % 2 ^ 32
      rw [UInt8.toNat_toUInt32]; change x.toBitVec.toNat = x.toBitVec.toNat % 2 ^ 32
      have := x.toBitVec.isLt; exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [this, BitVec.getLsbD_setWidth]; by_cases h : i < 8
    · simp [h, show i < 32 by omega]
    · simp [h, BitVec.getLsbD_of_ge x.toBitVec i (by omega)]
  have hb0 : (((jmpCondToU8 cond).toUInt32 ||| ((if isImm then (1 : UInt32) else 0) <<< 8) ||| (cmpRhs.toUInt32 <<< 16)) &&& 0xFF).toUInt8 =
      jmpCondToU8 cond := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hnarrow : ∀ w : UInt32, w.toUInt8.toBitVec.getLsbD i = w.toBitVec.getLsbD i := fun w => by
      have : w.toUInt8.toBitVec = w.toBitVec.setWidth 8 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt32.toNat_toUInt8 w
      rw [this, BitVec.getLsbD_setWidth]; simp [hi]
    have hff : ∀ k : Fin 8, (0xFF : UInt32).toBitVec.getLsbD k.val = true := by decide
    rw [hnarrow, UInt32.toBitVec_and, BitVec.getLsbD_and, hff ⟨i, hi⟩]
    simp only [UInt32.toBitVec_or, hshl8, hshl16, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hu8]
    simp [hi, show i < 16 by omega]
  have hb1 : ((((jmpCondToU8 cond).toUInt32 ||| ((if isImm then (1 : UInt32) else 0) <<< 8) ||| (cmpRhs.toUInt32 <<< 16)) >>> 8) &&& 1) =
      if isImm then 1 else 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : ∀ k : Fin 32, (1 : UInt32).toBitVec.getLsbD k.val = decide (k.val = 0) := by decide
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, h1 ⟨i, hi⟩]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [hshr8, UInt32.toBitVec_or, hshl8, hshl16,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hu8]
      cases isImm <;> simp
    · cases isImm <;> simp [hi0]
  have hb2 : ((((jmpCondToU8 cond).toUInt32 ||| ((if isImm then (1 : UInt32) else 0) <<< 8) ||| (cmpRhs.toUInt32 <<< 16)) >>> 16) &&& 0xFF).toUInt8 =
      cmpRhs := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hnarrow : ∀ w : UInt32, w.toUInt8.toBitVec.getLsbD i = w.toBitVec.getLsbD i := fun w => by
      have : w.toUInt8.toBitVec = w.toBitVec.setWidth 8 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt32.toNat_toUInt8 w
      rw [this, BitVec.getLsbD_setWidth]; simp [hi]
    have hff : ∀ k : Fin 8, (0xFF : UInt32).toBitVec.getLsbD k.val = true := by decide
    have h1b : ∀ (b : Bool) (k : Nat), 8 ≤ k → (if b then (1 : UInt32) else 0).toBitVec.getLsbD k = false := by
      intro b k hk; cases b
      · simp
      · change Nat.testBit 1 k = false; rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 1 < 2 ^ k := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk; omega
        rw [Nat.div_eq_of_lt this]; rfl
    rw [hnarrow, UInt32.toBitVec_and, BitVec.getLsbD_and, hff ⟨i, hi⟩]
    simp only [hshr16, UInt32.toBitVec_or, hshl8, hshl16,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hu8, h1b isImm (16 + i - 8) (by omega)]
    simp [hi, show ¬ (16 + i < 8) by omega, show 16 + i < 32 by omega, show ¬ (16 + i < 16) by omega,
          show 16 + i - 16 = i by omega]
  refine ⟨by rw [hb0, jmpCondOfU8_toU8], by rw [hb1]; cases isImm <;> rfl, hb2⟩

theorem boolCset64_arg0_unpack (cond : JmpCond) (isImm inv : Bool) :
    let arg0 : UInt32 := (jmpCondToU8 cond).toUInt32 ||| ((if isImm then (1 : UInt32) else 0) <<< 8) ||| ((if inv then (1 : UInt32) else 0) <<< 16)
    jmpCondOfU8 (arg0 &&& 0xFF).toUInt8 = cond ∧
    (((arg0 >>> 8) &&& 1) == 1) = isImm ∧
    (((arg0 >>> 16) &&& 1) == 1) = inv := by
  dsimp only
  have h := csel64_arg0_unpack cond isImm (if inv then 1 else 0)
  have hinvEq : (if inv then (1 : UInt8) else 0).toUInt32 = if inv then (1 : UInt32) else 0 := by cases inv <;> rfl
  rw [hinvEq] at h
  refine ⟨h.1, h.2.1, ?_⟩
  have h3 : (((((jmpCondToU8 cond).toUInt32 ||| ((if isImm then (1 : UInt32) else 0) <<< 8) |||
      ((if inv then (1 : UInt32) else 0) <<< 16)) >>> 16) &&& 0xFF).toUInt8 &&& 1) = if inv then 1 else 0 := by
    rw [h.2.2]; cases inv <;> rfl
  have hbit : (((((jmpCondToU8 cond).toUInt32 ||| ((if isImm then (1 : UInt32) else 0) <<< 8) |||
      ((if inv then (1 : UInt32) else 0) <<< 16)) >>> 16) &&& 1)) = if inv then 1 else 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : ∀ k : Fin 32, (1 : UInt32).toBitVec.getLsbD k.val = decide (k.val = 0) := by decide
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, h1 ⟨i, hi⟩]
    by_cases hi0 : i = 0
    · subst hi0
      have hc := congrArg (fun x : UInt8 => x.toBitVec.getLsbD 0) h3
      have hn : ∀ w : UInt32, w.toUInt8.toBitVec.getLsbD 0 = w.toBitVec.getLsbD 0 := fun w => by
        have : w.toUInt8.toBitVec = w.toBitVec.setWidth 8 := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth]; exact UInt32.toNat_toUInt8 w
        rw [this, BitVec.getLsbD_setWidth]; rfl
      simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, hn, UInt32.toBitVec_and] at hc
      cases inv <;> cases isImm <;> simp
    · cases inv <;> simp [hi0]
  rw [hbit]; cases inv <;> rfl

/-- Helper: address arithmetic `base + sextInt64 off0 + UInt64.ofNat (8 * k) = base + sextInt64 (off0 + 8 * k)`. -/
private theorem pubkey_addr_add (baseVal : UInt64) (off0 : Int) (k : Nat) (hk : k < 4) :
    (baseVal + sextInt64 off0) + UInt64.ofNat (8 * k) = baseVal + sextInt64 (off0 + (8 * k : Int)) := by
  have h8k : sextInt64 (8 * k : Int) = UInt64.ofNat (8 * k) := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (BitVec.ofInt 64 (8 * k : Int)).toNat = (UInt64.ofNat (8 * k)).toNat
    rw [BitVec.toNat_ofInt, UInt64.toNat_ofNat', Int.emod_eq_of_lt (by omega) (by omega),
        Nat.mod_eq_of_lt (by omega)]; rfl
  rw [sextInt64_add, h8k, UInt64.add_assoc]

/-- Concrete 1-step lemma for `.alu64Reg` `.xor` / `.or` inside `pubkeyEqBranch`. -/
private theorem step1_alu64Reg_pure {p1 : PackedIrProg} {sys : SyscallHandler} {s : PackedIrState}
    {aop : AluOp} {dst src : Reg}
    (hcu : ¬ s.vm.cu ≤ 0) (hlt : s.vm.pc < p1.numSlots)
    (hcold : ¬ (s.coldMidBlock && !p1.isLeader s.vm.pc) = true)
    (hop : p1.getSlot s.vm.pc = .alu64Reg aop dst src)
    (haop : aop = .xor ∨ aop = .or) :
    let v := if aop == .xor then s.vm.getReg dst ^^^ s.vm.getReg src else s.vm.getReg dst ||| s.vm.getReg src
    stepPackedIr p1 sys s =
      .cont ({ s with vm := { s.vm with cu := s.vm.cu - 1 }, coldMidBlock := false }.setReg dst v (s.vm.pc + 1)) := by
  have hnorm : stepPackedIr p1 sys s = stepOpView p1 sys (.alu64Reg aop dst src) { s with coldMidBlock := false } false := by
    unfold stepPackedIr; simp only [hcu, show ¬ s.vm.pc ≥ p1.numSlots by omega, hcold, Bool.false_eq_true, ↓reduceIte, hop]
  rw [hnorm]; rcases haop with rfl | rfl
  · simp [stepOpView, IrOpView.slotSpan, evalAlu64, VmState.getReg, show (AluOp.xor == .xor) = true from rfl]
  · simp [stepOpView, IrOpView.slotSpan, evalAlu64, VmState.getReg, show (AluOp.or == .xor) = false from rfl]

/-- Either destructive operand can receive a commutative result. -/
abbrev BothOrders (a b dst src : Reg) : Prop :=
  (dst = a ∧ src = b) ∨ (dst = b ∧ src = a)

private theorem bothOrders_left {a b d s : Reg} (h : BothOrders a b d s)
    {P : Reg → Prop} (ha : P a) (hb : P b) : P d := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption

/-- **Master Combinator 4c (`mkCertPubkeyEqBranch`):**
    16-slot branchless 32-byte (4 × u64) `Pubkey` equality/inequality diamond → `.macroOp .pubkeyEqBranch`. -/
def mkCertPubkeyEqBranch {p1 : PackedIrProg} {fl : ProgFlags} {exitMask : UInt16}
    {live : ByteArray} {pc : Nat}
    (wsA wsB : UInt8) (baseA baseB tA0 tB0 tA1 tB1 tA2 tB2 tA3 tB3 : Reg)
    (xA0 xB0 xA1 xB1 oA0 o1 xA2 xB2 oA0' o2 xA3 xB3 oA0'' o3 : Reg)
    (hOrders : BothOrders tA0 tB0 xA0 xB0 ∧
    BothOrders tA1 tB1 xA1 xB1 ∧
    BothOrders xA0 xA1 oA0 o1 ∧
    BothOrders tA2 tB2 xA2 xB2 ∧
    BothOrders oA0 xA2 oA0' o2 ∧
    BothOrders tA3 tB3 xA3 xB3 ∧
    BothOrders oA0' xA3 oA0'' o3)
    (offA0 offA1 offA2 offA3 offB0 offB1 offB2 offB3 : Int16)
    (dA0 dA1 dA2 dA3 dB0 dB1 dB2 dB3 : UInt16)
    (cond : JmpCond) (brOff : Int16) (wfA wfB : WinFact)
    (hEndLe : pc + 16 ≤ p1.numSlots) (hWsA : wsA.toNat < 2) (hWsB : wsB.toNat < 2)
    (hCond : cond = .eq ∨ cond = .ne)
    (hOffA : offA1.toInt = offA0.toInt + 8 ∧ offA2.toInt = offA0.toInt + 16 ∧ offA3.toInt = offA0.toInt + 24)
    (hOffB : offB1.toInt = offB0.toInt + 8 ∧ offB2.toInt = offB0.toInt + 16 ∧ offB3.toInt = offB0.toInt + 24)
    (hBase : baseA.toNat < 11 ∧ baseB.toNat < 11)
    (hTemps : tA0.toNat < 10 ∧ tB0.toNat < 10 ∧ tA1.toNat < 10 ∧ tB1.toNat < 10 ∧
              tA2.toNat < 10 ∧ tB2.toNat < 10 ∧ tA3.toNat < 10 ∧ tB3.toNat < 10)
    (hDisj : (tA0 ≠ baseA ∧ tA0 ≠ baseB) ∧
             (tB0 ≠ baseA ∧ tB0 ≠ baseB ∧ tB0 ≠ tA0) ∧
             (tA1 ≠ baseA ∧ tA1 ≠ baseB ∧ tA1 ≠ xA0) ∧
             (tB1 ≠ baseA ∧ tB1 ≠ baseB ∧ tB1 ≠ xA0 ∧ tB1 ≠ tA1) ∧
             (tA2 ≠ baseA ∧ tA2 ≠ baseB ∧ tA2 ≠ oA0) ∧
             (tB2 ≠ baseA ∧ tB2 ≠ baseB ∧ tB2 ≠ oA0 ∧ tB2 ≠ tA2) ∧
             (tA3 ≠ baseA ∧ tA3 ≠ baseB ∧ tA3 ≠ oA0') ∧
             (tB3 ≠ baseA ∧ tB3 ≠ baseB ∧ tB3 ≠ oA0' ∧ tB3 ≠ tA3))
    (hWinA : (winPairGet (winSpecAt p1 pc) wsA).le (.exact wfA))
    (hWinB : (winPairGet (winSpecAt p1 pc) wsB).le (.exact wfB))
    (hWfA : wfA.baseReg = baseA ∧ wfA.minOff.toInt + (dA0.toNat : Int) = offA0.toInt ∧ dA0.toNat + 32 ≤ wfA.span.toNat)
    (hWfB : wfB.baseReg = baseB ∧ wfB.minOff.toInt + (dB0.toNat : Int) = offB0.toInt ∧ dB0.toNat + 32 ≤ wfB.span.toNat)
    (hDead : ∀ q, (q = ((pc : Int) + 16 + brOff.toInt).toNat ∨ q = pc + 16) →
      isRegDeadAt live p1.numSlots q tA0 = true ∧ isRegDeadAt live p1.numSlots q tB0 = true ∧
      isRegDeadAt live p1.numSlots q tA1 = true ∧ isRegDeadAt live p1.numSlots q tB1 = true ∧
      isRegDeadAt live p1.numSlots q tA2 = true ∧ isRegDeadAt live p1.numSlots q tB2 = true ∧
      isRegDeadAt live p1.numSlots q tA3 = true ∧ isRegDeadAt live p1.numSlots q tB3 = true)
    (hSlots :
      p1.getSlot pc = .fastWinLoad wsA .b8 tA0 baseA offA0 dA0 ∧
      p1.getSlot (pc + 1) = .fastWinLoad wsB .b8 tB0 baseB offB0 dB0 ∧
      p1.getSlot (pc + 2) = .alu64Reg .xor xA0 xB0 ∧
      p1.getSlot (pc + 3) = .fastWinLoad wsA .b8 tA1 baseA offA1 dA1 ∧
      p1.getSlot (pc + 4) = .fastWinLoad wsB .b8 tB1 baseB offB1 dB1 ∧
      p1.getSlot (pc + 5) = .alu64Reg .xor xA1 xB1 ∧
      p1.getSlot (pc + 6) = .alu64Reg .or oA0 o1 ∧
      p1.getSlot (pc + 7) = .fastWinLoad wsA .b8 tA2 baseA offA2 dA2 ∧
      p1.getSlot (pc + 8) = .fastWinLoad wsB .b8 tB2 baseB offB2 dB2 ∧
      p1.getSlot (pc + 9) = .alu64Reg .xor xA2 xB2 ∧
      p1.getSlot (pc + 10) = .alu64Reg .or oA0' o2 ∧
      p1.getSlot (pc + 11) = .fastWinLoad wsA .b8 tA3 baseA offA3 dA3 ∧
      p1.getSlot (pc + 12) = .fastWinLoad wsB .b8 tB3 baseB offB3 dB3 ∧
      p1.getSlot (pc + 13) = .alu64Reg .xor xA3 xB3 ∧
      p1.getSlot (pc + 14) = .alu64Reg .or oA0'' o3 ∧
      p1.getSlot (pc + 15) = .jcc64Imm cond oA0'' brOff 0) :
    CertifiedSpanRule p1 fl exitMask live pc where
  op2 := .macroOp .pubkeyEqBranch 16 0 0 wsA wsB (if cond == .ne then 1 else 0) 0
    (dA0.toUInt32 ||| (dB0.toUInt32 <<< 16)) brOff.toUInt16.toUInt32
  span := 16
  clrInteriorLeaders := false
  span_pos := by omega
  pc_end_le := hEndLe
  op2_wf := by dsimp only [IrOpView.WellFormed]; decide
  op2_nonEmpty := rfl
  p1_nonEmpty := by rw [hSlots.1]; rfl
  clr_noCallReg := fun h => by cases h
  local_sim := fun {p2 sys s2 s1} hhdr hlive hR hcu hpc hcold hget2 htails => by
    rcases hOrders with ⟨hx0, hx1, ho1, hx2, ho2, hx3, ho3⟩
    rcases hSlots with ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15⟩
    rcases hTemps with ⟨htA0, htB0, htA1, htB1, htA2, htB2, htA3, htB3⟩
    rcases hDisj with ⟨⟨hA0bA, hA0bB⟩, ⟨hB0bA, hB0bB, hB0A0⟩, ⟨hA1bA, hA1bB, hA1A0⟩, ⟨hB1bA, hB1bB, hB1A0, hB1A1⟩,
                       ⟨hA2bA, hA2bB, hA2A0⟩, ⟨hB2bA, hB2bB, hB2A0, hB2A2⟩, ⟨hA3bA, hA3bB, hA3A0⟩, ⟨hB3bA, hB3bB, hB3A0, hB3A3⟩⟩
    have hL0 := live_out_fastWinLoad (hlive pc (by omega)) hs0
    have hL1 := live_out_fastWinLoad (hlive (pc + 1) (by omega)) hs1
    have hRc := liveRel_clearCold hR
    have hrl : RegAgreeOn (getSlotLive live p1.numSlots pc) s2.vm s1.vm := by simpa [hpc] using hRc.regsLive
    have hbAEq : s2.vm.getReg baseA = s1.vm.getReg baseA := liveRel_getReg_any hRc hrl baseA (fun _ => hL0.2)
    have hbBEq : s2.vm.getReg baseB = s1.vm.getReg baseB :=
      liveRel_getReg_any hRc hrl baseB (fun _ => maskSub_back_reg hBase.2 hA0bB.symm hL1.2 hL0.1)
    have ht1 : p2.getSlot (pc + 1) = .fastWinLoad wsB .b8 tB0 baseB offB0 dB0 := (htails 1 (by omega) (by omega)).trans hs1
    have ht3 : p2.getSlot (pc + 3) = .fastWinLoad wsA .b8 tA1 baseA offA1 dA1 := (htails 3 (by omega) (by omega)).trans hs3
    have hwsA2 : WinExpectHolds s2 wsA (.exact wfA) := by
      have hs := hRc.winSpec2 rfl
      rw [show ({ s2 with coldMidBlock := false } : PackedIrState).vm.pc = pc from hR.pcEq.trans hpc] at hs
      simpa [WinExpectHolds, PackedIrState.getWin] using winExpect_from_winPairGet hs hWsA hWinA
    have hwsB2 : WinExpectHolds s2 wsB (.exact wfB) := by
      have hs := hRc.winSpec2 rfl
      rw [show ({ s2 with coldMidBlock := false } : PackedIrState).vm.pc = pc from hR.pcEq.trans hpc] at hs
      simpa [WinExpectHolds, PackedIrState.getWin] using winExpect_from_winPairGet hs hWsB hWinB
    have hVal2 : ∀ ws lw, s2.getWin ws = some lw → WinValid s2.vm lw := fun ws lw hlw => by
      unfold PackedIrState.getWin at hlw
      by_cases h0 : ws == 0
      · simp [h0] at hlw; exact hR.valid2.1 lw hlw
      · simp [h0] at hlw; exact hR.valid2.2 lw hlw
    let baseAddrA := s1.vm.getReg baseA + sextInt64 offA0.toInt
    let baseAddrB := s1.vm.getReg baseB + sextInt64 offB0.toInt
    let ldA (k : Nat) := s1.vm.mem.loadWithCfg p1.cfg .b8 (baseAddrA + UInt64.ofNat (8 * k))
    let ldB (k : Nat) := s1.vm.mem.loadWithCfg p1.cfg .b8 (baseAddrB + UInt64.ofNat (8 * k))
    have hAddrA0 : s1.vm.getReg baseA + sextInt64 offA0.toInt = baseAddrA + UInt64.ofNat (8 * 0) := by simp [baseAddrA]
    have hAddrA1 : s1.vm.getReg baseA + sextInt64 offA1.toInt = baseAddrA + UInt64.ofNat (8 * 1) := by
      rw [pubkey_addr_add _ _ 1 (by omega)]; congr 2; omega
    have hAddrA2 : s1.vm.getReg baseA + sextInt64 offA2.toInt = baseAddrA + UInt64.ofNat (8 * 2) := by
      rw [pubkey_addr_add _ _ 2 (by omega)]; congr 2; omega
    have hAddrA3 : s1.vm.getReg baseA + sextInt64 offA3.toInt = baseAddrA + UInt64.ofNat (8 * 3) := by
      rw [pubkey_addr_add _ _ 3 (by omega)]; congr 2; omega
    have hAddrB0 : s1.vm.getReg baseB + sextInt64 offB0.toInt = baseAddrB + UInt64.ofNat (8 * 0) := by simp [baseAddrB]
    have hAddrB1 : s1.vm.getReg baseB + sextInt64 offB1.toInt = baseAddrB + UInt64.ofNat (8 * 1) := by
      rw [pubkey_addr_add _ _ 1 (by omega)]; congr 2; omega
    have hAddrB2 : s1.vm.getReg baseB + sextInt64 offB2.toInt = baseAddrB + UInt64.ofNat (8 * 2) := by
      rw [pubkey_addr_add _ _ 2 (by omega)]; congr 2; omega
    have hAddrB3 : s1.vm.getReg baseB + sextInt64 offB3.toInt = baseAddrB + UInt64.ofNat (8 * 3) := by
      rw [pubkey_addr_add _ _ 3 (by omega)]; congr 2; omega
    let targetPc := ((pc : Int) + 16 + brOff.toInt).toNat
    have hUnpack := pubkeyEq_arg0_unpack dA0 dB0
    have hOffEq : Int16.ofUInt16 brOff.toUInt16.toUInt32.toUInt16 = brOff := by
      have : brOff.toUInt16.toUInt32.toUInt16 = brOff.toUInt16 := by
        apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change brOff.toUInt16.toUInt32.toUInt16.toNat = brOff.toUInt16.toNat
        rw [UInt32.toNat_toUInt16, UInt16.toNat_toUInt32]; exact Nat.mod_eq_of_lt brOff.toUInt16.toBitVec.isLt
      rw [this, int16_ofUInt16_toUInt16]
    have hNeEq : ((if cond == .ne then (1 : UInt8) else 0) != 0) = (cond == .ne) := by cases cond <;> rfl
    -- Reduce `stepPackedIr p2 sys s2` uniformly across BOTH fast window path and cold path!
    let avAt2 (slotIdx : Nat) (addr : UInt64) :=
      stepMacroFaultAt s2 slotIdx .accessViolation
        (loadFaultVm p1.cfg { s2.vm with cu := s2.vm.cu - Int64.ofInt (slotIdx + 1 : Nat), pc := pc + slotIdx } .b8 addr)
    have hp2Eq : stepPackedIr p2 sys s2 =
        match ldA 0, ldB 0, ldA 1, ldB 1, ldA 2, ldB 2, ldA 3, ldB 3 with
        | some a0, some b0, some a1, some b1, some a2, some b2, some a3, some b3 =>
          let allEq := (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
          let taken := if cond == .ne then !allEq else allEq
          let destPc := if taken then targetPc else pc + 16
          stepMacroCond s2 16 (fun k => pc + k)
            (PackedIrState.clearWins { s2.vm with cu := s2.vm.cu - Int64.ofInt 16, pc := destPc })
        | none, _, _, _, _, _, _, _                                    => avAt2 0  baseAddrA
        | some _, none, _, _, _, _, _, _                               => avAt2 1  baseAddrB
        | some _, some _, none, _, _, _, _, _                          => avAt2 3  (baseAddrA + 8)
        | some _, some _, some _, none, _, _, _, _                     => avAt2 4  (baseAddrB + 8)
        | some _, some _, some _, some _, none, _, _, _                => avAt2 7  (baseAddrA + 16)
        | some _, some _, some _, some _, some _, none, _, _           => avAt2 8  (baseAddrB + 16)
        | some _, some _, some _, some _, some _, some _, none, _      => avAt2 11 (baseAddrA + 24)
        | some _, some _, some _, some _, some _, some _, some _, none => avAt2 12 (baseAddrB + 24) := by
      rw [stepPackedIr_p2_at hhdr hR hcu (hpc.symm ▸ by omega) (hpc.symm ▸ hcold) (hpc.symm ▸ hget2)]
      have hpc2 : s2.vm.pc = pc := hR.pcEq.trans hpc
      have hsp16 : (if (16 : UInt8) == 0 then 1 else (16 : UInt8).toNat) = 16 := rfl
      simp only [stepOpView, stepMacroOp, hhdr.cfgEq, hpc2, hsp16,
        hUnpack.1, hUnpack.2, hOffEq, hNeEq, show decodeMacroCu 0 = 16 from rfl]
      have hba : s2.vm.getReg baseA + sextInt64 (offA1.toInt - 8) = baseAddrA := by
        rw [hbAEq, show offA1.toInt - 8 = offA0.toInt by omega]
      have hbb : s2.vm.getReg baseB + sextInt64 offB0.toInt = baseAddrB := by rw [hbBEq]
      cases hgap : p1.cfg.enableStackFrameGaps with
      | true =>
        simp only [↓reduceIte, ht3, ht1, hba, hbb, hR.memEq, ite_self, avAt2]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hlwA : ({ s2 with coldMidBlock := false } : PackedIrState).getWin wsA with
        | none =>
          simp only [ht3, ht1, hba, hbb, hR.memEq, ite_self, avAt2]; rfl
        | some lwA =>
          cases hlwB : ({ s2 with coldMidBlock := false } : PackedIrState).getWin wsB with
          | none =>
            simp only [ht3, ht1, hba, hbb, hR.memEq, ite_self, avAt2]; rfl
          | some lwB =>
            have hA' : s2.getWin wsA = some lwA := by simpa [PackedIrState.getWin] using hlwA
            have hB' : s2.getWin wsB = some lwB := by simpa [PackedIrState.getWin] using hlwB
            obtain ⟨hbrA, hminA, hspA, _⟩ := hwsA2 lwA hA'
            obtain ⟨hbrB, hminB, hspB, _⟩ := hwsB2 lwB hB'
            have hcond : (dA0.toNat + 32 ≤ lwA.span && dB0.toNat + 32 ≤ lwB.span) = true := by
              simp [hspA, hspB, hWfA.2.2, hWfB.2.2]
            dsimp only; rw [hcond]; simp only [↓reduceIte]
            have mkLdA : ∀ k < 4,
                some (readRegionBytes (getRegion s2.vm.mem lwA.region) .b8 (lwA.hostOff + dA0.toNat + 8 * k)) = ldA k := by
              intro k hk
              have hl := winFact_load_eq_loadWithCfg (cfg := p1.cfg) hgap (hVal2 wsA lwA hA')
                ⟨hbrA, hminA, hspA⟩ (dA0.toNat + 8 * k) (offA0.toInt + (8 * k : Int)) (by omega) (by omega)
              rw [hWfA.1, hbAEq, ← pubkey_addr_add _ _ k hk, ← Nat.add_assoc] at hl
              exact hl.trans (by rw [hR.memEq])
            have mkLdB : ∀ k < 4,
                some (readRegionBytes (getRegion s2.vm.mem lwB.region) .b8 (lwB.hostOff + dB0.toNat + 8 * k)) = ldB k := by
              intro k hk
              have hl := winFact_load_eq_loadWithCfg (cfg := p1.cfg) hgap (hVal2 wsB lwB hB')
                ⟨hbrB, hminB, hspB⟩ (dB0.toNat + 8 * k) (offB0.toInt + (8 * k : Int)) (by omega) (by omega)
              rw [hWfB.1, hbBEq, ← pubkey_addr_add _ _ k hk, ← Nat.add_assoc] at hl
              exact hl.trans (by rw [hR.memEq])
            rw [← mkLdA 0 (by omega), ← mkLdB 0 (by omega), ← mkLdA 1 (by omega), ← mkLdB 1 (by omega),
                ← mkLdA 2 (by omega), ← mkLdB 2 (by omega), ← mkLdA 3 (by omega), ← mkLdB 3 (by omega)]
            simp only [Nat.mul_zero, Nat.add_zero, ite_self]; rfl
    -- Clean `PkInv` + 2 step combinators (`pkStepLoad`, `pkStepAlu`) for all 15 steps + 8 fault paths!
    let isTemp (r : Reg) : Prop :=
      r = tA0 ∨ r = tB0 ∨ r = tA1 ∨ r = tB1 ∨ r = tA2 ∨ r = tB2 ∨ r = tA3 ∨ r = tB3
    let PkInv (j : Nat) (st : PackedIrState) : Prop :=
      st.vm.pc = pc + j ∧
      st.vm.cu = s1.vm.cu - Int64.ofInt (j : Int) ∧
      st.vm.frames = s1.vm.frames ∧
      st.vm.mem = s1.vm.mem ∧
      st.vm.faultVaddr = s1.vm.faultVaddr ∧
      st.vm.faultLen = s1.vm.faultLen ∧
      st.vm.faultKind = s1.vm.faultKind ∧
      st.vm.returnData = s1.vm.returnData ∧
      st.vm.returnProgramId = s1.vm.returnProgramId ∧
      st.vm.regs.size = s1.vm.regs.size ∧
      (∀ i, 11 ≤ i → i < s1.vm.regs.size → st.vm.regs[i]! = s1.vm.regs[i]!) ∧
      (∀ r : Reg, ¬ isTemp r → st.vm.getReg r = s1.vm.getReg r) ∧
      (j = 0 → ¬ (st.coldMidBlock && !p1.isLeader pc) = true) ∧
      (j ≠ 0 → st.coldMidBlock = false) ∧
      RegsWf st.vm ∧
      PackedIrStateValid st
    let mkSet (st : PackedIrState) (r : Reg) (v : UInt64) (npc : Nat) : PackedIrState :=
      ({ st with vm := { st.vm with cu := st.vm.cu - 1 }, coldMidBlock := false } : PackedIrState).setReg r v npc
    have hPkSet : ∀ {j : Nat} {st : PackedIrState} (hinv : PkInv j st) (r : Reg) (v : UInt64),
        r.toNat < 10 → isTemp r → PkInv (j + 1) (mkSet st r v (pc + (j + 1))) := by
      intro j st hinv r v hr htr
      rcases hinv with ⟨hpc', hcu', hfr', hmem', hfv', hfl', hfk', hrd', hrp', hsz', hhi', hnt', _, _, hwf', hval'⟩
      refine ⟨rfl, by change st.vm.cu - 1 = _; rw [hcu', int64_sub_succ], hfr', hmem', hfv', hfl', hfk', hrd', hrp',
        (array_set_bang_size _ _ _).trans hsz',
        fun i hi hlti => by
          change (st.vm.regs.set! r.toNat v)[i]! = s1.vm.regs[i]!
          rw [getElem_bang_set_bang_ne _ _ _ _ (by omega)]; exact hhi' i hi hlti,
        fun q hnq => by
          have hqr : q ≠ r := fun h => hnq (h ▸ htr)
          exact (vmState_getReg_setReg_ne _ r q v hqr).trans (hnt' q hnq),
        fun h => by omega, fun _ => rfl,
        setReg_preserves_regsWf _ r v hwf',
        PackedIrState.valid_setReg (PackedIrState.valid_of_vm_update hval' rfl (memLayoutEq_refl _)) r v (pc + (j + 1))⟩
    have hPkCold : ∀ {j : Nat} {st : PackedIrState}, PkInv j st →
        ¬ (st.coldMidBlock && !p1.isLeader st.vm.pc) = true := by
      intro j st hinv
      by_cases hj : j = 0
      · subst hj; rw [hinv.1, Nat.add_zero]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      · rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hj]; simp
    have hPkLoad : ∀ {j rem : Nat} {st : PackedIrState} {Q : PackedIrState → Prop}
        {ws : UInt8} {dst base : Reg} {off : Int16} {d : UInt16} {v : UInt64},
        PkInv j st → j < 16 → dst.toNat < 10 → isTemp dst → ¬ isTemp base →
        p1.getSlot (pc + j) = .fastWinLoad ws .b8 dst base off d →
        s1.vm.mem.loadWithCfg p1.cfg .b8 (s1.vm.getReg base + sextInt64 off.toInt) = some v →
        (∀ st' : PackedIrState,
          st'.vm.getReg dst = v →
          (∀ q, q ≠ dst → st'.vm.getReg q = st.vm.getReg q) →
          PkInv (j + 1) st' → PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm Q (j + 1) rem st') →
        PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm Q j (rem + 1) st := by
      intro j rem st Q ws dst base off d v hinv hj hdst htd hnb hop hld hcont
      let st' := mkSet st dst v (pc + (j + 1))
      have hinv' : PkInv (j + 1) st' := hPkSet hinv dst v hdst htd
      have hgetS : st'.vm.getReg dst = v := by
        have hwf := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold RegsWf at hwf
        exact vmState_getReg_setReg_self _ dst v (by change dst.toNat < st.vm.regs.size; omega)
      have hgetN : ∀ q, q ≠ dst → st'.vm.getReg q = st.vm.getReg q := fun q hne =>
        vmState_getReg_setReg_ne _ dst q v hne
      refine PureTrace.step (s' := st') (fun hpos => ?_) (fun _ => hcont st' hgetS hgetN hinv')
      have hst1 := step1_fastWinLoad (sys := sys) hpos (by rw [hinv.1]; omega) (hPkCold hinv)
        hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by rw [hinv.1]; exact hop)
      dsimp only at hst1
      have hld' : st.vm.mem.loadWithCfg p1.cfg .b8 (st.vm.getReg base + sextInt64 off.toInt) = some v := by
        rw [hinv.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.1 base hnb]; exact hld
      rw [hld', show st.vm.pc + 1 = pc + (j + 1) by rw [hinv.1]; omega] at hst1
      exact ⟨hst1, fun _ => by rw [hinv'.1, hpc], hinv'.2.1, hinv'.2.2.1, hinv'.2.2.2.1⟩
    have hPkAlu : ∀ {j rem : Nat} {st : PackedIrState} {Q : PackedIrState → Prop}
        {aop : AluOp} {dst src : Reg},
        PkInv j st → j < 16 → dst.toNat < 10 → isTemp dst →
        p1.getSlot (pc + j) = .alu64Reg aop dst src → (aop = .xor ∨ aop = .or) →
        (∀ st' : PackedIrState,
          st'.vm.getReg dst = (if aop == .xor then st.vm.getReg dst ^^^ st.vm.getReg src else st.vm.getReg dst ||| st.vm.getReg src) →
          (∀ q, q ≠ dst → st'.vm.getReg q = st.vm.getReg q) →
          PkInv (j + 1) st' → PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm Q (j + 1) rem st') →
        PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm Q j (rem + 1) st := by
      intro j rem st Q aop dst src hinv hj hdst htd hop haop hcont
      let v := if aop == .xor then st.vm.getReg dst ^^^ st.vm.getReg src else st.vm.getReg dst ||| st.vm.getReg src
      let st' := mkSet st dst v (pc + (j + 1))
      have hinv' : PkInv (j + 1) st' := hPkSet hinv dst v hdst htd
      have hgetS : st'.vm.getReg dst = v := by
        have hwf := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold RegsWf at hwf
        exact vmState_getReg_setReg_self _ dst v (by change dst.toNat < st.vm.regs.size; omega)
      have hgetN : ∀ q, q ≠ dst → st'.vm.getReg q = st.vm.getReg q := fun q hne =>
        vmState_getReg_setReg_ne _ dst q v hne
      refine PureTrace.step (s' := st') (fun hpos => ?_) (fun _ => hcont st' hgetS hgetN hinv')
      have hst1 := step1_alu64Reg_pure (sys := sys) hpos (by rw [hinv.1]; omega) (hPkCold hinv)
        (by rw [hinv.1]; exact hop) haop
      rw [hinv.1] at hst1
      exact ⟨by simpa [st', mkSet, v, Nat.add_assoc] using hst1,
        fun _ => by rw [hinv'.1, hpc], hinv'.2.1, hinv'.2.2.1, hinv'.2.2.2.1⟩
    have hPkFaultDone : ∀ {j : Nat} {st : PackedIrState} {ws : UInt8} {dst base : Reg} {off : Int16} {d : UInt16} {addr : UInt64},
        PkInv j st → j < 16 → ¬ isTemp base →
        p1.getSlot (pc + j) = .fastWinLoad ws .b8 dst base off d →
        s1.vm.getReg base + sextInt64 off.toInt = addr →
        s1.vm.mem.loadWithCfg p1.cfg .b8 addr = none →
        PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm
          (fun sAt => sAt.vm.pc = s1.vm.pc + j ∧ sAt.vm.cu = s1.vm.cu - Int64.ofInt (j : Int) ∧
            sAt.vm.frames = s1.vm.frames ∧ sAt.vm.mem = s1.vm.mem ∧
            (¬ sAt.vm.cu ≤ 0 → ∃ fVm1, stepPackedIr p1 sys sAt = .halt .accessViolation fVm1 ∧
              OutcomeObsEq (.halt .accessViolation (loadFaultVm p1.cfg
                { s2.vm with cu := s2.vm.cu - Int64.ofInt (j + 1 : Nat), pc := pc + j } .b8 addr))
                (.halt .accessViolation fVm1))) j 0 st := by
      intro j st ws dst base off d addr hinv hj hnb hop haddr hnone
      refine PureTrace.done ⟨by rw [hinv.1, hpc], hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, fun hpos => ?_⟩
      have hst1 := step1_fastWinLoad (sys := sys) hpos (by rw [hinv.1]; omega) (hPkCold hinv)
        hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by rw [hinv.1]; exact hop)
      dsimp only at hst1
      rw [hinv.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.1 base hnb, haddr, hnone] at hst1
      refine ⟨_, hst1, rfl, by simp [loadFaultVm, hinv.1], ?_, by simp [loadFaultVm, hR.framesEq, hinv.2.2.1],
        by simp [loadFaultVm, hR.memEq], fun h => by cases h⟩
      simp only [loadFaultVm]
      rw [hinv.2.1, hR.cuEq, int64_sub_succ]
    have hnbA : ¬ isTemp baseA := by rintro (h | h | h | h | h | h | h | h) <;> first
      | exact hA0bA h.symm | exact hB0bA h.symm | exact hA1bA h.symm | exact hB1bA h.symm
      | exact hA2bA h.symm | exact hB2bA h.symm | exact hA3bA h.symm | exact hB3bA h.symm
    have hnbB : ¬ isTemp baseB := by rintro (h | h | h | h | h | h | h | h) <;> first
      | exact hA0bB h.symm | exact hB0bB h.symm | exact hA1bB h.symm | exact hB1bB h.symm
      | exact hA2bB h.symm | exact hB2bB h.symm | exact hA3bB h.symm | exact hB3bB h.symm
    have hinv0 : PkInv 0 s1 := ⟨by rw [hpc, Nat.add_zero], by change s1.vm.cu = s1.vm.cu - 0; simp,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
      fun _ => hcold, fun h => absurd rfl h, hR.wf1, hR.valid1⟩
    have htmp : ∀ r, isTemp r → r.toNat < 10 := by
      rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
    have ix0 : isTemp xA0 := bothOrders_left hx0 (Or.inl rfl) (Or.inr (Or.inl rfl))
    have ix1 : isTemp xA1 := bothOrders_left hx1 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have io1 : isTemp oA0 := bothOrders_left ho1 ix0 ix1
    have ix2 : isTemp xA2 := bothOrders_left hx2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    have io2 : isTemp oA0' := bothOrders_left ho2 io1 ix2
    have ix3 : isTemp xA3 := bothOrders_left hx3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    have io3 : isTemp oA0'' := bothOrders_left ho3 io2 ix3
    -- Backward liveness across all 16 slots for any non-temp register `r` live at `destPc`
    have hLiveNonTemp : ∀ (destPc : Nat) (r : Reg),
        (destPc = targetPc ∨ destPc = pc + 16) → r.toNat < 11 →
        (getSlotLive live p1.numSlots destPc &&& regBit r) ≠ 0 →
        ¬ isTemp r ∧ maskSub (regBit r) (getSlotLive live p1.numSlots pc) := by
      intro destPc r hdest hr hbit
      have hd := hDead destPc hdest
      have hnt : ¬ isTemp r := by
        rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact hbit (beq_iff_eq.mp hd.1)
        · exact hbit (beq_iff_eq.mp hd.2.1)
        · exact hbit (beq_iff_eq.mp hd.2.2.1)
        · exact hbit (beq_iff_eq.mp hd.2.2.2.1)
        · exact hbit (beq_iff_eq.mp hd.2.2.2.2.1)
        · exact hbit (beq_iff_eq.mp hd.2.2.2.2.2.1)
        · exact hbit (beq_iff_eq.mp hd.2.2.2.2.2.2.1)
        · exact hbit (beq_iff_eq.mp hd.2.2.2.2.2.2.2)
      have hrb : maskSub (regBit r) (getSlotLive live p1.numSlots destPc) := by
        unfold maskSub; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hrb_i : (regBit r).toBitVec.getLsbD i = decide (i = r.toNat) := by
          unfold regBit IrOpView.regBit; simp only [hr, ↓reduceIte]
          have hsh : ((1 : UInt16) <<< r.toUInt16).toBitVec.getLsbD i =
              (1#16 <<< (r.toUInt16.toBitVec.toNat % 16)).getLsbD i := rfl
          rw [hsh, BitVec.getLsbD_shiftLeft]
          have hrM : r.toUInt16.toBitVec.toNat % 16 = r.toNat := by change r.toNat % 16 = r.toNat; exact Nat.mod_eq_of_lt (by omega)
          rw [hrM]; by_cases hlt : i < r.toNat
          · simp [hi, hlt, show i ≠ r.toNat by omega]
          · by_cases heq : i = r.toNat
            · subst heq; simp [hi]
            · simp [hi, hlt, heq, show i - r.toNat ≠ 0 by omega]
        simp only [UInt16.toBitVec_and, BitVec.getLsbD_and, hrb_i]
        by_cases heq : i = r.toNat
        · subst heq
          have hbT : (getSlotLive live p1.numSlots destPc).toBitVec.getLsbD r.toNat = true :=
            (regBit_ne_zero_iff r _ hr).mp hbit
          simp [hbT]
        · simp [heq]
      have h15 : maskSub (regBit r) (getSlotLive live p1.numSlots (pc + 15)) := by
        have hL15 := hlive (pc + 15) (by omega)
        unfold slotLiveReq liveSlotUseDef at hL15; rw [hs15] at hL15; dsimp only at hL15
        have hout := maskSub_req_out_smr hL15 (u16_or_allRegs_smr (getSlotLive_allRegs_smr _ _ _) (getSlotLive_allRegs_smr _ _ _))
        have h0 : ((getSlotLive live p1.numSlots (jumpTargetPc (pc + 15) brOff) |||
            getSlotLive live p1.numSlots (pc + 15 + 1)) &&& ~~~(0 : UInt16)) =
            (getSlotLive live p1.numSlots (jumpTargetPc (pc + 15) brOff) |||
            getSlotLive live p1.numSlots (pc + 15 + 1)) := by apply UInt16.eq_of_toBitVec_eq; simp
        rw [h0] at hout
        have hjEq : jumpTargetPc (pc + 15) brOff = targetPc := by
          unfold jumpTargetPc; dsimp only [targetPc]; congr 1
        rcases hdest with rfl | rfl
        · exact maskSub_trans hrb (maskSub_trans (by rw [← hjEq]; exact maskSub_or_left _ _) hout)
        · exact maskSub_trans hrb (maskSub_trans (by simpa [Nat.add_assoc] using maskSub_or_right _ _) hout)
      have hback : ∀ q, q < 15 → maskSub (regBit r) (getSlotLive live p1.numSlots (pc + (q + 1))) →
          maskSub (regBit r) (getSlotLive live p1.numSlots (pc + q)) := by
        intro q hq hnext
        have hLq := hlive (pc + q) (by omega)
        have hStepAlu : ∀ {aop : AluOp} {d s : Reg}, p1.getSlot (pc + q) = .alu64Reg aop d s → isTemp d →
            maskSub (regBit r) (getSlotLive live p1.numSlots (pc + q)) := by
          intro aop d s hop htd
          unfold slotLiveReq liveSlotUseDef at hLq; rw [hop] at hLq; dsimp only [IrOpView.slotSpan] at hLq
          have ho : maskSub (getSlotLive live p1.numSlots (pc + (q + 1)) &&& ~~~regBit d)
              (getSlotLive live p1.numSlots (pc + q)) := by
            have h' : maskSub (getSlotLive live p1.numSlots (pc + q + 1) &&& ~~~regBit d)
                (getSlotLive live p1.numSlots (pc + q)) := by
              split at hLq
              · exact maskSub_req_out_smr hLq (getSlotLive_allRegs_smr _ _ _)
              · split at hLq
                · exact maskSub_req_out_smr hLq (getSlotLive_allRegs_smr _ _ _)
                · exact maskSub_req_out_smr hLq (getSlotLive_allRegs_smr _ _ _)
            simpa [Nat.add_assoc] using h'
          exact maskSub_back_reg hr (fun h => hnt (h ▸ htd)) hnext ho
        have hStepLd : ∀ {ws : UInt8} {d b : Reg} {off : Int16} {dl : UInt16},
            p1.getSlot (pc + q) = .fastWinLoad ws .b8 d b off dl → isTemp d →
            maskSub (regBit r) (getSlotLive live p1.numSlots (pc + q)) := by
          intro ws d b off dl hop htd
          have hL := (live_out_fastWinLoad hLq hop).1
          exact maskSub_back_reg hr (fun h => hnt (h ▸ htd)) hnext (by simpa [Nat.add_assoc] using hL)
        match q with
        | 0  => exact hStepLd hs0  (Or.inl rfl)
        | 1  => exact hStepLd hs1  (Or.inr (Or.inl rfl))
        | 2  => exact hStepAlu hs2 ix0
        | 3  => exact hStepLd hs3  (Or.inr (Or.inr (Or.inl rfl)))
        | 4  => exact hStepLd hs4  (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | 5  => exact hStepAlu hs5 ix1
        | 6  => exact hStepAlu hs6 io1
        | 7  => exact hStepLd hs7  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | 8  => exact hStepLd hs8  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        | 9  => exact hStepAlu hs9 ix2
        | 10 => exact hStepAlu hs10 io2
        | 11 => exact hStepLd hs11 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        | 12 => exact hStepLd hs12 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
        | 13 => exact hStepAlu hs13 ix3
        | 14 => exact hStepAlu hs14 io3
        | _ + 15 => omega
      have h0 : maskSub (regBit r) (getSlotLive live p1.numSlots (pc + 0)) :=
        hback 0 (by omega) (hback 1 (by omega) (hback 2 (by omega) (hback 3 (by omega)
        (hback 4 (by omega) (hback 5 (by omega) (hback 6 (by omega) (hback 7 (by omega)
        (hback 8 (by omega) (hback 9 (by omega) (hback 10 (by omega) (hback 11 (by omega)
        (hback 12 (by omega) (hback 13 (by omega) (hback 14 (by omega) h15))))))))))))))
      exact ⟨hnt, by simpa using h0⟩
    -- Compositional chunk combinators (zero term nesting, O(1) per word!)
    have hxval : ∀ {u v d s : Reg} {st : PackedIrState} {x y : UInt64},
        BothOrders u v d s → st.vm.getReg u = x → st.vm.getReg v = y →
        st.vm.getReg d ^^^ st.vm.getReg s = x ^^^ y := by
      rintro u v d s st x y (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) rfl rfl
      · rfl
      · exact UInt64.xor_comm _ _
    have hoval : ∀ {u v d s : Reg} {st : PackedIrState} {x y : UInt64},
        BothOrders u v d s → st.vm.getReg u = x → st.vm.getReg v = y →
        st.vm.getReg d ||| st.vm.getReg s = x ||| y := by
      rintro u v d s st x y (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) rfl rfl
      · rfl
      · exact UInt64.or_comm _ _
    have hChunk0 : ∀ {rem : Nat} {Q : PackedIrState → Prop} {a0 b0 : UInt64},
        ldA 0 = some a0 → ldB 0 = some b0 →
        (∀ st3 : PackedIrState, st3.vm.getReg xA0 = a0 ^^^ b0 → PkInv 3 st3 →
          PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm Q 3 rem st3) →
        PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm Q 0 (rem + 3) s1 := by
      intro rem Q a0 b0 hA0 hB0 hcont
      exact hPkLoad hinv0 (by omega) htA0 (Or.inl rfl) hnbA hs0 (by rw [hAddrA0]; exact hA0) fun st1 hg1 _ h1 =>
            hPkLoad h1 (by omega) htB0 (Or.inr (Or.inl rfl)) hnbB hs1 (by rw [hAddrB0]; exact hB0) fun st2 hg2 hn2 h2 =>
            hPkAlu h2 (by omega) (htmp _ ix0) ix0 hs2 (Or.inl rfl) fun st3 hg3 _ h3 =>
              hcont st3 (hg3.trans (hxval (st := st2) hx0 ((hn2 _ hB0A0.symm).trans hg1) hg2)) h3
    have hChunkK : ∀ {j rem : Nat} {st : PackedIrState} {Q : PackedIrState → Prop}
        {tAk tBk prev xd xs od os : Reg} {offAk offBk : Int16} {dAk dBk : UInt16} {acc ak bk : UInt64},
        PkInv j st → j + 4 ≤ 16 → st.vm.getReg prev = acc →
        tAk.toNat < 10 → tBk.toNat < 10 → isTemp tAk → isTemp tBk →
        tAk ≠ prev → tBk ≠ prev → tBk ≠ tAk →
        BothOrders tAk tBk xd xs → BothOrders prev xd od os → isTemp prev →
        p1.getSlot (pc + j) = .fastWinLoad wsA .b8 tAk baseA offAk dAk →
        p1.getSlot (pc + (j + 1)) = .fastWinLoad wsB .b8 tBk baseB offBk dBk →
        p1.getSlot (pc + (j + 2)) = .alu64Reg .xor xd xs →
        p1.getSlot (pc + (j + 3)) = .alu64Reg .or od os →
        s1.vm.mem.loadWithCfg p1.cfg .b8 (s1.vm.getReg baseA + sextInt64 offAk.toInt) = some ak →
        s1.vm.mem.loadWithCfg p1.cfg .b8 (s1.vm.getReg baseB + sextInt64 offBk.toInt) = some bk →
        (∀ st' : PackedIrState, st'.vm.getReg od = acc ||| (ak ^^^ bk) → PkInv (j + 4) st' →
          PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm Q (j + 4) rem st') →
        PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm Q j (rem + 4) st := by
      intro j rem st Q tAk tBk prev xd xs od os offAk offBk dAk dBk acc ak bk hinv hj hacc htAk htBk hiAk hiBk hAk0 hBk0 hBkAk
        hx ho ip hsA hsB hsX hsO hldA hldB hcont
      have ix : isTemp xd := bothOrders_left hx hiAk hiBk
      have io : isTemp od := bothOrders_left ho ip ix
      have hprev : prev ≠ xd := bothOrders_left (P := fun r => prev ≠ r) hx hAk0.symm hBk0.symm
      exact hPkLoad hinv (by omega) htAk hiAk hnbA hsA hldA fun st1 hg1 hn1 h1 =>
            hPkLoad h1 (by omega) htBk hiBk hnbB hsB hldB fun st2 hg2 hn2 h2 =>
            hPkAlu h2 (by omega) (htmp _ ix) ix hsX (Or.inl rfl) fun st3 hg3 hn3 h3 =>
            hPkAlu h3 (by omega) (htmp _ io) io hsO (Or.inr rfl) fun st4 hg4 _ h4 => by
              have hacc3 : st3.vm.getReg prev = acc :=
                (hn3 prev hprev).trans ((hn2 prev hBk0.symm).trans ((hn1 prev hAk0.symm).trans hacc))
              have hxor3 : st3.vm.getReg xd = ak ^^^ bk :=
                hg3.trans (hxval (st := st2) hx ((hn2 _ hBkAk.symm).trans hg1) hg2)
              exact hcont st4 (hg4.trans (hoval (st := st3) ho hacc3 hxor3)) h4
    -- Now dispatch on the 8 loads cleanly using `hChunk0` + `hChunkK`!
    cases hA0 : ldA 0 with
    | none =>
      rw [hA0] at hp2Eq
      exact sim_stepMacroFaultAt_pure hcu (liveRel_vmObsEq hR) (by simpa [avAt2, hR.pcEq, hpc] using hp2Eq)
        (hPkFaultDone hinv0 (by omega) hnbA hs0 (by simp [baseAddrA]) (by simpa [ldA] using hA0))
    | some a0 =>
      cases hB0 : ldB 0 with
      | none =>
        rw [hA0, hB0] at hp2Eq
        exact sim_stepMacroFaultAt_pure hcu (liveRel_vmObsEq hR) (by simpa [avAt2, hR.pcEq, hpc] using hp2Eq)
          (hPkLoad hinv0 (by omega) htA0 (Or.inl rfl) hnbA hs0 (by rw [hAddrA0]; exact hA0) fun _ _ _ h1 =>
           hPkFaultDone h1 (by omega) hnbB hs1 (by simp [baseAddrB]) (by simpa [ldB] using hB0))
      | some b0 =>
        cases hA1 : ldA 1 with
        | none =>
          rw [hA0, hB0, hA1] at hp2Eq
          exact sim_stepMacroFaultAt_pure hcu (liveRel_vmObsEq hR) (by simpa [avAt2, hR.pcEq, hpc] using hp2Eq)
            (hChunk0 (rem := 0) hA0 hB0 fun _ _ h3 => hPkFaultDone h3 (by omega) hnbA hs3 hAddrA1 hA1)
        | some a1 =>
          cases hB1 : ldB 1 with
          | none =>
            rw [hA0, hB0, hA1, hB1] at hp2Eq
            exact sim_stepMacroFaultAt_pure hcu (liveRel_vmObsEq hR) (by simpa [avAt2, hR.pcEq, hpc] using hp2Eq)
              (hChunk0 (rem := 1) hA0 hB0 fun _ _ h3 =>
               hPkLoad h3 (by omega) htA1 (Or.inr (Or.inr (Or.inl rfl))) hnbA hs3 (by rw [hAddrA1]; exact hA1) fun _ _ _ h4 =>
               hPkFaultDone h4 (by omega) hnbB hs4 hAddrB1 hB1)
          | some b1 =>
            have hC1 : ∀ {rem : Nat} {st3 : PackedIrState} {Q : PackedIrState → Prop},
                PkInv 3 st3 → st3.vm.getReg xA0 = a0 ^^^ b0 →
                (∀ st7 : PackedIrState, st7.vm.getReg oA0 = (a0 ^^^ b0) ||| (a1 ^^^ b1) → PkInv 7 st7 →
                  PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm Q 7 rem st7) →
                PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm Q 3 (rem + 4) st3 := fun h3 hacc3 hcont =>
              hChunkK h3 (by omega) hacc3 htA1 htB1 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                hA1A0 hB1A0 hB1A1 hx1 ho1 ix0 hs3 hs4 hs5 hs6 (by rw [hAddrA1]; exact hA1) (by rw [hAddrB1]; exact hB1) hcont
            cases hA2 : ldA 2 with
            | none =>
              rw [hA0, hB0, hA1, hB1, hA2] at hp2Eq
              exact sim_stepMacroFaultAt_pure hcu (liveRel_vmObsEq hR) (by simpa [avAt2, hR.pcEq, hpc] using hp2Eq)
                (hChunk0 (rem := 4) hA0 hB0 fun _ hacc3 h3 =>
                 hC1 (rem := 0) h3 hacc3 fun _ _ h7 => hPkFaultDone h7 (by omega) hnbA hs7 hAddrA2 hA2)
            | some a2 =>
              cases hB2 : ldB 2 with
              | none =>
                rw [hA0, hB0, hA1, hB1, hA2, hB2] at hp2Eq
                exact sim_stepMacroFaultAt_pure hcu (liveRel_vmObsEq hR) (by simpa [avAt2, hR.pcEq, hpc] using hp2Eq)
                  (hChunk0 (rem := 5) hA0 hB0 fun _ hacc3 h3 =>
                   hC1 (rem := 1) h3 hacc3 fun _ _ h7 =>
                   hPkLoad h7 (by omega) htA2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hnbA hs7 (by rw [hAddrA2]; exact hA2) fun _ _ _ h8 =>
                   hPkFaultDone h8 (by omega) hnbB hs8 hAddrB2 hB2)
              | some b2 =>
                have hC2 : ∀ {rem : Nat} {st7 : PackedIrState} {Q : PackedIrState → Prop},
                    PkInv 7 st7 → st7.vm.getReg oA0 = (a0 ^^^ b0) ||| (a1 ^^^ b1) →
                    (∀ st11 : PackedIrState, st11.vm.getReg oA0' = ((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| (a2 ^^^ b2) → PkInv 11 st11 →
                      PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm Q 11 rem st11) →
                    PureTrace p1 sys (fun k => s1.vm.pc + k) s1.vm Q 7 (rem + 4) st7 := fun h7 hacc7 hcont =>
                  hChunkK h7 (by omega) hacc7 htA2 htB2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                    hA2A0 hB2A0 hB2A2 hx2 ho2 io1 hs7 hs8 hs9 hs10 (by rw [hAddrA2]; exact hA2) (by rw [hAddrB2]; exact hB2) hcont
                cases hA3 : ldA 3 with
                | none =>
                  rw [hA0, hB0, hA1, hB1, hA2, hB2, hA3] at hp2Eq
                  exact sim_stepMacroFaultAt_pure hcu (liveRel_vmObsEq hR) (by simpa [avAt2, hR.pcEq, hpc] using hp2Eq)
                    (hChunk0 (rem := 8) hA0 hB0 fun _ hacc3 h3 =>
                     hC1 (rem := 4) h3 hacc3 fun _ hacc7 h7 =>
                     hC2 (rem := 0) h7 hacc7 fun _ _ h11 => hPkFaultDone h11 (by omega) hnbA hs11 hAddrA3 hA3)
                | some a3 =>
                  cases hB3 : ldB 3 with
                  | none =>
                    rw [hA0, hB0, hA1, hB1, hA2, hB2, hA3, hB3] at hp2Eq
                    exact sim_stepMacroFaultAt_pure hcu (liveRel_vmObsEq hR) (by simpa [avAt2, hR.pcEq, hpc] using hp2Eq)
                      (hChunk0 (rem := 9) hA0 hB0 fun _ hacc3 h3 =>
                       hC1 (rem := 5) h3 hacc3 fun _ hacc7 h7 =>
                       hC2 (rem := 1) h7 hacc7 fun _ _ h11 =>
                       hPkLoad h11 (by omega) htA3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hnbA hs11 (by rw [hAddrA3]; exact hA3) fun _ _ _ h12 =>
                       hPkFaultDone h12 (by omega) hnbB hs12 hAddrB3 hB3)
                  | some b3 =>
                    rw [hA0, hB0, hA1, hB1, hA2, hB2, hA3, hB3] at hp2Eq; dsimp only at hp2Eq
                    let allEq := (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
                    let taken := if cond == .ne then !allEq else allEq
                    let destPc := if taken then targetPc else pc + 16
                    have hZeroIff : ((((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| (a2 ^^^ b2)) ||| (a3 ^^^ b3) == 0) = allEq := by
                      have hp := pubkey_eq_u64_iff_xor_or_zero a0 b0 a1 b1 a2 b2 a3 b3
                      cases h1 : ((((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| (a2 ^^^ b2)) ||| (a3 ^^^ b3) == 0) <;>
                      cases h2 : allEq
                      · rfl
                      · exfalso; simp only [allEq, Bool.and_eq_true, beq_iff_eq] at h2
                        have hEq0 : (((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| (a2 ^^^ b2)) ||| (a3 ^^^ b3) = 0 :=
                          hp.mpr ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
                        rw [hEq0] at h1; cases h1
                      · exfalso; have hEq0 := beq_iff_eq.mp h1
                        obtain ⟨e0, e1, e2, e3⟩ := hp.mp hEq0
                        simp [allEq, e0, e1, e2, e3] at h2
                      · rfl
                    have hJccTaken : evalJcc64 cond ((((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| (a2 ^^^ b2)) ||| (a3 ^^^ b3)) (sext32To64 0) = taken := by
                      have hz : sext32To64 0 = (0 : UInt64) := by decide
                      rw [hz]
                      rcases hCond with rfl | rfl
                      · simp only [evalJcc64, taken, show (JmpCond.eq == .ne) = false from rfl, Bool.false_eq_true, ↓reduceIte, hZeroIff]
                      · simp only [evalJcc64, taken, show (JmpCond.ne == .ne) = true from rfl, ↓reduceIte, bne, hZeroIff]
                    have hjTgt : jumpTargetPc (pc + 15) brOff = targetPc := by
                      unfold jumpTargetPc; dsimp only [targetPc]; congr 1
                    apply sim_pureTrace (cost := 16) (by omega) hcu (liveRel_vmObsEq hR) (by rw [← hpc] at hp2Eq; exact hp2Eq)
                    exact hChunk0 (rem := 13) hA0 hB0 fun _ hacc3 h3 =>
                          hC1 (rem := 9) h3 hacc3 fun _ hacc7 h7 =>
                          hC2 (rem := 5) h7 hacc7 fun _ hacc11 h11 =>
                          hChunkK (rem := 1) h11 (by omega) hacc11 htA3 htB3
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
                            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
                            hA3A0 hB3A0 hB3A3 hx3 ho3 io2 hs11 hs12 hs13 hs14 (by rw [hAddrA3]; exact hA3) (by rw [hAddrB3]; exact hB3)
                            fun st15 hAcc15 h15' => by
                              let st16 := PackedIrState.clearWins { st15.vm with cu := st15.vm.cu - 1, pc := destPc } false
                              refine PureTrace.step (s' := st16) (fun hpos => ?_) (fun _ => PureTrace.done ?_)
                              · have hnorm : stepPackedIr p1 sys st15 = stepOpView p1 sys (.jcc64Imm cond oA0'' brOff 0) { st15 with coldMidBlock := false } false := by
                                  unfold stepPackedIr
                                  simp only [hpos, show ¬ st15.vm.pc ≥ p1.numSlots by rw [h15'.1]; omega, hPkCold h15', ↓reduceIte]
                                  rw [h15'.1]; exact congrArg (fun op => stepOpView p1 sys op { st15 with coldMidBlock := false } false) hs15
                                have hacc' : ({ st15.vm with cu := st15.vm.cu - 1 } : VmState).getReg oA0'' =
                                    (((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| (a2 ^^^ b2)) ||| (a3 ^^^ b3) := hAcc15
                                rw [hnorm]
                                simp only [stepOpView, IrOpView.slotSpan, hacc', hJccTaken]
                                simp only [h15'.1, hjTgt]
                                have hcu16 : st15.vm.cu - 1 = s1.vm.cu - Int64.ofInt ((15 + 1 : Nat) : Int) := by
                                  rw [h15'.2.1, int64_sub_succ]
                                exact ⟨by simp [st16, destPc, Nat.add_assoc],
                                  fun h => absurd rfl h, hcu16, h15'.2.2.1, h15'.2.2.2.1⟩
                              · have hdestMem : destPc = targetPc ∨ destPc = pc + 16 := by
                                  dsimp only [destPc]; split <;> first | exact Or.inl rfl | exact Or.inr rfl
                                refine {
                                  pcEq := by dsimp only [st16, destPc, PackedIrState.clearWins]; rw [hpc]
                                  cuEq := by change s2.vm.cu - Int64.ofInt 16 = st15.vm.cu - 1
                                             rw [h15'.2.1, hR.cuEq, int64_sub_succ]; rfl
                                  framesEq := hR.framesEq.trans h15'.2.2.1.symm
                                  memEq := hR.memEq.trans h15'.2.2.2.1.symm
                                  faultVaddrEq := hR.faultVaddrEq.trans h15'.2.2.2.2.1.symm
                                  faultLenEq := hR.faultLenEq.trans h15'.2.2.2.2.2.1.symm
                                  faultKindEq := hR.faultKindEq.trans h15'.2.2.2.2.2.2.1.symm
                                  returnDataEq := hR.returnDataEq.trans h15'.2.2.2.2.2.2.2.1.symm
                                  returnProgramIdEq := hR.returnProgramIdEq.trans h15'.2.2.2.2.2.2.2.2.1.symm
                                  regsSizeEq := hR.regsSizeEq.trans h15'.2.2.2.2.2.2.2.2.2.1.symm
                                  regsHiEq := fun i hi hlti =>
                                    (hR.regsHiEq i hi (h15'.2.2.2.2.2.2.2.2.2.1 ▸ hlti)).trans
                                      (h15'.2.2.2.2.2.2.2.2.2.2.1 i hi (h15'.2.2.2.2.2.2.2.2.2.1 ▸ hlti)).symm
                                  coldEq := rfl, coldWinsNone := fun h => by cases h
                                  wf2 := hR.wf2, wf1 := h15'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                  valid2 := PackedIrState.valid_clearWins _ false
                                  valid1 := PackedIrState.valid_clearWins _ false
                                  noFrames := fun h => h15'.2.2.1.trans (hR.noFrames h)
                                  noCold := fun _ => rfl
                                  regsLive := by
                                    intro r hr hbit
                                    obtain ⟨hnt, hsub⟩ := hLiveNonTemp destPc r hdestMem hr hbit
                                    change s2.vm.getReg r = st15.vm.getReg r
                                    rw [h15'.2.2.2.2.2.2.2.2.2.2.2.1 r hnt]
                                    exact liveRel_getReg_any hRc hrl r (fun _ => hsub)
                                  winSpec2 := winSpecHolds_clearWins _ _ false
                                }

end SpecializedCombinators

/-! ## 6. Axiom-Cleanliness Gates -/

#trjitt_verify_axioms guardP
#trjitt_verify_axioms clearLeadersSpan_test_entry
#trjitt_verify_axioms winSpecAt_winStepOk
#trjitt_verify_axioms winSpecAt_straight_afterWrite
#trjitt_verify_axioms winExpect_afterWrite_le
#trjitt_verify_axioms winSpecAt_diamond
#trjitt_verify_axioms applyCertifiedScanner_sound
#trjitt_verify_axioms sim_pureTrace
#trjitt_verify_axioms sim_stepMacroFaultAt_pure
#trjitt_verify_axioms mkCertPureMacro1
#trjitt_verify_axioms mkCertPureChain
#trjitt_verify_axioms mkCertPureDiamond
#trjitt_verify_axioms mkCertPure2Out
#trjitt_verify_axioms mkCertFusedCmpBranch
#trjitt_verify_axioms mkCertWinLoadPair64
#trjitt_verify_axioms mkCertWinStorePair64
#trjitt_verify_axioms mkCertPubkeyEqBranch
#trjitt_verify_axioms pubkeyEq_arg0_unpack
#trjitt_verify_axioms csel64_arg0_unpack
#trjitt_verify_axioms boolCset64_arg0_unpack

end Trjitt.Ir
