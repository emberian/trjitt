/-
  Trjitt.Pass.SpeculativeTrace
  Zero-TCB AI-Oracle Speculative Trace Specialization & Hallucination-Proof Policy Algebra:

  1. **Hallucination-Proof Learned Pass-Schedule Policy Algebra**
     (`VerifiedIrPass`, `PassChoice`, `LearnedPassPolicy`, `compileWithPolicy`,
      `learnedPolicy_hallucination_proof`, `AdaptivePassPolicy`, `distilledSolanaPolicy`):
     - Strictly `O(N)` single-pass `Array`-backed parameterized passes (`windowedRceWithSpan`,
       `dynamicFrameWithSpan`, zero quadratic `List ++`) packaged as verified pass morphisms.
     - Universal (`∀ policy prog sys fuel st`) consensus soundness guarantee: ANY arbitrary
       external ML, bandit, RL, or heuristic pass-scheduling oracle preserves 100% exact
       Solana sBPF `v0..v3` consensus semantics (`ExitCode`, `pc`, `cu`, `frames`, `mem`, `r0`).
     - Concrete `O(N)` feature-driven policy (`distilledSolanaPolicy`) inspecting loop density,
       stack-frame version, and memory-to-ALU ratios.

  2. **Zero-TCB Untrusted-Oracle Speculative Entry-Envelope & Whole-DAG Fast-Clone**
     (`TraceEnvelope`, `checkEnvelopeSound`, `verifyMaxDagCu`, `analyzeFastCloneEnvelope`,
      `holdsEnvelope`, `runSpecializedFastClone`, `runWithSpeculativeFastClone`,
      `speculativeFastClone_sound`, `executeAiSpeculative_sound`):
     - `O(N)` forward `r10`-delta propagation + `O(N)` reverse-topological DAG `maxCu` analyzer
       and `O(N)` local proof-carrying envelope validator (`checkEnvelopeSound`).
     - Single 4-check entry guard (`holdsEnvelope`) dispatching to `runSpecializedFastClone`:
       * ZERO per-instruction or per-block CU bounds checks inside the hot clone,
       * ZERO 4-region `GuestMem` virtual-address searches on verified `[r1 + off]` input
         accesses and verified `[r10 + off]` stack accesses,
       * Exact fallback to `runIrFuel` on any guard miss (low CU, short buffer, malformed pointer).
     - Universal (`∀ oracle prog sys fuel st`) exact consensus soundness even against
       adversarial / hallucinating untrusted oracles.

  3. **Kernel-Verified Non-Vacuity Suite** on `vaultSolventTransferProg`, `ammMulDiv64Prog`,
     `defiAccount8FieldProg`, `fnv1aLoopProg`, and an adversarial hallucinating oracle,
     gated end-to-end by `#trjitt_verify_axioms`.

  Zero runtime translation validation, zero `sorry`, zero `bv_decide`, zero `native_decide`,
  strictly `[propext, Classical.choice, Quot.sound]`.
-/

import Trjitt.AxiomGate
import Trjitt.Pass.Ir
import Trjitt.Pass.Peephole
import Trjitt.Pass.WindowedRce
import Trjitt.Pass.DynamicFrame
import Trjitt.Pass.Pipeline
import Trjitt.Tactics.PassSim
import Trjitt.Examples.SolanaVault
import Trjitt.Bench

namespace Trjitt.Pass.SpeculativeTrace

open Trjitt.Sbpf
open Trjitt.Pass.Ir
open Trjitt.Pass.Peephole
open Trjitt.Pass.WindowedRce
open Trjitt.Pass.DynamicFrame
open Trjitt.Pass.Pipeline
open Trjitt.Tactics.PassSim
open Trjitt.Examples.SolanaVault
open Trjitt.Bench

/-! ## Section 1: Pure-Kernel `Array` & 64-Bit Signed/Unsigned Arithmetic Lemmas -/

section ArithmeticAndArrayHelpers

private theorem getElem!_push_lt {α : Type} [Inhabited α] (arr : Array α) (x : α)
    {i : Nat} (hi : i < arr.size) :
    (arr.push x)[i]! = arr[i]! := by
  have hi' : i < (arr.push x).size := by simp; omega
  rw [getElem!_pos _ i hi', getElem!_pos _ i hi, Array.getElem_push_lt hi]

private theorem getElem!_push_self {α : Type} [Inhabited α] (arr : Array α) (x : α) :
    (arr.push x)[arr.size]! = x := by
  have hi' : arr.size < (arr.push x).size := by simp
  rw [getElem!_pos _ arr.size hi', Array.getElem_push_eq]

private theorem sextInt64_zero : sextInt64 0 = 0 := by decide

private theorem sextInt64_add (a b : Int) :
    sextInt64 (a + b) = sextInt64 a + sextInt64 b := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 (a + b) = BitVec.ofInt 64 a + BitVec.ofInt 64 b
  exact BitVec.ofInt_add a b

private theorem sextInt64_of_nonneg (x : Int) (hx : 0 ≤ x) :
    sextInt64 x = UInt64.ofNat x.toNat := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofInt 64 x = BitVec.ofNat 64 x.toNat
  have hcast : x = (x.toNat : Int) := by omega
  have hbv : BitVec.ofInt 64 x = BitVec.ofInt 64 (x.toNat : Int) := congrArg (BitVec.ofInt 64) hcast
  rw [hbv, BitVec.ofInt_natCast]

private theorem u64_add_sext_neg_eq_sub (s k : Nat) (hks : k ≤ s) :
    UInt64.ofNat s + sextInt64 (-(k : Int)) = UInt64.ofNat (s - k) := by
  apply UInt64.eq_of_toBitVec_eq
  change BitVec.ofNat 64 s + BitVec.ofInt 64 (-(k : Int)) = BitVec.ofNat 64 (s - k)
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  congr 1
  omega

private theorem u64_add_zero_right (a : UInt64) : a + 0 = a := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem int64_toInt_bounds (x : Int64) :
    -(2 ^ 63 : Int) ≤ x.toInt ∧ x.toInt < (2 ^ 63 : Int) := by
  have h1 : -(2 ^ 63 : Int) ≤ x.toBitVec.toInt := by
    have := @BitVec.le_toInt 64 x.toBitVec
    simpa using this
  have h2 : x.toBitVec.toInt < (2 ^ 63 : Int) := by
    have := @BitVec.toInt_lt 64 x.toBitVec
    simpa using this
  exact ⟨h1, h2⟩

private theorem int64_not_le_zero_of_pos (x : Int64) (hpos : 1 ≤ x.toInt) :
    ¬ (x ≤ 0) := by
  intro hle
  have h : x.toInt ≤ (0 : Int64).toInt := Int64.le_iff_toInt_le.mp hle
  have h0 : (0 : Int64).toInt = 0 := by decide
  omega

private theorem int64_sub_one_toInt (x : Int64) (hpos : 1 ≤ x.toInt) :
    (x - 1).toInt = x.toInt - 1 := by
  have hb := int64_toInt_bounds x
  have h1 : (1 : Int64).toInt = 1 := by decide
  rw [Int64.toInt_sub, h1, Int.bmod_def]
  have hmod : (x.toInt - 1) % (2 ^ 64 : Nat) = x.toInt - 1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]
  split <;> omega

private theorem int64_sub_two_eq (x : Int64) :
    (x - 1) - 1 = x - 2 := by
  apply Int64.toBitVec_inj.mp
  change (x.toBitVec - 1#64) - 1#64 = x.toBitVec - 2#64
  rw [BitVec.sub_sub]
  rfl

private theorem int64_sub_two_toInt (x : Int64) (hge2 : 2 ≤ x.toInt) :
    (x - 2).toInt = x.toInt - 2 := by
  rw [← int64_sub_two_eq]
  have h1 := int64_sub_one_toInt x (by omega)
  have h2 := int64_sub_one_toInt (x - 1) (by omega)
  omega

private theorem int64_ofInt_one_eq : Int64.ofInt (1 : Nat) = (1 : Int64) := by decide

private theorem u64_stack_vaddr_toNat : (0x200000000 : UInt64).toNat = 0x200000000 := by decide
private theorem u64_input_vaddr_toNat : (0x400000000 : UInt64).toNat = 0x400000000 := by decide
private theorem u64_size_eq : UInt64.size = 18446744073709551616 := rfl

/-- Universal zero-search input-region offset translation:
    when `stack` sits at `0x2_0000_0000` with `< 8 GiB` size and `input` sits at `0x4_0000_0000`
    with at least `reqInputBytes < 4 GiB`, any non-negative `[0x4_0000_0000 + off]` access within
    `reqInputBytes` misses `stack` and hits `input` at host byte offset `off.toInt.toNat`! -/
private theorem directInput_offsets (m : GuestMem) (w : MemWidth) (off : Int16)
    (reqInputBytes : Nat)
    (hreqLt : reqInputBytes < 0x100000000)
    (hstackVa : m.stack.vaddr = 0x200000000)
    (hstackSz : m.stack.data.size < 0x200000000)
    (hinputVa : m.input.vaddr = 0x400000000)
    (hinputSz : reqInputBytes ≤ m.input.data.size)
    (hoffNonneg : 0 ≤ off.toInt)
    (hoffEnd : off.toInt.toNat + w.bytes.toNat ≤ reqInputBytes) :
    m.stack.offsetOf ((0x400000000 : UInt64) + sextInt64 off.toInt) w.bytes = none ∧
    m.input.offsetOf ((0x400000000 : UInt64) + sextInt64 off.toInt) w.bytes = some off.toInt.toNat := by
  have hw := memWidth_bytes_pos w
  have hsext : sextInt64 off.toInt = UInt64.ofNat off.toInt.toNat :=
    sextInt64_of_nonneg off.toInt hoffNonneg
  have haddrToNat : ((0x400000000 : UInt64) + sextInt64 off.toInt).toNat =
      0x400000000 + off.toInt.toNat := by
    rw [hsext]
    have hlt : (0x400000000 : UInt64).toNat + off.toInt.toNat < UInt64.size := by
      rw [u64_input_vaddr_toNat, u64_size_eq]; omega
    have h := uint64_add_toNat_of_lt (0x400000000 : UInt64) off.toInt.toNat hlt
    rw [u64_input_vaddr_toNat] at h
    exact h
  constructor
  · unfold MemRegion.offsetOf
    rw [hstackVa]
    have hge : (0x400000000 : UInt64) + sextInt64 off.toInt ≥ 0x200000000 :=
      UInt64.le_iff_toNat_le.mpr (by rw [haddrToNat, u64_stack_vaddr_toNat]; omega)
    simp only [hge, ↓reduceIte]
    have hsub : (((0x400000000 : UInt64) + sextInt64 off.toInt) - 0x200000000).toNat =
        0x200000000 + off.toInt.toNat := by
      rw [uint64_sub_toNat_of_le hge, haddrToNat, u64_stack_vaddr_toNat]; omega
    rw [hsub]
    have hnot : ¬ (0x200000000 + off.toInt.toNat + w.bytes.toNat ≤ m.stack.data.size) := by omega
    simp only [hnot, ↓reduceIte]
  · unfold MemRegion.offsetOf
    rw [hinputVa]
    have hge : (0x400000000 : UInt64) + sextInt64 off.toInt ≥ 0x400000000 :=
      UInt64.le_iff_toNat_le.mpr (by rw [haddrToNat, u64_input_vaddr_toNat]; omega)
    simp only [hge, ↓reduceIte]
    have hsub : (((0x400000000 : UInt64) + sextInt64 off.toInt) - 0x400000000).toNat =
        off.toInt.toNat := by
      rw [uint64_sub_toNat_of_le hge, haddrToNat, u64_input_vaddr_toNat]; omega
    rw [hsub]
    have hok : off.toInt.toNat + w.bytes.toNat ≤ m.input.data.size := by omega
    simp only [hok, ↓reduceIte]

/-- Universal zero-search direct input load equivalence. -/
theorem directInput_load_eq (m : GuestMem) (w : MemWidth) (off : Int16) (reqInputBytes : Nat)
    (hreqLt : reqInputBytes < 0x100000000)
    (hstackVa : m.stack.vaddr = 0x200000000)
    (hstackSz : m.stack.data.size < 0x200000000)
    (hinputVa : m.input.vaddr = 0x400000000)
    (hinputSz : reqInputBytes ≤ m.input.data.size)
    (hoffNonneg : 0 ≤ off.toInt)
    (hoffEnd : off.toInt.toNat + w.bytes.toNat ≤ reqInputBytes) :
    m.load w ((0x400000000 : UInt64) + sextInt64 off.toInt) =
      some (readRegionBytes m.input w off.toInt.toNat) := by
  obtain ⟨hmiss, hhit⟩ := directInput_offsets m w off reqInputBytes hreqLt hstackVa hstackSz
    hinputVa hinputSz hoffNonneg hoffEnd
  unfold GuestMem.load
  dsimp only
  rw [hmiss, hhit]
  cases w <;> rfl

/-- Universal zero-search direct input store equivalence. -/
theorem directInput_store_eq (m : GuestMem) (w : MemWidth) (off : Int16) (val : UInt64)
    (reqInputBytes : Nat)
    (hreqLt : reqInputBytes < 0x100000000)
    (hstackVa : m.stack.vaddr = 0x200000000)
    (hstackSz : m.stack.data.size < 0x200000000)
    (hinputVa : m.input.vaddr = 0x400000000)
    (hinputSz : reqInputBytes ≤ m.input.data.size)
    (hinputWr : m.input.writable = true)
    (hoffNonneg : 0 ≤ off.toInt)
    (hoffEnd : off.toInt.toNat + w.bytes.toNat ≤ reqInputBytes) :
    m.store w ((0x400000000 : UInt64) + sextInt64 off.toInt) val =
      some (writeRegionBytes m .input off.toInt.toNat w val) := by
  obtain ⟨hmiss, hhit⟩ := directInput_offsets m w off reqInputBytes hreqLt hstackVa hstackSz
    hinputVa hinputSz hoffNonneg hoffEnd
  unfold GuestMem.store
  dsimp only
  simp only [hmiss, hhit, hinputWr, ↓reduceIte, writeRegionBytes]

/-- Universal zero-search stack-region offset translation for constant `r10` frame delta `d`. -/
private theorem directStack_offset (m : GuestMem) (w : MemWidth) (d : Int) (off : Int16)
    (reqStackBytes : Nat)
    (hstackVa : m.stack.vaddr = 0x200000000)
    (hstackSzLt : m.stack.data.size < 0x200000000)
    (hstackReq : reqStackBytes ≤ m.stack.data.size)
    (hoffUpper : d + off.toInt + (w.bytes.toNat : Int) ≤ 0)
    (hoffLower : (-(d + off.toInt)).toNat ≤ reqStackBytes) :
    m.stack.offsetOf
      (((0x200000000 : UInt64) + m.stack.data.size.toUInt64 + sextInt64 d) + sextInt64 off.toInt)
      w.bytes = some (m.stack.data.size - (-(d + off.toInt)).toNat) := by
  have hw := memWidth_bytes_pos w
  let S := m.stack.data.size
  let k := (-(d + off.toInt)).toNat
  have hk_neg : d + off.toInt = -(k : Int) := by omega
  have hk_ge_w : w.bytes.toNat ≤ k := by omega
  have hk_le_S : k ≤ S := by omega
  have haddrEq :
      ((0x200000000 : UInt64) + S.toUInt64 + sextInt64 d) + sextInt64 off.toInt =
      (0x200000000 : UInt64) + UInt64.ofNat (S - k) := by
    calc ((0x200000000 : UInt64) + S.toUInt64 + sextInt64 d) + sextInt64 off.toInt
        = (0x200000000 : UInt64) + S.toUInt64 + (sextInt64 d + sextInt64 off.toInt) := by
            rw [UInt64.add_assoc]
      _ = (0x200000000 : UInt64) + S.toUInt64 + sextInt64 (d + off.toInt) := by
            rw [← sextInt64_add]
      _ = (0x200000000 : UInt64) + (UInt64.ofNat S + sextInt64 (-(k : Int))) := by
            rw [hk_neg, UInt64.add_assoc]
      _ = (0x200000000 : UInt64) + UInt64.ofNat (S - k) := by
            rw [u64_add_sext_neg_eq_sub S k hk_le_S]
  have haddrToNat : (((0x200000000 : UInt64) + S.toUInt64 + sextInt64 d) + sextInt64 off.toInt).toNat =
      0x200000000 + (S - k) := by
    rw [haddrEq]
    have hlt : (0x200000000 : UInt64).toNat + (S - k) < UInt64.size := by
      rw [u64_stack_vaddr_toNat, u64_size_eq]; omega
    have h := uint64_add_toNat_of_lt (0x200000000 : UInt64) (S - k) hlt
    rw [u64_stack_vaddr_toNat] at h
    exact h
  unfold MemRegion.offsetOf
  rw [hstackVa]
  have hge : ((0x200000000 : UInt64) + m.stack.data.size.toUInt64 + sextInt64 d) + sextInt64 off.toInt ≥ 0x200000000 :=
    UInt64.le_iff_toNat_le.mpr (by rw [haddrToNat, u64_stack_vaddr_toNat]; omega)
  simp only [hge, ↓reduceIte]
  have hsub : ((((0x200000000 : UInt64) + m.stack.data.size.toUInt64 + sextInt64 d) + sextInt64 off.toInt) - 0x200000000).toNat =
      m.stack.data.size - k := by
    rw [uint64_sub_toNat_of_le hge, haddrToNat, u64_stack_vaddr_toNat]; omega
  rw [hsub]
  have hok : m.stack.data.size - k + w.bytes.toNat ≤ m.stack.data.size := by omega
  simp only [hok, ↓reduceIte]; rfl

/-- Universal zero-search direct stack load equivalence (zero region-disjointness checks!). -/
theorem directStack_load_eq (m : GuestMem) (w : MemWidth) (d : Int) (off : Int16)
    (reqStackBytes : Nat)
    (hstackVa : m.stack.vaddr = 0x200000000)
    (hstackSzLt : m.stack.data.size < 0x200000000)
    (hstackReq : reqStackBytes ≤ m.stack.data.size)
    (hoffUpper : d + off.toInt + (w.bytes.toNat : Int) ≤ 0)
    (hoffLower : (-(d + off.toInt)).toNat ≤ reqStackBytes) :
    m.load w (((0x200000000 : UInt64) + m.stack.data.size.toUInt64 + sextInt64 d) + sextInt64 off.toInt) =
      some (readRegionBytes m.stack w (m.stack.data.size - (-(d + off.toInt)).toNat)) := by
  have hhit := directStack_offset m w d off reqStackBytes hstackVa hstackSzLt hstackReq hoffUpper hoffLower
  unfold GuestMem.load
  dsimp only
  rw [hhit]
  cases w <;> rfl

/-- Universal zero-search direct stack store equivalence (zero region-disjointness checks!). -/
theorem directStack_store_eq (m : GuestMem) (w : MemWidth) (d : Int) (off : Int16) (val : UInt64)
    (reqStackBytes : Nat)
    (hstackVa : m.stack.vaddr = 0x200000000)
    (hstackSzLt : m.stack.data.size < 0x200000000)
    (hstackReq : reqStackBytes ≤ m.stack.data.size)
    (hstackWr : m.stack.writable = true)
    (hoffUpper : d + off.toInt + (w.bytes.toNat : Int) ≤ 0)
    (hoffLower : (-(d + off.toInt)).toNat ≤ reqStackBytes) :
    m.store w (((0x200000000 : UInt64) + m.stack.data.size.toUInt64 + sextInt64 d) + sextInt64 off.toInt) val =
      some (writeRegionBytes m .stack (m.stack.data.size - (-(d + off.toInt)).toNat) w val) := by
  have hhit := directStack_offset m w d off reqStackBytes hstackVa hstackSzLt hstackReq hoffUpper hoffLower
  unfold GuestMem.store
  dsimp only
  simp only [hhit, hstackWr, ↓reduceIte, writeRegionBytes]

end ArithmeticAndArrayHelpers

/-! ## Section 2: Strictly `O(N)` Single-Pass Parameterized `Array` Passes -/

section LinearParameterizedPasses

/-! ### 2.1 Single-Pass `O(N)` Parameterized `windowedRceWithSpan (maxSpan : Nat)` -/

/-- Open coalescing group tracked in `O(1)` per slot during the single forward sweep. -/
structure OpenWindowGroup where
  leadPc   : Nat
  base     : Reg
  minOff   : Int
  maxEnd   : Int
  writable : Bool
  leadBody : FastMemOp
  sites    : Array (Nat × FastMemOp)
  deriving Repr, Inhabited

/-- Apply follow-up `fastMem*` rewrites from an `Array` in `O(sites.size)` time. -/
def applyFollowSitesArrAux (sites : Array (Nat × FastMemOp)) :
    Nat → Array (Option IrOp) → Array (Option IrOp)
  | 0, ops => ops
  | k + 1, ops =>
    let (pc, fop) := sites[k]!
    applyFollowSitesArrAux sites k (ops.set! pc (some (fastMemOpToIrOp fop)))

/-- Flush a completed `OpenWindowGroup` into `ops` when at least one follow-up site coalesced. -/
def flushWindowGroup (ops : Array (Option IrOp)) (grp : Option OpenWindowGroup) :
    Array (Option IrOp) :=
  match grp with
  | none => ops
  | some g =>
    if g.sites.isEmpty then ops
    else
      let span := (g.maxEnd - g.minOff).toNat
      let ops1 := ops.set! g.leadPc (some (.checkedWindow g.base g.minOff span g.writable g.leadBody))
      applyFollowSitesArrAux g.sites g.sites.size ops1

/-- Single-pass `O(N)` linear sweep over `[pc .. ops0.size)` building coalesced windows
    with custom span limit `maxSpan` (using `Array.push`, zero `List ++`!). -/
def windowedRceSpanLoop (ops0 : Array (Option IrOp)) (isLeader : Array Bool) (maxSpan : Nat) :
    Nat → Nat → Option OpenWindowGroup → Array (Option IrOp) → Array (Option IrOp)
  | 0, _, grp, out => flushWindowGroup out grp
  | rem + 1, pc, grp, out =>
    if pc ≥ ops0.size then
      flushWindowGroup out grp
    else
      -- Flush before any basic-block leader.
      let (grp1, out1) :=
        if isLeader[pc]! then (none, flushWindowGroup out grp)
        else (grp, out)
      match ops0[pc]! with
      | none =>
        windowedRceSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushWindowGroup out1 grp1)
      | some op =>
        if opEndsStraightLine op then
          windowedRceSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushWindowGroup out1 grp1)
        else
          match grp1 with
          | some g =>
            match extractMemAccess op with
            | some (b, off, width, isWrite, fop) =>
              if b == g.base then
                let newMin := min off g.minOff
                let newMax := max (off + (width : Int)) g.maxEnd
                if newMax - newMin ≤ (maxSpan : Int) then
                  let g' : OpenWindowGroup := {
                    g with
                    minOff   := newMin
                    maxEnd   := newMax
                    writable := g.writable || isWrite
                    sites    := g.sites.push (pc, fop)
                  }
                  if opWritesReg op g.base then
                    windowedRceSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushWindowGroup out1 (some g'))
                  else
                    windowedRceSpanLoop ops0 isLeader maxSpan rem (pc + 1) (some g') out1
                else
                  let out2 := flushWindowGroup out1 (some g)
                  let nextGrp :=
                    if opWritesReg op b then none
                    else some { leadPc := pc, base := b, minOff := off, maxEnd := off + (width : Int),
                                writable := isWrite, leadBody := fop, sites := #[] }
                  windowedRceSpanLoop ops0 isLeader maxSpan rem (pc + 1) nextGrp out2
              else if opWritesReg op g.base then
                let out2 := flushWindowGroup out1 (some g)
                let nextGrp :=
                  if opWritesReg op b then none
                  else some { leadPc := pc, base := b, minOff := off, maxEnd := off + (width : Int),
                              writable := isWrite, leadBody := fop, sites := #[] }
                windowedRceSpanLoop ops0 isLeader maxSpan rem (pc + 1) nextGrp out2
              else
                windowedRceSpanLoop ops0 isLeader maxSpan rem (pc + 1) (some g) out1
            | none =>
              if opWritesReg op g.base then
                windowedRceSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushWindowGroup out1 (some g))
              else
                windowedRceSpanLoop ops0 isLeader maxSpan rem (pc + 1) (some g) out1
          | none =>
            match extractMemAccess op with
            | some (b, off, width, isWrite, fop) =>
              let nextGrp :=
                if opWritesReg op b then none
                else some { leadPc := pc, base := b, minOff := off, maxEnd := off + (width : Int),
                            writable := isWrite, leadBody := fop, sites := #[] }
              windowedRceSpanLoop ops0 isLeader maxSpan rem (pc + 1) nextGrp out1
            | none =>
              windowedRceSpanLoop ops0 isLeader maxSpan rem (pc + 1) none out1

/-- **Strictly `O(N)` Single-Pass Parameterized Windowed RCE (`windowedRceWithSpan`).** -/
def windowedRceWithSpan (maxSpan : Nat) (prog : IrProg) : IrProg :=
  { prog with ops := windowedRceSpanLoop prog.ops prog.isLeader maxSpan prog.ops.size 0 none prog.ops }

private theorem extractMemAccess_spec' {op : IrOp} {base : Reg} {off : Int}
    {width : Nat} {wr : Bool} {fop : FastMemOp}
    (h : extractMemAccess op = some (base, off, width, wr, fop)) :
    op = .sbpf (fastMemOpToSbpf fop) := by
  cases op with
  | sbpf insn =>
    cases insn <;> simp [extractMemAccess] at h
    all_goals obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  | _ => simp [extractMemAccess] at h

private theorem rceSlotRel_fastMemOp' (fop : FastMemOp) :
    RceSlotRel (some (fastMemOpToIrOp fop)) (some (.sbpf (fastMemOpToSbpf fop))) := by
  cases fop <;> constructor

private theorem rceSlotRel_checkedWindow' (base : Reg) (minOff : Int) (span : Nat) (wr : Bool)
    (fop : FastMemOp) :
    RceSlotRel (some (.checkedWindow base minOff span wr fop)) (some (.sbpf (fastMemOpToSbpf fop))) := by
  cases fop <;> constructor

/-- Validity invariant on an `OpenWindowGroup` relative to immutable input `ops0`. -/
private def GroupValid (ops0 : Array (Option IrOp)) (g : OpenWindowGroup) : Prop :=
  g.leadPc < ops0.size ∧
  ops0[g.leadPc]! = some (.sbpf (fastMemOpToSbpf g.leadBody)) ∧
  ∀ i : Nat, i < g.sites.size →
    g.sites[i]!.1 < ops0.size ∧
    ops0[g.sites[i]!.1]! = some (.sbpf (fastMemOpToSbpf g.sites[i]!.2))

private theorem applyFollowSitesArrAux_spec (ops0 : Array (Option IrOp))
    (sites : Array (Nat × FastMemOp))
    (hsites : ∀ i : Nat, i < sites.size →
      sites[i]!.1 < ops0.size ∧ ops0[sites[i]!.1]! = some (.sbpf (fastMemOpToSbpf sites[i]!.2))) :
    ∀ (k : Nat) (ops : Array (Option IrOp)),
      k ≤ sites.size →
      ops.size = ops0.size →
      (∀ i : Nat, RceSlotRel ops[i]! ops0[i]!) →
      (applyFollowSitesArrAux sites k ops).size = ops0.size ∧
      (∀ i : Nat, RceSlotRel (applyFollowSitesArrAux sites k ops)[i]! ops0[i]!)
  | 0, ops, _, hsz, hrel => ⟨hsz, hrel⟩
  | k + 1, ops, hle, hsz, hrel => by
    simp only [applyFollowSitesArrAux]
    have hk := hsites k (by omega)
    apply applyFollowSitesArrAux_spec ops0 sites hsites k _ (by omega)
      (by simp [hsz])
    intro i
    by_cases heq : i = sites[k]!.1
    · subst heq
      rw [getElem_bang_set_bang_self ops sites[k]!.1 _ (by omega), hk.2]
      exact rceSlotRel_fastMemOp' sites[k]!.2
    · rw [getElem_bang_set_bang_ne ops sites[k]!.1 i _ heq]
      exact hrel i

private theorem flushWindowGroup_spec (ops0 out : Array (Option IrOp)) (grp : Option OpenWindowGroup)
    (hsz : out.size = ops0.size)
    (hrel : ∀ i : Nat, RceSlotRel out[i]! ops0[i]!)
    (hgrp : ∀ g, grp = some g → GroupValid ops0 g) :
    (flushWindowGroup out grp).size = ops0.size ∧
    (∀ i : Nat, RceSlotRel (flushWindowGroup out grp)[i]! ops0[i]!) := by
  cases grp with
  | none => exact ⟨hsz, hrel⟩
  | some g =>
    obtain ⟨hleadLt, hleadOp, hsites⟩ := hgrp g rfl
    simp only [flushWindowGroup]
    split
    · exact ⟨hsz, hrel⟩
    · let ops1 := out.set! g.leadPc
        (some (.checkedWindow g.base g.minOff (g.maxEnd - g.minOff).toNat g.writable g.leadBody))
      have h1_sz : ops1.size = ops0.size := by simp [ops1, hsz]
      have h1_rel : ∀ i : Nat, RceSlotRel ops1[i]! ops0[i]! := by
        intro i
        by_cases heq : i = g.leadPc
        · subst heq
          rw [getElem_bang_set_bang_self out g.leadPc _ (by omega), hleadOp]
          exact rceSlotRel_checkedWindow' g.base g.minOff (g.maxEnd - g.minOff).toNat g.writable g.leadBody
        · rw [getElem_bang_set_bang_ne out g.leadPc i _ heq]
          exact hrel i
      exact applyFollowSitesArrAux_spec ops0 g.sites hsites g.sites.size ops1 (Nat.le_refl _) h1_sz h1_rel

private theorem windowedRceSpanLoop_spec (ops0 : Array (Option IrOp)) (isLeader : Array Bool)
    (maxSpan : Nat) :
    ∀ (rem pc : Nat) (grp : Option OpenWindowGroup) (out : Array (Option IrOp)),
      out.size = ops0.size →
      (∀ i : Nat, RceSlotRel out[i]! ops0[i]!) →
      (∀ g, grp = some g → GroupValid ops0 g) →
      (windowedRceSpanLoop ops0 isLeader maxSpan rem pc grp out).size = ops0.size ∧
      (∀ i : Nat, RceSlotRel (windowedRceSpanLoop ops0 isLeader maxSpan rem pc grp out)[i]! ops0[i]!)
  | 0, _, grp, out, hsz, hrel, hgrp => flushWindowGroup_spec ops0 out grp hsz hrel hgrp
  | rem + 1, pc, grp, out, hsz, hrel, hgrp => by
    unfold windowedRceSpanLoop
    split
    · exact flushWindowGroup_spec ops0 out grp hsz hrel hgrp
    · rename_i hge
      have hpcLt : pc < ops0.size := by omega
      have hfl1 : (if isLeader[pc]! then (none, flushWindowGroup out grp) else (grp, out)).2.size = ops0.size ∧
          (∀ i : Nat, RceSlotRel (if isLeader[pc]! then (none, flushWindowGroup out grp) else (grp, out)).2[i]! ops0[i]!) ∧
          (∀ g, (if isLeader[pc]! then (none, flushWindowGroup out grp) else (grp, out)).1 = some g → GroupValid ops0 g) := by
        split
        · obtain ⟨hs, hr⟩ := flushWindowGroup_spec ops0 out grp hsz hrel hgrp
          exact ⟨hs, hr, fun _ h => nomatch h⟩
        · exact ⟨hsz, hrel, hgrp⟩
      generalize hpair : (if isLeader[pc]! then (none, flushWindowGroup out grp) else (grp, out)) = p1 at hfl1 ⊢
      rcases p1 with ⟨grp1, out1⟩
      obtain ⟨hsz1, hrel1, hgrp1⟩ := hfl1
      dsimp only
      cases hop : ops0[pc]! with
      | none =>
        obtain ⟨hs, hr⟩ := flushWindowGroup_spec ops0 out1 grp1 hsz1 hrel1 hgrp1
        exact windowedRceSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) none _ hs hr (fun _ h => nomatch h)
      | some op =>
        dsimp only
        split
        · obtain ⟨hs, hr⟩ := flushWindowGroup_spec ops0 out1 grp1 hsz1 hrel1 hgrp1
          exact windowedRceSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) none _ hs hr (fun _ h => nomatch h)
        · cases grp1 with
          | none =>
            cases hex : extractMemAccess op with
            | none =>
              exact windowedRceSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) none out1 hsz1 hrel1 (fun _ h => nomatch h)
            | some tup =>
              rcases tup with ⟨b, off, width, isWrite, fop⟩
              have hopEq : op = .sbpf (fastMemOpToSbpf fop) := extractMemAccess_spec' hex
              apply windowedRceSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) _ out1 hsz1 hrel1
              intro g hg
              split at hg
              · cases hg
              · injection hg with hg; subst hg
                exact ⟨hpcLt, by rw [hop, hopEq], fun i hi => by simp at hi⟩
          | some g =>
            have hgv : GroupValid ops0 g := hgrp1 g rfl
            cases hex : extractMemAccess op with
            | none =>
              dsimp only
              split
              · obtain ⟨hs, hr⟩ := flushWindowGroup_spec ops0 out1 (some g) hsz1 hrel1 (fun _ h => by injection h with h; subst h; exact hgv)
                exact windowedRceSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) none _ hs hr (fun _ h => nomatch h)
              · exact windowedRceSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) (some g) out1 hsz1 hrel1
                  (fun _ h => by injection h with h; subst h; exact hgv)
            | some tup =>
              rcases tup with ⟨b, off, width, isWrite, fop⟩
              have hopEq : op = .sbpf (fastMemOpToSbpf fop) := extractMemAccess_spec' hex
              dsimp only
              split
              · split
                · have hgv' : GroupValid ops0
                      { g with
                        minOff := min off g.minOff,
                        maxEnd := max (off + ↑width) g.maxEnd,
                        writable := g.writable || isWrite,
                        sites := g.sites.push (pc, fop) } := by
                    refine ⟨hgv.1, hgv.2.1, fun i hi => ?_⟩
                    simp only [Array.size_push] at hi
                    by_cases hlt : i < g.sites.size
                    · rw [getElem!_push_lt g.sites (pc, fop) hlt]
                      exact hgv.2.2 i hlt
                    · have heqi : i = g.sites.size := by omega
                      subst heqi
                      rw [getElem!_push_self]
                      exact ⟨hpcLt, by rw [hop, hopEq]⟩
                  split
                  · obtain ⟨hs, hr⟩ := flushWindowGroup_spec ops0 out1 (some _) hsz1 hrel1
                      (fun _ h => by injection h with h; subst h; exact hgv')
                    exact windowedRceSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) none _ hs hr (fun _ h => nomatch h)
                  · exact windowedRceSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) (some _) out1 hsz1 hrel1
                      (fun _ h => by injection h with h; subst h; exact hgv')
                · obtain ⟨hs, hr⟩ := flushWindowGroup_spec ops0 out1 (some g) hsz1 hrel1
                    (fun _ h => by injection h with h; subst h; exact hgv)
                  apply windowedRceSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) _ _ hs hr
                  intro g' hg'
                  split at hg'
                  · cases hg'
                  · injection hg' with hg'; subst hg'
                    exact ⟨hpcLt, by rw [hop, hopEq], fun i hi => by simp at hi⟩
              · split
                · obtain ⟨hs, hr⟩ := flushWindowGroup_spec ops0 out1 (some g) hsz1 hrel1
                    (fun _ h => by injection h with h; subst h; exact hgv)
                  apply windowedRceSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) _ _ hs hr
                  intro g' hg'
                  split at hg'
                  · cases hg'
                  · injection hg' with hg'; subst hg'
                    exact ⟨hpcLt, by rw [hop, hopEq], fun i hi => by simp at hi⟩
                · exact windowedRceSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) (some g) out1 hsz1 hrel1
                    (fun _ h => by injection h with h; subst h; exact hgv)

/-- Single-step bisimulation for `windowedRceWithSpan maxSpan` (for ALL `maxSpan : Nat`!). -/
theorem windowedRceWithSpan_sameVmStep (maxSpan : Nat) (prog : IrProg) (sys : SyscallHandler) :
    SameVmStep (windowedRceWithSpan maxSpan prog) prog sys := by
  obtain ⟨_, hrel⟩ := windowedRceSpanLoop_spec prog.ops prog.isLeader maxSpan
    prog.ops.size 0 none prog.ops rfl (fun _ => .refl _) (fun _ h => nomatch h)
  have hnone : ∀ pc : Nat, (windowedRceWithSpan maxSpan prog).ops[pc]!.isNone = prog.ops[pc]!.isNone :=
    fun pc => (hrel pc).isNone_eq
  intro st1 st2 hv1 hv2 hvm
  have hr : RceSlotRel (windowedRceWithSpan maxSpan prog).ops[st1.vm.pc]! prog.ops[st1.vm.pc]! := hrel st1.vm.pc
  generalize h1 : (windowedRceWithSpan maxSpan prog).ops[st1.vm.pc]! = o1 at hr
  generalize h2 : prog.ops[st1.vm.pc]! = o2 at hr
  cases hr with
  | refl _ =>
    exact stepIr_same_op_eq (prog1 := windowedRceWithSpan maxSpan prog) (prog2 := prog) sys rfl rfl hnone hv1 hv2 hvm
      (by rw [← hvm, h1, h2])
  | checkedLoad base' minOff span wr w dst base off
  | checkedStoreReg base' minOff span wr w base src off
  | checkedStoreImm base' minOff span wr w base off imm =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog.numSlots
      · simp [windowedRceWithSpan, hcu, hpc]
      · simp only [windowedRceWithSpan] at h1
        simp only [windowedRceWithSpan, hcu, hpc, ↓reduceIte, h1, h2]
        have hvw : ∀ lw, checkWindow vm1.mem base' (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg base') minOff span wr = some lw →
            WinValid { vm1 with cu := vm1.cu - 1 } lw :=
          fun lw hlw => checkWindow_valid { vm1 with cu := vm1.cu - 1 } base' minOff span wr hlw
        trjitt_ir_sim
  | fastLoad w dst base off | fastStoreReg w base src off | fastStoreImm w base off imm =>
    cases st1 with | mk vm1 win1 swin1 =>
    cases st2 with | mk vm2 win2 swin2 =>
    simp only at hvm h1 h2; subst hvm
    unfold stepIr
    by_cases hcu : vm1.cu ≤ 0
    · simp [hcu]
    · by_cases hpc : vm1.pc ≥ prog.numSlots
      · simp [windowedRceWithSpan, hcu, hpc]
      · simp only [windowedRceWithSpan] at h1
        simp only [windowedRceWithSpan, hcu, hpc, ↓reduceIte, h1, h2]
        have hv1' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win1, stackWin := swin1 } :=
          irStateValid_with_cu_pc hv1 (vm1.cu - 1) vm1.pc
        trjitt_ir_sim

/-- **Universal Soundness of `O(N)` Parameterized `windowedRceWithSpan` (`∀ maxSpan prog sys fuel st`).** -/
theorem windowedRceWithSpan_sound (maxSpan : Nat) (prog : IrProg) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) :
    runIrFuel (windowedRceWithSpan maxSpan prog) sys fuel st = runIrFuel prog sys fuel st :=
  runIrFuel_eq_of_sameVmStep (windowedRceWithSpan_sameVmStep maxSpan prog sys) fuel st

/-! ### 2.2 Single-Pass `O(N)` Parameterized `dynamicFrameWithSpan (maxSpan : Nat)` -/

/-- Open dynamic `r10` stack-frame group tracked in `O(1)` per slot during the single forward sweep. -/
structure OpenStackGroup where
  bumpPc   : Nat
  delta    : Int32
  hasAcc   : Bool
  minOff   : Int
  maxEnd   : Int
  writable : Bool
  sites    : Array (Nat × StackAccessOp)
  deriving Repr, Inhabited

/-- Apply follow-up `fastStack*` rewrites from an `Array` in `O(sites.size)` time. -/
def applyStackSitesArrAux (sites : Array (Nat × StackAccessOp)) :
    Nat → Array (Option IrOp) → Array (Option IrOp)
  | 0, ops => ops
  | k + 1, ops =>
    let (pc, sop) := sites[k]!
    applyStackSitesArrAux sites k (ops.set! pc (some (stackAccessToIrOp sop)))

/-- Flush a completed `OpenStackGroup` into `ops` when at least one `[r10 + off]` access coalesced. -/
def flushStackGroup (ops : Array (Option IrOp)) (grp : Option OpenStackGroup) :
    Array (Option IrOp) :=
  match grp with
  | none => ops
  | some g =>
    if !g.hasAcc then ops
    else
      let span := (g.maxEnd - g.minOff).toNat
      let ops1 := ops.set! g.bumpPc (some (.frameBump g.delta g.minOff span g.writable))
      applyStackSitesArrAux g.sites g.sites.size ops1

/-- Single-pass `O(N)` linear sweep for dynamic `r10` stack-frame hoisting with custom `maxSpan`. -/
def dynamicFrameSpanLoop (ops0 : Array (Option IrOp)) (isLeader : Array Bool) (maxSpan : Nat) :
    Nat → Nat → Option OpenStackGroup → Array (Option IrOp) → Array (Option IrOp)
  | 0, _, grp, out => flushStackGroup out grp
  | rem + 1, pc, grp, out =>
    if pc ≥ ops0.size then
      flushStackGroup out grp
    else
      let (grp1, out1) :=
        if isLeader[pc]! then (none, flushStackGroup out grp)
        else (grp, out)
      match ops0[pc]! with
      | none =>
        dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushStackGroup out1 grp1)
      | some op =>
        match op with
        | .sbpf (.alu64Imm .add dst delta) =>
          if dst == 10 then
            let out2 := flushStackGroup out1 grp1
            let nextGrp : OpenStackGroup := {
              bumpPc := pc, delta := delta, hasAcc := false,
              minOff := 0, maxEnd := 0, writable := false, sites := #[]
            }
            dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) (some nextGrp) out2
          else
            dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) grp1 out1
        | _ =>
          match grp1 with
          | none =>
            dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none out1
          | some g =>
            if opStopsStackRun op then
              dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushStackGroup out1 (some g))
            else
              match extractStackAccess op with
              | some (off, width, isWrite, sop) =>
                let accEnd := off + (width : Int)
                let newMin := cond g.hasAcc (min off g.minOff) off
                let newMax := cond g.hasAcc (max accEnd g.maxEnd) accEnd
                if newMax - newMin ≤ (maxSpan : Int) then
                  let g' : OpenStackGroup := {
                    g with
                    hasAcc   := true
                    minOff   := newMin
                    maxEnd   := newMax
                    writable := g.writable || isWrite
                    sites    := g.sites.push (pc, sop)
                  }
                  dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) (some g') out1
                else
                  dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushStackGroup out1 (some g))
              | none =>
                match op with
                | .sbpf (.lddw _ _) =>
                  dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushStackGroup out1 (some g))
                | _ =>
                  dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) (some g) out1

/-- **Strictly `O(N)` Single-Pass Parameterized Dynamic Frame Hoisting (`dynamicFrameWithSpan`).** -/
def dynamicFrameWithSpan (maxSpan : Nat) (prog : IrProg) : IrProg :=
  if prog.version.manualStackFrameBump then
    { prog with ops := dynamicFrameSpanLoop prog.ops prog.isLeader maxSpan prog.ops.size 0 none prog.ops }
  else
    prog

private theorem extractStackAccess_spec' {op : IrOp} {off : Int} {width : Nat}
    {wr : Bool} {sop : StackAccessOp}
    (h : extractStackAccess op = some (off, width, wr, sop)) :
    IsR10MemOp op sop := by
  cases op with
  | sbpf insn =>
    cases insn <;> simp [extractStackAccess] at h
    all_goals obtain ⟨h10, _, _, _, rfl⟩ := h; subst h10; constructor
  | checkedWindow b m s w body =>
    cases body <;> simp [extractStackAccess] at h
    all_goals obtain ⟨h10, _, _, _, rfl⟩ := h; subst h10; constructor
  | fastMemLoad w dst base off =>
    simp [extractStackAccess] at h; obtain ⟨h10, _, _, _, rfl⟩ := h; subst h10; constructor
  | fastMemStoreReg w base src off =>
    simp [extractStackAccess] at h; obtain ⟨h10, _, _, _, rfl⟩ := h; subst h10; constructor
  | fastMemStoreImm w base off imm =>
    simp [extractStackAccess] at h; obtain ⟨h10, _, _, _, rfl⟩ := h; subst h10; constructor
  | _ => simp [extractStackAccess] at h

private def StackGroupValid (ops0 : Array (Option IrOp)) (g : OpenStackGroup) : Prop :=
  g.bumpPc < ops0.size ∧
  ops0[g.bumpPc]! = some (.sbpf (.alu64Imm .add 10 g.delta)) ∧
  ∀ i : Nat, i < g.sites.size →
    g.sites[i]!.1 < ops0.size ∧
    ∃ origOp, ops0[g.sites[i]!.1]! = some origOp ∧ IsR10MemOp origOp g.sites[i]!.2

private theorem applyStackSitesArrAux_spec (ops0 : Array (Option IrOp))
    (sites : Array (Nat × StackAccessOp))
    (hsites : ∀ i : Nat, i < sites.size →
      sites[i]!.1 < ops0.size ∧
      ∃ origOp, ops0[sites[i]!.1]! = some origOp ∧ IsR10MemOp origOp sites[i]!.2) :
    ∀ (k : Nat) (ops : Array (Option IrOp)),
      k ≤ sites.size →
      ops.size = ops0.size →
      (∀ i : Nat, DynFrameSlotRel ops[i]! ops0[i]!) →
      (applyStackSitesArrAux sites k ops).size = ops0.size ∧
      (∀ i : Nat, DynFrameSlotRel (applyStackSitesArrAux sites k ops)[i]! ops0[i]!)
  | 0, ops, _, hsz, hrel => ⟨hsz, hrel⟩
  | k + 1, ops, hle, hsz, hrel => by
    simp only [applyStackSitesArrAux]
    obtain ⟨hpcLt, origOp, horig, his⟩ := hsites k (by omega)
    apply applyStackSitesArrAux_spec ops0 sites hsites k _ (by omega)
      (by simp [hsz])
    intro i
    by_cases heq : i = sites[k]!.1
    · subst heq
      rw [getElem_bang_set_bang_self ops sites[k]!.1 _ (by omega), horig]
      exact .stackOp his
    · rw [getElem_bang_set_bang_ne ops sites[k]!.1 i _ heq]
      exact hrel i

private theorem flushStackGroup_spec (ops0 out : Array (Option IrOp)) (grp : Option OpenStackGroup)
    (hsz : out.size = ops0.size)
    (hrel : ∀ i : Nat, DynFrameSlotRel out[i]! ops0[i]!)
    (hgrp : ∀ g, grp = some g → StackGroupValid ops0 g) :
    (flushStackGroup out grp).size = ops0.size ∧
    (∀ i : Nat, DynFrameSlotRel (flushStackGroup out grp)[i]! ops0[i]!) := by
  cases grp with
  | none => exact ⟨hsz, hrel⟩
  | some g =>
    obtain ⟨hbumpLt, hbumpOp, hsites⟩ := hgrp g rfl
    simp only [flushStackGroup]
    split
    · exact ⟨hsz, hrel⟩
    · let ops1 := out.set! g.bumpPc
        (some (.frameBump g.delta g.minOff (g.maxEnd - g.minOff).toNat g.writable))
      have h1_sz : ops1.size = ops0.size := by simp [ops1, hsz]
      have h1_rel : ∀ i : Nat, DynFrameSlotRel ops1[i]! ops0[i]! := by
        intro i
        by_cases heq : i = g.bumpPc
        · subst heq
          rw [getElem_bang_set_bang_self out g.bumpPc _ (by omega), hbumpOp]
          exact .bump g.delta g.minOff (g.maxEnd - g.minOff).toNat g.writable
        · rw [getElem_bang_set_bang_ne out g.bumpPc i _ heq]
          exact hrel i
      exact applyStackSitesArrAux_spec ops0 g.sites hsites g.sites.size ops1 (Nat.le_refl _) h1_sz h1_rel

private theorem dynamicFrameSpanLoop_spec (ops0 : Array (Option IrOp)) (isLeader : Array Bool)
    (maxSpan : Nat) :
    ∀ (rem pc : Nat) (grp : Option OpenStackGroup) (out : Array (Option IrOp)),
      out.size = ops0.size →
      (∀ i : Nat, DynFrameSlotRel out[i]! ops0[i]!) →
      (∀ g, grp = some g → StackGroupValid ops0 g) →
      (dynamicFrameSpanLoop ops0 isLeader maxSpan rem pc grp out).size = ops0.size ∧
      (∀ i : Nat, DynFrameSlotRel (dynamicFrameSpanLoop ops0 isLeader maxSpan rem pc grp out)[i]! ops0[i]!)
  | 0, _, grp, out, hsz, hrel, hgrp => flushStackGroup_spec ops0 out grp hsz hrel hgrp
  | rem + 1, pc, grp, out, hsz, hrel, hgrp => by
    unfold dynamicFrameSpanLoop
    split
    · exact flushStackGroup_spec ops0 out grp hsz hrel hgrp
    · rename_i hge
      have hpcLt : pc < ops0.size := by omega
      have hfl1 : (if isLeader[pc]! then (none, flushStackGroup out grp) else (grp, out)).2.size = ops0.size ∧
          (∀ i : Nat, DynFrameSlotRel (if isLeader[pc]! then (none, flushStackGroup out grp) else (grp, out)).2[i]! ops0[i]!) ∧
          (∀ g, (if isLeader[pc]! then (none, flushStackGroup out grp) else (grp, out)).1 = some g → StackGroupValid ops0 g) := by
        split
        · obtain ⟨hs, hr⟩ := flushStackGroup_spec ops0 out grp hsz hrel hgrp
          exact ⟨hs, hr, fun _ h => nomatch h⟩
        · exact ⟨hsz, hrel, hgrp⟩
      generalize hpair : (if isLeader[pc]! then (none, flushStackGroup out grp) else (grp, out)) = p1 at hfl1 ⊢
      rcases p1 with ⟨grp1, out1⟩
      obtain ⟨hsz1, hrel1, hgrp1⟩ := hfl1
      dsimp only
      have hnonBump : ∀ (op : IrOp), ops0[pc]! = some op →
          (match grp1 with
           | none => dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none out1
           | some g =>
             if opStopsStackRun op then
               dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushStackGroup out1 (some g))
             else
               match extractStackAccess op with
               | some (off, width, isWrite, sop) =>
                 let accEnd := off + (width : Int)
                 let newMin := cond g.hasAcc (min off g.minOff) off
                 let newMax := cond g.hasAcc (max accEnd g.maxEnd) accEnd
                 if newMax - newMin ≤ (maxSpan : Int) then
                   let g' : OpenStackGroup := {
                     g with
                     hasAcc := true, minOff := newMin, maxEnd := newMax,
                     writable := g.writable || isWrite, sites := g.sites.push (pc, sop)
                   }
                   dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) (some g') out1
                 else
                   dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushStackGroup out1 (some g))
               | none =>
                 match op with
                 | .sbpf (.lddw _ _) =>
                   dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushStackGroup out1 (some g))
                 | _ =>
                   dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) (some g) out1).size = ops0.size ∧
          (∀ i : Nat, DynFrameSlotRel
            (match grp1 with
             | none => dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none out1
             | some g =>
               if opStopsStackRun op then
                 dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushStackGroup out1 (some g))
               else
                 match extractStackAccess op with
                 | some (off, width, isWrite, sop) =>
                   let accEnd := off + (width : Int)
                   let newMin := cond g.hasAcc (min off g.minOff) off
                   let newMax := cond g.hasAcc (max accEnd g.maxEnd) accEnd
                   if newMax - newMin ≤ (maxSpan : Int) then
                     let g' : OpenStackGroup := {
                       g with
                       hasAcc := true, minOff := newMin, maxEnd := newMax,
                       writable := g.writable || isWrite, sites := g.sites.push (pc, sop)
                     }
                     dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) (some g') out1
                   else
                     dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushStackGroup out1 (some g))
                 | none =>
                   match op with
                   | .sbpf (.lddw _ _) =>
                     dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) none (flushStackGroup out1 (some g))
                   | _ =>
                     dynamicFrameSpanLoop ops0 isLeader maxSpan rem (pc + 1) (some g) out1)[i]! ops0[i]!) := by
        intro op hop
        cases grp1 with
        | none =>
          exact dynamicFrameSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) none out1 hsz1 hrel1 (fun _ h => nomatch h)
        | some g =>
          have hgv := hgrp1 g rfl
          by_cases hstop : opStopsStackRun op = true
          · simp only [hstop, ↓reduceIte]
            obtain ⟨hs, hr⟩ := flushStackGroup_spec ops0 out1 (some g) hsz1 hrel1
              (fun _ h => by injection h with h; subst h; exact hgv)
            exact dynamicFrameSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) none _ hs hr (fun _ h => nomatch h)
          · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
            cases hex : extractStackAccess op with
            | none =>
              dsimp only
              cases op with
              | sbpf insn =>
                cases insn with
                | lddw _ _ =>
                  obtain ⟨hs, hr⟩ := flushStackGroup_spec ops0 out1 (some g) hsz1 hrel1
                    (fun _ h => by injection h with h; subst h; exact hgv)
                  exact dynamicFrameSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) none _ hs hr (fun _ h => nomatch h)
                | _ =>
                  exact dynamicFrameSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) (some g) out1 hsz1 hrel1
                    (fun _ h => by injection h with h; subst h; exact hgv)
              | _ =>
                exact dynamicFrameSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) (some g) out1 hsz1 hrel1
                  (fun _ h => by injection h with h; subst h; exact hgv)
            | some tup =>
              rcases tup with ⟨off, width, isWrite, sop⟩
              have his := extractStackAccess_spec' hex
              dsimp only
              by_cases hsp : (cond g.hasAcc (max (off + ↑width) g.maxEnd) (off + ↑width)) -
                  (cond g.hasAcc (min off g.minOff) off) ≤ (maxSpan : Int)
              · simp only [hsp, ↓reduceIte]
                have hgv' : StackGroupValid ops0
                    { g with
                      hasAcc := true,
                      minOff := cond g.hasAcc (min off g.minOff) off,
                      maxEnd := cond g.hasAcc (max (off + ↑width) g.maxEnd) (off + ↑width),
                      writable := g.writable || isWrite,
                      sites := g.sites.push (pc, sop) } := by
                  refine ⟨hgv.1, hgv.2.1, fun i hi => ?_⟩
                  simp only [Array.size_push] at hi
                  by_cases hlt : i < g.sites.size
                  · rw [getElem!_push_lt g.sites (pc, sop) hlt]
                    exact hgv.2.2 i hlt
                  · have heqi : i = g.sites.size := by omega
                    subst heqi
                    rw [getElem!_push_self]
                    exact ⟨hpcLt, op, hop, his⟩
                exact dynamicFrameSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) (some _) out1 hsz1 hrel1
                  (fun _ h => by injection h with h; subst h; exact hgv')
              · simp only [hsp, ↓reduceIte]
                obtain ⟨hs, hr⟩ := flushStackGroup_spec ops0 out1 (some g) hsz1 hrel1
                  (fun _ h => by injection h with h; subst h; exact hgv)
                exact dynamicFrameSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) none _ hs hr (fun _ h => nomatch h)
      cases hop : ops0[pc]! with
      | none =>
        obtain ⟨hs, hr⟩ := flushStackGroup_spec ops0 out1 grp1 hsz1 hrel1 hgrp1
        exact dynamicFrameSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) none _ hs hr (fun _ h => nomatch h)
      | some op =>
        cases op with
        | sbpf insn =>
          cases insn with
          | alu64Imm aop dst delta =>
            cases aop with
            | add =>
              dsimp only
              split
              · rename_i h10
                have hdst10 : dst = 10 := beq_iff_eq.mp h10
                subst hdst10
                obtain ⟨hs, hr⟩ := flushStackGroup_spec ops0 out1 grp1 hsz1 hrel1 hgrp1
                apply dynamicFrameSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) (some _) _ hs hr
                intro g hg
                injection hg with hg; subst hg
                exact ⟨hpcLt, hop, fun i hi => by simp at hi⟩
              · exact dynamicFrameSpanLoop_spec ops0 isLeader maxSpan rem (pc + 1) grp1 out1 hsz1 hrel1 hgrp1
            | _ => exact hnonBump _ hop
          | _ => exact hnonBump _ hop
        | _ => exact hnonBump _ hop

/-- Single-step bisimulation for `dynamicFrameWithSpan maxSpan` (for ALL `maxSpan : Nat`!). -/
theorem dynamicFrameWithSpan_sameVmStep (maxSpan : Nat) (prog : IrProg) (sys : SyscallHandler) :
    SameVmStep (dynamicFrameWithSpan maxSpan prog) prog sys := by
  unfold dynamicFrameWithSpan
  split
  · obtain ⟨_, hrel⟩ := dynamicFrameSpanLoop_spec prog.ops prog.isLeader maxSpan
      prog.ops.size 0 none prog.ops rfl (fun _ => .refl _) (fun _ h => nomatch h)
    let prog' : IrProg := { prog with ops := dynamicFrameSpanLoop prog.ops prog.isLeader maxSpan prog.ops.size 0 none prog.ops }
    have hnone : ∀ pc : Nat, prog'.ops[pc]!.isNone = prog.ops[pc]!.isNone :=
      fun pc => (hrel pc).isNone_eq
    intro st1 st2 hv1 hv2 hvm
    have hr : DynFrameSlotRel prog'.ops[st1.vm.pc]! prog.ops[st1.vm.pc]! := hrel st1.vm.pc
    generalize h1 : prog'.ops[st1.vm.pc]! = o1 at hr
    generalize h2 : prog.ops[st1.vm.pc]! = o2 at hr
    cases hr with
    | refl _ =>
      exact stepIr_same_op_eq (prog1 := prog') (prog2 := prog) sys rfl rfl hnone hv1 hv2 hvm (by rw [← hvm, h1, h2])
    | bump delta minOff span wr =>
      cases st1 with | mk vm1 win1 swin1 =>
      cases st2 with | mk vm2 win2 swin2 =>
      simp only at hvm h1 h2; subst hvm
      unfold stepIr
      by_cases hcu : vm1.cu ≤ 0
      · simp [hcu]
      · by_cases hpc : vm1.pc ≥ prog.numSlots
        · simp [hcu, hpc]
        · simp only [prog'] at h1
          simp only [hcu, hpc, ↓reduceIte, h1, h2, stepSbpfIr, evalAlu64, IrState.setReg, Insn.slots]
    | stackOp his =>
      cases st1 with | mk vm1 win1 swin1 =>
      cases st2 with | mk vm2 win2 swin2 =>
      simp only at hvm h1 h2; subst hvm
      unfold stepIr
      by_cases hcu : vm1.cu ≤ 0
      · simp [hcu]
      · by_cases hpc : vm1.pc ≥ prog.numSlots
        · simp [hcu, hpc]
        · simp only [prog'] at h1
          simp only [hcu, hpc, ↓reduceIte, h1, h2]
          have hv1' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win1, stackWin := swin1 } :=
            irStateValid_with_cu_pc hv1 (vm1.cu - 1) vm1.pc
          have hv2' : IrStateValid { vm := { vm1 with cu := vm1.cu - 1 }, win := win2, stackWin := swin2 } :=
            irStateValid_with_cu_pc hv2 (vm1.cu - 1) vm1.pc
          cases his with
          | sbpfLoad _ _ _ | sbpfStoreReg _ _ _ | sbpfStoreImm _ _ _
          | fastLoad _ _ _ | fastStoreReg _ _ _ | fastStoreImm _ _ _ =>
            simp only [stackAccessToIrOp]; trjitt_ir_sim
          | checkedLoad b m s wr _ _ _ | checkedStoreReg b m s wr _ _ _ | checkedStoreImm b m s wr _ _ _ =>
            have hvw : ∀ lw, checkWindow vm1.mem b (({ vm1 with cu := vm1.cu - 1 } : VmState).getReg b) m s wr = some lw →
                WinValid { vm1 with cu := vm1.cu - 1 } lw :=
              fun lw hlw => checkWindow_valid { vm1 with cu := vm1.cu - 1 } b m s wr hlw
            simp only [stackAccessToIrOp]; trjitt_ir_sim
  · intro st1 st2 hv1 hv2 hvm
    exact stepIr_same_op_eq sys rfl rfl (fun _ => rfl) hv1 hv2 hvm (by rw [hvm])

/-- **Universal Soundness of `O(N)` Parameterized `dynamicFrameWithSpan` (`∀ maxSpan prog sys fuel st`).** -/
theorem dynamicFrameWithSpan_sound (maxSpan : Nat) (prog : IrProg) (sys : SyscallHandler)
    (fuel : Nat) (st : VmState) :
    runIrFuel (dynamicFrameWithSpan maxSpan prog) sys fuel st = runIrFuel prog sys fuel st :=
  runIrFuel_eq_of_sameVmStep (dynamicFrameWithSpan_sameVmStep maxSpan prog sys) fuel st

end LinearParameterizedPasses

/-! ## Section 3: Hallucination-Proof Learned Pass-Schedule Policy Algebra -/

section LearnedPolicyAlgebra

/-- **Verified Pass Morphism (`VerifiedIrPass`):**
    Packages a pure `IrProg → IrProg` compiler pass together with its universal
    Solana consensus soundness proof across ALL programs, syscall handlers, fuel, and states. -/
structure VerifiedIrPass where
  name  : String
  run   : IrProg → IrProg
  sound : ∀ (prog : IrProg) (sys : SyscallHandler), SyscallWf sys →
    ∀ (fuel : Nat) (st : VmState), RegsWf st →
      OutcomeObsEq (runIrFuel (run prog) sys fuel st) (runIrFuel prog sys fuel st)

/-- Identity pass morphism. -/
def VerifiedIrPass.id : VerifiedIrPass where
  name  := "id"
  run   := fun p => p
  sound := fun _ _ _ _ _ _ => OutcomeObsEq.refl _

/-- Sequential composition (`p2 ∘ p1`) of verified pass morphisms. -/
def VerifiedIrPass.comp (p2 p1 : VerifiedIrPass) : VerifiedIrPass where
  name  := s!"{p1.name} >>> {p2.name}"
  run   := fun prog => p2.run (p1.run prog)
  sound := fun prog sys hsys fuel st hwf =>
    (p2.sound (p1.run prog) sys hsys fuel st hwf).trans (p1.sound prog sys hsys fuel st hwf)

/-- Conditional (feature-gated) verified pass morphism. -/
def VerifiedIrPass.cond (pred : IrProg → Bool) (p : VerifiedIrPass) : VerifiedIrPass where
  name  := s!"cond({p.name})"
  run   := fun prog => if pred prog then p.run prog else prog
  sound := fun prog sys hsys fuel st hwf => by
    by_cases hp : pred prog = true
    · simp only [hp, ↓reduceIte]; exact p.sound prog sys hsys fuel st hwf
    · simp only [hp]; exact OutcomeObsEq.refl _

/-- Fixed-count iterated application of a verified pass morphism. -/
def VerifiedIrPass.repeatN : Nat → VerifiedIrPass → VerifiedIrPass
  | 0, _     => VerifiedIrPass.id
  | k + 1, p => VerifiedIrPass.comp (VerifiedIrPass.repeatN k p) p

/-- Sequential fold of an arbitrary list of verified pass morphisms. -/
def VerifiedIrPass.seq : List VerifiedIrPass → VerifiedIrPass
  | []      => VerifiedIrPass.id
  | p :: ps => VerifiedIrPass.comp (VerifiedIrPass.seq ps) p

/-! ### 3.1 Catalog of Verified Pass Morphisms -/

/-- Identity ALU64 & Endian elimination (`IrOp.nop 1`). -/
def elimIdentitiesPass : VerifiedIrPass where
  name  := "elimIdentities"
  run   := elimIdentities
  sound := fun prog sys _ fuel st _ => OutcomeObsEq.of_eq (elimIdentities_exact prog sys fuel st)

/-- Dead-temp compare-and-branch fusion (`IrOp.fusedCmpBranch`). -/
def fuseCmpBranchPass : VerifiedIrPass where
  name  := "fuseCmpBranch"
  run   := fuseCmpBranch
  sound := fun prog _ hsys fuel st hwf => fuseCmpBranch_sound prog hsys fuel st hwf

/-- Full Peephole pass (`elimIdentities >>> fuseCmpBranch`). -/
def peepholePass : VerifiedIrPass where
  name  := "peephole"
  run   := peephole
  sound := fun prog _ hsys fuel st hwf => peephole_sound prog hsys fuel st hwf

/-- Strictly `O(N)` parameterized windowed range-check elimination with span bound `maxSpan`. -/
def windowedRcePass (maxSpan : Nat := 4096) : VerifiedIrPass where
  name  := s!"windowedRce({maxSpan})"
  run   := windowedRceWithSpan maxSpan
  sound := fun prog sys _ fuel st _ => OutcomeObsEq.of_eq (windowedRceWithSpan_sound maxSpan prog sys fuel st)

/-- Strictly `O(N)` parameterized sBPF v1/v2 dynamic `r10` stack-frame hoisting with span bound `maxSpan`. -/
def dynamicFramePass (maxSpan : Nat := 4096) : VerifiedIrPass where
  name  := s!"dynamicFrame({maxSpan})"
  run   := dynamicFrameWithSpan maxSpan
  sound := fun prog sys _ fuel st _ => OutcomeObsEq.of_eq (dynamicFrameWithSpan_sound maxSpan prog sys fuel st)

/-- Standard canonical optimization pipeline (`peephole >>> windowedRce >>> dynamicFrame`). -/
def canonicalPipelinePass : VerifiedIrPass where
  name  := "canonicalPipeline"
  run   := optimizeIr
  sound := fun prog _ hsys fuel st hwf => optimizeIr_sound prog hsys fuel st hwf

/-! ### 3.2 Untrusted ML / Bandit / Heuristic Policy Algebra -/

/-- Action space selectable by an untrusted neural, bandit, evolutionary, or heuristic
    pass-scheduling oracle (including custom span thresholds and repetition counts). -/
inductive PassChoice where
  | id
  | elimIdentities
  | fuseCmpBranch
  | peephole
  | windowedRce (maxSpan : Nat := 4096)
  | dynamicFrame (maxSpan : Nat := 4096)
  | canonicalPipeline
  | repeatPass (count : Nat) (inner : PassChoice)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Interpret any `PassChoice` action into its verified pass morphism. -/
def interpretPassChoice : PassChoice → VerifiedIrPass
  | .id                     => VerifiedIrPass.id
  | .elimIdentities         => elimIdentitiesPass
  | .fuseCmpBranch          => fuseCmpBranchPass
  | .peephole               => peepholePass
  | .windowedRce maxSpan    => windowedRcePass maxSpan
  | .dynamicFrame maxSpan   => dynamicFramePass maxSpan
  | .canonicalPipeline      => canonicalPipelinePass
  | .repeatPass count inner => VerifiedIrPass.repeatN count (interpretPassChoice inner)

/-- Completely untrusted external ML / bandit / heuristic pass-schedule policy oracle. -/
abbrev LearnedPassPolicy := VerifiedProgram → IrProg → List PassChoice

/-- Execute a pass schedule left-to-right on an `IrProg`. -/
def runPassSchedule : List PassChoice → IrProg → IrProg
  | [], prog      => prog
  | c :: cs, prog => runPassSchedule cs ((interpretPassChoice c).run prog)

/-- Compile a `VerifiedProgram` using an arbitrary untrusted `LearnedPassPolicy`. -/
def compileWithPolicy (policy : LearnedPassPolicy) (prog : VerifiedProgram) : IrProg :=
  let ir0 := liftSbpf prog
  runPassSchedule (policy prog ir0) ir0

/-- Universal soundness of executing ANY pass schedule `schedule : List PassChoice`. -/
theorem runPassSchedule_sound (schedule : List PassChoice) (prog : IrProg)
    {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq (runIrFuel (runPassSchedule schedule prog) sys fuel st) (runIrFuel prog sys fuel st) := by
  induction schedule generalizing prog with
  | nil => exact OutcomeObsEq.refl _
  | cons c cs ih =>
    simp only [runPassSchedule]
    have h1 := ih ((interpretPassChoice c).run prog)
    have h2 := (interpretPassChoice c).sound prog sys hsys fuel st hwf
    exact h1.trans h2

/-- **Universal IR Policy Soundness (`runLearnedPolicy_sound`):**
    Applying ANY arbitrary policy `policy : LearnedPassPolicy` to ANY `ir : IrProg`
    preserves exact observable Solana consensus execution semantics (`OutcomeObsEq`). -/
theorem runLearnedPolicy_sound (policy : LearnedPassPolicy) (prog : VerifiedProgram) (ir : IrProg)
    {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq
      (runIrFuel (runPassSchedule (policy prog ir) ir) sys fuel st)
      (runIrFuel ir sys fuel st) :=
  runPassSchedule_sound (policy prog ir) ir hsys fuel st hwf

/-- **Hallucination-Proof Policy Compiler Theorem (`learnedPolicy_hallucination_proof`):**
    For **EVERY** arbitrary function `policy : LearnedPassPolicy` (even an unverified
    neural network, LLM, bandit, evolutionary search, or adversarial random schedule!),
    `compileWithPolicy policy prog` is 100% universally sound against `Sbpf.runFuel prog`
    for ALL `prog`, `sys`, `fuel`, and `st`! -/
theorem learnedPolicy_hallucination_proof (policy : LearnedPassPolicy) (prog : VerifiedProgram)
    {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq
      (runIrFuel (compileWithPolicy policy prog) sys fuel st)
      (Sbpf.runFuel prog sys fuel st) := by
  unfold compileWithPolicy
  have h := runLearnedPolicy_sound policy prog (liftSbpf prog) hsys fuel st hwf
  rw [liftSbpf_exact] at h
  exact h

/-- Closed-loop adaptive RL / MCTS pass policy inspecting the evolving `IrProg` at each round. -/
abbrev AdaptivePassPolicy := Nat → VerifiedProgram → IrProg → Option PassChoice

/-- Execute up to `maxRounds` rounds of a closed-loop adaptive policy. -/
def runAdaptiveLoop (policy : AdaptivePassPolicy) (prog : VerifiedProgram) :
    Nat → Nat → IrProg → IrProg
  | 0, _, ir => ir
  | rem + 1, stepIdx, ir =>
    match policy stepIdx prog ir with
    | none   => ir
    | some c => runAdaptiveLoop policy prog rem (stepIdx + 1) ((interpretPassChoice c).run ir)

/-- Compile a `VerifiedProgram` via an arbitrary untrusted closed-loop `AdaptivePassPolicy`. -/
def compileWithAdaptivePolicy (maxRounds : Nat) (policy : AdaptivePassPolicy)
    (prog : VerifiedProgram) : IrProg :=
  runAdaptiveLoop policy prog maxRounds 0 (liftSbpf prog)

private theorem runAdaptiveLoop_sound (policy : AdaptivePassPolicy) (prog : VerifiedProgram)
    {sys : SyscallHandler} (hsys : SyscallWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    ∀ (rem stepIdx : Nat) (ir : IrProg),
      OutcomeObsEq (runIrFuel (runAdaptiveLoop policy prog rem stepIdx ir) sys fuel st)
                   (runIrFuel ir sys fuel st)
  | 0, _, _ => OutcomeObsEq.refl _
  | rem + 1, stepIdx, ir => by
    simp only [runAdaptiveLoop]
    cases hc : policy stepIdx prog ir with
    | none => exact OutcomeObsEq.refl _
    | some c =>
      have h1 := runAdaptiveLoop_sound policy prog hsys fuel st hwf rem (stepIdx + 1)
        ((interpretPassChoice c).run ir)
      have h2 := (interpretPassChoice c).sound ir sys hsys fuel st hwf
      exact h1.trans h2

/-- **Hallucination-Proof Adaptive RL Policy Theorem (`adaptivePolicy_hallucination_proof`).** -/
theorem adaptivePolicy_hallucination_proof (maxRounds : Nat) (policy : AdaptivePassPolicy)
    (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq
      (runIrFuel (compileWithAdaptivePolicy maxRounds policy prog) sys fuel st)
      (Sbpf.runFuel prog sys fuel st) := by
  unfold compileWithAdaptivePolicy
  have h := runAdaptiveLoop_sound policy prog hsys fuel st hwf maxRounds 0 (liftSbpf prog)
  rw [liftSbpf_exact] at h
  exact h

/-! ### 3.3 `O(N)` Program Telemetry Extractor & Distilled Solana Policy -/

/-- Single-pass `O(N)` static program telemetry extracted for pass-schedule selection. -/
structure ProgramFeatures where
  totalSlots           : Nat := 0
  insnCount            : Nat := 0
  aluCount             : Nat := 0
  memCount             : Nat := 0
  branchCount          : Nat := 0
  backEdgeCount        : Nat := 0
  r10BumpCount         : Nat := 0
  identityCount        : Nat := 0
  manualStackFrameBump : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Single-pass `O(N)` feature extraction over `prog.ops` (`Array` fold, zero quadratic scans). -/
def extractProgramFeatures (prog : IrProg) : ProgramFeatures :=
  let init : ProgramFeatures := {
    totalSlots           := prog.numSlots
    manualStackFrameBump := prog.version.manualStackFrameBump
  }
  let rec go (pc : Nat) (f : ProgramFeatures) : Nat → ProgramFeatures
    | 0 => f
    | rem + 1 =>
      if pc ≥ prog.ops.size then f
      else
        let f' := match prog.ops[pc]! with
          | none => f
          | some op =>
            let f1 := { f with insnCount := f.insnCount + 1 }
            match op with
            | .sbpf insn =>
              let idInc := if isIdentityInsn prog.version insn then 1 else 0
              match insn with
              | .alu64Imm .add 10 _ =>
                { f1 with aluCount := f1.aluCount + 1, r10BumpCount := f1.r10BumpCount + 1,
                          identityCount := f1.identityCount + idInc }
              | .alu64Imm _ _ _ | .alu64Reg _ _ _ | .alu32Imm _ _ _ | .alu32Reg _ _ _
              | .endian _ _ | .lddw _ _ =>
                { f1 with aluCount := f1.aluCount + 1, identityCount := f1.identityCount + idInc }
              | .ldx _ _ _ _ | .stx _ _ _ _ | .stImm _ _ _ _ =>
                { f1 with memCount := f1.memCount + 1 }
              | .ja off | .jcc64Imm _ _ off _ | .jcc64Reg _ _ _ off
              | .jcc32Imm _ _ off _ | .jcc32Reg _ _ _ off =>
                let tgt := jumpTargetPc pc off
                let beInc := if tgt ≤ pc then 1 else 0
                { f1 with branchCount := f1.branchCount + 1, backEdgeCount := f1.backEdgeCount + beInc }
              | _ => f1
            | .checkedWindow _ _ _ _ _ | .fastMemLoad _ _ _ _
            | .fastMemStoreReg _ _ _ _ | .fastMemStoreImm _ _ _ _
            | .fastStackLoad _ _ _ | .fastStackStoreReg _ _ _ | .fastStackStoreImm _ _ _ =>
              { f1 with memCount := f1.memCount + 1 }
            | .frameBump _ _ _ _ =>
              { f1 with aluCount := f1.aluCount + 1, r10BumpCount := f1.r10BumpCount + 1 }
            | .fusedCmpBranch fb _ =>
              let beInc := if (fusedBranchSuccs fb).any (fun s => decide (s ≤ pc)) then 1 else 0
              { f1 with branchCount := f1.branchCount + 1, backEdgeCount := f1.backEdgeCount + beInc }
            | .nop _ => f1
        go (pc + 1) f' rem
  go 0 init prog.ops.size

/-- **Concrete Distilled Solana Pass Policy (`distilledSolanaPolicy`):**
    Inspects `O(N)` program telemetry (loop density, sBPF v1/v2 dynamic stack bumps,
    memory-to-ALU ratio, identity/branch presence) to emit a tailored pass schedule:
    - Always runs `peephole` when identities or branches are present,
    - Selects tight `windowedRce 256` on dense loop kernels vs wide `windowedRce 4096`
      on straight-line / DeFi multi-field account kernels,
    - Enables `dynamicFrame 4096` on sBPF v1/v2 programs containing `r10` stack bumps. -/
def distilledSolanaPolicy : LearnedPassPolicy := fun _prog ir =>
  let f := extractProgramFeatures ir
  let pPeep : List PassChoice :=
    if f.identityCount > 0 || f.branchCount > 0 then [.peephole] else []
  let pRce : List PassChoice :=
    if f.memCount ≥ 2 then
      if f.backEdgeCount > 0 && f.aluCount > f.memCount * 2 then
        [.windowedRce 256]
      else
        [.windowedRce 4096]
    else []
  let pFrame : List PassChoice :=
    if f.manualStackFrameBump && f.r10BumpCount > 0 then [.dynamicFrame 4096] else []
  pPeep ++ pRce ++ pFrame

/-- Direct soundness corollary for `distilledSolanaPolicy`. -/
theorem distilledSolanaPolicy_sound (prog : VerifiedProgram)
    {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq
      (runIrFuel (compileWithPolicy distilledSolanaPolicy prog) sys fuel st)
      (Sbpf.runFuel prog sys fuel st) :=
  learnedPolicy_hallucination_proof distilledSolanaPolicy prog hsys fuel st hwf

end LearnedPolicyAlgebra

/-! ## Section 4: Zero-TCB Untrusted-Oracle Speculative Entry-Envelope & Fast-Clone -/

section SpeculativeEnvelope

/-- **Speculative Entry-Envelope (`TraceEnvelope`):**
    Untrusted-oracle proposed entry preconditions + per-slot inductive certificates
    (`r10Deltas` tracking constant frame offset from `r10_entry` and `maxCuBounds`
    upper-bounding remaining CU to halt from every reachable slot). -/
structure TraceEnvelope where
  entryPc            : Nat
  requiredCu         : Nat
  requiredInputBytes : Nat
  requiredStackBytes : Nat
  writesInput        : Bool
  writesStack        : Bool
  r10Deltas          : Array (Option Int)
  maxCuBounds        : Array Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Completely untrusted speculative envelope oracle (ML model, profiler, or static analyzer). -/
abbrev EnvelopeOracle := IrProg → Option TraceEnvelope

/-! ### 4.1 Flat `O(1)` Per-Instruction Static Predicates for the Zero-TCB Validator -/

/-- Exact step CU & fuel cost of an `IrOp` inside a verified fast clone (`2` for `fusedCmpBranch`, `1` otherwise). -/
@[inline] def opStepCost : IrOp → Nat
  | .fusedCmpBranch _ _ => 2
  | _                   => 1

/-- Whether an `IrOp` is permitted inside a strictly-forward DAG fast clone
    (no calls/syscalls; `.nop` must cost exactly 1 CU to match 1 fuel unit). -/
def opAllowedInFastClone : IrOp → Bool
  | .sbpf (.callImm _) | .sbpf (.callSyscall _) | .sbpf (.callReg _) => false
  | .nop c => c == 1
  | _ => true

/-- Whether an `IrOp` is a top-level `.exit` instruction. -/
@[inline] def opIsExit : IrOp → Bool
  | .sbpf .exit => true
  | _           => false

/-- Exact register-write predicate matching every `setReg` performed by `stepIr`
    on fast-clone-eligible ops (flat 1-level match). -/
def opWritesRegR (op : IrOp) (r : Reg) : Bool :=
  match op with
  | .sbpf (.alu64Imm _ dst _) | .sbpf (.alu64Reg _ dst _)
  | .sbpf (.alu32Imm _ dst _) | .sbpf (.alu32Reg _ dst _)
  | .sbpf (.endian _ dst)     | .sbpf (.lddw dst _)
  | .sbpf (.ldx _ dst _ _)    | .fastMemLoad _ dst _ _
  | .fastStackLoad _ dst _ => dst == r
  | .checkedWindow _ _ _ _ (.load _ dst _ _) => dst == r
  | .frameBump _ _ _ _ => r == 10
  | .sbpf (.callImm _) | .sbpf (.callSyscall _) | .sbpf (.callReg _) => true
  | _ => false

/-- Post-instruction `r10` delta relative to `r10_entry` (returns `none` if `r10` is
    mutated by a non-constant-delta instruction). -/
def r10DeltaAfter (op : IrOp) (d : Int) : Option Int :=
  match op with
  | .sbpf (.alu64Imm .add dst imm) => if dst == 10 then some (d + imm.toInt) else some d
  | .frameBump imm _ _ _           => some (d + imm.toInt)
  | _                              => if opWritesRegR op 10 then none else some d

/-- Extract `(baseReg, off, width, isWrite)` for ANY memory-access `IrOp`
    (covering canonical `sbpf`, `checkedWindow`, `fastMem*`, and `fastStack*`). -/
def opMemAccessSpec : IrOp → Option (Reg × Int16 × MemWidth × Bool)
  | .sbpf (.ldx w _ src off)                  => some (src, off, w, false)
  | .sbpf (.stx w dst _ off)                  => some (dst, off, w, true)
  | .sbpf (.stImm w dst off _)                => some (dst, off, w, true)
  | .checkedWindow _ _ _ _ (.load w _ b off)  => some (b, off, w, false)
  | .checkedWindow _ _ _ _ (.storeReg w b _ off) => some (b, off, w, true)
  | .checkedWindow _ _ _ _ (.storeImm w b off _) => some (b, off, w, true)
  | .fastMemLoad w _ b off                    => some (b, off, w, false)
  | .fastMemStoreReg w b _ off                => some (b, off, w, true)
  | .fastMemStoreImm w b off _                => some (b, off, w, true)
  | .fastStackLoad w _ off                    => some (10, off, w, false)
  | .fastStackStoreReg w _ off                => some (10, off, w, true)
  | .fastStackStoreImm w off _                => some (10, off, w, true)
  | _                                         => none

/-- Check that a memory access off `r1` or `r10` is fully covered by `env` at delta `d`
    (non-`r1`/non-`r10` accesses pass trivially and execute exact slow-path `GuestMem`). -/
def memAccessCovered (env : TraceEnvelope) (d : Int)
    (base : Reg) (off : Int16) (w : MemWidth) (isWrite : Bool) : Bool :=
  if base == 1 then
    decide (0 ≤ off.toInt ∧ off.toInt.toNat + w.bytes.toNat ≤ env.requiredInputBytes) &&
    (!isWrite || env.writesInput)
  else if base == 10 then
    decide (d + off.toInt + (w.bytes.toNat : Int) ≤ 0 ∧ (-(d + off.toInt)).toNat ≤ env.requiredStackBytes) &&
    (!isWrite || env.writesStack)
  else
    true

/-! ### 4.2 Zero-TCB `O(N)` Local Inductive Envelope Validator (`checkEnvelopeSound`) -/

/-- Validate all local inductive invariants at slot `pc` in `O(1)` time. -/
def checkSlotEnvelope (prog : IrProg) (env : TraceEnvelope) (pc : Nat) : Bool :=
  match env.r10Deltas[pc]! with
  | none => true
  | some d =>
    match prog.ops[pc]! with
    | none => false
    | some op =>
      if opAllowedInFastClone op && !opWritesRegR op 1 &&
         decide (opStepCost op ≤ env.maxCuBounds[pc]!) &&
         (match opMemAccessSpec op with
          | none => true
          | some (base, off, w, isWr) => memAccessCovered env d base off w isWr) then
        match r10DeltaAfter op d with
        | none => false
        | some d' =>
          if opIsExit op then true
          else
            match opSuccPcs op pc with
            | none => false
            | some succs =>
              succs.all (fun s =>
                decide (pc < s ∧ s < prog.numSlots) &&
                (env.r10Deltas[s]! == some d') &&
                decide (opStepCost op + env.maxCuBounds[s]! ≤ env.maxCuBounds[pc]!))
      else false

/-- `O(N)` sweep verifying `checkSlotEnvelope` across `[0 .. k)`. -/
def checkAllSlots (prog : IrProg) (env : TraceEnvelope) : Nat → Bool
  | 0 => true
  | k + 1 => checkSlotEnvelope prog env k && checkAllSlots prog env k

/-- **Zero-TCB `O(N)` Compile-Time Envelope Validator (`checkEnvelopeSound`):**
    Independently certifies ANY untrusted-oracle proposed `TraceEnvelope` in a single
    linear pass over `[0 .. prog.numSlots)`. -/
def checkEnvelopeSound (prog : IrProg) (env : TraceEnvelope) : Bool :=
  (env.entryPc == prog.entryPc) &&
  decide (prog.entryPc < prog.numSlots) &&
  decide (prog.numSlots ≤ prog.ops.size) &&
  (env.r10Deltas.size == prog.numSlots) &&
  (env.maxCuBounds.size == prog.numSlots) &&
  (env.r10Deltas[prog.entryPc]! == some 0) &&
  decide (env.maxCuBounds[prog.entryPc]! ≤ env.requiredCu) &&
  decide (env.requiredInputBytes < 0x100000000) &&
  decide (env.requiredStackBytes < 0x200000000) &&
  checkAllSlots prog env prog.numSlots

/-- Dependent certified envelope bundling `env` with its `checkEnvelopeSound` witness. -/
structure VerifiedEnvelope (prog : IrProg) where
  env   : TraceEnvelope
  sound : checkEnvelopeSound prog env = true

/-! ### 4.3 `O(N)` Forward `r10`-Delta + Reverse-Topological DAG `maxCu` Analyzer -/

/-- Propagate a post-instruction `r10` delta `d'` to all successors `succs`,
    enforcing strictly-forward DAG edges (`pc < s < numSlots`) and exact join equality. -/
def propagateSuccDeltas (numSlots pc : Nat) (d' : Int) :
    List Nat → Array (Option Int) → Option (Array (Option Int))
  | [], deltas => some deltas
  | s :: rest, deltas =>
    if pc < s && s < numSlots then
      match deltas[s]! with
      | none => propagateSuccDeltas numSlots pc d' rest (deltas.set! s (some d'))
      | some dPrev =>
        if dPrev == d' then propagateSuccDeltas numSlots pc d' rest deltas
        else none
    else none

/-- Forward `O(N)` sweep computing reachability + exact constant `r10` deltas for a DAG. -/
def computeReachR10DeltaLoop (prog : IrProg) :
    Nat → Nat → Array (Option Int) → Option (Array (Option Int))
  | 0, _, deltas => some deltas
  | rem + 1, pc, deltas =>
    if pc ≥ prog.numSlots then some deltas
    else
      match deltas[pc]! with
      | none => computeReachR10DeltaLoop prog rem (pc + 1) deltas
      | some d =>
        match prog.ops[pc]! with
        | none => none
        | some op =>
          if !opAllowedInFastClone op || opWritesRegR op 1 then none
          else
            match r10DeltaAfter op d with
            | none => none
            | some d' =>
              if opIsExit op then
                computeReachR10DeltaLoop prog rem (pc + 1) deltas
              else
                match opSuccPcs op pc with
                | none => none
                | some succs =>
                  match propagateSuccDeltas prog.numSlots pc d' succs deltas with
                  | none => none
                  | some deltas' => computeReachR10DeltaLoop prog rem (pc + 1) deltas'

/-- Pure `O(N)` forward DAG reachability & constant `r10`-delta analyzer. -/
def computeReachR10Delta (prog : IrProg) : Option (Array (Option Int)) :=
  if prog.entryPc < prog.numSlots && prog.numSlots ≤ prog.ops.size then
    let init := (Array.replicate prog.numSlots none).set! prog.entryPc (some 0)
    computeReachR10DeltaLoop prog prog.numSlots 0 init
  else none

/-- Reverse-topological `O(N)` sweep computing exact worst-case `maxCu` from every reachable PC. -/
def computeMaxDagCuLoop (prog : IrProg) (deltas : Array (Option Int)) :
    Nat → Array Nat → Array Nat
  | 0, maxCu => maxCu
  | pc + 1, maxCu =>
    match deltas[pc]! with
    | none => computeMaxDagCuLoop prog deltas pc maxCu
    | some _ =>
      match prog.ops[pc]! with
      | none => computeMaxDagCuLoop prog deltas pc maxCu
      | some op =>
        let cost := opStepCost op
        let bound :=
          if opIsExit op then cost
          else
            match opSuccPcs op pc with
            | none => cost
            | some succs =>
              cost + succs.foldl (fun acc s => max acc maxCu[s]!) 0
        computeMaxDagCuLoop prog deltas pc (maxCu.set! pc bound)

/-- Pure `O(N)` reverse-topological DAG worst-case CU table. -/
def computeMaxDagCu (prog : IrProg) (deltas : Array (Option Int)) : Array Nat :=
  computeMaxDagCuLoop prog deltas prog.numSlots (Array.replicate prog.numSlots 0)

/-- Single-pass `O(N)` scan computing exact `(reqInputBytes, writesInput, reqStackBytes, writesStack)`
    (returns `none` if any reachable `r1`/`r10` access violates envelope sign conventions). -/
def computeMemBoundsLoop (prog : IrProg) (deltas : Array (Option Int)) :
    Nat → Nat → Nat → Bool → Nat → Bool → Option (Nat × Bool × Nat × Bool)
  | 0, _, reqIn, wrIn, reqSt, wrSt => some (reqIn, wrIn, reqSt, wrSt)
  | rem + 1, pc, reqIn, wrIn, reqSt, wrSt =>
    if pc ≥ prog.numSlots then some (reqIn, wrIn, reqSt, wrSt)
    else
      match deltas[pc]! with
      | none => computeMemBoundsLoop prog deltas rem (pc + 1) reqIn wrIn reqSt wrSt
      | some d =>
        match prog.ops[pc]! with
        | none => none
        | some op =>
          match opMemAccessSpec op with
          | none => computeMemBoundsLoop prog deltas rem (pc + 1) reqIn wrIn reqSt wrSt
          | some (base, off, w, isWr) =>
            if base == 1 then
              if 0 ≤ off.toInt then
                let need := off.toInt.toNat + w.bytes.toNat
                computeMemBoundsLoop prog deltas rem (pc + 1) (max reqIn need) (wrIn || isWr) reqSt wrSt
              else none
            else if base == 10 then
              if d + off.toInt + (w.bytes.toNat : Int) ≤ 0 then
                let need := (-(d + off.toInt)).toNat
                computeMemBoundsLoop prog deltas rem (pc + 1) reqIn wrIn (max reqSt need) (wrSt || isWr)
              else none
            else
              computeMemBoundsLoop prog deltas rem (pc + 1) reqIn wrIn reqSt wrSt

/-- Construct the candidate `TraceEnvelope` in strictly `O(N)` time. -/
def buildCandidateEnvelope (prog : IrProg) : Option TraceEnvelope :=
  match computeReachR10Delta prog with
  | none => none
  | some deltas =>
    let maxCuBounds := computeMaxDagCu prog deltas
    match computeMemBoundsLoop prog deltas prog.numSlots 0 0 false 0 false with
    | none => none
    | some (reqIn, wrIn, reqSt, wrSt) =>
      some {
        entryPc            := prog.entryPc
        requiredCu         := maxCuBounds[prog.entryPc]!
        requiredInputBytes := reqIn
        requiredStackBytes := reqSt
        writesInput        := wrIn
        writesStack        := wrSt
        r10Deltas          := deltas
        maxCuBounds        := maxCuBounds
      }

/-- **Pure `O(N)` Reverse-Topological DAG Envelope Analyzer (`analyzeFastCloneEnvelope`):**
    Computes exact `maxCu`, `reqInputBytes`, `reqStackBytes`, `r10Deltas`, and `maxCuBounds`,
    certifying the result through the Zero-TCB validator `checkEnvelopeSound`. -/
def analyzeFastCloneEnvelope (prog : IrProg) : Option (VerifiedEnvelope prog) :=
  match buildCandidateEnvelope prog with
  | none => none
  | some env =>
    if h : checkEnvelopeSound prog env = true then
      some ⟨env, h⟩
    else none

/-- **Verified Static Upper Bound on Worst-Case DAG Compute Units (`verifyMaxDagCu`):**
    Returns `some maxCu` iff `prog` is a verified bounded DAG whose maximum CU consumption
    along every path from `prog.entryPc` is `≤ maxCu ≤ fuelBound`. -/
def verifyMaxDagCu (prog : IrProg) (fuelBound : Nat := prog.numSlots) : Option Nat :=
  match analyzeFastCloneEnvelope prog with
  | none => none
  | some ve =>
    if ve.env.requiredCu ≤ fuelBound then some ve.env.requiredCu else none

/-! ### 4.4 Single 4-Check Entry Guard (`holdsEnvelope`) & Zero-Check Hot Fast-Clone -/

/-- **Single 4-Check Entry Guard (`holdsEnvelope`):**
    Runs ONCE at function entry (`pc = entryPc`, empty call stack):
    1. `cuOk`:    `st.pc == env.entryPc ∧ st.frames.isEmpty ∧ env.requiredCu ≤ st.cu.toInt`
    2. `inputOk`: `r1 == 0x4_0000_0000 ∧ input.vaddr == 0x4_0000_0000 ∧ reqInput ≤ input.size ∧ (writesInput → input.writable)`
    3. `stackOk`: `stack.vaddr == 0x2_0000_0000 ∧ reqStack ≤ stack.size < 8 GiB ∧ (writesStack → stack.writable)`
    4. `r10Ok`:   `r10 == 0x2_0000_0000 + stack.size.toUInt64` -/
@[inline] def holdsEnvelope (env : TraceEnvelope) (st : VmState) : Bool :=
  let cuOk :=
    (st.pc == env.entryPc) &&
    st.frames.isEmpty &&
    decide ((env.requiredCu : Int) ≤ st.cu.toInt)
  let inputOk :=
    (st.getReg 1 == 0x400000000) &&
    (st.mem.input.vaddr == 0x400000000) &&
    decide (env.requiredInputBytes ≤ st.mem.input.data.size) &&
    (!env.writesInput || st.mem.input.writable)
  let stackOk :=
    (st.mem.stack.vaddr == 0x200000000) &&
    decide (env.requiredStackBytes ≤ st.mem.stack.data.size) &&
    decide (st.mem.stack.data.size < 0x200000000) &&
    (!env.writesStack || st.mem.stack.writable)
  let r10Ok :=
    (st.getReg 10 == 0x200000000 + st.mem.stack.data.size.toUInt64)
  cuOk && inputOk && stackOk && r10Ok

/-- Direct zero-search fast-clone load:
    - `[r1 + off]` reads `vm.mem.input.data` directly at `off.toInt.toNat` (ZERO region search!),
    - `[r10 + off]` reads `vm.mem.stack.data` directly at `stack.size - (-(d + off))` (ZERO region search!),
    - other base registers execute exact `GuestMem.load`. -/
@[inline] def fastCloneLoad (vm : VmState) (d : Int) (w : MemWidth) (base : Reg) (off : Int16) :
    Option UInt64 :=
  if base == 1 then
    some (readRegionBytes vm.mem.input w off.toInt.toNat)
  else if base == 10 then
    let hostOff := vm.mem.stack.data.size - (-(d + off.toInt)).toNat
    some (readRegionBytes vm.mem.stack w hostOff)
  else
    vm.mem.load w (vm.getReg base + sextInt64 off.toInt)

/-- Direct zero-search fast-clone store:
    - `[r1 + off]` writes `vm.mem.input.data` directly at `off.toInt.toNat` (ZERO region search!),
    - `[r10 + off]` writes `vm.mem.stack.data` directly at `stack.size - (-(d + off))` (ZERO region search!),
    - other base registers execute exact `GuestMem.store`. -/
@[inline] def fastCloneStore (vm : VmState) (d : Int) (w : MemWidth) (base : Reg) (off : Int16)
    (val : UInt64) : Option GuestMem :=
  if base == 1 then
    some (writeRegionBytes vm.mem .input off.toInt.toNat w val)
  else if base == 10 then
    let hostOff := vm.mem.stack.data.size - (-(d + off.toInt)).toNat
    some (writeRegionBytes vm.mem .stack hostOff w val)
  else
    vm.mem.store w (vm.getReg base + sextInt64 off.toInt) val

/-- Execute a `FastMemOp` inside the specialized hot clone (zero window checks, zero region searches on `r1`/`r10`). -/
@[inline] def stepFastCloneMemBody (body : FastMemOp) (d : Int) (vm1 : VmState) (nextPc : Nat) :
    StepOutcome :=
  match body with
  | .load w dst base off =>
    match fastCloneLoad vm1 d w base off with
    | none   => .halt .accessViolation vm1
    | some v => .cont { vm1.setReg dst v with pc := nextPc }
  | .storeReg w base src off =>
    match fastCloneStore vm1 d w base off (vm1.getReg src) with
    | none      => .halt .accessViolation vm1
    | some mem' => .cont { vm1 with mem := mem', pc := nextPc }
  | .storeImm w base off imm =>
    match fastCloneStore vm1 d w base off (sext32To64 imm) with
    | none      => .halt .accessViolation vm1
    | some mem' => .cont { vm1 with mem := mem', pc := nextPc }

/-- **Single-Step Specialized Hot-Clone Execution (`stepFastClone`):**
    - ZERO `vm.cu ≤ 0` bounds check!
    - ZERO `vm.pc ≥ prog.numSlots` bounds check!
    - ZERO `vm.frames.size > 0` check on `.exit`!
    - ZERO `checkWindow` / `checkStackWindow` runtime checks!
    - ZERO 4-region `GuestMem` search on `[r1 + off]` and `[r10 + off]`! -/
def stepFastClone (prog : IrProg) (env : TraceEnvelope) (vm : VmState) : StepOutcome :=
  let d : Int := (env.r10Deltas[vm.pc]!).getD 0
  match prog.ops[vm.pc]! with
  | none => .halt .invalidCallTarget vm
  | some op =>
    let nextPc := vm.pc + 1
    match op with
    | .sbpf insn =>
      let vm1 := { vm with cu := vm.cu - 1 }
      let nextSbpf := vm.pc + insn.slots
      match insn with
      | .alu64Imm aop dst imm =>
        match evalAlu64 prog.version aop true (vm1.getReg dst) (sext32To64 imm) with
        | none   => .halt .divByZeroOrOverflow vm1
        | some v => .cont { vm1.setReg dst v with pc := nextSbpf }
      | .alu64Reg aop dst src =>
        match evalAlu64 prog.version aop false (vm1.getReg dst) (vm1.getReg src) with
        | none   => .halt .divByZeroOrOverflow vm1
        | some v => .cont { vm1.setReg dst v with pc := nextSbpf }
      | .alu32Imm aop dst imm =>
        match evalAlu32 prog.version aop true (vm1.getReg dst) (sext32To64 imm) with
        | none   => .halt .divByZeroOrOverflow vm1
        | some v => .cont { vm1.setReg dst v with pc := nextSbpf }
      | .alu32Reg aop dst src =>
        match evalAlu32 prog.version aop false (vm1.getReg dst) (vm1.getReg src) with
        | none   => .halt .divByZeroOrOverflow vm1
        | some v => .cont { vm1.setReg dst v with pc := nextSbpf }
      | .endian k dst =>
        .cont { vm1.setReg dst (evalEndian k (vm1.getReg dst)) with pc := nextSbpf }
      | .lddw dst imm =>
        .cont { vm1.setReg dst imm with pc := nextSbpf }
      | .ldx w dst src off =>
        match fastCloneLoad vm1 d w src off with
        | none   => .halt .accessViolation vm1
        | some v => .cont { vm1.setReg dst v with pc := nextSbpf }
      | .stx w dst src off =>
        match fastCloneStore vm1 d w dst off (vm1.getReg src) with
        | none      => .halt .accessViolation vm1
        | some mem' => .cont { vm1 with mem := mem', pc := nextSbpf }
      | .stImm w dst off imm =>
        match fastCloneStore vm1 d w dst off (sext32To64 imm) with
        | none      => .halt .accessViolation vm1
        | some mem' => .cont { vm1 with mem := mem', pc := nextSbpf }
      | .ja off =>
        .cont { vm1 with pc := jumpTargetPc vm.pc off }
      | .jcc64Imm cond dst off imm =>
        let taken := evalJcc64 cond (vm1.getReg dst) (sext32To64 imm)
        .cont { vm1 with pc := if taken then jumpTargetPc vm.pc off else nextSbpf }
      | .jcc64Reg cond dst src off =>
        let taken := evalJcc64 cond (vm1.getReg dst) (vm1.getReg src)
        .cont { vm1 with pc := if taken then jumpTargetPc vm.pc off else nextSbpf }
      | .jcc32Imm cond dst off imm =>
        let taken := evalJcc32 cond (vm1.getReg dst) (sext32To64 imm)
        .cont { vm1 with pc := if taken then jumpTargetPc vm.pc off else nextSbpf }
      | .jcc32Reg cond dst src off =>
        let taken := evalJcc32 cond (vm1.getReg dst) (vm1.getReg src)
        .cont { vm1 with pc := if taken then jumpTargetPc vm.pc off else nextSbpf }
      | .exit =>
        .halt .ok vm1
      | .callImm _ | .callSyscall _ | .callReg _ =>
        .halt .invalidCallTarget vm1
    | .nop _ =>
      .cont { vm with cu := vm.cu - 1, pc := nextPc }
    | .fusedCmpBranch fb _ =>
      let vm1 := { vm with cu := vm.cu - 1 }
      match evalFusedBranch prog.version fb vm1 with
      | none       => .halt .divByZeroOrOverflow vm1
      | some tgtPc => .cont { vm with cu := vm.cu - 2, pc := tgtPc }
    | .checkedWindow _ _ _ _ body =>
      stepFastCloneMemBody body d { vm with cu := vm.cu - 1 } nextPc
    | .fastMemLoad w dst base off =>
      stepFastCloneMemBody (.load w dst base off) d { vm with cu := vm.cu - 1 } nextPc
    | .fastMemStoreReg w base src off =>
      stepFastCloneMemBody (.storeReg w base src off) d { vm with cu := vm.cu - 1 } nextPc
    | .fastMemStoreImm w base off imm =>
      stepFastCloneMemBody (.storeImm w base off imm) d { vm with cu := vm.cu - 1 } nextPc
    | .frameBump delta _ _ _ =>
      let vm1 := { vm with cu := vm.cu - 1 }
      .cont { vm1.setReg 10 (vm1.getReg 10 + sext32To64 delta) with pc := nextPc }
    | .fastStackLoad w dst off =>
      let vm1 := { vm with cu := vm.cu - 1 }
      let hostOff := vm1.mem.stack.data.size - (-(d + off.toInt)).toNat
      .cont { vm1.setReg dst (readRegionBytes vm1.mem.stack w hostOff) with pc := nextPc }
    | .fastStackStoreReg w src off =>
      let vm1 := { vm with cu := vm.cu - 1 }
      let hostOff := vm1.mem.stack.data.size - (-(d + off.toInt)).toNat
      .cont { vm1 with mem := writeRegionBytes vm1.mem .stack hostOff w (vm1.getReg src), pc := nextPc }
    | .fastStackStoreImm w off imm =>
      let vm1 := { vm with cu := vm.cu - 1 }
      let hostOff := vm1.mem.stack.data.size - (-(d + off.toInt)).toNat
      .cont { vm1 with mem := writeRegionBytes vm1.mem .stack hostOff w (sext32To64 imm), pc := nextPc }

/-- Structurally recursive loop executing the specialized hot clone (`rem` bounded by `prog.numSlots`). -/
def runSpecializedFastCloneLoop (prog : IrProg) (env : TraceEnvelope) :
    Nat → VmState → StepOutcome
  | 0, vm => .halt .outOfCompute vm
  | rem + 1, vm =>
    match stepFastClone prog env vm with
    | .halt c vm' => .halt c vm'
    | .cont vm'   => runSpecializedFastCloneLoop prog env rem vm'

/-- **Direct Envelope-Specialized Fast Execution (`runSpecializedFastClone`).** -/
def runSpecializedFastClone (prog : IrProg) (env : TraceEnvelope) (st : VmState) : StepOutcome :=
  runSpecializedFastCloneLoop prog env prog.numSlots st

/-- **Guarded Speculative Fast-Clone Dispatch (`runWithSpeculativeFastClone`):**
    Validates `env` via `checkEnvelopeSound`, runs ONE 4-check entry guard `holdsEnvelope env st`
    (plus `env.requiredCu ≤ fuel`), and enters the zero-check hot clone; on any miss, falls back
    immediately to generic `runIrFuel prog sys fuel st`. -/
def runWithSpeculativeFastClone (prog : IrProg) (env : TraceEnvelope)
    (sys : SyscallHandler) (fuel : Nat) (st : VmState) : StepOutcome :=
  if checkEnvelopeSound prog env && decide (env.requiredCu ≤ fuel) && holdsEnvelope env st then
    runSpecializedFastClone prog env st
  else
    runIrFuel prog sys fuel st

/-- Dispatch with an arbitrary untrusted speculative `EnvelopeOracle`. -/
def runWithUntrustedOracle (oracle : EnvelopeOracle) (prog : IrProg)
    (sys : SyscallHandler) (fuel : Nat) (st : VmState) : StepOutcome :=
  match oracle prog with
  | some env => runWithSpeculativeFastClone prog env sys fuel st
  | none     => runIrFuel prog sys fuel st

/-- **Full Zero-TCB AI-Guided Compiler & Speculative Runtime (`executeAiSpeculative`):**
    Composes an arbitrary untrusted `LearnedPassPolicy` AND an arbitrary untrusted
    `EnvelopeOracle` end-to-end on any `Sbpf.VerifiedProgram`. -/
def executeAiSpeculative (policy : LearnedPassPolicy) (oracle : EnvelopeOracle)
    (prog : VerifiedProgram) (sys : SyscallHandler) (fuel : Nat) (st : VmState) : StepOutcome :=
  let ir := compileWithPolicy policy prog
  runWithUntrustedOracle oracle ir sys fuel st

/-! ### 4.5 Universal Exact Consensus Soundness Proofs (`speculativeFastClone_sound`) -/

private theorem checkAllSlots_implies (prog : IrProg) (env : TraceEnvelope) :
    ∀ (k pc : Nat), checkAllSlots prog env k = true → pc < k →
      checkSlotEnvelope prog env pc = true
  | 0, _, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | k + 1, pc, hall, hlt => by
    simp only [checkAllSlots, Bool.and_eq_true] at hall
    by_cases heq : pc = k
    · subst heq; exact hall.1
    · exact checkAllSlots_implies prog env k pc hall.2 (by omega)

/-- Inductive execution invariant maintained throughout `runSpecializedFastCloneLoop`. -/
private structure FastCloneInv (prog : IrProg) (env : TraceEnvelope) (vm : VmState) : Type where
  pcLt        : vm.pc < prog.numSlots
  framesEmpty : vm.frames = #[]
  regsWf      : 11 ≤ vm.regs.size
  r1Eq        : vm.getReg 1 = 0x400000000
  inputVa     : vm.mem.input.vaddr = 0x400000000
  inputSz     : env.requiredInputBytes ≤ vm.mem.input.data.size
  inputWr     : env.writesInput = true → vm.mem.input.writable = true
  stackVa     : vm.mem.stack.vaddr = 0x200000000
  stackReq    : env.requiredStackBytes ≤ vm.mem.stack.data.size
  stackLt     : vm.mem.stack.data.size < 0x200000000
  stackWr     : env.writesStack = true → vm.mem.stack.writable = true
  delta       : Int
  deltaAt     : env.r10Deltas[vm.pc]! = some delta
  r10Eq       : vm.getReg 10 = (0x200000000 + vm.mem.stack.data.size.toUInt64) + sextInt64 delta

private theorem regsWf_of_r10_eq (st : VmState) (hsz : st.mem.stack.data.size < 0x200000000)
    (hr10 : st.getReg 10 = 0x200000000 + st.mem.stack.data.size.toUInt64) :
    11 ≤ st.regs.size := by
  by_cases h11 : 11 ≤ st.regs.size
  · exact h11
  · exfalso
    have hnot : ¬ (10 < st.regs.size) := by omega
    have hzero : st.getReg 10 = 0 := by
      unfold VmState.getReg
      have h10 : (10 : Reg).toNat = 10 := rfl
      rw [h10, getElem!_neg _ 10 hnot]; rfl
    rw [hzero] at hr10
    have hne : ((0x200000000 : UInt64) + st.mem.stack.data.size.toUInt64).toNat =
        0x200000000 + st.mem.stack.data.size := by
      have hlt64 : (0x200000000 : UInt64).toNat + st.mem.stack.data.size < UInt64.size := by
        rw [u64_stack_vaddr_toNat, u64_size_eq]; omega
      have h := uint64_add_toNat_of_lt (0x200000000 : UInt64) st.mem.stack.data.size hlt64
      rw [u64_stack_vaddr_toNat] at h
      exact h
    have h0 := congrArg UInt64.toNat hr10
    rw [hne] at h0
    have hz : (0 : UInt64).toNat = 0 := rfl
    omega

private def fastCloneInv_of_entry {prog : IrProg} {env : TraceEnvelope} {st : VmState}
    (hsound : checkEnvelopeSound prog env = true)
    (hholds : holdsEnvelope env st = true) :
    FastCloneInv prog env st ×
    PLift (env.maxCuBounds[st.pc]! ≤ env.requiredCu ∧
      (env.requiredCu : Int) ≤ st.cu.toInt ∧
      env.requiredInputBytes < 0x100000000 ∧
      (∀ pc, pc < prog.numSlots → checkSlotEnvelope prog env pc = true)) := by
  unfold checkEnvelopeSound at hsound
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsound
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hentryEq, hentryLt⟩, _⟩, _⟩, _⟩, hdelta0⟩, hmaxLe⟩, hinLt⟩, _⟩, hallSlots⟩ := hsound
  unfold holdsEnvelope at hholds
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hholds
  obtain ⟨⟨⟨⟨⟨hpcEq, hfrEmpty⟩, hcuGe⟩, ⟨⟨⟨hr1Eq, hinVa⟩, hinSz⟩, hinWr⟩⟩,
    ⟨⟨⟨hstVa, hstReq⟩, hstLt⟩, hstWr⟩⟩, hr10Eq⟩ := hholds
  have hpcEntry : st.pc = prog.entryPc := hpcEq.trans hentryEq
  have hfrEq : st.frames = #[] := by
    cases h : st.frames with
    | mk l =>
      cases l with
      | nil => rfl
      | cons _ _ => simp [h, Array.isEmpty] at hfrEmpty
  have hwf : 11 ≤ st.regs.size := regsWf_of_r10_eq st hstLt hr10Eq
  have hinWr' : env.writesInput = true → st.mem.input.writable = true := by
    intro h; rcases hinWr with hf | ht
    · rw [h] at hf; cases hf
    · exact ht
  have hstWr' : env.writesStack = true → st.mem.stack.writable = true := by
    intro h; rcases hstWr with hf | ht
    · rw [h] at hf; cases hf
    · exact ht
  exact ⟨{
    pcLt        := by rw [hpcEntry]; exact hentryLt
    framesEmpty := hfrEq
    regsWf      := hwf
    r1Eq        := hr1Eq
    inputVa     := hinVa
    inputSz     := hinSz
    inputWr     := hinWr'
    stackVa     := hstVa
    stackReq    := hstReq
    stackLt     := hstLt
    stackWr     := hstWr'
    delta       := 0
    deltaAt     := by rw [hpcEntry]; exact hdelta0
    r10Eq       := by rw [hr10Eq, sextInt64_zero, u64_add_zero_right]
  }, ⟨by rw [hpcEntry]; exact hmaxLe, hcuGe, hinLt,
    fun pc hpc => checkAllSlots_implies prog env prog.numSlots pc hallSlots hpc⟩⟩

private def fastCloneInv_with_cu_pc {prog : IrProg} {env : TraceEnvelope} {vm : VmState}
    (hinv : FastCloneInv prog env vm) (cu' : Int64) {pc' : Nat}
    (hpcLt : pc' < prog.numSlots) (hdelta : env.r10Deltas[pc']! = some hinv.delta) :
    FastCloneInv prog env { vm with cu := cu', pc := pc' } where
  pcLt        := hpcLt
  framesEmpty := hinv.framesEmpty
  regsWf      := hinv.regsWf
  r1Eq        := hinv.r1Eq
  inputVa     := hinv.inputVa
  inputSz     := hinv.inputSz
  inputWr     := hinv.inputWr
  stackVa     := hinv.stackVa
  stackReq    := hinv.stackReq
  stackLt     := hinv.stackLt
  stackWr     := hinv.stackWr
  delta       := hinv.delta
  deltaAt     := hdelta
  r10Eq       := hinv.r10Eq

private def fastCloneInv_setReg_ne1_ne10 {prog : IrProg} {env : TraceEnvelope} {vm : VmState}
    (hinv : FastCloneInv prog env vm) (cu' : Int64) (dst : Reg) (v : UInt64) {pc' : Nat}
    (hne1 : dst ≠ 1) (hne10 : dst ≠ 10)
    (hpcLt : pc' < prog.numSlots) (hdelta : env.r10Deltas[pc']! = some hinv.delta) :
    FastCloneInv prog env { ({ vm with cu := cu' }).setReg dst v with pc := pc' } where
  pcLt        := hpcLt
  framesEmpty := hinv.framesEmpty
  regsWf      := by simpa [VmState.setReg, array_set_bang_size] using hinv.regsWf
  r1Eq        := by
    change (({ vm with cu := cu' } : VmState).setReg dst v).getReg 1 = 0x400000000
    rw [vmState_getReg_setReg_ne _ dst 1 v (Ne.symm hne1)]
    exact hinv.r1Eq
  inputVa     := hinv.inputVa
  inputSz     := hinv.inputSz
  inputWr     := hinv.inputWr
  stackVa     := hinv.stackVa
  stackReq    := hinv.stackReq
  stackLt     := hinv.stackLt
  stackWr     := hinv.stackWr
  delta       := hinv.delta
  deltaAt     := hdelta
  r10Eq       := by
    change (({ vm with cu := cu' } : VmState).setReg dst v).getReg 10 = _
    rw [vmState_getReg_setReg_ne _ dst 10 v (Ne.symm hne10)]
    exact hinv.r10Eq

private def fastCloneInv_bumpR10 {prog : IrProg} {env : TraceEnvelope} {vm : VmState}
    (hinv : FastCloneInv prog env vm) (cu' : Int64) (imm : Int32) {pc' : Nat}
    (hpcLt : pc' < prog.numSlots)
    (hdelta : env.r10Deltas[pc']! = some (hinv.delta + imm.toInt)) :
    FastCloneInv prog env
      { ({ vm with cu := cu' }).setReg 10 (vm.getReg 10 + sext32To64 imm) with pc := pc' } where
  pcLt        := hpcLt
  framesEmpty := hinv.framesEmpty
  regsWf      := by simpa [VmState.setReg, array_set_bang_size] using hinv.regsWf
  r1Eq        := by
    change (({ vm with cu := cu' } : VmState).setReg 10 _).getReg 1 = 0x400000000
    rw [vmState_getReg_setReg_ne _ 10 1 _ (by decide)]
    exact hinv.r1Eq
  inputVa     := hinv.inputVa
  inputSz     := hinv.inputSz
  inputWr     := hinv.inputWr
  stackVa     := hinv.stackVa
  stackReq    := hinv.stackReq
  stackLt     := hinv.stackLt
  stackWr     := hinv.stackWr
  delta       := hinv.delta + imm.toInt
  deltaAt     := hdelta
  r10Eq       := by
    have hlt10 : (10 : Reg).toNat < ({ vm with cu := cu' } : VmState).regs.size := by
      dsimp only
      have : (10 : Reg).toNat = 10 := rfl
      have := hinv.regsWf; omega
    change (({ vm with cu := cu' } : VmState).setReg 10 (vm.getReg 10 + sext32To64 imm)).getReg 10 = _
    rw [vmState_getReg_setReg_self _ 10 _ hlt10, hinv.r10Eq]
    change ((0x200000000 + vm.mem.stack.data.size.toUInt64) + sextInt64 hinv.delta) + sextInt64 imm.toInt = _
    rw [UInt64.add_assoc, ← sextInt64_add]
    rfl

private def fastCloneInv_with_mem {prog : IrProg} {env : TraceEnvelope} {vm : VmState}
    (hinv : FastCloneInv prog env vm) (cu' : Int64) {mem' : GuestMem} {pc' : Nat}
    (hlay : MemLayoutEq vm.mem mem')
    (hpcLt : pc' < prog.numSlots) (hdelta : env.r10Deltas[pc']! = some hinv.delta) :
    FastCloneInv prog env { vm with cu := cu', mem := mem', pc := pc' } where
  pcLt        := hpcLt
  framesEmpty := hinv.framesEmpty
  regsWf      := hinv.regsWf
  r1Eq        := hinv.r1Eq
  inputVa     := by rw [← hlay.2.2.2.1]; exact hinv.inputVa
  inputSz     := by rw [← hlay.2.2.2.2.1]; exact hinv.inputSz
  inputWr     := fun h => by rw [← hlay.2.2.2.2.2.1]; exact hinv.inputWr h
  stackVa     := by rw [← hlay.1]; exact hinv.stackVa
  stackReq    := by rw [← hlay.2.1]; exact hinv.stackReq
  stackLt     := by rw [← hlay.2.1]; exact hinv.stackLt
  stackWr     := fun h => by rw [← hlay.2.2.1]; exact hinv.stackWr h
  delta       := hinv.delta
  deltaAt     := hdelta
  r10Eq       := by
    change vm.getReg 10 = (0x200000000 + mem'.stack.data.size.toUInt64) + sextInt64 hinv.delta
    rw [← hlay.2.1]
    exact hinv.r10Eq

private theorem fastCloneLoad_eq_slow {prog : IrProg} {env : TraceEnvelope} {vm : VmState}
    (hinv : FastCloneInv prog env vm) (hinLt : env.requiredInputBytes < 0x100000000)
    (w : MemWidth) (base : Reg) (off : Int16)
    (hcov : memAccessCovered env hinv.delta base off w false = true) :
    fastCloneLoad { vm with cu := vm.cu - 1 } hinv.delta w base off =
      ({ vm with cu := vm.cu - 1 } : VmState).mem.load w
        (({ vm with cu := vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) := by
  unfold memAccessCovered at hcov
  unfold fastCloneLoad
  by_cases hb1 : base == 1
  · have h1 : base = 1 := beq_iff_eq.mp hb1
    subst h1
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_true, decide_eq_true_eq,
      Bool.not_false, Bool.true_or] at hcov ⊢
    change some (readRegionBytes vm.mem.input w off.toInt.toNat) =
      vm.mem.load w (vm.getReg 1 + sextInt64 off.toInt)
    rw [hinv.r1Eq]
    exact (directInput_load_eq vm.mem w off env.requiredInputBytes hinLt
      hinv.stackVa hinv.stackLt hinv.inputVa hinv.inputSz hcov.1 hcov.2).symm
  · by_cases hb10 : base == 10
    · have h10 : base = 10 := beq_iff_eq.mp hb10
      subst h10
      simp only [hb1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
        decide_eq_true_eq, Bool.not_false, Bool.true_or] at hcov ⊢
      change some (readRegionBytes vm.mem.stack w (vm.mem.stack.data.size - (-(hinv.delta + off.toInt)).toNat)) =
        vm.mem.load w (vm.getReg 10 + sextInt64 off.toInt)
      rw [hinv.r10Eq]
      exact (directStack_load_eq vm.mem w hinv.delta off env.requiredStackBytes
        hinv.stackVa hinv.stackLt hinv.stackReq hcov.1 hcov.2).symm
    · simp only [hb1, hb10, Bool.false_eq_true, ↓reduceIte]

private theorem fastCloneStore_eq_slow {prog : IrProg} {env : TraceEnvelope} {vm : VmState}
    (hinv : FastCloneInv prog env vm) (hinLt : env.requiredInputBytes < 0x100000000)
    (w : MemWidth) (base : Reg) (off : Int16) (val : UInt64)
    (hcov : memAccessCovered env hinv.delta base off w true = true) :
    fastCloneStore { vm with cu := vm.cu - 1 } hinv.delta w base off val =
      ({ vm with cu := vm.cu - 1 } : VmState).mem.store w
        (({ vm with cu := vm.cu - 1 } : VmState).getReg base + sextInt64 off.toInt) val := by
  unfold memAccessCovered at hcov
  unfold fastCloneStore
  by_cases hb1 : base == 1
  · have h1 : base = 1 := beq_iff_eq.mp hb1
    subst h1
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_true, Bool.false_or] at hcov ⊢
    change some (writeRegionBytes vm.mem .input off.toInt.toNat w val) =
      vm.mem.store w (vm.getReg 1 + sextInt64 off.toInt) val
    rw [hinv.r1Eq]
    exact (directInput_store_eq vm.mem w off val env.requiredInputBytes hinLt
      hinv.stackVa hinv.stackLt hinv.inputVa hinv.inputSz (hinv.inputWr hcov.2)
      hcov.1.1 hcov.1.2).symm
  · by_cases hb10 : base == 10
    · have h10 : base = 10 := beq_iff_eq.mp hb10
      subst h10
      simp only [hb1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_true, Bool.false_or] at hcov ⊢
      change some (writeRegionBytes vm.mem .stack (vm.mem.stack.data.size - (-(hinv.delta + off.toInt)).toNat) w val) =
        vm.mem.store w (vm.getReg 10 + sextInt64 off.toInt) val
      rw [hinv.r10Eq]
      exact (directStack_store_eq vm.mem w hinv.delta off val env.requiredStackBytes
        hinv.stackVa hinv.stackLt hinv.stackReq (hinv.stackWr hcov.2)
        hcov.1.1 hcov.1.2).symm
    · simp only [hb1, hb10, Bool.false_eq_true, ↓reduceIte]

private theorem evalFusedBranch_mem_succs_local (ver : Version) (fb : FusedBranch) (vm : VmState)
    (tgtPc : Nat) (hfb : evalFusedBranch ver fb vm = some tgtPc) :
    tgtPc ∈ fusedBranchSuccs fb := by
  cases fb with
  | movJcc64Imm _ _ _ _ _ | movJcc64Reg _ _ _ _ _ | movJcc32Imm _ _ _ _ _ | movJcc32Reg _ _ _ _ _ =>
    simp only [evalFusedBranch, Option.some.injEq] at hfb; subst hfb
    simp only [fusedBranchSuccs]; split <;> simp
  | aluImmJcc64Imm _ _ _ _ _ _ _ | aluRegJcc64Imm _ _ _ _ _ _ _
  | aluImmJcc64Reg _ _ _ _ _ _ _ | aluRegJcc64Reg _ _ _ _ _ _ _ =>
    simp only [evalFusedBranch] at hfb
    split at hfb
    · cases hfb
    · simp only [Option.some.injEq] at hfb; subst hfb
      simp only [fusedBranchSuccs]; split <;> simp

/-- Core inductive bisimulation between `runSpecializedFastCloneLoop` (zero CU checks,
    zero 4-region searches on `r1`/`r10`) and generic `runIrState`! -/
private theorem runSpecializedFastCloneLoop_eq_runIrState
    (prog : IrProg) (env : TraceEnvelope) (sys : SyscallHandler)
    (hinLt : env.requiredInputBytes < 0x100000000)
    (hslots : ∀ pc, pc < prog.numSlots → checkSlotEnvelope prog env pc = true) :
    ∀ (rem fuel : Nat) (irSt : IrState),
      IrStateValid irSt →
      FastCloneInv prog env irSt.vm →
      prog.numSlots - irSt.vm.pc ≤ rem →
      env.maxCuBounds[irSt.vm.pc]! ≤ fuel →
      (env.maxCuBounds[irSt.vm.pc]! : Int) ≤ irSt.vm.cu.toInt →
      runSpecializedFastCloneLoop prog env rem irSt.vm = runIrState prog sys fuel irSt ∧
      (∀ s, runSpecializedFastCloneLoop prog env rem irSt.vm ≠ .halt .outOfCompute s)
  | 0, _, irSt, _, hinv, hrem, _, _ => by
    have := hinv.pcLt; omega
  | rem + 1, fuel, irSt, hirValid, hinv, hrem, hfuel, hcu => by
    have hslot := hslots irSt.vm.pc hinv.pcLt
    unfold checkSlotEnvelope at hslot
    rw [hinv.deltaAt] at hslot
    cases hop : prog.ops[irSt.vm.pc]! with
    | none => simp [hop] at hslot
    | some op =>
      simp only [hop] at hslot
      by_cases hcond : (opAllowedInFastClone op && !opWritesRegR op 1 &&
          decide (opStepCost op ≤ env.maxCuBounds[irSt.vm.pc]!) &&
          (match opMemAccessSpec op with
           | none => true
           | some (base, off, w, isWr) => memAccessCovered env hinv.delta base off w isWr)) = true
      · simp only [hcond, ↓reduceIte] at hslot
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hallow, hnotW1⟩, hcostLe⟩, hmemCov⟩ := hcond
        cases hr10After : r10DeltaAfter op hinv.delta with
        | none => simp [hr10After] at hslot
        | some d' =>
          simp only [hr10After] at hslot
          have hcostPos : 1 ≤ opStepCost op := by cases op <;> simp [opStepCost]
          have hfuelPos : 1 ≤ fuel := by omega
          cases fuel with
          | zero => omega
          | succ n =>
            have hcuPos : 1 ≤ irSt.vm.cu.toInt := by omega
            have hnotCuLe0 : ¬ (irSt.vm.cu ≤ 0) := int64_not_le_zero_of_pos irSt.vm.cu hcuPos
            have hnotPcGe : ¬ (irSt.vm.pc ≥ prog.numSlots) := by have := hinv.pcLt; omega
            have hcu1ToInt : (irSt.vm.cu - 1).toInt = irSt.vm.cu.toInt - 1 :=
              int64_sub_one_toInt irSt.vm.cu hcuPos
            have hirValid1 : IrStateValid { irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } } :=
              irStateValid_with_cu_pc hirValid (irSt.vm.cu - 1) irSt.vm.pc
            have hgetD : (env.r10Deltas[irSt.vm.pc]!).getD 0 = hinv.delta := by
              rw [hinv.deltaAt]; rfl
            -- Unfold one iteration on both sides
            simp only [runSpecializedFastCloneLoop, runIrState]
            -- Dispatch cleanly by `op`!
            cases op with
            | nop c =>
              simp only [opAllowedInFastClone, beq_iff_eq] at hallow
              subst hallow
              simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs,
                List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq, beq_iff_eq] at hslot
              obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
              simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hr10After
              subst hr10After
              have hstepIr : stepIr prog sys irSt =
                  .cont { irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1, pc := irSt.vm.pc + 1 } } := by
                simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, int64_ofInt_one_eq]
              have hstepFc : stepFastClone prog env irSt.vm =
                  .cont { irSt.vm with cu := irSt.vm.cu - 1, pc := irSt.vm.pc + 1 } := by
                simp only [stepFastClone, hgetD, hop]
              rw [hstepFc, hstepIr]
              exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                (fastCloneInv_with_cu_pc hinv (irSt.vm.cu - 1) hnextLt hdelNext)
                (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
            | fusedCmpBranch fb c =>
              simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs,
                List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hslot
              simp only [opStepCost] at hcostLe
              simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hr10After
              subst hr10After
              have hcuGe2 : 2 ≤ irSt.vm.cu.toInt := by omega
              have hnotCu1Le0 : ¬ (irSt.vm.cu - 1 ≤ 0) :=
                int64_not_le_zero_of_pos (irSt.vm.cu - 1) (by omega)
              have hcu2ToInt : (irSt.vm.cu - 2).toInt = irSt.vm.cu.toInt - 2 :=
                int64_sub_two_toInt irSt.vm.cu hcuGe2
              cases hfb : evalFusedBranch prog.version fb { irSt.vm with cu := irSt.vm.cu - 1 } with
              | none =>
                have hstepIr : stepIr prog sys irSt = .halt .divByZeroOrOverflow { irSt.vm with cu := irSt.vm.cu - 1 } := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, hfb]
                have hstepFc : stepFastClone prog env irSt.vm = .halt .divByZeroOrOverflow { irSt.vm with cu := irSt.vm.cu - 1 } := by
                  simp only [stepFastClone, hgetD, hop, hfb]
                rw [hstepFc, hstepIr]
                exact ⟨rfl, fun _ h => nomatch h⟩
              | some tgtPc =>
                have hmem := evalFusedBranch_mem_succs_local prog.version fb { irSt.vm with cu := irSt.vm.cu - 1 } tgtPc hfb
                obtain ⟨⟨⟨hpcLt', htgtLt⟩, hdelNext⟩, hmaxNext⟩ := hslot tgtPc hmem
                simp only [opStepCost] at hmaxNext
                have hstepIr : stepIr prog sys irSt =
                    .contFused2 (IrState.clearWins { irSt.vm with cu := irSt.vm.cu - 2, pc := tgtPc }) := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, hfb, hnotCu1Le0, int64_sub_two_eq]
                have hstepFc : stepFastClone prog env irSt.vm =
                    .cont { irSt.vm with cu := irSt.vm.cu - 2, pc := tgtPc } := by
                  simp only [stepFastClone, hgetD, hop, hfb]
                cases n with
                | zero => omega
                | succ m =>
                  rw [hstepFc, hstepIr]
                  dsimp only
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem m (IrState.clearWins { irSt.vm with cu := irSt.vm.cu - 2, pc := tgtPc })
                    ((stepIr_preserves_valid prog sys hirValid).2 hstepIr)
                    (fastCloneInv_with_cu_pc hinv (irSt.vm.cu - 2) htgtLt hdelNext)
                    (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
            | frameBump delta minOff span wr =>
              simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs,
                List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq, beq_iff_eq] at hslot
              obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
              simp only [r10DeltaAfter, Option.some.injEq] at hr10After
              subst hr10After
              have hstepIr : stepIr prog sys irSt =
                  .cont { ({ irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } }).setReg 10
                    (irSt.vm.getReg 10 + sext32To64 delta) (irSt.vm.pc + 1) with
                    stackWin := checkStackWindow irSt.vm.mem
                      ((({ irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } }).setReg 10
                        (irSt.vm.getReg 10 + sext32To64 delta) (irSt.vm.pc + 1)).vm.getReg 10)
                      minOff span wr } := by
                simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte]; rfl
              have hstepFc : stepFastClone prog env irSt.vm =
                  .cont { ({ irSt.vm with cu := irSt.vm.cu - 1 }).setReg 10
                    (irSt.vm.getReg 10 + sext32To64 delta) with pc := irSt.vm.pc + 1 } := by
                simp only [stepFastClone, hgetD, hop]; rfl
              rw [hstepFc, hstepIr]
              exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                (fastCloneInv_bumpR10 hinv (irSt.vm.cu - 1) delta hnextLt hdelNext)
                (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
            | fastStackLoad w dst off =>
              simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs,
                List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq, beq_iff_eq] at hslot
              obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
              simp only [opWritesRegR, beq_eq_false_iff_ne] at hnotW1
              simp only [r10DeltaAfter, opWritesRegR] at hr10After
              have hne10 : dst ≠ 10 := by
                by_cases h10 : dst == 10
                · simp [h10] at hr10After
                · exact fun heq => h10 (beq_iff_eq.mpr heq)
              have hr10Eq : d' = hinv.delta := by
                have h10f : (dst == 10) = false := beq_eq_false_iff_ne.mpr hne10
                simp only [h10f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr10After
                exact hr10After.symm
              subst hr10Eq
              simp only [opMemAccessSpec, memAccessCovered, show ((10 : Reg) == 1) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or,
                Bool.and_true, decide_eq_true_eq] at hmemCov
              have hld : execFastStackLoad { irSt.vm with cu := irSt.vm.cu - 1 } irSt.stackWin w off =
                  some (readRegionBytes irSt.vm.mem.stack w (irSt.vm.mem.stack.data.size - (-(hinv.delta + off.toInt)).toNat)) := by
                rw [fastStackLoad_eq_slow _ _ hirValid1.2]
                change irSt.vm.mem.load w (irSt.vm.getReg 10 + sextInt64 off.toInt) = _
                rw [hinv.r10Eq]
                exact directStack_load_eq irSt.vm.mem w hinv.delta off env.requiredStackBytes
                  hinv.stackVa hinv.stackLt hinv.stackReq hmemCov.1 hmemCov.2
              have hstepIr : stepIr prog sys irSt =
                  .cont ({ irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } }.setReg dst
                    (readRegionBytes irSt.vm.mem.stack w (irSt.vm.mem.stack.data.size - (-(hinv.delta + off.toInt)).toNat))
                    (irSt.vm.pc + 1)) := by
                simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, hld]
              have hstepFc : stepFastClone prog env irSt.vm =
                  .cont { ({ irSt.vm with cu := irSt.vm.cu - 1 }).setReg dst
                    (readRegionBytes irSt.vm.mem.stack w (irSt.vm.mem.stack.data.size - (-(hinv.delta + off.toInt)).toNat))
                    with pc := irSt.vm.pc + 1 } := by
                simp only [stepFastClone, hgetD, hop]
              rw [hstepFc, hstepIr]
              exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                (fastCloneInv_setReg_ne1_ne10 hinv (irSt.vm.cu - 1) dst _ hnotW1 hne10 hnextLt hdelNext)
                (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
            | fastStackStoreReg w src off =>
              simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs,
                List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq, beq_iff_eq] at hslot
              obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
              simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hr10After
              subst hr10After
              simp only [opMemAccessSpec, memAccessCovered, show ((10 : Reg) == 1) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or,
                Bool.and_eq_true, decide_eq_true_eq] at hmemCov
              have hst : execFastStackStore { irSt.vm with cu := irSt.vm.cu - 1 } irSt.stackWin w off (irSt.vm.getReg src) =
                  some (writeRegionBytes irSt.vm.mem .stack (irSt.vm.mem.stack.data.size - (-(hinv.delta + off.toInt)).toNat) w (irSt.vm.getReg src)) := by
                rw [fastStackStore_eq_slow _ _ hirValid1.2]
                change irSt.vm.mem.store w (irSt.vm.getReg 10 + sextInt64 off.toInt) (irSt.vm.getReg src) = _
                rw [hinv.r10Eq]
                exact directStack_store_eq irSt.vm.mem w hinv.delta off (irSt.vm.getReg src) env.requiredStackBytes
                  hinv.stackVa hinv.stackLt hinv.stackReq (hinv.stackWr hmemCov.2) hmemCov.1.1 hmemCov.1.2
              have hstepIr : stepIr prog sys irSt =
                  .cont { irSt with
                    vm := { irSt.vm with
                      cu := irSt.vm.cu - 1,
                      mem := writeRegionBytes irSt.vm.mem .stack (irSt.vm.mem.stack.data.size - (-(hinv.delta + off.toInt)).toNat) w (irSt.vm.getReg src),
                      pc := irSt.vm.pc + 1 } } := by
                simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte]
                change (match execFastStackStore { irSt.vm with cu := irSt.vm.cu - 1 } irSt.stackWin w off (irSt.vm.getReg src) with
                  | none => _ | some mem' => _) = _
                rw [hst]
              have hstepFc : stepFastClone prog env irSt.vm =
                  .cont { irSt.vm with
                    cu := irSt.vm.cu - 1,
                    mem := writeRegionBytes irSt.vm.mem .stack (irSt.vm.mem.stack.data.size - (-(hinv.delta + off.toInt)).toNat) w (irSt.vm.getReg src),
                    pc := irSt.vm.pc + 1 } := by
                simp only [stepFastClone, hgetD, hop]; rfl
              rw [hstepFc, hstepIr]
              exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                (fastCloneInv_with_mem hinv (irSt.vm.cu - 1) (memLayoutEq_writeRegionBytes _ _ _ _ _) hnextLt hdelNext)
                (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
            | fastStackStoreImm w off imm =>
              simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs,
                List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq, beq_iff_eq] at hslot
              obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
              simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hr10After
              subst hr10After
              simp only [opMemAccessSpec, memAccessCovered, show ((10 : Reg) == 1) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_or,
                Bool.and_eq_true, decide_eq_true_eq] at hmemCov
              have hst : execFastStackStore { irSt.vm with cu := irSt.vm.cu - 1 } irSt.stackWin w off (sext32To64 imm) =
                  some (writeRegionBytes irSt.vm.mem .stack (irSt.vm.mem.stack.data.size - (-(hinv.delta + off.toInt)).toNat) w (sext32To64 imm)) := by
                rw [fastStackStore_eq_slow _ _ hirValid1.2]
                change irSt.vm.mem.store w (irSt.vm.getReg 10 + sextInt64 off.toInt) (sext32To64 imm) = _
                rw [hinv.r10Eq]
                exact directStack_store_eq irSt.vm.mem w hinv.delta off (sext32To64 imm) env.requiredStackBytes
                  hinv.stackVa hinv.stackLt hinv.stackReq (hinv.stackWr hmemCov.2) hmemCov.1.1 hmemCov.1.2
              have hstepIr : stepIr prog sys irSt =
                  .cont { irSt with
                    vm := { irSt.vm with
                      cu := irSt.vm.cu - 1,
                      mem := writeRegionBytes irSt.vm.mem .stack (irSt.vm.mem.stack.data.size - (-(hinv.delta + off.toInt)).toNat) w (sext32To64 imm),
                      pc := irSt.vm.pc + 1 } } := by
                simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, hst]
              have hstepFc : stepFastClone prog env irSt.vm =
                  .cont { irSt.vm with
                    cu := irSt.vm.cu - 1,
                    mem := writeRegionBytes irSt.vm.mem .stack (irSt.vm.mem.stack.data.size - (-(hinv.delta + off.toInt)).toNat) w (sext32To64 imm),
                    pc := irSt.vm.pc + 1 } := by
                simp only [stepFastClone, hgetD, hop]
              rw [hstepFc, hstepIr]
              exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                (fastCloneInv_with_mem hinv (irSt.vm.cu - 1) (memLayoutEq_writeRegionBytes _ _ _ _ _) hnextLt hdelNext)
                (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
            | checkedWindow baseW minOff span wr body =>
              simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs,
                List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq, beq_iff_eq] at hslot
              obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
              have hvw : ∀ lw, checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr = some lw →
                  WinValid { irSt.vm with cu := irSt.vm.cu - 1 } lw :=
                fun lw hlw => checkWindow_valid { irSt.vm with cu := irSt.vm.cu - 1 } baseW minOff span wr hlw
              cases body with
              | load w dst base off =>
                simp only [opWritesRegR, beq_eq_false_iff_ne] at hnotW1
                simp only [r10DeltaAfter, opWritesRegR] at hr10After
                have hne10 : dst ≠ 10 := by
                  by_cases h10 : dst == 10
                  · simp [h10] at hr10After
                  · exact fun heq => h10 (beq_iff_eq.mpr heq)
                have hr10Eq : d' = hinv.delta := by
                  have h10f : (dst == 10) = false := beq_eq_false_iff_ne.mpr hne10
                  simp only [h10f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr10After
                  exact hr10After.symm
                subst hr10Eq
                simp only [opMemAccessSpec] at hmemCov
                have hldEq : fastCloneLoad { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off =
                    execFastMemLoad { irSt.vm with cu := irSt.vm.cu - 1 }
                      (checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr) w base off := by
                  rw [fastMemLoad_eq_slow _ _ hvw]
                  exact fastCloneLoad_eq_slow hinv hinLt w base off hmemCov
                cases hld : fastCloneLoad { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off with
                | none =>
                  have hstepIr : stepIr prog sys irSt = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepFastMemOp]
                    change (match execFastMemLoad { irSt.vm with cu := irSt.vm.cu - 1 }
                      (checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr) w base off with
                      | none => _ | some _ => _) = _
                    rw [← hldEq, hld]
                  have hstepFc : stepFastClone prog env irSt.vm = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepFastClone, hgetD, hop, stepFastCloneMemBody, hld]
                  rw [hstepFc, hstepIr]
                  exact ⟨rfl, fun _ h => nomatch h⟩
                | some v =>
                  have hstepIr : stepIr prog sys irSt =
                      .cont ({ irSt with
                        vm := { irSt.vm with cu := irSt.vm.cu - 1 },
                        win := checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr }.setReg dst v (irSt.vm.pc + 1)) := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepFastMemOp]
                    change (match execFastMemLoad { irSt.vm with cu := irSt.vm.cu - 1 }
                      (checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr) w base off with
                      | none => _ | some _ => _) = _
                    rw [← hldEq, hld]; rfl
                  have hstepFc : stepFastClone prog env irSt.vm =
                      .cont { ({ irSt.vm with cu := irSt.vm.cu - 1 }).setReg dst v with pc := irSt.vm.pc + 1 } := by
                    simp only [stepFastClone, hgetD, hop, stepFastCloneMemBody, hld]
                  rw [hstepFc, hstepIr]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_setReg_ne1_ne10 hinv (irSt.vm.cu - 1) dst v hnotW1 hne10 hnextLt hdelNext)
                    (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
              | storeReg w base src off =>
                simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hr10After
                subst hr10After
                simp only [opMemAccessSpec] at hmemCov
                have hstSlow := fastCloneStore_eq_slow hinv hinLt w base off (irSt.vm.getReg src) hmemCov
                have hstEq : fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off (irSt.vm.getReg src) =
                    execFastMemStore { irSt.vm with cu := irSt.vm.cu - 1 }
                      (checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr) w base off (irSt.vm.getReg src) := by
                  rw [fastMemStore_eq_slow _ _ hvw]; exact hstSlow
                cases hst : fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off (irSt.vm.getReg src) with
                | none =>
                  have hstepIr : stepIr prog sys irSt = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepFastMemOp]
                    change (match execFastMemStore { irSt.vm with cu := irSt.vm.cu - 1 }
                      (checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr) w base off (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [← hstEq, hst]
                  have hstepFc : stepFastClone prog env irSt.vm = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepFastClone, hgetD, hop, stepFastCloneMemBody]
                    change (match fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [hst]
                  rw [hstepFc, hstepIr]
                  exact ⟨rfl, fun _ h => nomatch h⟩
                | some mem' =>
                  have hlay : MemLayoutEq irSt.vm.mem mem' :=
                    memLayoutEq_guestMem_store (by rw [← hstSlow]; exact hst)
                  have hstepIr : stepIr prog sys irSt =
                      .cont { irSt with
                        vm := { irSt.vm with cu := irSt.vm.cu - 1, mem := mem', pc := irSt.vm.pc + 1 },
                        win := checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepFastMemOp]
                    change (match execFastMemStore { irSt.vm with cu := irSt.vm.cu - 1 }
                      (checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr) w base off (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [← hstEq, hst]; rfl
                  have hstepFc : stepFastClone prog env irSt.vm =
                      .cont { irSt.vm with cu := irSt.vm.cu - 1, mem := mem', pc := irSt.vm.pc + 1 } := by
                    simp only [stepFastClone, hgetD, hop, stepFastCloneMemBody]
                    change (match fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [hst]
                  rw [hstepFc, hstepIr]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_with_mem hinv (irSt.vm.cu - 1) hlay hnextLt hdelNext)
                    (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
              | storeImm w base off imm =>
                simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hr10After
                subst hr10After
                simp only [opMemAccessSpec] at hmemCov
                have hstSlow := fastCloneStore_eq_slow hinv hinLt w base off (sext32To64 imm) hmemCov
                have hstEq : fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off (sext32To64 imm) =
                    execFastMemStore { irSt.vm with cu := irSt.vm.cu - 1 }
                      (checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr) w base off (sext32To64 imm) := by
                  rw [fastMemStore_eq_slow _ _ hvw]; exact hstSlow
                cases hst : fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off (sext32To64 imm) with
                | none =>
                  have hstepIr : stepIr prog sys irSt = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepFastMemOp]
                    change (match execFastMemStore { irSt.vm with cu := irSt.vm.cu - 1 }
                      (checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr) w base off (sext32To64 imm) with
                      | none => _ | some _ => _) = _
                    rw [← hstEq, hst]
                  have hstepFc : stepFastClone prog env irSt.vm = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepFastClone, hgetD, hop, stepFastCloneMemBody, hst]
                  rw [hstepFc, hstepIr]
                  exact ⟨rfl, fun _ h => nomatch h⟩
                | some mem' =>
                  have hlay : MemLayoutEq irSt.vm.mem mem' :=
                    memLayoutEq_guestMem_store (by rw [← hstSlow]; exact hst)
                  have hstepIr : stepIr prog sys irSt =
                      .cont { irSt with
                        vm := { irSt.vm with cu := irSt.vm.cu - 1, mem := mem', pc := irSt.vm.pc + 1 },
                        win := checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepFastMemOp]
                    change (match execFastMemStore { irSt.vm with cu := irSt.vm.cu - 1 }
                      (checkWindow irSt.vm.mem baseW (irSt.vm.getReg baseW) minOff span wr) w base off (sext32To64 imm) with
                      | none => _ | some _ => _) = _
                    rw [← hstEq, hst]; rfl
                  have hstepFc : stepFastClone prog env irSt.vm =
                      .cont { irSt.vm with cu := irSt.vm.cu - 1, mem := mem', pc := irSt.vm.pc + 1 } := by
                    simp only [stepFastClone, hgetD, hop, stepFastCloneMemBody, hst]
                  rw [hstepFc, hstepIr]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_with_mem hinv (irSt.vm.cu - 1) hlay hnextLt hdelNext)
                    (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
            | fastMemLoad w dst base off =>
              simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs,
                List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq, beq_iff_eq] at hslot
              obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
              simp only [opWritesRegR, beq_eq_false_iff_ne] at hnotW1
              simp only [r10DeltaAfter, opWritesRegR] at hr10After
              have hne10 : dst ≠ 10 := by
                by_cases h10 : dst == 10
                · simp [h10] at hr10After
                · exact fun heq => h10 (beq_iff_eq.mpr heq)
              have hr10Eq : d' = hinv.delta := by
                have h10f : (dst == 10) = false := beq_eq_false_iff_ne.mpr hne10
                simp only [h10f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr10After
                exact hr10After.symm
              subst hr10Eq
              simp only [opMemAccessSpec] at hmemCov
              have hldEq : fastCloneLoad { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off =
                  execFastMemLoad { irSt.vm with cu := irSt.vm.cu - 1 } irSt.win w base off := by
                rw [fastMemLoad_eq_slow _ _ hirValid1.1]
                exact fastCloneLoad_eq_slow hinv hinLt w base off hmemCov
              cases hld : fastCloneLoad { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off with
              | none =>
                have hstepIr : stepIr prog sys irSt = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepFastMemOp, ← hldEq, hld]
                have hstepFc : stepFastClone prog env irSt.vm = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                  simp only [stepFastClone, hgetD, hop, stepFastCloneMemBody, hld]
                rw [hstepFc, hstepIr]
                exact ⟨rfl, fun _ h => nomatch h⟩
              | some v =>
                have hstepIr : stepIr prog sys irSt =
                    .cont ({ irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } }.setReg dst v (irSt.vm.pc + 1)) := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepFastMemOp, ← hldEq, hld]
                have hstepFc : stepFastClone prog env irSt.vm =
                    .cont { ({ irSt.vm with cu := irSt.vm.cu - 1 }).setReg dst v with pc := irSt.vm.pc + 1 } := by
                  simp only [stepFastClone, hgetD, hop, stepFastCloneMemBody, hld]
                rw [hstepFc, hstepIr]
                exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                  rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                  (fastCloneInv_setReg_ne1_ne10 hinv (irSt.vm.cu - 1) dst v hnotW1 hne10 hnextLt hdelNext)
                  (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
            | fastMemStoreReg w base src off =>
              simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs,
                List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq, beq_iff_eq] at hslot
              obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
              simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hr10After
              subst hr10After
              simp only [opMemAccessSpec] at hmemCov
              have hstSlow := fastCloneStore_eq_slow hinv hinLt w base off (irSt.vm.getReg src) hmemCov
              have hstEq : fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off (irSt.vm.getReg src) =
                  execFastMemStore { irSt.vm with cu := irSt.vm.cu - 1 } irSt.win w base off (irSt.vm.getReg src) := by
                rw [fastMemStore_eq_slow _ _ hirValid1.1]; exact hstSlow
              cases hst : fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off (irSt.vm.getReg src) with
              | none =>
                have hstepIr : stepIr prog sys irSt = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepFastMemOp]
                  change (match execFastMemStore { irSt.vm with cu := irSt.vm.cu - 1 } irSt.win w base off (irSt.vm.getReg src) with
                    | none => _ | some _ => _) = _
                  rw [← hstEq, hst]
                have hstepFc : stepFastClone prog env irSt.vm = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                  simp only [stepFastClone, hgetD, hop, stepFastCloneMemBody]
                  change (match fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off (irSt.vm.getReg src) with
                    | none => _ | some _ => _) = _
                  rw [hst]
                rw [hstepFc, hstepIr]
                exact ⟨rfl, fun _ h => nomatch h⟩
              | some mem' =>
                have hlay : MemLayoutEq irSt.vm.mem mem' :=
                  memLayoutEq_guestMem_store (by rw [← hstSlow]; exact hst)
                have hstepIr : stepIr prog sys irSt =
                    .cont { irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1, mem := mem', pc := irSt.vm.pc + 1 } } := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepFastMemOp]
                  change (match execFastMemStore { irSt.vm with cu := irSt.vm.cu - 1 } irSt.win w base off (irSt.vm.getReg src) with
                    | none => _ | some _ => _) = _
                  rw [← hstEq, hst]
                have hstepFc : stepFastClone prog env irSt.vm =
                    .cont { irSt.vm with cu := irSt.vm.cu - 1, mem := mem', pc := irSt.vm.pc + 1 } := by
                  simp only [stepFastClone, hgetD, hop, stepFastCloneMemBody]
                  change (match fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off (irSt.vm.getReg src) with
                    | none => _ | some _ => _) = _
                  rw [hst]
                rw [hstepFc, hstepIr]
                exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                  rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                  (fastCloneInv_with_mem hinv (irSt.vm.cu - 1) hlay hnextLt hdelNext)
                  (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
            | fastMemStoreImm w base off imm =>
              simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs,
                List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                decide_eq_true_eq, beq_iff_eq] at hslot
              obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
              simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hr10After
              subst hr10After
              simp only [opMemAccessSpec] at hmemCov
              have hstSlow := fastCloneStore_eq_slow hinv hinLt w base off (sext32To64 imm) hmemCov
              have hstEq : fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off (sext32To64 imm) =
                  execFastMemStore { irSt.vm with cu := irSt.vm.cu - 1 } irSt.win w base off (sext32To64 imm) := by
                rw [fastMemStore_eq_slow _ _ hirValid1.1]; exact hstSlow
              cases hst : fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w base off (sext32To64 imm) with
              | none =>
                have hstepIr : stepIr prog sys irSt = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepFastMemOp, ← hstEq, hst]
                have hstepFc : stepFastClone prog env irSt.vm = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                  simp only [stepFastClone, hgetD, hop, stepFastCloneMemBody, hst]
                rw [hstepFc, hstepIr]
                exact ⟨rfl, fun _ h => nomatch h⟩
              | some mem' =>
                have hlay : MemLayoutEq irSt.vm.mem mem' :=
                  memLayoutEq_guestMem_store (by rw [← hstSlow]; exact hst)
                have hstepIr : stepIr prog sys irSt =
                    .cont { irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1, mem := mem', pc := irSt.vm.pc + 1 } } := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepFastMemOp, ← hstEq, hst]
                have hstepFc : stepFastClone prog env irSt.vm =
                    .cont { irSt.vm with cu := irSt.vm.cu - 1, mem := mem', pc := irSt.vm.pc + 1 } := by
                  simp only [stepFastClone, hgetD, hop, stepFastCloneMemBody, hst]
                rw [hstepFc, hstepIr]
                exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                  rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                  (fastCloneInv_with_mem hinv (irSt.vm.cu - 1) hlay hnextLt hdelNext)
                  (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
            | sbpf insn =>
              cases insn with
              | callImm _ | callSyscall _ | callReg _ =>
                simp [opAllowedInFastClone] at hallow
              | exit =>
                have hfr0 : ¬ (irSt.vm.frames.size > 0) := by simp [hinv.framesEmpty]
                have hstepIr : stepIr prog sys irSt = .halt .ok { irSt.vm with cu := irSt.vm.cu - 1 } := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, hfr0]
                have hstepFc : stepFastClone prog env irSt.vm = .halt .ok { irSt.vm with cu := irSt.vm.cu - 1 } := by
                  simp only [stepFastClone, hgetD, hop]
                rw [hstepFc, hstepIr]
                exact ⟨rfl, fun _ h => nomatch h⟩
              | alu64Imm aop dst imm =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
                simp only [opWritesRegR, beq_eq_false_iff_ne] at hnotW1
                by_cases hbump : aop = .add ∧ dst = 10
                · obtain ⟨rfl, rfl⟩ := hbump
                  simp only [r10DeltaAfter, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hr10After
                  subst hr10After
                  have hstepIr : stepIr prog sys irSt =
                      .cont ({ irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } }.setReg 10
                        (irSt.vm.getReg 10 + sext32To64 imm) (irSt.vm.pc + 1)) := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, evalAlu64, Insn.slots]; rfl
                  have hstepFc : stepFastClone prog env irSt.vm =
                      .cont { ({ irSt.vm with cu := irSt.vm.cu - 1 }).setReg 10
                        (irSt.vm.getReg 10 + sext32To64 imm) with pc := irSt.vm.pc + 1 } := by
                    simp only [stepFastClone, hgetD, hop, evalAlu64, Insn.slots]; rfl
                  rw [hstepFc, hstepIr]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_bumpR10 hinv (irSt.vm.cu - 1) imm hnextLt hdelNext)
                    (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
                · have hne10 : dst ≠ 10 := by
                    intro h10; subst h10
                    cases aop with
                    | add => exact hbump ⟨rfl, rfl⟩
                    | _ => simp [r10DeltaAfter, opWritesRegR] at hr10After
                  have hr10Eq : d' = hinv.delta := by
                    have h10f : (dst == 10) = false := beq_eq_false_iff_ne.mpr hne10
                    cases aop <;> simp only [r10DeltaAfter, opWritesRegR, h10f, Bool.false_eq_true,
                      ↓reduceIte, Option.some.injEq] at hr10After <;> exact hr10After.symm
                  subst hr10Eq
                  cases hev : evalAlu64 prog.version aop true (irSt.vm.getReg dst) (sext32To64 imm) with
                  | none =>
                    have hstepIr : stepIr prog sys irSt = .halt .divByZeroOrOverflow { irSt.vm with cu := irSt.vm.cu - 1 } := by
                      simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr]
                      change (match evalAlu64 prog.version aop true (irSt.vm.getReg dst) (sext32To64 imm) with
                        | none => _ | some _ => _) = _
                      rw [hev]
                    have hstepFc : stepFastClone prog env irSt.vm = .halt .divByZeroOrOverflow { irSt.vm with cu := irSt.vm.cu - 1 } := by
                      simp only [stepFastClone, hgetD, hop]
                      change (match evalAlu64 prog.version aop true (irSt.vm.getReg dst) (sext32To64 imm) with
                        | none => _ | some _ => _) = _
                      rw [hev]
                    rw [hstepFc, hstepIr]
                    exact ⟨rfl, fun _ h => nomatch h⟩
                  | some v =>
                    have hstepIr : stepIr prog sys irSt =
                        .cont ({ irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } }.setReg dst v (irSt.vm.pc + 1)) := by
                      simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]
                      change (match evalAlu64 prog.version aop true (irSt.vm.getReg dst) (sext32To64 imm) with
                        | none => _ | some _ => _) = _
                      rw [hev]
                    have hstepFc : stepFastClone prog env irSt.vm =
                        .cont { ({ irSt.vm with cu := irSt.vm.cu - 1 }).setReg dst v with pc := irSt.vm.pc + 1 } := by
                      simp only [stepFastClone, hgetD, hop, Insn.slots]
                      change (match evalAlu64 prog.version aop true (irSt.vm.getReg dst) (sext32To64 imm) with
                        | none => _ | some _ => _) = _
                      rw [hev]
                    rw [hstepFc, hstepIr]
                    exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                      rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                      (fastCloneInv_setReg_ne1_ne10 hinv (irSt.vm.cu - 1) dst v hnotW1 hne10 hnextLt hdelNext)
                      (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
              | alu64Reg aop dst src =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
                simp only [opWritesRegR, beq_eq_false_iff_ne] at hnotW1
                simp only [r10DeltaAfter, opWritesRegR] at hr10After
                have hne10 : dst ≠ 10 := by
                  by_cases h10 : dst == 10
                  · simp [h10] at hr10After
                  · exact fun heq => h10 (beq_iff_eq.mpr heq)
                have hr10Eq : d' = hinv.delta := by
                  have h10f : (dst == 10) = false := beq_eq_false_iff_ne.mpr hne10
                  simp only [h10f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr10After
                  exact hr10After.symm
                subst hr10Eq
                cases hev : evalAlu64 prog.version aop false (irSt.vm.getReg dst) (irSt.vm.getReg src) with
                | none =>
                  have hstepIr : stepIr prog sys irSt = .halt .divByZeroOrOverflow { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr]
                    change (match evalAlu64 prog.version aop false (irSt.vm.getReg dst) (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [hev]
                  have hstepFc : stepFastClone prog env irSt.vm = .halt .divByZeroOrOverflow { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepFastClone, hgetD, hop]
                    change (match evalAlu64 prog.version aop false (irSt.vm.getReg dst) (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [hev]
                  rw [hstepFc, hstepIr]
                  exact ⟨rfl, fun _ h => nomatch h⟩
                | some v =>
                  have hstepIr : stepIr prog sys irSt =
                      .cont ({ irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } }.setReg dst v (irSt.vm.pc + 1)) := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]
                    change (match evalAlu64 prog.version aop false (irSt.vm.getReg dst) (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [hev]
                  have hstepFc : stepFastClone prog env irSt.vm =
                      .cont { ({ irSt.vm with cu := irSt.vm.cu - 1 }).setReg dst v with pc := irSt.vm.pc + 1 } := by
                    simp only [stepFastClone, hgetD, hop, Insn.slots]
                    change (match evalAlu64 prog.version aop false (irSt.vm.getReg dst) (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [hev]
                  rw [hstepFc, hstepIr]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_setReg_ne1_ne10 hinv (irSt.vm.cu - 1) dst v hnotW1 hne10 hnextLt hdelNext)
                    (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
              | alu32Imm aop dst imm =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
                simp only [opWritesRegR, beq_eq_false_iff_ne] at hnotW1
                simp only [r10DeltaAfter, opWritesRegR] at hr10After
                have hne10 : dst ≠ 10 := by
                  by_cases h10 : dst == 10
                  · simp [h10] at hr10After
                  · exact fun heq => h10 (beq_iff_eq.mpr heq)
                have hr10Eq : d' = hinv.delta := by
                  have h10f : (dst == 10) = false := beq_eq_false_iff_ne.mpr hne10
                  simp only [h10f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr10After
                  exact hr10After.symm
                subst hr10Eq
                cases hev : evalAlu32 prog.version aop true (irSt.vm.getReg dst) (sext32To64 imm) with
                | none =>
                  have hstepIr : stepIr prog sys irSt = .halt .divByZeroOrOverflow { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr]
                    change (match evalAlu32 prog.version aop true (irSt.vm.getReg dst) (sext32To64 imm) with
                      | none => _ | some _ => _) = _
                    rw [hev]
                  have hstepFc : stepFastClone prog env irSt.vm = .halt .divByZeroOrOverflow { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepFastClone, hgetD, hop]
                    change (match evalAlu32 prog.version aop true (irSt.vm.getReg dst) (sext32To64 imm) with
                      | none => _ | some _ => _) = _
                    rw [hev]
                  rw [hstepFc, hstepIr]
                  exact ⟨rfl, fun _ h => nomatch h⟩
                | some v =>
                  have hstepIr : stepIr prog sys irSt =
                      .cont ({ irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } }.setReg dst v (irSt.vm.pc + 1)) := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]
                    change (match evalAlu32 prog.version aop true (irSt.vm.getReg dst) (sext32To64 imm) with
                      | none => _ | some _ => _) = _
                    rw [hev]
                  have hstepFc : stepFastClone prog env irSt.vm =
                      .cont { ({ irSt.vm with cu := irSt.vm.cu - 1 }).setReg dst v with pc := irSt.vm.pc + 1 } := by
                    simp only [stepFastClone, hgetD, hop, Insn.slots]
                    change (match evalAlu32 prog.version aop true (irSt.vm.getReg dst) (sext32To64 imm) with
                      | none => _ | some _ => _) = _
                    rw [hev]
                  rw [hstepFc, hstepIr]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_setReg_ne1_ne10 hinv (irSt.vm.cu - 1) dst v hnotW1 hne10 hnextLt hdelNext)
                    (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
              | alu32Reg aop dst src =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
                simp only [opWritesRegR, beq_eq_false_iff_ne] at hnotW1
                simp only [r10DeltaAfter, opWritesRegR] at hr10After
                have hne10 : dst ≠ 10 := by
                  by_cases h10 : dst == 10
                  · simp [h10] at hr10After
                  · exact fun heq => h10 (beq_iff_eq.mpr heq)
                have hr10Eq : d' = hinv.delta := by
                  have h10f : (dst == 10) = false := beq_eq_false_iff_ne.mpr hne10
                  simp only [h10f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr10After
                  exact hr10After.symm
                subst hr10Eq
                cases hev : evalAlu32 prog.version aop false (irSt.vm.getReg dst) (irSt.vm.getReg src) with
                | none =>
                  have hstepIr : stepIr prog sys irSt = .halt .divByZeroOrOverflow { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr]
                    change (match evalAlu32 prog.version aop false (irSt.vm.getReg dst) (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [hev]
                  have hstepFc : stepFastClone prog env irSt.vm = .halt .divByZeroOrOverflow { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepFastClone, hgetD, hop]
                    change (match evalAlu32 prog.version aop false (irSt.vm.getReg dst) (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [hev]
                  rw [hstepFc, hstepIr]
                  exact ⟨rfl, fun _ h => nomatch h⟩
                | some v =>
                  have hstepIr : stepIr prog sys irSt =
                      .cont ({ irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } }.setReg dst v (irSt.vm.pc + 1)) := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]
                    change (match evalAlu32 prog.version aop false (irSt.vm.getReg dst) (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [hev]
                  have hstepFc : stepFastClone prog env irSt.vm =
                      .cont { ({ irSt.vm with cu := irSt.vm.cu - 1 }).setReg dst v with pc := irSt.vm.pc + 1 } := by
                    simp only [stepFastClone, hgetD, hop, Insn.slots]
                    change (match evalAlu32 prog.version aop false (irSt.vm.getReg dst) (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [hev]
                  rw [hstepFc, hstepIr]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_setReg_ne1_ne10 hinv (irSt.vm.cu - 1) dst v hnotW1 hne10 hnextLt hdelNext)
                    (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
              | endian k dst =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
                simp only [opWritesRegR, beq_eq_false_iff_ne] at hnotW1
                simp only [r10DeltaAfter, opWritesRegR] at hr10After
                have hne10 : dst ≠ 10 := by
                  by_cases h10 : dst == 10
                  · simp [h10] at hr10After
                  · exact fun heq => h10 (beq_iff_eq.mpr heq)
                have hr10Eq : d' = hinv.delta := by
                  have h10f : (dst == 10) = false := beq_eq_false_iff_ne.mpr hne10
                  simp only [h10f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr10After
                  exact hr10After.symm
                subst hr10Eq
                have hstepIr : stepIr prog sys irSt =
                    .cont ({ irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } }.setReg dst
                      (evalEndian k (irSt.vm.getReg dst)) (irSt.vm.pc + 1)) := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]; rfl
                have hstepFc : stepFastClone prog env irSt.vm =
                    .cont { ({ irSt.vm with cu := irSt.vm.cu - 1 }).setReg dst
                      (evalEndian k (irSt.vm.getReg dst)) with pc := irSt.vm.pc + 1 } := by
                  simp only [stepFastClone, hgetD, hop, Insn.slots]; rfl
                rw [hstepFc, hstepIr]
                exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                  rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                  (fastCloneInv_setReg_ne1_ne10 hinv (irSt.vm.cu - 1) dst _ hnotW1 hne10 hnextLt hdelNext)
                  (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
              | lddw dst imm =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
                simp only [opWritesRegR, beq_eq_false_iff_ne] at hnotW1
                simp only [r10DeltaAfter, opWritesRegR] at hr10After
                have hne10 : dst ≠ 10 := by
                  by_cases h10 : dst == 10
                  · simp [h10] at hr10After
                  · exact fun heq => h10 (beq_iff_eq.mpr heq)
                have hr10Eq : d' = hinv.delta := by
                  have h10f : (dst == 10) = false := beq_eq_false_iff_ne.mpr hne10
                  simp only [h10f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr10After
                  exact hr10After.symm
                subst hr10Eq
                have hstepIr : stepIr prog sys irSt =
                    .cont ({ irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } }.setReg dst imm (irSt.vm.pc + 2)) := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]
                have hstepFc : stepFastClone prog env irSt.vm =
                    .cont { ({ irSt.vm with cu := irSt.vm.cu - 1 }).setReg dst imm with pc := irSt.vm.pc + 2 } := by
                  simp only [stepFastClone, hgetD, hop, Insn.slots]
                rw [hstepFc, hstepIr]
                exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                  rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                  (fastCloneInv_setReg_ne1_ne10 hinv (irSt.vm.cu - 1) dst imm hnotW1 hne10 hnextLt hdelNext)
                  (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
              | ldx w dst src off =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
                simp only [opWritesRegR, beq_eq_false_iff_ne] at hnotW1
                simp only [r10DeltaAfter, opWritesRegR] at hr10After
                have hne10 : dst ≠ 10 := by
                  by_cases h10 : dst == 10
                  · simp [h10] at hr10After
                  · exact fun heq => h10 (beq_iff_eq.mpr heq)
                have hr10Eq : d' = hinv.delta := by
                  have h10f : (dst == 10) = false := beq_eq_false_iff_ne.mpr hne10
                  simp only [h10f, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hr10After
                  exact hr10After.symm
                subst hr10Eq
                simp only [opMemAccessSpec] at hmemCov
                have hldEq := fastCloneLoad_eq_slow hinv hinLt w src off hmemCov
                cases hld : fastCloneLoad { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w src off with
                | none =>
                  have hstepIr : stepIr prog sys irSt = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr]
                    change (match ({ irSt.vm with cu := irSt.vm.cu - 1 } : VmState).mem.load w
                      (({ irSt.vm with cu := irSt.vm.cu - 1 } : VmState).getReg src + sextInt64 off.toInt) with
                      | none => _ | some _ => _) = _
                    rw [← hldEq, hld]
                  have hstepFc : stepFastClone prog env irSt.vm = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepFastClone, hgetD, hop, hld]
                  rw [hstepFc, hstepIr]
                  exact ⟨rfl, fun _ h => nomatch h⟩
                | some v =>
                  have hstepIr : stepIr prog sys irSt =
                      .cont ({ irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1 } }.setReg dst v (irSt.vm.pc + 1)) := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]
                    change (match ({ irSt.vm with cu := irSt.vm.cu - 1 } : VmState).mem.load w
                      (({ irSt.vm with cu := irSt.vm.cu - 1 } : VmState).getReg src + sextInt64 off.toInt) with
                      | none => _ | some _ => _) = _
                    rw [← hldEq, hld]
                  have hstepFc : stepFastClone prog env irSt.vm =
                      .cont { ({ irSt.vm with cu := irSt.vm.cu - 1 }).setReg dst v with pc := irSt.vm.pc + 1 } := by
                    simp only [stepFastClone, hgetD, hop, Insn.slots, hld]
                  rw [hstepFc, hstepIr]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_setReg_ne1_ne10 hinv (irSt.vm.cu - 1) dst v hnotW1 hne10 hnextLt hdelNext)
                    (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
              | stx w dst src off =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
                simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hr10After
                subst hr10After
                simp only [opMemAccessSpec] at hmemCov
                have hstEq := fastCloneStore_eq_slow hinv hinLt w dst off (irSt.vm.getReg src) hmemCov
                cases hst : fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w dst off (irSt.vm.getReg src) with
                | none =>
                  have hstepIr : stepIr prog sys irSt = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr]
                    change (match ({ irSt.vm with cu := irSt.vm.cu - 1 } : VmState).mem.store w
                      (({ irSt.vm with cu := irSt.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt) (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [← hstEq, hst]
                  have hstepFc : stepFastClone prog env irSt.vm = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepFastClone, hgetD, hop]
                    change (match fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w dst off (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [hst]
                  rw [hstepFc, hstepIr]
                  exact ⟨rfl, fun _ h => nomatch h⟩
                | some mem' =>
                  have hlay : MemLayoutEq irSt.vm.mem mem' :=
                    memLayoutEq_guestMem_store (by rw [← hstEq]; exact hst)
                  have hstepIr : stepIr prog sys irSt =
                      .cont { irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1, mem := mem', pc := irSt.vm.pc + 1 } } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]
                    change (match ({ irSt.vm with cu := irSt.vm.cu - 1 } : VmState).mem.store w
                      (({ irSt.vm with cu := irSt.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt) (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [← hstEq, hst]
                  have hstepFc : stepFastClone prog env irSt.vm =
                      .cont { irSt.vm with cu := irSt.vm.cu - 1, mem := mem', pc := irSt.vm.pc + 1 } := by
                    simp only [stepFastClone, hgetD, hop, Insn.slots]
                    change (match fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w dst off (irSt.vm.getReg src) with
                      | none => _ | some _ => _) = _
                    rw [hst]
                  rw [hstepFc, hstepIr]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_with_mem hinv (irSt.vm.cu - 1) hlay hnextLt hdelNext)
                    (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
              | stImm w dst off imm =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
                simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hr10After
                subst hr10After
                simp only [opMemAccessSpec] at hmemCov
                have hstEq := fastCloneStore_eq_slow hinv hinLt w dst off (sext32To64 imm) hmemCov
                cases hst : fastCloneStore { irSt.vm with cu := irSt.vm.cu - 1 } hinv.delta w dst off (sext32To64 imm) with
                | none =>
                  have hstepIr : stepIr prog sys irSt = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr]
                    change (match ({ irSt.vm with cu := irSt.vm.cu - 1 } : VmState).mem.store w
                      (({ irSt.vm with cu := irSt.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt) (sext32To64 imm) with
                      | none => _ | some _ => _) = _
                    rw [← hstEq, hst]
                  have hstepFc : stepFastClone prog env irSt.vm = .halt .accessViolation { irSt.vm with cu := irSt.vm.cu - 1 } := by
                    simp only [stepFastClone, hgetD, hop, hst]
                  rw [hstepFc, hstepIr]
                  exact ⟨rfl, fun _ h => nomatch h⟩
                | some mem' =>
                  have hlay : MemLayoutEq irSt.vm.mem mem' :=
                    memLayoutEq_guestMem_store (by rw [← hstEq]; exact hst)
                  have hstepIr : stepIr prog sys irSt =
                      .cont { irSt with vm := { irSt.vm with cu := irSt.vm.cu - 1, mem := mem', pc := irSt.vm.pc + 1 } } := by
                    simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]
                    change (match ({ irSt.vm with cu := irSt.vm.cu - 1 } : VmState).mem.store w
                      (({ irSt.vm with cu := irSt.vm.cu - 1 } : VmState).getReg dst + sextInt64 off.toInt) (sext32To64 imm) with
                      | none => _ | some _ => _) = _
                    rw [← hstEq, hst]
                  have hstepFc : stepFastClone prog env irSt.vm =
                      .cont { irSt.vm with cu := irSt.vm.cu - 1, mem := mem', pc := irSt.vm.pc + 1 } := by
                    simp only [stepFastClone, hgetD, hop, Insn.slots, hst]
                  rw [hstepFc, hstepIr]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_with_mem hinv (irSt.vm.cu - 1) hlay hnextLt hdelNext)
                    (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
              | ja off =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨hpcLt', hnextLt⟩, hdelNext⟩, hmaxNext⟩ := hslot
                simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hr10After
                subst hr10After
                have hstepIr : stepIr prog sys irSt =
                    .cont (IrState.clearWins { irSt.vm with cu := irSt.vm.cu - 1, pc := jumpTargetPc irSt.vm.pc off }) := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr]
                have hstepFc : stepFastClone prog env irSt.vm =
                    .cont { irSt.vm with cu := irSt.vm.cu - 1, pc := jumpTargetPc irSt.vm.pc off } := by
                  simp only [stepFastClone, hgetD, hop]
                rw [hstepFc, hstepIr]
                exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                  rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                  (fastCloneInv_with_cu_pc hinv (irSt.vm.cu - 1) hnextLt hdelNext)
                  (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega) (by dsimp only [IrState.setReg, IrState.clearWins, VmState.setReg]; omega)
              | jcc64Imm cond dst off imm =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩, ⟨⟨⟨hf1, hf2⟩, hf3⟩, hf4⟩⟩ := hslot
                simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hr10After
                subst hr10After
                let taken := evalJcc64 cond (irSt.vm.getReg dst) (sext32To64 imm)
                let nextPc := if taken then jumpTargetPc irSt.vm.pc off else irSt.vm.pc + 1
                have hstepIr : stepIr prog sys irSt =
                    .cont (IrState.clearWins { irSt.vm with cu := irSt.vm.cu - 1, pc := nextPc }) := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]; rfl
                have hstepFc : stepFastClone prog env irSt.vm =
                    .cont { irSt.vm with cu := irSt.vm.cu - 1, pc := nextPc } := by
                  simp only [stepFastClone, hgetD, hop, Insn.slots]; rfl
                rw [hstepFc, hstepIr]
                by_cases htk : taken = true
                · have hnp : nextPc = jumpTargetPc irSt.vm.pc off := by simp [nextPc, htk]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_with_cu_pc hinv (irSt.vm.cu - 1) (by rw [hnp]; exact ht2) (by rw [hnp]; exact ht3))
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                · have hnp : nextPc = irSt.vm.pc + 1 := by simp [nextPc, htk]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_with_cu_pc hinv (irSt.vm.cu - 1) (by rw [hnp]; exact hf2) (by rw [hnp]; exact hf3))
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
              | jcc64Reg cond dst src off =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩, ⟨⟨⟨hf1, hf2⟩, hf3⟩, hf4⟩⟩ := hslot
                simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hr10After
                subst hr10After
                let taken := evalJcc64 cond (irSt.vm.getReg dst) (irSt.vm.getReg src)
                let nextPc := if taken then jumpTargetPc irSt.vm.pc off else irSt.vm.pc + 1
                have hstepIr : stepIr prog sys irSt =
                    .cont (IrState.clearWins { irSt.vm with cu := irSt.vm.cu - 1, pc := nextPc }) := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]; rfl
                have hstepFc : stepFastClone prog env irSt.vm =
                    .cont { irSt.vm with cu := irSt.vm.cu - 1, pc := nextPc } := by
                  simp only [stepFastClone, hgetD, hop, Insn.slots]; rfl
                rw [hstepFc, hstepIr]
                by_cases htk : taken = true
                · have hnp : nextPc = jumpTargetPc irSt.vm.pc off := by simp [nextPc, htk]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_with_cu_pc hinv (irSt.vm.cu - 1) (by rw [hnp]; exact ht2) (by rw [hnp]; exact ht3))
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                · have hnp : nextPc = irSt.vm.pc + 1 := by simp [nextPc, htk]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_with_cu_pc hinv (irSt.vm.cu - 1) (by rw [hnp]; exact hf2) (by rw [hnp]; exact hf3))
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
              | jcc32Imm cond dst off imm =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩, ⟨⟨⟨hf1, hf2⟩, hf3⟩, hf4⟩⟩ := hslot
                simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hr10After
                subst hr10After
                let taken := evalJcc32 cond (irSt.vm.getReg dst) (sext32To64 imm)
                let nextPc := if taken then jumpTargetPc irSt.vm.pc off else irSt.vm.pc + 1
                have hstepIr : stepIr prog sys irSt =
                    .cont (IrState.clearWins { irSt.vm with cu := irSt.vm.cu - 1, pc := nextPc }) := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]; rfl
                have hstepFc : stepFastClone prog env irSt.vm =
                    .cont { irSt.vm with cu := irSt.vm.cu - 1, pc := nextPc } := by
                  simp only [stepFastClone, hgetD, hop, Insn.slots]; rfl
                rw [hstepFc, hstepIr]
                by_cases htk : taken = true
                · have hnp : nextPc = jumpTargetPc irSt.vm.pc off := by simp [nextPc, htk]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_with_cu_pc hinv (irSt.vm.cu - 1) (by rw [hnp]; exact ht2) (by rw [hnp]; exact ht3))
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                · have hnp : nextPc = irSt.vm.pc + 1 := by simp [nextPc, htk]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_with_cu_pc hinv (irSt.vm.cu - 1) (by rw [hnp]; exact hf2) (by rw [hnp]; exact hf3))
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
              | jcc32Reg cond dst src off =>
                simp only [opIsExit, Bool.false_eq_true, ↓reduceIte, opSuccPcs, insnSuccPcs,
                  List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
                  decide_eq_true_eq, beq_iff_eq] at hslot
                obtain ⟨⟨⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩, ⟨⟨⟨hf1, hf2⟩, hf3⟩, hf4⟩⟩ := hslot
                simp only [r10DeltaAfter, opWritesRegR, Bool.false_eq_true, ↓reduceIte,
                  Option.some.injEq] at hr10After
                subst hr10After
                let taken := evalJcc32 cond (irSt.vm.getReg dst) (irSt.vm.getReg src)
                let nextPc := if taken then jumpTargetPc irSt.vm.pc off else irSt.vm.pc + 1
                have hstepIr : stepIr prog sys irSt =
                    .cont (IrState.clearWins { irSt.vm with cu := irSt.vm.cu - 1, pc := nextPc }) := by
                  simp only [stepIr, hnotCuLe0, hnotPcGe, hop, ↓reduceIte, stepSbpfIr, Insn.slots]; rfl
                have hstepFc : stepFastClone prog env irSt.vm =
                    .cont { irSt.vm with cu := irSt.vm.cu - 1, pc := nextPc } := by
                  simp only [stepFastClone, hgetD, hop, Insn.slots]; rfl
                rw [hstepFc, hstepIr]
                by_cases htk : taken = true
                · have hnp : nextPc = jumpTargetPc irSt.vm.pc off := by simp [nextPc, htk]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_with_cu_pc hinv (irSt.vm.cu - 1) (by rw [hnp]; exact ht2) (by rw [hnp]; exact ht3))
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                · have hnp : nextPc = irSt.vm.pc + 1 := by simp [nextPc, htk]
                  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
                    rem n _ ((stepIr_preserves_valid prog sys hirValid).1 hstepIr)
                    (fastCloneInv_with_cu_pc hinv (irSt.vm.cu - 1) (by rw [hnp]; exact hf2) (by rw [hnp]; exact hf3))
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
                    (by simp only [IrState.clearWins, nextPc, htk, Bool.false_eq_true, ↓reduceIte]; omega)
      · simp [hcond] at hslot

/-- **Exact Hot-Clone Equivalence (`runSpecializedFastClone_exact`):**
    Whenever `checkEnvelopeSound prog env = true`, `env.requiredCu ≤ fuel`, and the 4-check
    entry guard `holdsEnvelope env st = true`, the zero-check hot clone `runSpecializedFastClone`
    is bit-for-bit identical to `runIrFuel prog sys fuel st` AND never hits `.outOfCompute`! -/
theorem runSpecializedFastClone_exact (prog : IrProg) (env : TraceEnvelope)
    (sys : SyscallHandler) (fuel : Nat) (st : VmState)
    (hsound : checkEnvelopeSound prog env = true)
    (hfuel : env.requiredCu ≤ fuel)
    (hholds : holdsEnvelope env st = true) :
    runSpecializedFastClone prog env st = runIrFuel prog sys fuel st ∧
    (∀ s, runSpecializedFastClone prog env st ≠ .halt .outOfCompute s) := by
  let ⟨hinv, ⟨hmaxLe, hcuGe, hinLt, hslots⟩⟩ := fastCloneInv_of_entry hsound hholds
  exact runSpecializedFastCloneLoop_eq_runIrState prog env sys hinLt hslots
    prog.numSlots fuel { vm := st } (irStateValid_init st) hinv
    (Nat.sub_le _ _) (by dsimp only; omega) (by dsimp only; omega)

/-- **Universal Bit-Exact Guarded Fast-Clone Soundness (`speculativeFastClone_exact`):**
    For ALL `prog`, ALL (possibly adversarial) `env : TraceEnvelope`, ALL `sys`, `fuel`, `st`,
    `runWithSpeculativeFastClone prog env sys fuel st = runIrFuel prog sys fuel st`! -/
theorem speculativeFastClone_exact (prog : IrProg) (env : TraceEnvelope)
    (sys : SyscallHandler) (fuel : Nat) (st : VmState) :
    runWithSpeculativeFastClone prog env sys fuel st = runIrFuel prog sys fuel st := by
  unfold runWithSpeculativeFastClone
  by_cases hguard : (checkEnvelopeSound prog env && decide (env.requiredCu ≤ fuel) && holdsEnvelope env st) = true
  · simp only [hguard, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact (runSpecializedFastClone_exact prog env sys fuel st hguard.1.1 hguard.1.2 hguard.2).1
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]

/-- **Universal Untrusted-Oracle Speculative Soundness (`speculativeFastClone_sound`):**
    For **EVERY** untrusted oracle `oracle : EnvelopeOracle` (even an adversarial or
    hallucinating AI model!), **EVERY** `prog : IrProg`, **EVERY** `sys`, `fuel`, `st`,
    `runWithUntrustedOracle oracle prog sys fuel st` produces the EXACT same `ExitCode`,
    remaining `cu`, `GuestMem`, `frames`, `pc`, and `r0` (`OutcomeObsEq`) as `runIrFuel prog`! -/
theorem speculativeFastClone_sound (oracle : EnvelopeOracle) (prog : IrProg)
    (sys : SyscallHandler) (fuel : Nat) (st : VmState) :
    OutcomeObsEq
      (runWithUntrustedOracle oracle prog sys fuel st)
      (runIrFuel prog sys fuel st) := by
  unfold runWithUntrustedOracle
  cases oracle prog with
  | none     => exact OutcomeObsEq.refl _
  | some env => exact OutcomeObsEq.of_eq (speculativeFastClone_exact prog env sys fuel st)

/-- **Verified DAG Worst-Case CU Bound Theorem (`verifyMaxDagCu_sound`):**
    Whenever `verifyMaxDagCu prog fuelBound = some maxCu`, any invocation satisfying
    the analyzed envelope with `maxCu ≤ fuel` never halts with `.outOfCompute`! -/
theorem verifyMaxDagCu_sound (prog : IrProg) (fuelBound maxCu : Nat)
    (hv : verifyMaxDagCu prog fuelBound = some maxCu) :
    maxCu ≤ fuelBound ∧
    ∃ ve : VerifiedEnvelope prog,
      ve.env.requiredCu = maxCu ∧
      ∀ (sys : SyscallHandler) (fuel : Nat) (st : VmState),
        maxCu ≤ fuel →
        holdsEnvelope ve.env st = true →
        runSpecializedFastClone prog ve.env st = runIrFuel prog sys fuel st ∧
        (∀ s, runIrFuel prog sys fuel st ≠ .halt .outOfCompute s) := by
  unfold verifyMaxDagCu at hv
  cases han : analyzeFastCloneEnvelope prog with
  | none => simp [han] at hv
  | some ve =>
    simp only [han] at hv
    split at hv
    · rename_i hle
      injection hv with hmax
      subst hmax
      refine ⟨hle, ve, rfl, fun sys fuel st hfuel hholds => ?_⟩
      obtain ⟨heq, hnoOoc⟩ := runSpecializedFastClone_exact prog ve.env sys fuel st ve.sound hfuel hholds
      exact ⟨heq, fun s h => hnoOoc s (heq.trans h)⟩
    · cases hv

/-- **Crown Zero-TCB End-to-End AI-Compiler Theorem (`executeAiSpeculative_sound`):**
    Composing ANY untrusted learned pass-schedule policy `policy : LearnedPassPolicy`
    with ANY untrusted speculative trace-envelope oracle `oracle : EnvelopeOracle`
    preserves 100% exact Solana sBPF `v0..v3` consensus semantics against `Sbpf.runFuel`
    for ALL `prog`, `sys`, `fuel`, and `st`! -/
theorem executeAiSpeculative_sound (policy : LearnedPassPolicy) (oracle : EnvelopeOracle)
    (prog : VerifiedProgram) {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq
      (executeAiSpeculative policy oracle prog sys fuel st)
      (Sbpf.runFuel prog sys fuel st) := by
  unfold executeAiSpeculative
  have h1 := speculativeFastClone_sound oracle (compileWithPolicy policy prog) sys fuel st
  have h2 := learnedPolicy_hallucination_proof policy prog hsys fuel st hwf
  exact h1.trans h2

/-- Concrete Zero-TCB AI-Compiler pipeline using `distilledSolanaPolicy` + `analyzeFastCloneEnvelope`. -/
def verifiedEnvelopeOracle : EnvelopeOracle := fun ir =>
  (analyzeFastCloneEnvelope ir).map VerifiedEnvelope.env

theorem executeDistilledSpeculative_sound (prog : VerifiedProgram)
    {sys : SyscallHandler} (hsys : SyscallWf sys)
    (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq
      (executeAiSpeculative distilledSolanaPolicy verifiedEnvelopeOracle prog sys fuel st)
      (Sbpf.runFuel prog sys fuel st) :=
  executeAiSpeculative_sound distilledSolanaPolicy verifiedEnvelopeOracle prog hsys fuel st hwf

end SpeculativeEnvelope

/-! ## Section 5: Kernel-Verified Non-Vacuity Witnesses on Production Solana Contracts -/

section ProductionWitnesses

/-- **Non-Vacuity Witness 1 (`vaultSolventTransferProg`, sBPF v1):**
    `analyzeFastCloneEnvelope` succeeds on the policy-compiled SPL vault contract with exact
    `requiredCu = 22`, `requiredInputBytes = 40`, `requiredStackBytes = 80`, `writesInput = true`,
    `writesStack = true`; the 4-check entry guard hits (`holdsEnvelope = true`) and executes the
    zero-check fast clone producing exact `r0 = 0`, `cu = 78`, updated vault balances `(3500, 2700)`,
    and `receipt = 1`! -/
theorem vaultSolventTransfer_fastClone_witness :
    let ir := compileWithPolicy distilledSolanaPolicy vaultSolventTransferProg
    let init := mkSolanaState (packU64Fields [5000, 1200, 1500, 1000, 0]) 100
    ∃ ve : VerifiedEnvelope ir,
      analyzeFastCloneEnvelope ir = some ve ∧
      ve.env.requiredCu = 22 ∧
      ve.env.requiredInputBytes = 40 ∧
      ve.env.requiredStackBytes = 80 ∧
      ve.env.writesInput = true ∧
      ve.env.writesStack = true ∧
      holdsEnvelope ve.env init = true ∧
      ∃ sFast : VmState,
        runSpecializedFastClone ir ve.env init = .halt .ok sFast ∧
        sFast.getReg 0 = 0 ∧
        sFast.cu = 78 ∧
        sFast.mem.load .b8 0x400000000 = some 3500 ∧
        sFast.mem.load .b8 0x400000008 = some 2700 ∧
        sFast.mem.load .b8 0x400000020 = some 1 := by
  let ir := compileWithPolicy distilledSolanaPolicy vaultSolventTransferProg
  let init := mkSolanaState (packU64Fields [5000, 1200, 1500, 1000, 0]) 100
  have hchk :
      (match analyzeFastCloneEnvelope ir with
       | none => false
       | some ve =>
         ve.env.requiredCu == 22 &&
         ve.env.requiredInputBytes == 40 &&
         ve.env.requiredStackBytes == 80 &&
         ve.env.writesInput &&
         ve.env.writesStack &&
         holdsEnvelope ve.env init &&
         match runSpecializedFastClone ir ve.env init with
         | .halt .ok s =>
           s.getReg 0 == 0 && s.cu == 78 &&
           s.mem.load .b8 0x400000000 == some 3500 &&
           s.mem.load .b8 0x400000008 == some 2700 &&
           s.mem.load .b8 0x400000020 == some 1
         | _ => false) = true := by
    decide +kernel
  cases han : analyzeFastCloneEnvelope ir with
  | none => simp [han] at hchk
  | some ve =>
    simp only [han] at hchk
    cases hrun : runSpecializedFastClone ir ve.env init with
    | cont _ => simp [hrun] at hchk
    | halt code sFast =>
      cases code with
      | ok =>
        simp only [hrun, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨⟨⟨⟨⟨hcuR, hinR⟩, hstR⟩, hwrI⟩, hwrS⟩, hholds⟩, ⟨⟨⟨⟨hr0, hcu⟩, h0⟩, h8⟩, h20⟩⟩ := hchk
        exact ⟨ve, han, hcuR, hinR, hstR, hwrI, hwrS, hholds, sFast, hrun, hr0, hcu, h0, h8, h20⟩
      | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
      | invalidCallTarget | executionOverrun | syscallAbort =>
        simp [hrun] at hchk

/-- **Guard-Miss Fallback Witness (`vaultSolventTransfer_lowCu_fallback`):**
    When `cu = 10 < 22`, `holdsEnvelope` returns `false`, `runWithSpeculativeFastClone`
    immediately falls back to `runIrFuel`, and halts with exact `.outOfCompute` matching `Sbpf.runFuel`! -/
theorem vaultSolventTransfer_lowCu_fallback :
    let ir := compileWithPolicy distilledSolanaPolicy vaultSolventTransferProg
    let lowCuInit := mkSolanaState (packU64Fields [5000, 1200, 1500, 1000, 0]) 10
    ∃ ve : VerifiedEnvelope ir,
      analyzeFastCloneEnvelope ir = some ve ∧
      holdsEnvelope ve.env lowCuInit = false ∧
      ∃ sFast : VmState,
        runWithSpeculativeFastClone ir ve.env defaultSyscallHandler 64 lowCuInit = .halt .outOfCompute sFast ∧
        sFast.cu = 0 := by
  let ir := compileWithPolicy distilledSolanaPolicy vaultSolventTransferProg
  let lowCuInit := mkSolanaState (packU64Fields [5000, 1200, 1500, 1000, 0]) 10
  have hchk :
      (match analyzeFastCloneEnvelope ir with
       | none => false
       | some ve =>
         (!holdsEnvelope ve.env lowCuInit) &&
         match runWithSpeculativeFastClone ir ve.env defaultSyscallHandler 64 lowCuInit with
         | .halt .outOfCompute s => s.cu == 0
         | _ => false) = true := by
    decide +kernel
  cases han : analyzeFastCloneEnvelope ir with
  | none => simp [han] at hchk
  | some ve =>
    simp only [han] at hchk
    cases hrun : runWithSpeculativeFastClone ir ve.env defaultSyscallHandler 64 lowCuInit with
    | cont _ => simp [hrun] at hchk
    | halt code sFast =>
      cases code with
      | outOfCompute =>
        simp only [hrun, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
        exact ⟨ve, han, hchk.1, sFast, hrun, hchk.2⟩
      | ok | divByZeroOrOverflow | accessViolation | callDepthExceeded
      | invalidCallTarget | executionOverrun | syscallAbort =>
        simp [hrun] at hchk

/-- **Non-Vacuity Witness 2 (`ammMulDiv64Prog`, sBPF v0):**
    `analyzeFastCloneEnvelope` succeeds on the policy-compiled AMM constant-product swap
    with exact `requiredCu = 22`, `requiredInputBytes = 32`, `requiredStackBytes = 0`,
    `writesInput = true`, `writesStack = false`; the entry guard hits and the zero-check
    hot clone computes `dy = 400_000`, `x' = 1_250_000`, `y' = 1_600_000`! -/
theorem ammMulDiv64_fastClone_witness :
    let ir := compileWithPolicy distilledSolanaPolicy ammMulDiv64Prog
    let init := mkSolanaState (packU64Fields [1000000, 2000000, 250000, 0]) 100
    ∃ ve : VerifiedEnvelope ir,
      analyzeFastCloneEnvelope ir = some ve ∧
      ve.env.requiredCu = 22 ∧
      ve.env.requiredInputBytes = 32 ∧
      ve.env.requiredStackBytes = 0 ∧
      ve.env.writesInput = true ∧
      ve.env.writesStack = false ∧
      holdsEnvelope ve.env init = true ∧
      ∃ sFast : VmState,
        runSpecializedFastClone ir ve.env init = .halt .ok sFast ∧
        sFast.getReg 0 = 400000 ∧
        sFast.mem.load .b8 0x400000000 = some 1250000 ∧
        sFast.mem.load .b8 0x400000008 = some 1600000 ∧
        sFast.mem.load .b8 0x400000018 = some 400000 := by
  let ir := compileWithPolicy distilledSolanaPolicy ammMulDiv64Prog
  let init := mkSolanaState (packU64Fields [1000000, 2000000, 250000, 0]) 100
  have hchk :
      (match analyzeFastCloneEnvelope ir with
       | none => false
       | some ve =>
         ve.env.requiredCu == 22 &&
         ve.env.requiredInputBytes == 32 &&
         ve.env.requiredStackBytes == 0 &&
         ve.env.writesInput &&
         (!ve.env.writesStack) &&
         holdsEnvelope ve.env init &&
         match runSpecializedFastClone ir ve.env init with
         | .halt .ok s =>
           s.getReg 0 == 400000 &&
           s.mem.load .b8 0x400000000 == some 1250000 &&
           s.mem.load .b8 0x400000008 == some 1600000 &&
           s.mem.load .b8 0x400000018 == some 400000
         | _ => false) = true := by
    decide +kernel
  cases han : analyzeFastCloneEnvelope ir with
  | none => simp [han] at hchk
  | some ve =>
    simp only [han] at hchk
    cases hrun : runSpecializedFastClone ir ve.env init with
    | cont _ => simp [hrun] at hchk
    | halt code sFast =>
      cases code with
      | ok =>
        simp only [hrun, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
        obtain ⟨⟨⟨⟨⟨⟨hcuR, hinR⟩, hstR⟩, hwrI⟩, hwrS⟩, hholds⟩, ⟨⟨⟨hr0, hx⟩, hy⟩, hdy⟩⟩ := hchk
        exact ⟨ve, han, hcuR, hinR, hstR, hwrI, hwrS, hholds, sFast, hrun, hr0, hx, hy, hdy⟩
      | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
      | invalidCallTarget | executionOverrun | syscallAbort =>
        simp [hrun] at hchk

/-- Kernel-reducible `VerifiedProgram` form of `Trjitt.Bench.defiAccount8FieldProg` (sBPF v1,
    35 slots, 3 basic blocks; identical instructions & block layout without `while`-loop verifier
    opacity so Lean's kernel certifies the full trace witness directly). -/
def defiAccount8FieldKernelProg : VerifiedProgram where
  version  := .v1
  entryPc  := 0
  numSlots := 35
  insns    := #[
    some (.alu64Imm .add 10 (-64)),
    some (.ldx .b8 2 1 0),
    some (.ldx .b8 3 1 8),
    some (.ldx .b8 4 1 16),
    some (.ldx .b8 5 1 24),
    some (.ldx .b8 6 1 32),
    some (.ldx .b8 7 1 40),
    some (.ldx .b8 8 1 48),
    some (.ldx .b8 9 1 56),
    some (.stx .b8 10 6 (-8)),
    some (.stx .b8 10 8 (-16)),
    some (.stx .b8 10 9 (-24)),
    some (.endian .le64 4),
    some (.alu64Reg .add 3 7),
    some (.alu64Reg .mov 0 2),
    some (.alu64Reg .mul 0 4),
    some (.alu64Reg .mul 0 5),
    some (.alu64Imm .div 0 10000),
    some (.alu64Reg .mov 6 0),
    some (.jcc64Reg .lt 6 3 12),
    some (.ldx .b8 6 10 (-8)),
    some (.ldx .b8 8 10 (-16)),
    some (.ldx .b8 9 10 (-24)),
    some (.alu64Imm .rsh 7 8),
    some (.alu64Reg .add 6 7),
    some (.alu64Imm .add 8 1),
    some (.alu64Imm .add 9 1),
    some (.stx .b8 1 3 8),
    some (.stx .b8 1 6 32),
    some (.stx .b8 1 8 48),
    some (.stx .b8 1 9 56),
    some .exit,
    some (.stImm .b8 1 40 0),
    some (.alu64Imm .mov 0 0),
    some .exit
  ]
  isLeader := #[
    true,  false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false,
    true,  false, false, false, false, false, false, false, false, false, false, false,
    true,  false, false
  ]
  blocks := #[
    { startPc := 0,  endPc := 20, insnCount := 20 },
    { startPc := 20, endPc := 32, insnCount := 12 },
    { startPc := 32, endPc := 35, insnCount := 3 }
  ]
  pcToBlock := #[
    some 0, none, none, none, none, none, none, none, none, none,
    none,   none, none, none, none, none, none, none, none, none,
    some 1, none, none, none, none, none, none, none, none, none, none, none,
    some 2, none, none
  ]

/-- Universal consensus soundness specialization for `Trjitt.Bench.defiAccount8FieldProg`. -/
theorem defiAccount8Field_universal_sound (policy : LearnedPassPolicy) (oracle : EnvelopeOracle)
    {sys : SyscallHandler} (hsys : SyscallWf sys) (fuel : Nat) (st : VmState) (hwf : RegsWf st) :
    OutcomeObsEq
      (executeAiSpeculative policy oracle defiAccount8FieldProg sys fuel st)
      (Sbpf.runFuel defiAccount8FieldProg sys fuel st) :=
  executeAiSpeculative_sound policy oracle defiAccount8FieldProg hsys fuel st hwf

/-- **Non-Vacuity Witness 3 (`defiAccount8FieldKernelProg`, sBPF v1):**
    `analyzeFastCloneEnvelope` succeeds on the policy-compiled 8-field DeFi margin account
    kernel with exact `requiredCu = 32`, `requiredInputBytes = 64`, `requiredStackBytes = 88`,
    `writesInput = true`, `writesStack = true`; the 4-check entry guard hits and the zero-check
    hot clone computes the exact healthy margin update (`max_borrow = 40_000_000`, `cu = 68`)! -/
theorem defiAccount8Field_fastClone_witness :
    let ir := compileWithPolicy distilledSolanaPolicy defiAccount8FieldKernelProg
    let init := mkSolanaState (packU64Fields [500000, 100000, 100, 8000, 250, 25000, 42000000, 7]) 100
    ∃ ve : VerifiedEnvelope ir,
      analyzeFastCloneEnvelope ir = some ve ∧
      ve.env.requiredCu = 32 ∧
      ve.env.requiredInputBytes = 64 ∧
      ve.env.requiredStackBytes = 88 ∧
      ve.env.writesInput = true ∧
      ve.env.writesStack = true ∧
      holdsEnvelope ve.env init = true ∧
      ∃ sFast : VmState,
        runSpecializedFastClone ir ve.env init = .halt .ok sFast ∧
        sFast.getReg 0 = 40000000 ∧
        sFast.cu = 68 ∧
        sFast.mem.load .b8 0x400000008 = some 125000 ∧
        sFast.mem.load .b8 0x400000030 = some 42000001 ∧
        sFast.mem.load .b8 0x400000038 = some 8 := by
  let ir := compileWithPolicy distilledSolanaPolicy defiAccount8FieldKernelProg
  let init := mkSolanaState (packU64Fields [500000, 100000, 100, 8000, 250, 25000, 42000000, 7]) 100
  have hchk :
      (match analyzeFastCloneEnvelope ir with
       | none => false
       | some ve =>
         ve.env.requiredCu == 32 &&
         ve.env.requiredInputBytes == 64 &&
         ve.env.requiredStackBytes == 88 &&
         ve.env.writesInput &&
         ve.env.writesStack &&
         holdsEnvelope ve.env init &&
         match runSpecializedFastClone ir ve.env init with
         | .halt .ok s =>
           s.getReg 0 == 40000000 && s.cu == 68 &&
           s.mem.load .b8 0x400000008 == some 125000 &&
           s.mem.load .b8 0x400000030 == some 42000001 &&
           s.mem.load .b8 0x400000038 == some 8
         | _ => false) = true := by
    decide +kernel
  cases han : analyzeFastCloneEnvelope ir with
  | none => simp [han] at hchk
  | some ve =>
    simp only [han] at hchk
    cases hrun : runSpecializedFastClone ir ve.env init with
    | cont _ => simp [hrun] at hchk
    | halt code sFast =>
      cases code with
      | ok =>
        simp only [hrun, Bool.and_eq_true, beq_iff_eq] at hchk
        obtain ⟨⟨⟨⟨⟨⟨hcuR, hinR⟩, hstR⟩, hwrI⟩, hwrS⟩, hholds⟩, ⟨⟨⟨⟨hr0, hcu⟩, hdebt⟩, hslot⟩, hnonce⟩⟩ := hchk
        exact ⟨ve, han, hcuR, hinR, hstR, hwrI, hwrS, hholds, sFast, hrun, hr0, hcu, hdebt, hslot, hnonce⟩
      | outOfCompute | divByZeroOrOverflow | accessViolation | callDepthExceeded
      | invalidCallTarget | executionOverrun | syscallAbort =>
        simp [hrun] at hchk

/-- **Backward-Edge Rejection Witness (`fnv1aLoop_rejected_by_dag_analyzer`):**
    Cyclic programs like `fnv1aLoopProg` are cleanly rejected by `analyzeFastCloneEnvelope`
    (`= none`) and fall back to verified generic `runIrFuel`! -/
theorem fnv1aLoop_rejected_by_dag_analyzer :
    (analyzeFastCloneEnvelope (compileWithPolicy distilledSolanaPolicy fnv1aLoopProg)).isNone = true := by
  decide +kernel

/-- **Adversarial Hallucinating Oracle Rejection Witness:**
    An untrusted oracle proposing bogus under-estimated `requiredCu = 1` and `requiredInputBytes = 0`
    is unconditionally rejected by `checkEnvelopeSound = false`! -/
def adversarialHallucinatingOracle : EnvelopeOracle := fun prog =>
  some {
    entryPc            := prog.entryPc
    requiredCu         := 1
    requiredInputBytes := 0
    requiredStackBytes := 0
    writesInput        := false
    writesStack        := false
    r10Deltas          := Array.replicate prog.numSlots (some 0)
    maxCuBounds        := Array.replicate prog.numSlots 1
  }

theorem adversarialOracle_rejected_on_vault :
    let ir := compileWithPolicy distilledSolanaPolicy vaultSolventTransferProg
    ∃ env : TraceEnvelope,
      adversarialHallucinatingOracle ir = some env ∧
      checkEnvelopeSound ir env = false := by
  unfold adversarialHallucinatingOracle
  exact ⟨_, rfl, by decide +kernel⟩

/-- Exact `verifyMaxDagCu` witnesses for all 3 bounded-DAG Solana benchmarks. -/
theorem verifyMaxDagCu_benchmarks :
    verifyMaxDagCu (compileWithPolicy distilledSolanaPolicy vaultSolventTransferProg) 64 = some 22 ∧
    verifyMaxDagCu (compileWithPolicy distilledSolanaPolicy ammMulDiv64Prog) 64 = some 22 ∧
    verifyMaxDagCu (compileWithPolicy distilledSolanaPolicy defiAccount8FieldKernelProg) 64 = some 32 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end ProductionWitnesses

/-! ## Section 6: Compile-Time 3-Axiom Allowlist Gates (`#trjitt_verify_axioms`) -/

#trjitt_verify_axioms directInput_load_eq
#trjitt_verify_axioms directInput_store_eq
#trjitt_verify_axioms directStack_load_eq
#trjitt_verify_axioms directStack_store_eq
#trjitt_verify_axioms windowedRceWithSpan_sameVmStep
#trjitt_verify_axioms windowedRceWithSpan_sound
#trjitt_verify_axioms dynamicFrameWithSpan_sameVmStep
#trjitt_verify_axioms dynamicFrameWithSpan_sound
#trjitt_verify_axioms runPassSchedule_sound
#trjitt_verify_axioms runLearnedPolicy_sound
#trjitt_verify_axioms learnedPolicy_hallucination_proof
#trjitt_verify_axioms adaptivePolicy_hallucination_proof
#trjitt_verify_axioms distilledSolanaPolicy_sound
#trjitt_verify_axioms runSpecializedFastClone_exact
#trjitt_verify_axioms speculativeFastClone_exact
#trjitt_verify_axioms speculativeFastClone_sound
#trjitt_verify_axioms verifyMaxDagCu_sound
#trjitt_verify_axioms executeAiSpeculative_sound
#trjitt_verify_axioms executeDistilledSpeculative_sound
#trjitt_verify_axioms vaultSolventTransfer_fastClone_witness
#trjitt_verify_axioms vaultSolventTransfer_lowCu_fallback
#trjitt_verify_axioms ammMulDiv64_fastClone_witness
#trjitt_verify_axioms defiAccount8Field_universal_sound
#trjitt_verify_axioms defiAccount8Field_fastClone_witness
#trjitt_verify_axioms fnv1aLoop_rejected_by_dag_analyzer
#trjitt_verify_axioms adversarialOracle_rejected_on_vault
#trjitt_verify_axioms verifyMaxDagCu_benchmarks

end Trjitt.Pass.SpeculativeTrace
